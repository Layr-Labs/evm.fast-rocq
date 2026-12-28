From Candidate Require Import ProofBatch0094 ProofBatch0123 ProofBatch0090 ProofBatch0109 ProofBatch0097 ProofBatch0000 ProofBatch0022 ProofBatch0009 ProofBatch0081 ProofBatch0027 ProofBatch0063 ProofBatch0120 ProofBatch0043 ProofBatch0013 ProofBatch0080 ProofBatch0034 ProofBatch0004 ProofBatch0077 ProofBatch0083 ProofBatch0082 ProofBatch0067 ProofBatch0036 ProofBatch0018 ProofBatch0023 ProofBatch0054 ProofBatch0057 ProofBatch0005 ProofBatch0079 ProofBatch0056 ProofBatch0006 ProofBatch0078 ProofBatch0045 ProofBatch0074 ProofBatch0014 ProofBatch0007 ProofBatch0046 ProofBatch0003 ProofBatch0026 ProofBatch0059 ProofBatch0058 ProofBatch0084 ProofBatch0073 ProofBatch0088 ProofBatch0100 ProofBatch0037 ProofBatch0042 ProofBatch0038 ProofBatch0012 ProofBatch0030 ProofBatch0044 ProofBatch0015 ProofBatch0053 ProofBatch0049 ProofBatch0047 ProofBatch0055 ProofBatch0028 ProofBatch0061 ProofBatch0051 ProofBatch0062 ProofBatch0041 ProofBatch0076 ProofBatch0035 ProofBatch0069 ProofBatch0070 ProofBatch0068 ProofBatch0001 ProofBatch0075 ProofBatch0024 ProofBatch0072 ProofBatch0060 ProofBatch0052 ProofBatch0117 ProofBatch0016 ProofBatch0095 ProofBatch0101 ProofBatch0099 ProofBatch0033 ProofBatch0089 ProofBatch0118 ProofBatch0071 ProofBatch0096 ProofBatch0091 ProofBatch0107 ProofBatch0066 ProofBatch0092 ProofBatch0108 ProofBatch0011 ProofBatch0020 ProofBatch0019 ProofBatch0103 ProofBatch0106 ProofBatch0110 ProofBatch0122 ProofBatch0105 ProofBatch0085 ProofBatch0121 ProofBatch0098 ProofBatch0086 ProofBatch0114 ProofBatch0064 ProofBatch0102 ProofBatch0093.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qdx2.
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
Import QlA Qboj QGm Qb5n QbiQ QU Qnz Qaq Qih Qdl Qmg QKc QQ QFm QtK QcEy QIC Qi0 QN Qam Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

 
Lemma pop_success_parked (s u z:T) child top parent prev rest bs pl rows n bo arr tx log builder msg fence first:
current_chain s child top ((parent,prev)::rest) ->
receipt_packet_stack s msg ->packet_owner s bs tx msg fence first ->receipt_order s ->
frame_record parent ->w2n child+280<=w2n parent ->
full_packet u parent prev ->mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent prev bs pl rows n bo arr tx log builder msg fence first ->
evaluate(incorporate_success_call,u)=(None,z) ->
pop_headers s u parent ->
preserves_regions s u bs tx msg fence first ->
full_packet z parent prev /\
(forall p r,List.In(p,r)rest ->forall b len,relocated_segment s p b len ->
forall q,contained_word b len q ->memory z q=memory u q).
Proof.
intros C Floor Own Order Fr Gap Full M Ch I Run Prefix Pass.
destruct(pop_merge_inputs s u child top parent prev rest bs tx msg fence first C Floor Own Fr Full Prefix Pass)
as(Chain & Logs).
destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 I))as(h & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & Al & Limit & _ & _ & FM & MF & FH & _).
split;[exact(returned_collection_full u z parent prev h child M Fr Gap (proj1(proj1 I)) Ch Ptr Limit Al Full Run)|].
change(w2n h<=scratchStart)in Limit.
destruct(reserved_log_facts u bs pl rows n bo arr tx log builder msg fence first parent prev Fr Full FM ltac:(lia) Logs)
as(Log & Base).
destruct(Order child top _ C)as(_ & (_ & _ & Earlier) & _).
destruct(Own)as(owns & R & Seg).
destruct(Pass owns R)as(more & Ru & Sub).
destruct Ru as(h' & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
intros p r Old b len Part q Cell.
refine(protected_success_word u z child parent prev bs pl rows n bo arr tx log builder msg fence first [(parent,prev)]
Chain (or_introl eq_refl) Full M Fr Gap Ch I Log Base h old fresh warm L Run q (or_intror _)).
pose proof(Seg child top _ C p r (or_intror(or_intror Old)) b len (or_introl Part))as A.
destruct(Fit b len (Sub b len A))as(_ & _ & Roof).
unfold contained_word in Cell;split;[lia|].
intros a size Item;left.
pose proof(proj1(pop_headers_back s u parent Prefix) a size Item)as Back.
pose proof(Earlier a size Back p r Old b len (or_introl Part));lia.
Qed.
End Qdx2.

Module QaaT.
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
Import QlA Qc1 QU Qnz Qaq Qih Qdl Qmg QKc QQ Qpg QFm QtK QcEy Q6W Qdx2 Qboj QIC QaP Qi0 QN Qam Qatw Qad Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

 
Definition pop_span {F}(s u z:state 64 F) parent (rest:list(word 64*word 64)):=
memaddrs z=memaddrs u /\
(forall low,allocated_through low(globals u) ->allocated_through low(globals z)) /\
(forall p,owned_packet_cell u parent p ->memory z p=memory u p) /\
(forall p r,List.In(p,r)rest ->forall b len,relocated_segment s p b len ->
forall q,contained_word b len q ->memory z q=memory u q).

Definition pop_paths {F}(s t:state 64 F) child parent prev rest bs tx msg fence first:=
(pop_span s s t parent rest /\preserves_regions s t bs tx msg fence first) \/
exists u z pl rows n bo arr log builder,
mapped u /\has_word u(strlit "child")child /\
indexed_stack_state u parent prev bs pl rows n bo arr tx log builder msg fence first /\
evaluate(incorporate_success_call,u)=(None,z) /\
pop_span s s u parent rest /\pop_span s z t parent rest /\
preserves_regions s u bs tx msg fence first /\preserves_reservations z t bs tx msg fence first.

Lemma pop_span_heap (s u z:T) parent rest:
pop_span s u z parent rest ->
forall h k,heap_ptr_at u h ->w2n h<=w2n heap_limit ->heap_ptr_at z k ->w2n h<=w2n k.
Proof.
intros(_ & Grow & _) h k H Lim K.
destruct(Grow (w2n h)(ex_intro _ h (conj H (conj (N.le_refl _) Lim))))as(t & P & L & _).
unfold heap_ptr_at in K;rewrite K in P;injection P as <-;exact L.
Qed.

Lemma pop_without_merge (s t:T) parent prev rest bs tx msg fence first:
frame_record parent ->full_packet s parent prev ->
pop_span s s t parent rest ->preserves_regions s t bs tx msg fence first ->
receipt_pop_effect s t bs tx msg fence first parent prev rest.
Proof.
intros Fr Before (D & Grow & Words & Park) Pass.
pose proof(owned_pop_headers s t parent prev Before Words)as Band.
pose proof(full_packet_frame s t parent prev Before D Grow Words)as After.
refine(conj After(conj (fun p r I b len=>Park p r I b len)(conj Pass(conj _ _)))).
- intros hp _;exact(proj1(pop_same s t parent prev hp bs tx msg fence first Fr After Band)).
- exact(proj2(pop_same s t parent prev (n2w 0) bs tx msg fence first Fr After Band)).
Qed.

Lemma pop_with_merge (s u z t:T) child top parent prev rest bs pl rows n bo arr tx log builder msg fence first:
current_chain s child top ((parent,prev)::rest) ->
receipt_packet_stack s msg ->packet_owner s bs tx msg fence first ->receipt_order s ->
frame_record parent ->w2n child+280<=w2n parent ->
full_packet s parent prev ->mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent prev bs pl rows n bo arr tx log builder msg fence first ->
evaluate(incorporate_success_call,u)=(None,z) ->
pop_span s s u parent rest ->pop_span s z t parent rest ->
preserves_regions s u bs tx msg fence first ->preserves_reservations z t bs tx msg fence first ->
receipt_pop_effect s t bs tx msg fence first parent prev rest.
Proof.
intros C Floor Own Order Fr Gap Before M Ch I Run First Last Pass End.
pose proof First as(D & G & Keep & Park).
pose proof Last as(D' & G' & Keep' & Park').
pose proof(owned_pop_headers s u parent prev Before Keep)as Prefix.
pose proof(full_packet_frame s u parent prev Before D G Keep)as Full.
destruct(pop_success_parked s u z child top parent prev rest bs pl rows n bo arr tx log builder msg fence first
C Floor Own Order Fr Gap Full M Ch I Run Prefix Pass)as(Merged & Protected).
pose proof(owned_pop_headers z t parent prev Merged Keep')as Suffix.
pose proof(full_packet_frame z t parent prev Merged D' G' Keep')as After.
assert(Low:forall hp h,heap_ptr_at s hp ->heap_ptr_at u h ->w2n hp<=w2n h).
{ destruct Own as(_ & (hp & _ & _ & _ & Ptr & _ & Limit & _) & _).
intros x h H K;unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
exact(pop_span_heap s s u parent rest First hp h Ptr Limit K). }
assert(Grow:forall h stop,heap_ptr_at z h ->heap_ptr_at t stop ->w2n h<=w2n stop).
{ destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 I))as(hp & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & Al & Limit & _).
destruct(success_heap_growth u z hp M Ptr Al Limit Run)as(h & P & _ & _ & Hi).
intros k stop H T0;unfold heap_ptr_at in H;rewrite P in H;injection H as <-.
exact(pop_span_heap s z t parent rest Last h stop P Hi T0). }
destruct(pop_merge_effect s u z t child top parent prev rest bs pl rows n bo arr tx log builder msg fence first
C Floor Own Fr Gap Full After M Ch I Run Prefix Suffix Low Grow Pass End)as(Move & _ & Origin & Add).
refine(conj After(conj _ (conj Move(conj Origin Add)))).
intros p r Old b len Part q Cell.
now rewrite(Park' p r Old b len Part q Cell),(Protected p r Old b len Part q Cell),(Park p r Old b len Part q Cell).
Qed.
End QaaT.

Module QafP.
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
Import QAk QlA QaeW Qc1 QmL Qa0J QY QZ Qaq Qih Qdl Qul QpQ QUg QtK QaaT QIC Qhf Qi0 QN Qad Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma pop_span_join (s u z:T) parent prev rest:
full_packet s parent prev ->pop_span s s u parent rest ->
(forall p r,List.In(p,r)rest ->forall b len,relocated_segment s p b len ->relocated_segment u p b len) ->
pop_span u u z parent rest ->pop_span s s z parent rest.
Proof.
intros P (D & Grow & Keep & Park) Lift (Dz & Gz & Kz & Z).
refine(conj(eq_trans Dz D)(conj(fun low A=>Gz low(Grow low A))(conj _ _))).
- intros q Q;rewrite <- (Keep q Q);apply Kz.
refine(owned_cell_transfer u s parent prev q (full_packet_frame s u parent prev P D Grow Keep) _ Q).
intros b B;symmetry;exact(Keep b (owned_cell_transfer s u parent prev b P Keep B)).
- intros p r Old b len Part q Cell.
rewrite (Z p r Old b len (Lift p r Old b len Part) q Cell);exact(Park p r Old b len Part q Cell).
Qed.

Definition pop_transfer {F}(en mid:state 64 F) parent prev rest bs tx msg fence first:=
full_packet en parent prev /\pop_span en en mid parent rest /\
preserves_regions en mid bs tx msg fence first /\
forall p q,List.In(p,q)rest ->forall b len,relocated_segment en p b len ->relocated_segment mid p b len.

Lemma transfer_pop_paths (en mid t:T) child parent prev rest bs tx msg fence first:
pop_transfer en mid parent prev rest bs tx msg fence first ->
pop_paths mid t child parent prev rest bs tx msg fence first ->
pop_paths en t child parent prev rest bs tx msg fence first.
Proof.
intros(F & First & Pass & Lift)[(Span & Rest)|(u & z & pl & rows & n & bo & arr & log & builder & M & Ch & I & Call & Span & (D & G & W & Park) & R & End)].
- left;exact(conj(pop_span_join en mid t parent prev rest F First Lift Span)
(regions_compose en mid t _ _ _ _ _ Pass Rest)).
- right;exists u,z,pl,rows,n,bo,arr,log,builder.
refine(conj M(conj Ch(conj I(conj Call(conj(pop_span_join en mid u parent prev rest F First Lift Span)
(conj _ (conj(regions_compose en mid u _ _ _ _ _ Pass R)End))))))).
exact(conj D(conj G(conj W(fun p q H b len L=>Park p q H b len(Lift p q H b len L))))).
Qed.

Lemma pop_epilogue_transfer (s u:T) parent prev rest bs tx msg fence first:
frame_record parent ->scratchStart<=w2n prev ->
full_packet s parent prev ->tail_full s rest ->
(forall p r,List.In(p,r)rest ->frame_record p) ->
epilogue_protected s u ->preserves_reservations s u bs tx msg fence first ->
(forall p r,List.In(p,r)((parent,prev)::rest) ->parked_words s u p) ->
pop_transfer s u parent prev rest bs tx msg fence first.
Proof.
intros Fr Low Full Older Frames (High & _ & D & Grow) Pass Park.
change(w2n heap_limit)with scratchStart in High.
assert(Span:pop_span s s u parent rest).
{ refine(conj D(conj Grow(conj _ (fun p r I b len=>Park p r (or_intror I) b len)))).
pose proof Full as(tab & k & n & o & cap & z & w & _ & Ready & _).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp & H & _).
intros q Q;pose proof(full_pair s parent prev Full)as Pair.
destruct(pair_cells_above s parent prev hp Pair H Fr q Q)as[Below|Above].
- destruct(packet_heap_reserved s parent prev hp q Pair Fr H Q Below)as(b & len & Part & Cell).
exact(Park parent prev (or_introl eq_refl) b len Part q Cell).
- apply High;lia. }
assert(Lift:forall p r,List.In(p,r)rest ->forall b len,relocated_segment s p b len ->relocated_segment u p b len).
{ intros p r I b len A.
destruct(Frames p r I)as(P & Roof & _).
destruct(Older p r I)as(tab & k & n & o & cap & z & w & Pub & _ & (Lo & ON & NK & KT & TE) & _).
change scratchEnd with 2965299200 in Roof.
assert(Slot:gas_cell u p 136=gas_cell s p 136).
{ apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(relocated_back_five u s p tab b len (eq_trans Slot Pub) (eq_sym Slot) _ A).
intros i [<-|[<-|[<-|[<-|[]]]]];symmetry;apply High;
rewrite frame_slot_offset by(pose proof(w2n_lt p);lia);lia. }
assert(Pre:preserves_regions s u bs tx msg fence first).
{ intros owns R;exists owns;exact(conj(Pass owns R)(fun b len A=>A)). }
exact(conj Full(conj Span(conj Pre Lift))).
Qed.

Lemma pop_journal_transfer (start s u:T) child rec parent prev rest bs tx msg fence first log:
current_chain s child rec ((parent,prev)::rest) ->
packet_full_head start s ->packet_owner s bs tx msg fence first ->
frame_record parent ->scratchStart<=w2n prev ->
(forall p r,List.In(p,r)rest ->frame_record p) ->
epilogue_protected s u ->preserves_reservations s u bs tx msg fence first ->
group_pass s u log ->
(forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,relocated_segment s p b len ->
journal_group s log b len) ->
pop_transfer s u parent prev rest bs tx msg fence first.
Proof.
intros C Head (owns & R & Seg) Fr Low Older Prot Pass Journal Clear.
destruct(proj2 Head _ _ _ C)as((_ & _ & (_ & Packets & _) & _) & _).
refine(pop_epilogue_transfer s u parent prev rest bs tx msg fence first Fr Low
(Packets parent prev (or_introl eq_refl)) (fun p r I=>Packets p r (or_intror I)) Older Prot Pass _).
intros p r Old b len Part.
destruct R as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(Fit b len (Seg child rec _ C p r (or_intror Old) b len (or_introl Part)))as(Base & Size & Roof).
assert(Bound:forall hp,heap_ptr_at s hp ->w2n b+len<=w2n hp).
{ intros hp H;unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-;exact Roof. }
exact(proj2(Journal b len (fun _=>False) Base Size Bound (Clear p r Old b len Part))).
Qed.
End QafP.

Module Qbok.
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

Import Qc1 Qby QjH Qah Qee QfD Qff QbM Qaq QaK QQ Qct Qac QaP Qlp Qqy QN Qjt Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition pop_catch_effect {F}(s t:state 64 F) ev rec:=
memaddrs t=memaddrs s /\
(forall low,allocated_through low(globals s) ->allocated_through low(globals t)) /\
(forall a,w2n a<scratchStart ->memory t a=memory s a) /\
(forall a,handler_outside ev rec a ->memory t a=memory s a) /\
forall bs tx msg fence first,preserves_reservations s t bs tx msg fence first.

Lemma catch_effect {F}(s t:state 64 F) ev rec:
mapped s ->frame_record ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->startup_stack t ev rec ->
evaluate(child_catch,s)=(None,t) ->pop_catch_effect s t ev rec.
Proof.
intros Ms Fr Lo Gap Stack Run.
destruct(ordinary_call_exit _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "frame_exception")=Some([(strlit "err",One)],(exception_fn,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(single_arg_word _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
destruct Stack as(Ev & Cur & (ew & Empty) & _).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";builder_index_name true] ->
FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key k allow _ (exception_fn,en)(proj1 Ms) _ _ _ Body);
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:active_child en ev)by(unfold active_child;rewrite <-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite <-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite <-K by(do 2 right;now left);exact Empty).

destruct(exception_frame_keys en u ev rec err rv [strlit "ev"] ltac:(vm_compute;reflexivity) Ms E A C Fr Gap eq_refl Body)as(_ & Keep).

destruct(exception_catalog_footprint en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & Byte & _).
refine(conj D(conj _(conj Words(conj Keep _)))).
- intros low (hp & Ptr & Bound);exists hp;split;[|exact Bound].
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp)).
rewrite Keys by(cbn;auto);exact Ptr.
- intros bs tx msg fence first owns Rt.
exact(runtime_tables_heap_frame s (set_locals(locals s)u) _ _ _ _ _ _ Rt D Byte Keys (fun a B=>Words a ltac:(lia))).
Qed.

Lemma pop_catch_frame {F}(x y:state 64 F) ev rec:
state_frame y=state_frame x ->pop_catch_effect x y ev rec.
Proof.
intros Eq;refine(conj(f_equal (@memaddrs 64 F) Eq)(conj _(conj _(conj _ _)))).
- now rewrite(f_equal (@globals 64 F) Eq:globals y=globals x).
- now rewrite(f_equal (@memory 64 F) Eq:memory y=memory x).
- now rewrite(f_equal (@memory 64 F) Eq:memory y=memory x).
- intros;apply preserve_reservations_frame;exact Eq.
Qed.

Lemma pop_catch_join {F}(x y z:state 64 F) ev rec:
pop_catch_effect x y ev rec ->pop_catch_effect y z ev rec ->pop_catch_effect x z ev rec.
Proof.
intros(D & G & W & H & R)(D' & G' & W' & H' & R').
refine(conj(eq_trans D' D)(conj(fun low A=>G' low(G low A))(conj
(fun a B=>eq_trans (W' a B)(W a B))(conj(fun a B=>eq_trans (H' a B)(H a B)) _)))).
intros bs tx msg fence first;apply(preserve_reservations_trans x y z);auto.
Qed.

Lemma pop_suffix_effect {F}(z y:state 64 F) ev rec:
mapped z ->frame_record ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->startup_stack y ev rec ->
(state_frame y=state_frame z \/exists h u,state_frame h=state_frame z /\
evaluate(child_catch,h)=(None,u) /\state_frame y=state_frame u) ->
pop_catch_effect z y ev rec.
Proof.
intros M Fr Low Gap St [Eq|(h & u & H & Run & Y)].
- exact(pop_catch_frame z y ev rec Eq).
- assert(Mh:mapped h)by(change(mapped(state_frame h));now rewrite H).
assert(Su:startup_stack u ev rec)by(change(startup_stack(state_frame u)ev rec);now rewrite <-Y).
exact(pop_catch_join z h y ev rec (pop_catch_frame z h ev rec H)
(pop_catch_join h u y ev rec (catch_effect h u ev rec Mh Fr Low Gap Su Run)
(pop_catch_frame u y ev rec Y))).
Qed.
End Qbok.

Module Qa8B.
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

Import Qc1 QXT Qaq Qbok QaP Qqk Qqy QN.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Definition pop_word (ev rec a:word 64):=
w2n a+8<=scratchStart \/
(w2n rec+104<=w2n a /\w2n a<w2n ev /\scratchStart<=w2n a) \/
a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w.

Definition pop_tail {F}(s t:state 64 F) ev rec:=
memaddrs t=memaddrs s /\
(forall low,allocated_through low(globals s) ->allocated_through low(globals t)) /\
(forall a,pop_word ev rec a ->memory t a=memory s a) /\
forall bs tx msg fence first,preserves_reservations s t bs tx msg fence first.

Lemma catch_tail {F}(s t:state 64 F) ev rec:
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
pop_catch_effect s t ev rec ->pop_tail s t ev rec.
Proof.
intros Fr Low Gap (D & G & Heap & Keep & R).
refine(conj D(conj G(conj _ R))).
intros a [B|H];[apply Heap;lia|exact(Keep a (proj1(proj2(anc_active_cell ev rec a Fr Low Gap H))))].
Qed.

Lemma pop_tail_join {F}(x y z:state 64 F) ev rec:
pop_tail x y ev rec ->pop_tail y z ev rec ->pop_tail x z ev rec.
Proof.
intros(D & G & W & R)(D' & G' & W' & R').
refine(conj(eq_trans D' D)(conj(fun low A=>G' low(G low A))(conj
(fun a B=>eq_trans (W' a B)(W a B)) _))).
intros bs tx msg fence first;apply(preserve_reservations_trans x y z);auto.
Qed.

Lemma pop_tail_keys {F}(s t:state 64 F) ev rec:
memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k registered_handler_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,pop_word ev rec a ->memory t a=memory s a) ->pop_tail s t ev rec.
Proof.
intros D B K W;refine(conj D(conj _(conj W _))).
- intros low (hp & Ptr & Bound);exists hp;split;[rewrite K by(now left);exact Ptr|exact Bound].
- intros bs tx msg fence first owns Rt.
exact(runtime_tables_heap_frame s t _ _ _ _ _ _ Rt D B K (fun a A=>W a(or_introl A))).
Qed.
End Qa8B.

Module QbYJ.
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
Import Qc1 QI1 QY Qt9 QOw Qwu QZ Qaq Qa9e Qabt Qih QaK QQ QOy QpR QMr QaaT Qa8B QaP Qi0 QN Qam Qad Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

 
Definition pop_alloc {F}(s t:state 64 F) ev rec:=
memaddrs t=memaddrs s /\
(forall low,allocated_through low(globals s) ->allocated_through low(globals t)) /\
(forall a,pop_word ev rec a ->
(allocated_through (w2n a+8)(globals s) \/ scratchStart<=w2n a) ->
memory t a=memory s a) /\
forall bs tx msg fence first,preserves_reservations s t bs tx msg fence first.

Lemma fixed_pop_alloc {F}(s t:state 64 F) ev rec:
pop_tail s t ev rec ->pop_alloc s t ev rec.
Proof. intros(D & G & W & P);exact(conj D(conj G(conj(fun a A _=>W a A)P))). Qed.




Lemma pop_field_apart ev rec a i:
frame_record ev ->pop_word ev rec a ->i<=232 ->i<>88 ->i<>136 ->a<>(ev+n2w i)%w.
Proof.
intros (Lo & Hi & _) Q I A B E;subst a;change scratchEnd with 2965299200 in Hi.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct Q as[Small|[(_ & Small & _)|[Eq|Eq]]].
- rewrite Off in Small by lia;lia.
- rewrite Off in Small by lia;lia.
- apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia.
- apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia.
Qed.

Lemma pop_failed_accounting {F}(s t:state 64 F) ev rec r:
code s=guest_table ->active_child s ev ->frame_record ev ->
evaluate(failed_accounting,s)=(r,t) ->pop_tail s t ev rec.
Proof.
intros C Ev Fr Run;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(pop_tail_keys s t ev rec D B (fun k _=>failed_accounting_key s t r k C Run) _).
intros a A;apply(failed_accounting_frame s t ev r C Ev Run).
intros i I;apply(pop_field_apart ev rec a i Fr A);cbn in I;lia.
Qed.

Lemma pop_message_data {F}(s t:state 64 F) ev rec hp empty:
mapped s ->frame_record ev ->active_child s ev ->
heap_ptr_at s hp ->w2n hp<=scratchStart ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
gas_cell s ev 216=panSem.Word(n2w 0) ->
evaluate(message_set_retdata,s)=(None,t) ->pop_alloc s t ev rec.
Proof.
intros M Fr Ev Ptr Hi Emp Zero Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Away:forall a,pop_word ev rec a ->forall j,List.In j [144;152;216] ->a<>(ev+n2w j)%w).
{ intros a A j J;apply(pop_field_apart ev rec a j Fr A);cbn in J;lia. }
destruct(returned_message_retdata_length s t M Run)as(len & N & Bound).
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(zero_message_set_retdata s t ev empty(proj1 M) N Ev Emp Run)as(Gl & Keep).
apply fixed_pop_alloc;apply(pop_tail_keys s t ev rec D B);[intros;now rewrite Gl|intros a A;exact(Keep a(Away a A))].
- pose proof Fr as(Lo & Roof & _);change scratchEnd with 2965299200 in Roof.
pose proof(retdata_parent_read s ev 216(n2w 0) M Fr Ev ltac:(cbn;auto) Zero)as Cap.
assert(Pos:w2n(n2w 0:word 64)<w2n len).
{ change(w2n(n2w 0:word 64))with 0;destruct(N.eq_dec(w2n len)0)as[Z|Z];[exfalso;apply NZ;rewrite<-(n2w_w2n len),Z;reflexivity|lia]. }
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Bound;change(dimword 64)with 18446744073709551616;lia).
destruct(fresh_message_retdata s t ev hp len(n2w 0)(proj1 M) Ev Ptr Hi Lo
ltac:(change(dimword 64)with 18446744073709551616;lia) N Cap Pos Fit Run)
as(Keys & Span & _ & _ & _ & Keep).
change(w2n heap_limit)with scratchStart in Span.
assert(Stop:heap_ptr_at t (grown_retdata_heap hp len))by(unfold heap_ptr_at;rewrite Keys,FLOOKUP_UPDATE;reflexivity).
refine(conj D(conj _(conj _ _))).
+ intros l (h & Ph & Lim);unfold heap_ptr_at in Ptr;rewrite Ptr in Ph;injection Ph as <-.
exists(grown_retdata_heap hp len);split;[exact Stop|change(w2n heap_limit)with scratchStart;lia].
+ intros a A H;refine(Keep a _ (Away a A)).
destruct H as[(h & Ph & Lim)|High];[left|right;lia].
unfold heap_ptr_at in Ptr;rewrite Ptr in Ph;injection Ph as <-;lia.
+ intros bs tx msg fence first owns Rt.
refine(reserved_tables_across_older_frame s t _ _ _ _ _ hp _ owns Rt Ptr Stop _ _ _ _ D B _).
* unfold grown_retdata_heap,heap_next;apply aligned_align.
* change(w2n heap_limit)with scratchStart;lia.
* now rewrite Keys,FLOOKUP_UPDATE.
* now rewrite Keys,FLOOKUP_UPDATE.
* intros a A;apply Keep;[now left|apply Away;left;lia].
Qed.

Lemma pop_alloc_span {F}(x s t:state 64 F) parent prev rest hp:
frame_record parent ->full_packet s parent prev ->heap_ptr_at s hp ->w2n hp<=scratchStart ->
(forall p r,List.In(p,r)rest ->forall b len,relocated_segment x p b len ->
forall a,contained_word b len a ->allocated_through(w2n a+8)(globals s)) ->
pop_alloc s t parent prev ->pop_span x s t parent rest.
Proof.
intros Fr Full Ptr Limit Older (D & Grow & Keep & _).
refine(conj D(conj Grow(conj _ _))).
- intros a A.
destruct(active_cell_shape_hp s parent prev hp a(full_pair s parent prev Full)Fr Ptr A)as[H|H].
+ apply Keep;[left;lia|left].
exists hp;split;[exact Ptr|change(w2n heap_limit)with scratchStart;lia].
+ refine(Keep a (or_intror H)(or_intror _)).
pose proof Fr as(Lo & Hi & _);change scratchEnd with 2965299200 in Hi.
destruct H as[(_ & _ & S)|[->| ->]];[exact S| |];
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros p r Old b len Part a Cell.
pose proof(Older p r Old b len Part a Cell)as Fit.
apply Keep;[left|now left].
destruct Fit as(h & _ & L & B);change(w2n h<=scratchStart)in B;lia.
Qed.
End QbYJ.

Module QcEz.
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
Import SourceSemantics.
Import QpE QAk QdZ Qc1 QbEp QaNu QY Qaq Qih Qa1 QQ Qeg Qpg Qro QaN QUg QTC Qct QJ QbYJ QaaT Qtr Qi0 QmC QiA Qqy QN Qam QaF QbD.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import lemmas.
Import extra.

Lemma pop_result_push (s t:S) args ev rec r:
mapped s ->frame_record ev ->startup_stack s ev rec ->
parent_push_fits s ev ->return_log s ev rec ->full_packet s ev rec ->
evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
globals t=globals s /\
(forall a,owned_packet_cell s ev a ->memory t a=memory s a) /\
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a).
Proof.
intros M Fr St Fit (l & Slot & Place) Full Run Flow.
destruct(discard_push_slots s t args ev rec r M Fr St Fit Run Flow)as(-> & G & _).
split;[exact G|].
destruct St as(Ev & Cur & Empty & base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & Rest).
unfold parent_push_fits,cell_nat in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
destruct(source_work_total statement_steps(discard "stack_push" args)s)as(k & W).
destruct(discard_returned_grade _ _ _ _ _ Run W)as(vs & body & ls & sh & rv & z & j & A & L & Body & _ & -> & _).
assert(Enter:QJ.entry_call s(strlit "stack_push")args body ls sh)
by(exists vs;exact(conj A(conj L(normal_call_has_clock _ _ _ _ _ Run)))).
destruct(stack_push_entry_width s args body ls sh (proj1 M) Enter)as(-> & Width).
pose proof(returning_stack_push_frame (set_locals ls(dec_clock s)) z ev base cap sp rv M Fr Ev B Sp Cap
(proj1 Fit)(proj2 Fit) ltac:(pose proof(w2n_lt ev);lia) Width Body)as Keep.
pose proof Full as(tab & keys & nodes & ord & c & size & stride & _ & Ready & _).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp & H & _).
pose proof(full_pair s ev rec Full)as Pair.
split.
- intros a Own;apply Keep.
+ assert(Apart:(forall q,gas_cell s ev 88=panSem.Word q ->w2n q+24<=w2n base) \/w2n base+32*w2n cap<=w2n rec+104).
{ destruct(Place base cap B Cap)as[Bound|Bound];[left|now right].
intros q Q;rewrite Slot in Q;injection Q as <-;exact Bound. }
destruct(bank_misses_packet s ev rec base (w2n cap) hp Pair Fr H Low Gap Apart a Own);unfold outside_interval;lia.
+ destruct(active_cell_classify s ev rec hp a Pair Fr H Own)as[Below|(_ & Away)];[|apply Away;cbn;auto].
apply(pop_field_apart ev rec a 16 Fr (or_introl Below));lia.
- intros a A0;apply Keep;[unfold outside_interval;lia|apply(pop_field_apart ev rec a 16 Fr (or_introl A0));lia].
Qed.

Lemma pop_push_suffix (x s u t:S) args ev rec rest r:
mapped u ->frame_record ev ->startup_stack u ev rec ->
parent_push_fits u ev ->return_log u ev rec ->full_packet s ev rec ->
(forall p q,List.In(p,q)rest ->forall b len,relocated_segment x p b len ->w2n b+len<=scratchStart) ->
pop_span x s u ev rest ->
evaluate(discard "stack_push" args,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory u a) /\
pop_span x s t ev rest /\forall bs tx msg fence first,preserves_reservations u t bs tx msg fence first.
Proof.
intros M Fr St Fit Log P Old (D & Grow & W & Park) Run Flow.
pose proof(full_packet_frame s u ev rec P D Grow W)as Pu.
destruct(pop_result_push u t args ev rec r M Fr St Fit Log Pu Run Flow)as(G & Words & Heap).
destruct(evaluate_invariants _ _ _ _ Run)as(Dt & _ & Bt & _).
split;[exact Heap|].
split.
- refine(conj(eq_trans Dt D)(conj _(conj _ _))).
+ now rewrite G.
+ intros q Q;refine(eq_trans(Words q _)(W q Q)).
refine(owned_cell_transfer u s ev rec q Pu _ Q).
intros b B;symmetry;exact(W b (owned_cell_transfer s u ev rec b P W B)).
+ intros p q I b len L a A;rewrite Heap;[exact(Park p q I b len L a A)|].
specialize(Old p q I b len L);unfold contained_word in A;lia.
- intros bs tx msg fence first owns Rt.
refine(runtime_tables_heap_frame u t _ _ _ _ _ _ Rt Dt Bt _ Heap);now rewrite G.
Qed.
End QcEz.

Module Qb6e.
Import Qae.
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
Import SourceSemantics.
Import Qc1 QaNu Qa0K QY Qt9 Qwu Qrh Qaq Qih Qn6 Qa1 QnU QQ QSk QsO QnI QzB Qct QbYJ QcEz QaaT QaP Qtr Qi0 QN Qam QbD Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import lemmas.
Import extra.

Import ListNotations.

Definition pop_older (x s:S) (rest:list(word 64*word 64)):=
forall p r,List.In(p,r)rest ->forall b len,relocated_segment x p b len ->
forall a,contained_word b len a ->allocated_through(w2n a+8)(globals s).

Theorem pop_message_result (x s t:S) p ev rec rest r hp:
(p=failed_message_result \/p=cleanup_result) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
heap_ptr_at s hp ->w2n hp<=scratchStart ->gas_cell s ev 216=panSem.Word(n2w 0) ->
parent_push_fits s ev ->return_log s ev rec ->full_packet s ev rec ->
pop_older x s rest ->
(forall p0 q,List.In(p0,q)rest ->forall b len,relocated_segment x p0 b len ->w2n b+len<=scratchStart) ->
evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\
pop_span x s t ev rest /\forall bs tx msg fence first,preserves_reservations s t bs tx msg fence first.
Proof.
intros Which M Fr Low Gap St Ptr Hi Zero Fit Log Full Old Bound Run Flow.
assert(Shape:p=Seq message_set_retdata(message_result_push p))by(destruct Which as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(cleanup_step_then message_set_retdata (message_result_push p) s t r
ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto)
(proj1 M) Run Flow)as(u & Data & Push).
pose proof St as(Ev & Cur & (empty & Emp) & Pl).
pose proof(pop_message_data s u ev rec hp empty M Fr Ev Ptr Hi Emp Zero Data)as Alloc.
pose proof(pop_alloc_span x s u ev rec rest hp Fr Full Ptr Hi Old Alloc)as Span.
pose proof(retdata_parent_words_room s u ev rec hp empty M Ev Fr (or_introl Zero) Ptr Hi Low Gap Emp Data)as W.
pose proof(pre_keys message_set_retdata s u None (proj1 M) ltac:(cbn;tauto) Data)as K.
pose proof(kept_startup s u ev rec St W K)as Su.
assert(Fu:parent_push_fits u ev).
{ unfold parent_push_fits,cell_nat,gas_cell in *;rewrite !W by(unfold hcell,comp_cell;tauto);exact Fit. }
assert(Lu:return_log u ev rec).
{ refine(log_slots s u ev rec _ Log);intros i [->|[->| ->]];unfold gas_cell.
- apply W;unfold hcell,comp_cell;tauto.
- apply(proj1(proj2(proj2 Alloc)));[right;right;now left|right].
rewrite frame_offset by (first[exact Fr|lia]);pose proof(proj1 Fr);lia.
- apply W;unfold hcell,comp_cell;tauto. }
assert(Args:exists args,message_result_push p=discard "stack_push" args).
{ destruct Which as[->| ->];[exists [message_flag_argument 0]|exists [message_flag_argument 1]];reflexivity. }
destruct Args as(args & Eq);rewrite Eq in Push.
destruct(pop_push_suffix x s u t args ev rec rest r (mapped_preserved _ _ _ _ Data M)
Fr Su Fu Lu Full Bound Span Push Flow)as(Heap & End & Pass).
split.
- intros a A;rewrite Heap by lia;apply(proj1(proj2(proj2 Alloc)));[left;lia|left].
exists hp;split;[exact Ptr|change(w2n heap_limit)with scratchStart;lia].
- split;[exact End|intros bs tx msg fence first;apply(preserve_reservations_trans s u t);[exact(proj2(proj2(proj2 Alloc)) _ _ _ _ _)|apply Pass]].

Qed.
End Qb6e.

Module QblG.
Import QZ.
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
Import SourceSemantics.
Import QlA QaNu Qa0K QY Qt9 Qwu Qaq Qih QQ QnI QzB QUg Qct QbYJ Qb6e QaaT Qtr Qi0 QN Qam QbD Q1V Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import lemmas.
Import extra.

Import ListNotations.

 
Lemma anchored_span_join (x s u v:S) ev rec rest:
full_packet s ev rec ->pop_span x s u ev rest ->pop_span x u v ev rest ->
pop_span x s v ev rest.
Proof.
intros P (D & Grow & Keep & Park) (Dz & Gz & Kz & Z).
refine(conj(eq_trans Dz D)(conj(fun low A=>Gz low(Grow low A))(conj _ _))).
- intros q Q;rewrite <- (Keep q Q);apply Kz.
refine(owned_cell_transfer u s ev rec q (full_packet_frame s u ev rec P D Grow Keep) _ Q).
intros b B;symmetry;exact(Keep b (owned_cell_transfer s u ev rec b P Keep B)).
- intros p r Old b len Part q Cell.
rewrite (Z p r Old b len Part q Cell);exact(Park p r Old b len Part q Cell).
Qed.

Definition pop_ready (s:S) ev rec:=
startup_stack s ev rec /\parent_push_fits s ev /\return_log s ev rec /\
gas_cell s ev 216=panSem.Word(n2w 0).

Lemma pop_ready_frame (s t:S) ev rec:
pop_ready s ev rec ->keys_kept s t ->parent_fields s t ev ->
gas_cell t ev 88=gas_cell s ev 88 ->pop_ready t ev rec.
Proof.
intros (St & Fit & Log & Zero) Keys F L.
assert(K:forall i,i=8 \/i=16 \/i=88 \/i=216 \/i=232 ->gas_cell t ev i=gas_cell s ev i).
{ intros i I;destruct(N.eq_dec i 88)as[->|N88];[exact L|apply F;unfold success_parent_fields;cbn;lia]. }
refine(conj(kept_startup s t ev rec St (words_of_fields _ _ _ F) Keys)(conj _(conj _ _))).
- unfold parent_push_fits,cell_nat in *;rewrite !K by tauto;exact Fit.
- refine(log_slots s t ev rec _ Log);intros;apply K;tauto.
- rewrite K by tauto;exact Zero.
Qed.

Theorem pop_failed_arm (s t:S) child ev rec rest r hp bs tx msg fence first:
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
heap_ptr_at s hp ->w2n hp<=scratchStart ->pop_ready s ev rec ->full_packet s ev rec ->
(forall p q,List.In(p,q)rest ->forall b len,relocated_segment s p b len ->w2n b+len<=w2n hp) ->
w2n msg+176<=w2n hp ->
(forall a,evaluate(rollback_child_call,s)=(None,a) ->
gas_cell a msg 32=gas_cell s msg 32 /\
(forall p,scratchStart<=w2n p ->memory a p=memory s p) /\
pop_span s s a ev rest /\preserves_regions s a bs tx msg fence first) ->
evaluate(failed_message_arm,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
gas_cell t msg 32=gas_cell s msg 32 /\pop_paths s t child ev rec rest bs tx msg fence first.
Proof.
intros M Fr Low Gap Ptr Hi Ready Full Older MsgEnd Rollback Run Flow.
rewrite failed_message_code in Run.
destruct(cleanup_step_then rollback_child_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(a & Roll & After).
pose proof(mapped_preserved _ _ _ _ Roll M)as Ma.
destruct(cleanup_step_then child_merge_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Ma) After Flow)as(b & Merge & Next).
destruct(cleanup_step_then refund_if_charged _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma)) Next Flow)as(c & Refund & End).
assert(Account:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
destruct(Rollback a Roll)as(Target & High & Span & Pass).
assert(H:forall i,i<=232 ->gas_cell a ev i=gas_cell s ev i).
{ intros i I;apply High;rewrite frame_offset by(first[exact Fr|lia]);pose proof(proj1 Fr);lia. }
assert(Ra:pop_ready a ev rec).
{ refine(pop_ready_frame s a ev rec Ready (pre_keys _ _ _ _ (proj1 M) (or_introl eq_refl) Roll) _ (H 88 ltac:(lia))).
intros i I;apply H;unfold success_parent_fields in I;cbn in I;lia. }
pose proof(proj1(proj1 Ra))as Ev.
assert(Rc:pop_ready c ev rec).
{ refine(pop_ready_frame a c ev rec Ra (fun k _=>failed_accounting_key a c None k(proj1 Ma) Account)
(accounting_parent_fields a c ev None (proj1 Ma) Ev Fr Account) _).
apply(failed_accounting_frame a c ev None(proj1 Ma) Ev Account).
intros j J;apply field_apart;[exact Fr|lia|cbn in J;lia|cbn in J;lia]. }
assert(Pa:heap_ptr_at a hp)by(unfold heap_ptr_at;rewrite(fail_heap rollback_child_call s a None (proj1 M)(or_introl eq_refl)Roll);exact Ptr).
assert(Pc:heap_ptr_at c hp)by(unfold heap_ptr_at;rewrite(failed_accounting_key a c None _ (proj1 Ma)Account);exact Pa).
assert(Old:forall u:S,heap_ptr_at u hp ->pop_older s u rest).
{ intros u U p q I d len L w Cell;exists hp;split;[exact U|].
specialize(Older p q I d len L);unfold contained_word in Cell;change(w2n heap_limit)with scratchStart;lia. }
pose proof Span as(D & G & W & _).
pose proof(full_packet_frame s a ev rec Full D G W)as Fa.
pose proof(pop_failed_accounting a c ev rec None(proj1 Ma)Ev Fr Account)as Tail.
pose proof(pop_alloc_span s a c ev rec rest hp Fr Fa Pa Hi (Old a Pa)(fixed_pop_alloc a c ev rec Tail))as Ac.
pose proof(anchored_span_join s s a c ev rec rest Full Span Ac)as Sc.
pose proof Sc as(Dc & Gc & Wc & _).
pose proof(full_packet_frame s c ev rec Full Dc Gc Wc)as Fc.
destruct Rc as(St & Fit & Log & Zero).
assert(Bound:forall p q,List.In(p,q)rest ->forall d len,relocated_segment s p d len ->w2n d+len<=scratchStart)
by(intros p q I d len L;specialize(Older p q I d len L);lia).
destruct(pop_message_result s c t failed_message_result ev rec rest r hp (or_introl eq_refl)
(mapped_preserved _ _ _ _ Account Ma) Fr Low Gap St Pc Hi Zero Fit Log Fc (Old c Pc) Bound End Flow)as(Heap & Ct & Last).
split.
{ rewrite <-Target;unfold gas_cell.
assert(FitA:w2n(msg+n2w 32)%w+8<=w2n hp)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
rewrite Heap by assumption;apply(proj1(proj2(proj2 Tail)));left;lia. }
left;split;[exact(anchored_span_join s s c t ev rec rest Full Sc Ct)|].
intros owns Rt;destruct(Pass owns Rt)as(more & Ra0 & Sub).
exists more;exact(conj(Last bs tx msg fence first more (proj2(proj2(proj2 Tail)) bs tx msg fence first more Ra0))Sub).
Qed.
End QblG.

Module Qbol.
Import QY.
Import QZ.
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
Import Qc1 QI1 QwC Qacx QyB Qc5 QAJ QT QU Qqq Qaq Qih QQ QnI Qa9E QaN QzB QblG QaaT Qi0 Qqy QaQ QN Qam QaF Qad Qvx.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import alignment.

Import ListNotations.

 
Lemma pop_rollback_words {F}(s t:state 64 F) child bs tx msg fence first (owns:word 64->N->Prop):
mapped s ->has_word s(strlit "child")child ->frame_record child ->
rollback_ready s child ->child_message_links s child msg ->
runtime_tables_owning s bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
evaluate(rollback_child_call,s)=(None,t) ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M Ch Fr Ready Links Rt Bs Tx Msg Call.
destruct Ready as[(A & B)|(bound & account & storage & Access & _)].
- destruct(source_work_total statement_steps rollback_child_call s)as(k & Debit).
destruct(unchanged_child_rollback_call s t child k M Ch A B Call Debit)as(_ & Mem & Keys).
destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & Byte & _).
exact(conj(runtime_tables_heap_frame s t _ _ _ _ _ _ Rt D Byte(fun k _=>Keys k)(fun a _=>Mem a))
(conj(fun b len a _ _=>Mem a)(fun a _=>Mem a))).
- pose proof Rt as(hp & old & fresh & warm & _ & _ & Hi & _ & _ & _ & _ & _ & _ & _ & _ & _ & W & Group & _).
destruct(rollback_warm_members s hp bound child msg old fresh warm account storage owns W Group Access Links)as(_ & AR & SR).
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(unary_return s t _ _ _ child _ Fn Arg Call)as(ret & last & Body & ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:has_word en(strlit "child")child)by(unfold has_word,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(source_work_total statement_steps(function_body guestFn_rollback_child_access)en)as(k & Debit).

destruct(owned_access_rollback en last bs tx msg fence first owns child bound account storage ret k M Name Fr
(child_access_rows_frame s en bound child account storage eq_refl Access) Links
(runtime_tables_heap_frame s en bs tx msg fence first owns Rt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))
Bs Tx Msg Body Debit)as(_ & Post & Keep & Write & _).
split.
+ refine(runtime_tables_heap_frame last (set_locals(locals s)last) _ _ _ _ _ _ Post eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl)).
+ split;[exact Keep|].
intros a High;apply Write;intros [A|A];change(w2n hp<=scratchStart)in Hi.
* pose proof(truncate_cells_below _ _ _ AR a A);lia.
* pose proof(truncate_cells_below _ _ _ SR a A);lia.
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition pop_owned (s:S) ev rec (rest:list(word 64*word 64)) bs tx msg fence first:=
exists owns,runtime_tables_owning s bs tx msg fence first owns /\
owns bs 80 /\owns tx 72 /\owns fence(w2n first-w2n fence) /\
forall p r,List.In(p,r)((ev,rec)::rest) ->forall b len,relocated_segment s p b len ->owns b len.

Theorem failed_pop_owned (s t:S) child ev rec rest r hp bs tx msg fence first:
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
heap_ptr_at s hp ->w2n hp<=scratchStart ->pop_ready s ev rec ->full_packet s ev rec ->
has_word s(strlit "child")child ->frame_record child ->
rollback_ready s child ->child_message_links s child msg ->
pop_owned s ev rec rest bs tx msg fence first ->
evaluate(failed_message_arm,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
gas_cell t msg 32=gas_cell s msg 32 /\pop_paths s t child ev rec rest bs tx msg fence first.
Proof.
intros M Fr Low Gap Ptr Hi Ready Full Ch Fc Rdy Links (owns & Rt & Bs & Tx & Msg & Older) Run Flow.
pose proof Rt as(h0 & _ & _ & _ & H0 & _ & _ & _ & _ & FM & MF & FH & _).
unfold heap_ptr_at in H0;rewrite Ptr in H0;injection H0 as <-.
refine(pop_failed_arm s t child ev rec rest r hp bs tx msg fence first M Fr Low Gap Ptr Hi Ready Full _ ltac:(lia) _ Run Flow).
- intros p q I b len L.
pose proof Rt as(h & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
exact(proj2(proj2(Bounds b len(Older p q (or_intror I)b len L)))).
- intros a Call.
destruct(pop_rollback_words s a child bs tx msg fence first owns M Ch Fc Rdy Links Rt Bs Tx Msg Call)
as(_ & Keep & High).
split.
{ unfold gas_cell;apply(Keep fence (w2n first-w2n fence) _ Msg).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[exact High|split].
+ refine(conj(proj1(evaluate_invariants _ _ _ _ Call))(conj _(conj _ _))).
* intros l(h & H & B);exists h;rewrite(fail_heap rollback_child_call s a None (proj1 M)(or_introl eq_refl)Call);auto.
* intros w W;pose proof(full_pair s ev rec Full)as Pair.
destruct(active_cell_shape_hp s ev rec hp w Pair Fr Ptr W)as[Old|[Band|[->| ->]]].
-- destruct(packet_heap_reserved s ev rec hp w Pair Fr Ptr W Old)as(b & len & Seg & Cell).
exact(Keep b len w (Older ev rec(or_introl eq_refl)b len Seg)Cell).
-- apply High;lia.
-- apply High;rewrite frame_offset by(first[exact Fr|lia]);lia.
-- apply High;rewrite frame_offset by(first[exact Fr|lia]);lia.
* intros p q I b len L w Cell;exact(Keep b len w(Older p q(or_intror I)b len L)Cell).
+ intros X RX;pose proof(join_reservations s bs tx msg fence first owns X Rt RX)as Both.
destruct(pop_rollback_words s a child bs tx msg fence first _ M Ch Fc Rdy Links Both
(or_introl Bs)(or_introl Tx)(or_introl Msg)Call)as(Post & _).
exact(ex_intro _ _ (conj Post(fun b len (I:X b len)=>or_intror I))).
Qed.
End Qbol.

Module QaOw.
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
Import Qc1 QGm QmL QaXS QY QZ Qaq Qih Qdl QIO Qac QtK QcEy QafP Qbol Qboj QIC Qhf Qi0 QaQ QN Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Definition pop_resources {F}(s:state 64 F) parent prev rest bs tx msg fence first:=
reserved_chain s bs tx msg fence first ((parent,prev)::rest) /\
reserved_log s bs tx msg fence first parent.

Definition pop_roots {F}(s:state 64 F) bs tx msg fence first:=
exists owns,runtime_tables_owning s bs tx msg fence first owns /\
owns bs 80 /\owns tx 72 /\owns fence(w2n first-w2n fence).

Lemma parked_resources (s u:T) child rec parent prev rest bs tx msg fence first:
current_chain s child rec ((parent,prev)::rest) ->
receipt_packet_stack s msg ->packet_owner s bs tx msg fence first ->
(forall p q,List.In(p,q)((parent,prev)::rest) ->frame_record p) ->
tail_full s ((parent,prev)::rest) ->
epilogue_protected s u ->pop_transfer s u parent prev rest bs tx msg fence first ->
pop_resources u parent prev rest bs tx msg fence first.
Proof.
intros C Floor Own Frames Pack (High & _) (Full & (D & Grow & W & _) & Pass & _).
pose proof(full_packet_frame s u parent prev Full D Grow W)as Next.
destruct(pop_merge_inputs s u child rec parent prev rest bs tx msg fence first C Floor Own
(Frames parent prev(or_introl eq_refl)) Next (owned_pop_headers s u parent prev Full W) Pass)as(_ & Logs).
split;[|exact Logs].
destruct Own as(owns & Rt & Seg);destruct(Pass owns Rt)as(more & Ru & Sub).
exists more;split;[exact Ru|].
intros p q I b len L.
destruct(Frames p q I)as(P & Roof & _).
destruct(Pack p q I)as(tab & k & n & o & cap & z & w & Pub & _ & (Lo & ON & NK & KT & TE) & _).
change scratchEnd with 2965299200 in Roof;change(w2n heap_limit)with scratchStart in High.
assert(Back:relocated_segment s p b len).
{ refine(relocated_back_five s u p tab b len Pub _ _ L).
- apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i [<-|[<-|[<-|[<-|[]]]]];apply High;
rewrite frame_slot_offset by(pose proof(w2n_lt p);lia);lia. }
exact(conj(Sub b len(Seg child rec _ C p q (or_intror I) b len (or_introl Back)))
(Floor child rec _ C p q (or_intror I) b len (or_introl Back))).
Qed.

Lemma switched_resources (en x:T) parent prev rest bs tx msg fence first:
state_frame x=state_frame(switch_parent en parent prev) ->
pop_resources en parent prev rest bs tx msg fence first ->
pop_resources x parent prev rest bs tx msg fence first /\
(pop_roots en bs tx msg fence first ->pop_owned x parent prev rest bs tx msg fence first).
Proof.
intros Eq ((owns & R & Seg) & Log).
assert(Pass:preserves_reservations en x bs tx msg fence first).
{ apply(preserve_reservations_trans en (switch_parent en parent prev) x).
- exact(proj1(switch_keeps_reservations en parent prev bs tx msg fence first)).
- exact(preserve_reservations_frame _ _ _ _ _ _ _ Eq). }
assert(Mem:memory x=memory en)by exact(f_equal memory Eq).
assert(Chain:reserved_chain x bs tx msg fence first((parent,prev)::rest)).
{ exists owns;split;[exact(Pass owns R)|].
unfold relocated_segment,gas_cell;rewrite Mem;exact Seg. }
split.
- split;[exact Chain|].
unfold reserved_log,gas_cell;rewrite Mem.
intros l data cap Slot Data Size Small Low.
destruct(Log l data cap Slot Data Size Small Low)as(Above & Q & Rq & A).
split;[exact Above|exists Q;exact(conj(Pass Q Rq)A)].
- intros(X & Rx & Bs & Tx & Msg).
destruct Chain as(Q & Rq & A).
exists(fun b n=>X b n \/Q b n).
refine(conj(join_reservations x bs tx msg fence first X Q (Pass X Rx) Rq)
(conj(or_introl Bs)(conj(or_introl Tx)(conj(or_introl Msg)_)))).
intros p q I b len L;right;exact(proj1(A p q I b len L)).
Qed.
End QaOw.

Module QaDk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdu Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QcH Qe9 Qft Qe8 Qgi QhE Quq QcU.
Import QcV Qcg Qfd Qcs QaC Qm2 QmH Qi8 QcF QeQ.
Import lemmas.
Import Qbx QaA QeY Qat Qqc Qi8.
Import panLang.
Import Qj3 Qei QbI Qah QqC.
Import Parameters SourceSemantics.
Import alignment.
Import Qfi Qa0 Qhp Qb7 Qtn QcZ QaS.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdO Qam Qe8.
Import Qba Qao QPQ QER Qbl Qag Qaf Qab QcS QqR Qcz Qbp QfB.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFS Qi1 Qa9.
Import QYu QJr.
Import Qxb Qql.
Import QTH.
Import QfF Qfy QXb.
Import QvX.
Import Qcq Qsp Q2y.
Import Qg2 QJy Qg0 Qcg.
Import Quz Qbh.
Import QaX Qpt Qb2 Qaw.
Import QRD QX7.
Import Qsl.
Import Qh6 QbL Qke QJd Qto Qd4.

Import QD4.
Import Qhn QkB.
Import QhL QQb.
Import QaH QjA Qi5 Q21 QbE.

Import Qgo Qxt QMM Qgn QbX.
Import Qyu Qx2 QnV Qn3 Qdq Qcw QdK Qd9 Qlq Qfk Qe4 Qcc Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbV Qb8 Qbd QaS QaJ QbU Qa3 Qcr Qar Qam Qaz Qas QbN QZ QY QaD Qac QU Qae Qab Qb7 QaG.

Import QCx Qit Qdp.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Lemma older_caller_links {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder ->
forall hp stop,heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->
(forall h a,heap_ptr_at s h ->w2n bs<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a) ->
caller_table_links s ->caller_table_links t.
Proof.
intros Group (_ & _ & _ & _ & _ & _ & _ & _ & G1 & G2 & _) hp stop H P Le Dom Byte Older Links b u B U.
pose proof Group as(h & old & fresh & Ptr & _ & _ & BT & Th & Bg & Tg & Block & Tx & _).
rewrite G1 in B;injection B as <-;rewrite G2 in U;injection U as <-.
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(Links bs tx Bg Tg)as(Floor & Fields & hb & q & Pb & Sb & Rb & Wb).
split;[|split].
- apply(transaction_field_floor_frame s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold gas_cell;apply(Older hp _ H);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold heap_ptr_at in Pr;rewrite H in Pr;injection Pr as <-.
destruct(row_binding_member s tx _ _ spec Tx I)as(pre & item & post & Eq & (Sl & _)).
destruct(warmed_index_field s t bs pl rows n bo arr tx log builder hp stop false spec r
Group H I (transaction_field_fits spec I) (conj(proj1 Sl) Sr) Tr Le Dom Byte (fun a=>Older hp a H))as(St & Tt).
exists stop,r;exact(conj P(conj(proj2 St)Tt)).
- unfold heap_ptr_at in Pb;rewrite H in Pb;injection Pb as <-.
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(warmed_index_field s t bs pl rows n bo arr tx log builder hp stop true _ q
Group H Bin ltac:(change(72+8<=80);lia) Sb Rb Le Dom Byte (fun a=>Older hp a H))as(St & Tt).
exists stop,q;exact(conj P(conj St(conj Tt Wb))).
Qed.
Theorem admission_witness_links input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->
w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra en ->
withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra last /\
withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell directory floor /\
(caller_table_links en ->caller_table_links last).
Proof.
intros D start At Nib NB SB NF SF EF U P (G & Bounds & ExtraApart)
(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions) Run Cut.
set(builder:=BuilderKeyBuffer buf)in *.
pose proof G as(h & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & _).
unfold heap_ptr_at in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(witness_word_kept en last a rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At (proj1 Dir) Hi Top Nib A B U P Run Cut). }
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a)by(intros;apply Keep;lia).
destruct(catalog_account_witness input ctxt s0 k en last lower hp directory segments records zones bs pl rows n bo arr tx log builder nib rv
D At Nib NB U P G SB Dir Snap
ltac:(intros b len R;pose proof(catalog_read_piece_floor en hp directory segments records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Floor b len R);lia)
Run Cut)as(next & Grow & Out & Tables & _).
pose proof(catalog_index_witness_return input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf segments records zones
D At Nib NB U P G Ix SB Run Cut)as Index.
pose proof(withdrawal_group_witness_return input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv
D At Nib NB U P G SB Run Cut)as Group.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).

split.
- exact(ordinary_mark_layout_older en last bs pl rows n bo arr tx log buf extra hp next
(conj G(conj Bounds ExtraApart)) Group (proj1 Dir)(proj1 Out) Grow Dom Byte Old).
- split;[exists next,segments,records,zones;exact(conj Out(conj Tables(conj Index(conj Floor(conj (N.le_trans _ _ _ Bound Grow) Regions)))))|].
apply(older_caller_links en last bs pl rows n bo arr tx log builder G Group hp next (proj1 Dir)(proj1 Out) Grow Dom Byte).
intros h0 x Ph;unfold heap_ptr_at in Ph;rewrite(proj1 Dir)in Ph;injection Ph as <-;exact(Old x).
Qed.
Import Qah QT QhX Qhc Qbb.
Local Abbreviation optional := (function_body guestFn_get_account_optional).
Theorem admission_optional_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start optional s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
caller_table_links s ->query_owned extra addr ->has_word s(strlit "addr")addr ->
evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
caller_table_links t.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
refine(admission_optional_links bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key
s t addr rv Ms L C Links Q Addr _ Run).
intros u v r Here Lu Cu Live Body Time.
assert(Nu:FLOOKUP(globals u)nibble_key=Some(ValWord nib)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ (proj1 Ms) optional_nibble_stable Here));exact Nib. }
destruct(admission_witness_links input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r
D (reached_trans _ _ _ _ _ _ At Here) Nu NB SB NF SF EF U P Lu Cu Body ltac:(lia))as(Lv & Cv & W).
exact(conj Lv(conj Cv(W Live))).
Qed.
End QaDk.

Module QbtJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qyu Qx2 QnV Qn3 Qdq Qcw QdK Qd9 Qlq Qfk Qe4 Qcc Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbV Qb8 Qbd QaS QaJ QbU Qa3 Qcr Qar Qam Qaz Qas QbN QZ QY QaD Qac QU Qae Qab Qb7 QaG.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import extra.
Import panLang.
Import QCx Qog Qmk Qey Qbk QwU Qav QT QfB QaA QbG QbQ.
Local Abbreviation account := (function_body guestFn_get_account).

Import QaDk Qit Qdp.
Theorem admission_account_links input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start account s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
caller_table_links s ->query_owned extra addr ->has_word s(strlit "addr")addr ->
evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
caller_table_links t.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=ordinary_mark_layout bs pl rows n bo arr tx log buf extra).
set(Catalog:=withdrawal_scan_catalog (F:=HostMemory.HostMemory)).
assert(Frame:forall u v:state 64 HostMemory.HostMemory,state_frame v=state_frame u ->
Layout u /\ Catalog u bs pl rows n bo arr tx log buf cell directory floor ->
Layout v /\ Catalog v bs pl rows n bo arr tx log buf cell directory floor).
{ intros u v E [W S];split;[change(Layout(state_frame v));rewrite E;exact W|exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E S)]. }
rewrite get_account_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(Frame s en eq_refl (conj LayoutS C))as(Le & Ce).
destruct(admission_optional_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v
D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce (caller_table_links_frame s en eq_refl Links) Q eq_refl Get
ltac:(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia))as(Lz & Cz & Saved).
pose proof(caller_table_links_frame z b eq_refl Saved)as LbLinks.
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb & Cb).
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ End))as Result.
assert(Transition: Layout mid /\Catalog mid bs pl rows n bo arr tx log buf cell directory floor /\
caller_table_links mid).
{ destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj Lb(conj Cb LbLinks))].
assert(E:reached QG.entry_call start empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof Lb as(Group & Ext & _).
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M (declaration_base _ _ _ D)
E Ptr Align Hi ltac:(lia) Call)as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
destruct(active_catalog_older_frame b mid hp top bs pl rows n bo arr tx log buf cell directory floor
(path_mapped _ _ _ _ M E) Group Cb Hp Top AlignStop Span Dom Byte (fun a _ H=>Keep a H) Keys)as(Gm & Cm).
split;[exact(ordinary_mark_layout_older b mid bs pl rows n bo arr tx log buf extra hp top
Lb Gm Hp Top (proj1 Span) Dom Byte (fun a _ H=>Keep a H))|split;[exact Cm|]].

refine(older_caller_links b mid bs pl rows n bo arr tx log (BuilderKeyBuffer buf) Group Gm hp top Hp Top
(proj1 Span) Dom Byte _ LbLinks).
intros h x Hh _ Hx;unfold heap_ptr_at in Hh;rewrite Hp in Hh;injection Hh as <-;exact(Keep x Hx). }
destruct Transition as(Lm & Cm & W);destruct(Frame mid t Result(conj Lm Cm))as(Lt & Ct).
exact(conj Lt(conj Ct(caller_table_links_frame mid t Result W))).
Qed.
End QbtJ.

Module Q8Q.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qyu Qx2 QnV Qn3 Qdq Qcw QdK Qd9 Qlq Qfk Qe4 Qcc Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbV Qb8 Qbd QaS QaJ QbU Qa3 Qcr Qar Qam Qaz Qas QbN QZ QY QaD Qac QU Qae Qab Qb7 QaG.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import QCx QVL QYl Qqh QLa QV8 QcW Qav QWm QWT QfF Qbg QbI QT.
Import QaO QKu Qag.

Import QWJ Ql4 QYF QXR QH9 QaL Qkc Ql9 Qay Qby Qog Qat ProtectedGlobal QaW Qao QwV QbH.
Import QY7 QIy QY6 QWI QoR Qv9 QJv QfO QqH QaC QkD QAx QlG Qb6 Qcl.
Local Abbreviation mark:=(binding_name "sender").
Import QZB QZC QGp QhZ QnM Qdr Qms.
Import Q0O QRL QY8 QVM QMp Qb6 Q0y Qbu.
Import QYG QO6 Qey Q1a QGZ QbP Qjr QaY.
Import extra.
Local Abbreviation check := (function_body guestFn_check_transaction).
Local Abbreviation acct := (function_body guestFn_get_account).
Definition checked_account_tail := match first_sender_account_site with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example account_binding_shape:first_sender_account_site=
DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]checked_account_tail.
Proof. reflexivity. Qed.
Local Example account_prefix:
prefix_target(binding_name "acct")[strlit "sender"]check=Some first_sender_account_site /\
arithmetic_prefix(binding_name "acct")check=true.
Proof. vm_compute;split;reflexivity. Qed.

Import QaPQ Qap0 QbNs.

Import Qbs QbtJ Qit Qdp Qag Qxt Qgo Qgn Qb2.
Lemma caller_table_links_data {F}(s t:state 64 F):
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
caller_table_links s ->caller_table_links t.
Proof.
intros Data Dom Byte Links bs tx B T.
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as G.
rewrite G in B,T;destruct(Links bs tx B T)as(Fl & Fields & hp & r & H & (D & Cell) & R & W).
split;[apply(transaction_field_floor_frame s t tx Fl);intros;unfold gas_cell;now rewrite Mem|split].
- intros spec I;exact(linked_transaction_field_data s t tx spec Data Dom Byte(Fields spec I)).
- exists hp,r;split;[unfold heap_ptr_at;now rewrite G|].
split;[split;[now rewrite Dom|unfold gas_cell;now rewrite Mem]|exact(conj(truncate_row_data s t hp r Mem Dom Byte R)W)].
Qed.
Theorem admission_sender_linked_tail input ctxt s0 k s t lower bs pl rows n bo arr tx log buf c dir floor key h rv:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n bs<=w2n key ->w2n c+8<=w2n bs ->
w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
has_word s(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->sender_empty_rows s tx h ->
query_owned regions key ->ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
caller_table_links s ->exists next last,reached check s checked_account_tail next /\
evaluate(checked_account_tail,next)=(Some(panSem.Return rv),last) /\state_frame t=state_frame last /\
has_word next(strlit "sender")key /\sender_read_before_edit next tx key /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions next /\
withdrawal_scan_catalog next bs pl rows n bo arr tx log buf c dir floor /\caller_table_links next.
Proof.
intros regions D start U P At Run Cut SB Floor KeyLow Cell Buf KeyFit Sender AlignKey Low Empty Q Layout Scan Links.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct account_prefix as(Prefix & Pure).
destruct(checked_prefix_path _ _ _ _ Prefix check s s t rv (reached_root _ _) Run)
as(seen & done_ & Path & Seen & Slots & Sub).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Sub)as(t' & Run' & Fm);rewrite Run in Run';injection Run' as <-.
pose proof(arithmetic_prefix_data _ _ _ _ _ Path Pure (proj1 Ms))as Data.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:has_word seen(strlit "sender")key)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact Sender).
destruct(sender_read_nibble_order input ctxt s0 k seen D Rs)as(bs' & nib & B & Nib & Nlo).
rewrite account_binding_shape in Sub,Seen.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Seen Sub)
as(vs & pc & ls & rt & value & mid & last & Args & Look & Enter & Get & Next & Rest & Exit & _).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(value' & -> & Name & ->).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Send;rewrite Send in Args;injection Args as <-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in * end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(reached_return_time _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data
ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))
ltac:(rewrite(Qbg.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qbg.reached_byte_order _ _ _ _ At))
Layout Scan)as(Ls & Cs).
pose proof Ls as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
assert(EmptyEn:sender_empty_rows en tx h).
{ apply(sender_empty_rows_frame s en tx h);[change(memaddrs seen=memaddrs s);rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms))|
intros;exact(f_equal(fun mem=>mem a)(f_equal fst Data))|exact Empty]. }
pose proof(first_account_marked_return input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key h value
D (reached_trans _ _ _ _ _ _ At Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
ltac:(intros b len [[_ Hi]|[-> ->]];lia) Cell Buf KeyFit U P Ls Ce Q Name AlignKey Low EmptyEn Get ltac:(cbn in Time;lia))as Marked.
assert(Le:caller_table_links en).
{ apply(caller_table_links_frame seen en eq_refl).
exact(caller_table_links_data s seen Data (reached_domain _ _ _ _ Seen)
(Qbg.reached_byte_order _ _ _ _ Seen) Links). }
destruct(admission_account_links input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ At Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
ltac:(intros b len [[_ Hi]|[-> ->]];lia) Cell Buf KeyFit U P Ls Ce Le Q Name Get ltac:(cbn in Time;lia))
as(Lm & Cm & Keep).
exists q,last;split;[exact Next|split;[exact Rest|split;[exact(eq_trans Fm Exit)|]]].
split;[exact Send|split;[exact Marked|split;[exact Lm|]]].
split;[|exact(caller_table_links_frame mid q eq_refl Keep)].
exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm).
Qed.
End Q8Q.

Module QaD1.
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
Import Qaw QbI QFM QaAl QaxP QmL QavB QT QU Qhx QnR QbT QQ Qab QJ Qac Qq7 Q18 Qnq QaH QN Qam QDT Qdp Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Lemma publication_hash {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ptr len key st pad frontier ret:
let Tables:=fun u:state 64 F=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
mapped s ->Tables s ->caller_table_links s ->has_word s(strlit "code")ptr ->
has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n bs ->
evaluate(function_body guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin hp,
reached(function_body guestFn_set_code)s set_code_updates en /\
mapped en /\Tables en /\caller_table_links en /\
has_word en(strlit "h")hp /\has_word en(strlit "code_len")len /\
has_word en(strlit "code")ptr /\has_word en(strlit "addr")key /\
(forall a,query_words hp 32 a ->contained_word hp 32 a) /\
hash_reservations s en bs tx msg fence first hp /\call_records s en tx msg /\replay_extension s en bs tx msg /\
epilogue_protected s en /\setter_words s en bs tx msg fence first /\
evaluate(set_code_updates,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros Tables M R Links Code Len Addr Scratch Low Run.
pose proof R as(hp & os & fs & ws & H & Al & Cap & BT & TF & FM & MF & FH & _).
destruct(hash_before_updates s t hp len st pad frontier ret M H Cap Len Scratch Run)
as(en & fin & Visit & Hash & Narg & Loc & Top & Span & Gl & D & B & W & Updates & End).
set(next:=heap_next hp(n2w 32))in *.
assert(Align:aligned 3 next)by exact(aligned_heap_next _ _).
assert(Above:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)
by(intros a L U;apply W;[lia|now left]).
assert(Bs:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))
by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))
by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
pose proof(runtime_message_band s en bs pl rows n bo arr tx log builder msg fence first hp next
R H Top Align ltac:(lia) Bs Ts D B Above)as Re.
pose proof(payment_links_window s en bs tx msg fence first hp next
(message_table_regions bs pl rows n bo arr tx log builder fence first) hp 0 (w2n bs)
R H Top ltac:(lia) ltac:(left;lia) (or_intror eq_refl) Bs Ts D B (N.le_refl _)
(or_intror(message_prefix_region bs pl rows n bo arr tx log builder fence first))
(fun a L U _=>Above a L U) Links)as Le.
destruct(hash_resources s en bs pl rows n bo arr tx log builder msg fence first hp next
R Re H Top Align Span Gl D B Above)as(P & C & Ext).
exists en,fin,hp;refine(conj Visit(conj(path_mapped _ _ _ _ M Visit)(conj Re(conj Le(conj Hash(conj Narg
(conj _(conj _(conj _(conj P(conj C(conj Ext(conj _(conj (setter_words_heap s en bs tx msg fence first hp H Above)(conj Updates End))))))))))))))).
- unfold has_word;rewrite Loc by discriminate;exact Code.
- unfold has_word;rewrite Loc by discriminate;exact Addr.
- intros x(j & Jj & ->);unfold contained_word.
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt heap_limit);lia).
rewrite(query_cell_address hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
- split;[intros a High;apply W;[lia|right;lia]|split].
+ intros k I;rewrite Gl;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
+ split;[exact D|intros low(p & Ptr & Bound)].
exists next;split;[exact Top|rewrite(heap_fold s hp p H Ptr)in Bound;lia].
Qed.
End QaD1.

Module Qabm.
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
Import Qaw Qit QbI QFM QaxP QagL Qc1 QmL Q8v QaDd QavB QY QT QU QnR QbT QQ Qab QJ QaY Qac Qwm QaD1 Qhq Qaa QaH QN Qam QDT Qbk Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Publish.
Context {F:Type}(bs tx msg fence first:word 64).
Definition publication_effect (s t:state 64 F):Prop:=
caller_table_links t /\setter_protected s t /\preserves_reservations s t bs tx msg fence first /\
setter_words s t bs tx msg fence first /\call_records s t tx msg.

Definition publication_progress (s t:state 64 F) hash:Prop:=
publication_effect s t /\hash_reservations s t bs tx msg fence first hash.

Lemma publication_next (s x y:state 64 F) hash:
publication_progress s x hash ->publication_effect x y ->publication_progress s y hash.
Proof.
intros((_ & H & P & W & C) & Hash)(L & H' & P' & W' & C').
split;[|intros owns T;exact(P' _ (Hash owns T))].
exact(conj L(conj(setter_protected_trans s x y H H')
(conj(preserve_reservations_trans s x y _ _ _ _ _ P P')
(conj(setter_words_trans s x y bs tx msg fence first P W W')
(call_records_trans s x y _ _ C C'))))).
Qed.

Local Abbreviation root:=(function_body guestFn_set_code).
Theorem publication_updates pl rows n bo arr log builder (s t:state 64 F)ptr len key st pad frontier ret lower:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links s ->has_word s(strlit "code")ptr ->
has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n bs ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(forall x y v tab desc hash,reached root s(function_body guestFn_jset)x ->
mapped x ->publication_progress s x hash ->(forall a,query_words hash 32 a ->contained_word hash 32 a) ->
has_word x(strlit "t")tab ->has_word x(strlit "key")hash ->has_word x(strlit "value")desc ->
gas_cell x tx 48=panSem.Word tab ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->
lower<=clock y ->publication_effect x y) ->
(forall b x y v hash,(b=function_body guestFn_get_account \/b=function_body guestFn_modify_state_commit) ->
reached root s b x ->mapped x ->publication_progress s x hash ->has_word x(strlit "addr")key ->
evaluate(b,x)=(Some(panSem.Return v),y) ->lower<=clock y ->publication_effect x y) ->
publication_effect s t.
Proof.
intros M R Links Code Len Addr Scratch Low Run Time Publish Account.
destruct(publication_hash s t bs pl rows n bo arr tx log builder msg fence first ptr len key st pad frontier ret
M R Links Code Len Addr Scratch Low Run)
as(en & fin & hp & Visit & Me & Ge & Le & Hash & Narg & Ptr & Key & Words & Own & C & Ext & High & Preserved & Updates & Back).
assert(Initial:publication_progress s en hp).
{ split;[|exact Own].
refine(conj Le(conj(setter_full s en High)(conj _(conj Preserved C)))).
intros owns T;exact(runtime_table_restriction en bs tx msg fence first _ owns (fun b len I=>or_introl I)(Own owns T)). }
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ destruct(Ge)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T & _);exact T. }
assert(AfterCall:forall b x y v,reached set_code_updates en b x ->
evaluate(b,x)=(Some(panSem.Return v),y) ->reached root s b x /\mapped x /\lower<=clock y).
{ intros b x y v Hit Body;pose proof(reached_trans _ _ _ _ _ _ Visit Hit)as Site.
pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Run,Body in H;cbn[snd]in H.
exact(conj Site(conj(path_mapped _ _ _ _ M Site)(N.le_trans _ _ _ Time H))). }
pose (I:=fun x=>publication_progress s x hp).
assert(Current:forall x,I x ->runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
{ intros x ((_ & _ & P & _) & _);exact(P (message_table_regions bs pl rows n bo arr tx log builder fence first) R). }
assert(Move:forall x y,mapped y ->state_frame y=state_frame x ->I x ->I y).
{ intros x y My E Px;pose proof Px as((L & _) & _).
apply(publication_next s x y hp Px).
refine(conj(caller_table_links_frame x y E L)(conj(setter_full x y(epilogue_frame x y E))
(conj(preserve_reservations_frame x y _ _ _ _ _ E)(conj _
(call_records_frame x y _ _ E))))).
intros owns Rt b size O Lb a W;exact(f_equal(fun z:state 64 F=>memory z a)E). }
assert(Pfin:I fin).
{ refine(setter_updates en I tx ptr len hp Me Move _ _ _ _ fin ret Ts Hash Ptr Narg Updates Initial).
- intros x Px;destruct(Current x Px)as(h & _ & _ & _ & H & A & Cap & _);exists h;auto.
- intros x y p top Mx Frame Keys Keep Px.
pose proof(Current x Px)as Rx.
apply(publication_next s x y hp Px).
destruct(install_resources x y bs pl rows n bo arr tx log builder msg fence first p top Frame Rx)as(P & Rec & Rep).
refine(conj(payment_runtime_frame x y bs tx msg fence first (message_table_regions bs pl rows n bo arr tx log builder fence first)
p top Rx Frame(proj1(proj1 Px)))(conj _(conj P(conj _ Rec)))).
+ apply setter_full.
destruct Frame as[H T Al Span _ _ D _ _].
split;[exact Keep|split].
* intros k J;apply Keys;destruct J as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
* split;[exact D|intros low(q & Q & Bound)].
exists top;split;[exact T|rewrite(heap_fold x p q H Q)in Bound;lia].
+ apply(setter_words_heap x y bs tx msg fence first p (table_heap_before _ _ _ _ Frame)).
intros a _;exact(table_older_words _ _ _ _ Frame a).
- intros x y v tab desc Hit T K V Slot Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site & Mx & Ty).
exact(publication_next s x y hp Px (Publish x y v tab desc hp Site Mx Px Words T K V Slot Body Ty)).
- intros b x y v Which Hit Inh Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site & Mx & Ty).
exact(publication_next s x y hp Px (Account b x y v hp Which Site Mx Px (Inh key Key) Body Ty)). }
exact(proj1(Move fin t (mapped_preserved _ _ _ _ Run M) Back Pfin)).
Qed.
End Publish.
End Qabm.

Module Qan9.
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
Import Qaw Q8Q QFM QaIN Qc1 Q8v QavB QY QT Qzy QyY QU QQ Qab QJ Qac Qag Qabm Qazi QaH Qqy QN Qdp.
Open Scope N_scope.
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation jset := (function_body guestFn_jset).
Local Lemma lookups:
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.

Section Commit.
Context {F:Type}(bs tx msg fence first:word 64).
Let Step:=@publication_effect F bs tx msg fence first.

Lemma publish_data (x y:state 64 F):
caller_table_links x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Step x y.
Proof.
intros L E D B.
assert(Gl:globals y=globals x)by exact(f_equal snd E).
assert(Mem:memory y=memory x)by exact(f_equal fst E).
refine(conj(caller_table_links_data x y E D B L)(conj _(conj _(conj _(conj _ (mark_links_data x y tx E D B)))))).
- intros sp _;split;[intros;now rewrite Mem|split;[intros;now rewrite Gl|split;[exact D|now rewrite Gl]]].
- intros owns R;exact(runtime_tables_heap_frame x y bs tx msg fence first owns R D B ltac:(intros;now rewrite Gl) ltac:(intros;now rewrite Mem)).
- intros X R b len O Lb a C;now rewrite Mem.
- unfold gas_cell;now rewrite Mem.
Qed.

Lemma publish_join (s x y:state 64 F):Step s x ->Step x y ->Step s y.
Proof.
intros(_ & H & P & W & C)(L & Hy & Py & Wy & Cy).
exact(conj L(conj(setter_protected_trans s x y H Hy)
(conj(preserve_reservations_trans s x y bs tx msg fence first P Py)
(conj(setter_words_trans s x y bs tx msg fence first P W Wy)(call_records_trans s x y tx msg C Cy))))).
Qed.

Theorem publication_commit (s t:state 64 F) key ret pl rows n bo arr log builder:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links s ->has_word s(strlit "addr")key ->
evaluate(commit,s)=(Some(panSem.Return ret),t) ->
(forall x y v tab value,reached commit s jset x ->mapped x ->Step s x ->
gas_cell x tx 16=Word tab ->has_word x(strlit "t")tab ->has_word x(strlit "key")key ->has_word x(strlit "value")value ->
evaluate(jset,x)=(Some(panSem.Return v),y) ->Step x y) ->
(forall x y v,reached commit s clear_storage x ->mapped x ->Step s x ->
evaluate(clear_storage,x)=(Some(panSem.Return v),y) ->Step x y) ->
Step s t.
Proof.
intros M R Links Addr Run Journal Destroy.
set(P:=fun x:state 64 F=>forall y:state 64 F,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Step s y).
assert(Lift:forall x,Step s x ->P x).
{ intros x Sx y E D B;exact(publish_join s x y Sx(publish_data x y (proj1 Sx) E D B)). }
assert(Pt:P t).
{ refine(returning_indexed_commit_frame s t ret P(proj1 M) _ _ Run _).
- intros x y E D B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' D)(eq_trans B' B)).
- intros f vs p ls rt Check Lookup x y v Site Eval Inv.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(Inv x eq_refl eq_refl eq_refl)as Sx.
assert(Next:Step x y ->P(state_frame y)).
{ intros Sy;exact(Lift y(publish_join s x y Sx Sy)). }
apply Next.
change((bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage"))=true)in Check.
apply orb_true_iff in Check as[W|W];apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup.
+ rewrite(proj1 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof Sx as(_ & _ & Pass & _);destruct(Pass (message_table_regions bs pl rows n bo arr tx log builder fence first) R)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(commit_jset_operands s x tx(proj1 M)Site Ts)as(tab & k & value & _ & Slot & T & _ & V).
exact(Journal x y v tab value Site Mx Sx Slot T(modify_state_commit_journal_key s x key(proj1 M)Addr Site)V Eval).
+ rewrite(proj2 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Destroy x y v Site Mx Sx Eval).
- intros y E D B;exact(publish_data s y Links E D B). }
exact(Pt t eq_refl eq_refl eq_refl).
Qed.
End Commit.
End Qan9.

Module QaB9.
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
Import QY QT QQ QR9 Qab QJ QaY Qag Qan9 Qabm QN Qdp.
Open Scope N_scope.
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Opaque evaluate guest_table guestAst.

Section Clear.
Context {F:Type}(bs tx msg fence first:word 64).
Let Step:=@publication_effect F bs tx msg fence first.
Definition clear_effect (s t:state 64 F):Prop:=
Step s t /\gas_cell t tx 32=gas_cell s tx 32.

Lemma clear_data (s x y:state 64 F):
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->
clear_effect s x ->clear_effect s y.
Proof.
intros D M B (X & Cell).
split;[exact(publish_join bs tx msg fence first s x y X
(publish_data bs tx msg fence first x y (proj1 X) D M B))|].
rewrite <-Cell;unfold gas_cell;now rewrite(f_equal fst D:memory y=memory x).
Qed.

Theorem publication_clear (s t:state 64 F) ret:
mapped s ->caller_table_links s ->
evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->
(forall b u v value,
(b=function_body guestFn_htab_set \/b=function_body guestFn_sk_make \/b=function_body guestFn_jdel) ->
reached clear_storage s b u ->mapped u ->clear_effect s u ->
evaluate(b,u)=(Some(panSem.Return value),v) ->clock t<=clock v ->clear_effect u v) ->
clear_effect s t.
Proof.
intros M L Run Writer.
refine(observed_destroy_return s t (clear_effect s) ret M Run _ _ _ _).
- intros x y E;exact(clear_data s x y (f_equal (@memory_globals _) E)
(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)).
- intros x y _;exact(clear_data s x y).
- intros b u v value Kind At Eval Prev.
pose proof(reached_return_time _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
destruct(Writer b u v value Kind At (path_mapped _ _ _ _ M At) Prev Eval Time)as(Post & Cell).
exact(conj(publish_join bs tx msg fence first s u v (proj1 Prev) Post)(eq_trans Cell(proj2 Prev))).
- exact(conj(publish_data bs tx msg fence first s s L eq_refl eq_refl eq_refl)eq_refl).
Qed.
End Clear.
End QaB9.

Module QaD2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaw Qit QFM QbRN Qc1 Q8v QbWZ QY QT QQQ QaW QU Qd5 QZ QaE QQ Qab QJ Qac QbL Qb3p Qq7 QaB9 Qan9 Qhq Q1D Qia Qhw QaCr Qi4 QaH QaQ QN Qam Qar QaJ Qad Qbe QaS Qb2 Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem clear_delete_effect {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key ret:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links s ->creation_journal_names s log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
gas_cell s tx 32=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
clear_effect bs tx msg fence first s t.
Proof.
intros M R Links (J & Cap) Before After Slot T K Run.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Own:base log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
set(spec:=Build_record_table 32 20 24 8).
assert(Member:List.In spec tx_rows)by(cbn;auto 10).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(runtime_jdel_prepares_table_delete_frame_named (function_body guestFn_jdel) s s t bs pl rows n bo arr tx log builder msg fence first tab key ret M R Before After J Cap T K(reached_root _ _)Run)
as[Early|(en & fin & rv & At & Ev & Ft & Pen & Te & _ & Fields & _ & hp & next & H & Hen & Aln & Span & BG & TG & _ & _ & De & Be & Jf)].
{ exact(conj(publish_data bs tx msg fence first s t Links Early Dom Byte)
(f_equal(fun m=>m(tx+n2w 32)%w)(f_equal fst Early))). }
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof Pen as(h0 & _ & _ & _ & _ & _ & Lim & _ & TF & FM & Top & Fit & Bs & Ts & _).
assert(Se:gas_cell en tx 32=Word tab)by(rewrite Fields by lia;exact Slot).
assert(L:caller_table_links en).
{ refine(payment_links_window s en bs tx msg fence first hp next base log journal_bytes 0 R H Hen
(proj1 Span)(or_intror(conj Before After))(or_introl Own) BG TG De Be (N.le_0_l _)(or_introl eq_refl) _ Links).
intros a _ End Away;apply Jf;[now left|lia]. }
destruct(proj1(proj2(L bs tx Bs Ts)) spec Member)as(h & outer & Ptr & Val & Rs).
change(gas_cell en tx 32=Word(table_address outer))in Val.
assert(A:tab=table_address outer)by congruence;subst tab.
unfold heap_ptr_at in Ptr;rewrite Hen in Ptr;injection Ptr as <-.
assert(Target:exists h q,heap_ptr_at en h /\table_address q=table_address outer /\truncate_row en h q)
by(exists next,outer;auto).
assert(Pres:preserves_reservations s en bs tx msg fence first).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(combine_runtime_regions s bs tx msg fence first extra base Rt R)as Both.
apply(runtime_table_restriction en bs tx msg fence first both extra (fun b len I=>or_introl I)).
refine(reserved_tables_across_journal s en bs tx msg fence first hp next both log Both H Hen Aln Span Before After (or_intror Own) _ _ De Be (fun a Bound0=>Jf a(or_introl Bound0))).
all:assumption. }
pose proof(delete_reservations en fin bs pl rows n bo arr tx log builder msg fence first spec _ rv Me Pen Member Se Target Te Ev)as Del.
pose proof(runtime_delete_writes en fin outer next rv (proj1 Rs)(proj1 Me)Te Ev)as W.
assert(Keep:forall X,runtime_tables_owning s bs tx msg fence first X ->
forall b len a,X b len ->w2n tx<=w2n b ->contained_word b len a ->memory t a=memory s a).
{ intros X Rx b len a O Low C.
destruct(Pres X Rx)as(h2 & os & fs & ws & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _).
destruct(row_binding_member en tx _ _ spec Tx Member)as(pre & item & post & Fresh & ((_ & Sl) & _)).
change (gas_cell en tx 32=Word(table_address item)) in Sl;rewrite Se in Sl;injection Sl as S.
assert(I:List.In item((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Fresh;apply in_elt).
destruct(proj1 Group item I)as(Rd & Clear).
assert(item=outer)by(apply(reusable_address_unique en h2 next item outer Rd (proj1 Rs));congruence).
subst item;change(memory(state_frame t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
transitivity(memory en a).
- apply W;intros(c & k & Hit & Aw).
pose proof(Clear b len c k O Hit);unfold contained_word,segment_apart in *;lia.
- destruct Rx as(h3 & _ & _ & _ & P3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in P3;rewrite H in P3;injection P3 as <-.
destruct(Bounds b len O)as(_ & _ & End);apply Jf;unfold contained_word in C;lia. }
assert(P:heap_ptr_at t next).
{ change(heap_ptr_at(state_frame t)next);rewrite Ft;change(heap_ptr_at fin next).
unfold heap_ptr_at;rewrite(delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Ev);exact Hen. }
split.
2:{ unfold gas_cell;apply(Keep base R tx 72);[left;right;auto|lia|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h0);lia);lia. }
split.
- apply(caller_table_links_frame fin t Ft).
exact(payment_runtime_delete en fin bs tx msg fence first base spec _ rv Pen
ltac:(left;left;left;auto) ltac:(left;right;auto) L Member Se Me Te Ev).
- split;[|split;[|split]].
+ apply setter_full;split.
* intros a Hi;change(memory(state_frame t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
rewrite W;[apply Jf;[right;lia|lia]|].
intros(c & len & Seg & C0);pose proof(row_segments_below en next outer c len Rs Seg);unfold contained_word in C0;lia.
* split.
-- intros k I;

exact(full_globals_sound k _ (preserves_key_sound k 10)(function_body guestFn_jdel)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity) s t _ (proj1 M) Run).

-- split;[exact Dom|].
intros low(h & Ph & Rg);unfold heap_ptr_at in H;rewrite H in Ph;injection Ph as <-.
exists next;split;[exact P|lia].
+ exact(preserve_reservations_trans s fin t bs tx msg fence first (preserve_reservations_trans s en fin bs tx msg fence first Pres Del)
(preserve_reservations_frame fin t bs tx msg fence first Ft)).
+ intros X Rx b len O Low a C;exact(Keep X Rx b len a O ltac:(lia) C).
+ refine(call_records_trans s en t tx msg
(call_records_journal s en bs pl rows n bo arr tx log builder msg fence first hp next R Pen H After De Be Jf) _).
refine(call_records_trans en fin t tx msg _ (call_records_frame fin t tx msg Ft)).
exact(call_records_peer en fin bs pl rows n bo arr tx log builder msg fence first spec _ rv Pen (Del base Pen)
Member ltac:(intros sp [->| ->];cbn;lia) Se Me Te (or_intror Ev)).
Qed.
End QaD2.

Module QaD3.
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
Import Qaw QbgI Qc1 Q8v QY QT QcS QZ Qdh QQ Qa6 Qq7 QaB9 QaH QN Qam Qaz Qad Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma clear_make_key {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links s ->storage_key_order bs tx ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(block_key_address bs)) ->
evaluate(function_body guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->
clear_effect bs tx msg fence first s t.
Proof.
intros M R Links (Lo & Hi) Key Run.
pose proof R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & _ & TF & FM & Top & Fit & _ & _ & _ & _ & _ & Gr & _).
pose proof(w2n_lt hp)as Dim.
destruct(storage_key_range s t (block_key_address bs)ret(proj1 M)Key ltac:(lia)Run)as(Gl & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(T:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Gl;exact H).
assert(Keep:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a[C|[C|[C|(r & b & len & I & S & C)]]];apply W;unfold contained_word in C;try lia.
assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first (block_key_address bs) 64)
by(left;left;right;right;right;left;left;left;split;reflexivity).
pose proof(proj2(proj1 Gr r I)_ _ _ _ O S)as Away;unfold segment_apart in Away;lia. }
split.
2:{ unfold gas_cell;apply W;rewrite frame_slot_offset by lia;lia. }
split.
- refine(payment_links_window s t bs tx msg fence first hp hp _ (block_key_address bs) 64 0 R H T (N.le_refl _)
(or_intror(conj Lo Hi)) ltac:(left;left;left;right;right;right;left;left;left;split;reflexivity)
ltac:(now rewrite Gl) ltac:(now rewrite Gl) D B (N.le_0_l _) (or_introl eq_refl) _ Links).
intros a _ _ Off;apply W;lia.
- split;[|split;[|split]].
+ apply setter_full;split;[intros a HiA;apply W;lia|].
split;[intros;now rewrite Gl|split;[exact D|now rewrite Gl]].
+ exact(layout_reservations s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay
T Al (conj(N.le_refl _)Lim) ltac:(now rewrite Gl) ltac:(now rewrite Gl) D B Keep).
+ intros owns Rt b len O Lb a C;apply W;unfold contained_word in C;lia.
+ exact(key_buffer_records s t bs pl rows n bo arr tx log builder msg fence first Lo Hi Gl D B W R).
Qed.
End QaD3.

Module QaD4.
Import Parameters SourceSemantics.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaw Qa2X Q8v QY QT QQQ QU QZ QQ QbL QaGZ QaB9 Qhq Quz QaH Q5y QaQ QN Qam Qar QcAY Qke Qaz QaJ Qad QaS Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma clear_mark_effect {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab ret:
let key:=block_key_address bs in
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links s ->w2n key+59<=w2n tx ->
gas_cell s tx 24=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")(n2w 1) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
clear_effect bs tx msg fence first s t.
Proof.
intros key M R Links Gap Slot T K V Run.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(right;right;left;reflexivity).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _ & TF & FM & Top & Fit & Bs & Ts & _ & Tx & _ & Group & _).
destruct(Links bs tx Bs Ts)as(Fields & Rows & _).
destruct(Rows spec Member)as(h & r & Ptr & Val & Tr).
change(gas_cell s tx 24=Word(table_address r))in Val.
assert(A:table_address r=tab)by congruence.
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(bound_row_nth _ _ _ 2%nat spec Tx eq_refl)as(q & AtQ & (_ & Eq) & Width & _).
change(gas_cell s tx 24=Word(table_address q))in Eq.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
assert(Id:r=q)by(eapply(reusable_address_unique s hp hp);[exact(proj1 Tr)|exact(proj1(proj1 Group q Iq))|congruence]).
subst q;change(table_bytes r=52)in Width.
assert(Q:query_tx_key s tab key).
{ exists hp,r;refine(conj H(conj A(conj Tr(or_intror _)))).
apply(older_row_query s hp r key Tr).
pose proof(Fields spec tab Member Slot);rewrite A,Width;lia. }
assert(L:caller_table_links t).
{ exact(payment_runtime_set_by s t bs tx msg fence first base false spec tab key (n2w 1) ret R
ltac:(left;left;left;auto) ltac:(left;right;auto) Links ltac:(discriminate 1) Member Slot M T K V (or_introl Q) Run). }
assert(Post:forall extra,runtime_tables_owning s bs tx msg fence first extra ->
runtime_tables_owning t bs tx msg fence first extra /\
(forall b len a,extra b len ->contained_word b len a ->memory t a=memory s a)).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
destruct(query_tx_tables s t bs tx msg fence first spec tab key (n2w 1) ret both
ltac:(right;left;left;left;auto) ltac:(right;left;right;auto) ltac:(right;right;auto)
M (combine_runtime_regions s bs tx msg fence first extra base Rt R) Member Q Slot T K V Run)as(Fin & Keep & _).
split;[exact(runtime_table_restriction t bs tx msg fence first both extra (fun b len I=>or_introl I) Fin)|].
intros b len a O;exact(Keep b len a (or_introl O)). }
pose proof(w2n_lt hp)as Dim.
split.
2:{ unfold gas_cell;apply(proj2(Post base R) tx 72);[left;right;auto|unfold contained_word;rewrite frame_slot_offset by lia;lia]. }
refine(conj L(conj _(conj (fun X G=>proj1(Post X G))(conj _ _)))).
- destruct(setter_layout_globals s t hp ret M H Al Lim Run)as(Keys & top & P & _ & Grow).
apply setter_full;split.
+ rewrite <-A in T;exact(reusable_set_high s t hp r key(n2w 1)ret (proj1 Tr) H Lim M T K V Run).
+ split;[intros k I;apply Keys;cbn[setter_layout_keys map List.In];cbn[List.In]in I;tauto|].
split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros low(h & Ph & Rg);unfold heap_ptr_at in Ph;rewrite H in Ph;injection Ph as <-.
exists top;split;[exact P|lia].
- intros X G b len O _ a;exact(proj2(Post X G)b len a O).
- split.
+ unfold gas_cell;apply(proj2(Post base R) fence (w2n first-w2n fence));[right;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia.
+ intros _;destruct(proj1(Post base R))as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & D & _).
split;apply(proj1(proj2(L bs tx B D)));cbn;auto 10.
Qed.
End QaD4.

Module Q7g.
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
Import Qaw QaUQ Qh4 QT QL9 Qani Qd5 QaE QQ QJ QaB9 QaD2 QaD3 QaD4 Qabm QR3 QaH QN QG Qaz Qwx Qdp.
Open Scope N_scope.
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Opaque evaluate guest_table guestAst.

Definition publication_clears {F}(start:state 64 F):Prop:=
forall en t bs pl rows n bo arr tx log builder msg fence first ret,
reached QG.entry_call start clear_storage en ->mapped en ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links en ->creation_journal_names en log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
publication_effect bs tx msg fence first en t.

Theorem clears_from_start input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
publication_clears (set_clock k s0).
Proof.
intros D en t bs pl rows n bo arr tx log builder msg fence first ret Root M R Links (J & Cap) Before After Run.
pose proof R as(h & _ & _ & _ & _ & _ & Lim & BL & TL & MF & Ff & Fh & Bs & Ts & _).
set(key:=block_key_address bs).
destruct(clear_storage_key input ctxt s0 k en clear_storage en bs tx log D Root (reached_root _ _) Bs Ts J BL)as(Buf & Gap).
fold key in Gap.
assert(Low:w2n bs+80<=w2n key)by(apply block_key_above_record;lia).
refine(proj1(publication_clear bs tx msg fence first en t ret M Links Run _)).
intros b u v value Kind At Mu ((Lu & _ & Pu & _) & Cell) Eval _.
pose proof(Pu (message_table_regions bs pl rows n bo arr tx log builder fence first) R)as Ru.
pose proof Ru as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tu & _).
pose proof(proj1 M)as Code.
pose proof(transfer_table_bindings_at_reached en u clear_storage b (or_intror(or_introl eq_refl)) Code At)as Bind.
destruct Kind as[->|[->| ->]].
- destruct(clear_storage_set_operands en u tx Code At Tu)as(tab & arg & _ & Field & T & K & V).
pose proof(reached_mark_key en u key Code Buf ltac:(pose proof(w2n_lt tx);lia) At)as Key.
exact(clear_mark_effect u v bs pl rows n bo arr tx log builder msg fence first tab value Mu Ru Lu ltac:(fold key;lia) Field T Key V Eval).
- refine(clear_make_key u v bs pl rows n bo arr tx log builder msg fence first value Mu Ru Lu (conj Low (N.le_trans _ _ (w2n tx) Gap ltac:(lia))) _ Eval).
rewrite Bind;[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto].
- destruct(clear_storage_delete_operands en u tx Code At Ts)as(tab & arg & _ & Slot & Tab & Arg).
refine(clear_delete_effect u v bs pl rows n bo arr tx log builder msg fence first tab arg value Mu Ru Lu _ Before After (eq_trans Cell Slot) Tab Arg Eval).
split;rewrite Bind;first [exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto].
Qed.
End Q7g.

Module QLx.
Import Base Classical.
Import words.
Import panSem.
Import QaH Qbe QbL Qsl QD4 Qi5 QhL Qdp Qxt Qgo QaS QaJ Qad Qaz QY QaD Qa2 Qb2 Qar.
Open Scope N_scope.
Import ListNotations.

 
Lemma receipt_lookup_indexes {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links s ->w2n(block_key_address bs)+59<=w2n tx ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros R Links Gap;split;[exact R|].
destruct R as(hp & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & B & T & _ & Bind & _ & Group & _).
destruct(Links bs tx B T)as(Order & Fields & Block).
assert(Row:forall spec,List.In spec tx_rows ->
exists item,leaf_table_slot s tx(record_offset spec)(table_address item) /\
truncate_row s hp item /\table_bytes item=record_key_size spec).
{ intros spec I.
destruct(row_binding_member s tx tx_rows fresh spec Bind I)as(pre & actual & post & Ord & Slot & Width & _).
assert(J:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ord;apply in_elt).
pose proof(proj1(proj1 Group actual J))as Ready.
destruct(Fields spec I)as(top & r & H & V & Tr).
assert(E:actual=r)by(apply(reusable_address_unique s hp top actual r Ready (proj1 Tr));
pose proof(proj2 Slot)as WordAt;rewrite V in WordAt;now injection WordAt).
subst r;exists actual;refine(conj Slot(conj(conj Ready (proj2 Tr))Width)). }
split.
- assert(I:List.In (Build_record_table 40 52 56 8) tx_rows)by(cbn[tx_rows List.In];tauto).
destruct(Row _ I)as(item & Slot & Tr & Width).
exists hp,item;refine(conj Ptr(conj Slot(conj Tr(conj Width _)))).
pose proof(Order _ _ I(proj2 Slot));lia.
- split;[|exact Block].
destruct(Row (Build_record_table 8 20 24 32) (or_introl eq_refl))as(item & Slot & Tr & Width).
exists hp,item;exact(conj Ptr(conj Slot(conj Tr Width))).
Qed.
End QLx.

Module Qa0N.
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
Import QbP Qa9U Qjw QaY8 QxP QbIp Q8v QT QU Qap Q33 Qak Qi5 QQ Qcy Qab Qai QHY QJ QaY QLx Qey Qpa Qaa QaH QN Qmk QG Qaz Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation optional_body := (function_body guestFn_get_account_optional).
Local Example optional_decl:
FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma publication_created_getter input ctxt s0 k en t target rv lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let opt:=function_body guestFn_get_account in
reached QG.entry_call start opt en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+59<=w2n tx ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links en ->has_word en(strlit "addr")target ->created_key en bs tx msg fence first target ->
evaluate(opt,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->
caller_table_links t /\setter_protected en t /\relocation_step en t bs tx msg fence first /\record_frame en t tx msg.
Proof.
intros D start opt Root U P Floor Gap R Links Key New Run Time.
pose proof(receipt_lookup_indexes en bs pl rows n bo arr tx log builder msg fence first R Links Gap)as Ix.
pose proof R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct(Links bs tx Bs Ts)as(Fields & Rows & _).
destruct(creation_account_frames input ctxt s0 k en t target lower bs pl rows n bo arr tx log builder msg fence first rv
D Root U P (conj R(conj(proj2(proj2 Ix))(conj Fields Rows))) Key New Floor Run Time)
as(((h & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _) & (_ & BI) & Ft & Rt) & Pass & Rec).
split.
{ intros b u E G;rewrite B in E;rewrite T in G;injection E as <-;injection G as <-;auto. }
split;[|exact(conj Pass Rec)].
destruct(created_key_reads en bs tx msg fence first target New (proj2(proj2 Ix)))as(TK & _).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Root)as Me.
destruct(reached_optional_return_high input ctxt s0 k en t rv D Root Run)as(args & ls0 & result & z & A0 & L0 & Get0 & HighK).
pose proof Run as Whole.
pose proof(reached_root opt en)as Site.
unfold opt in Site,Run;rewrite get_account_shape in Site,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
rewrite A0 in Args;injection Args as <-.
rewrite(proj1 Me),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl L0)as(m0 & -> & Lm & _).
assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold has_word in Key;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qcy.loc "addr"))in Key;rewrite Key in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in *.
assert(K:has_word e(strlit "addr")target)by(unfold has_word,e;cbn[set_locals locals];exact Lm).
pose proof(table_resident_key_frame en e tx 8 20 target eq_refl TK)as Tk.
pose proof(reached_trans _ _ _ _ _ _ Root Read)as AtOpt.
pose proof(reached_return_time _ _ _ _ Read)as Bound.
rewrite Run in Bound;change(clock t<=clock(snd(evaluate(optional_body,e))))in Bound;rewrite Get0 in Bound;cbn[snd]in Bound.
assert(Low:lower<=clock z)by lia.
assert(Re:runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first)by exact(proj1(lookup_indexes_data en e bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)).
intros p P0;split.
- intros a A B0;rewrite HighK by exact A.
exact(resident_high input ctxt s0 k e z target result a p lower bs pl rows n bo arr tx log builder msg fence first
D AtOpt Re Tk K P0 B0 A U P Get0 Low).
- split.
+ intros name I;destruct(decide(name=strlit "scratch_ptr"))as[->|Ne].
* rewrite P0;exact(get_account_returns_scratch en t p rv Me P0 Whole).
* apply(get_account_frame_keys en t _ (proj1 Me)Whole);cbn in I;intuition congruence.
+ split;[exact(proj1(evaluate_invariants _ _ _ _ Whole))|].
intros low A;exact(get_account_heap_grows en t low rv (proj1 Me) A Whole).
Qed.
End Qa0N.

Module QaZt.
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
Import QkH QFM Qjw QaZl QRO QiY QxP Q8v QT QU Qap Qak QHp Qq1 Qi5 QQ QcP Qab Qai QJ Qag QaHx QLx Qa0N Qaa QaH QN Qha QG Qaz Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma publication_getter input ctxt s0 k en t target rv lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let opt:=function_body guestFn_get_account in
reached QG.entry_call start opt en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+59<=w2n tx ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links en ->has_word en(strlit "addr")target ->readable_key bs tx msg fence first en target ->
evaluate(opt,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->
caller_table_links t /\setter_protected en t /\relocation_step en t bs tx msg fence first /\call_records en t tx msg.
Proof.
intros D start opt Root U P Floor Gap R Links Key New Run Time.
pose proof(receipt_lookup_indexes en bs pl rows n bo arr tx log builder msg fence first R Links Gap)as Ix.
pose proof R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct(Links bs tx Bs Ts)as(Fields & Rows & _).
assert(Q:receipt_query en bs tx target).
{ destruct New as[S|N];[now left|right;exact(created_key_reads en bs tx msg fence first target N (proj2(proj2 Ix)))]. }
pose proof(proj2(receipt_getter_record input ctxt s0 k en t rv lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Run Time Floor target Q Key Ix))as Records.
destruct New as[Sep|Made].
2:{ destruct(publication_created_getter input ctxt s0 k en t target rv lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Floor Gap R Links Key Made Run Time)as(L & H & Pass & _).
exact(conj L(conj H(conj Pass Records))). }
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
assert(Mode:lookup_key en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first target Ix Lo)|now left]. }
destruct(key_facts_of_lookup en bs tx target (proj2(proj2 Ix)) Mode)as(Tx & Bl).
split.
2:{ exact(conj(getter_protected input ctxt s0 k en t rv lower bs pl rows n bo arr tx log builder msg fence first target
D Root (path_mapped _ _ _ _ Map Root) R Tx Key U P Run Time)
(conj(readable_getter_relocation input ctxt s0 k en t target lower bs pl rows n bo arr tx log builder msg fence first rv
D Root U P Ix Key (or_introl Sep) Floor Run Time) Records)). }
assert(Post:indexed_transfer_tables t bs pl rows n bo arr tx log builder msg fence first).
{ refine(returning_account_frame_k input ctxt s0 k opt en en t rv
(fun u=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first) D Root
(reached_root _ _)(conj R(conj(proj2(proj2 Ix))(conj Fields Rows))) _ _ _ _ Run).
- intros u w Frame L.
exact(indexed_transfer_tables_same_data u w bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals Frame)(f_equal memaddrs Frame)(f_equal be Frame)L).
- intros u ((hp & _ & _ & _ & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _) & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next (Live & Indexes & Ord & L) Heap.
exact(indexed_table_heap_frame u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord L Heap).
- intros u w v At Fr Ad L Body.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Body)as Bound.
exact(returning_initialized_indexed_optional input ctxt s0 k u w v lower bs pl rows n bo arr tx log builder msg fence first target
D (reached_trans _ _ _ _ _ _ Root At) U P ltac:(lia) L Floor (Ad target Key) Sep Body). }
destruct Post as((h & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _) & (_ & BI) & Ft & Rt).
intros b u E G;rewrite B in E;rewrite T in G;injection E as <-;injection G as <-;auto.
Qed.
End QaZt.

Module Q6X.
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
Import Qjw QT QU Qap Qq1 Qai QJ QaZt Qabm QaH QN QG Qaz Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition publication_getters {F}(start:state 64 F) lower:=
forall en t target rv bs pl rows n bo arr tx log builder msg fence first,
reached QG.entry_call start (function_body guestFn_get_account) en ->
w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+59<=w2n tx ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links en ->has_word en(strlit "addr")target ->
(separated_block_account_key bs target \/created_key en bs tx msg fence first target) ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->
publication_effect bs tx msg fence first en t.

Lemma getters_from_start input ctxt s0 k lower bound:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=bound ->publication_getters start bound.
Proof.
intros D start U P Le en t target rv bs pl rows n bo arr tx log builder msg fence first Root Floor Gap R Links Key New Run Time.
destruct(QaZt.publication_getter input ctxt s0 k en t target rv lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Floor Gap R Links Key New Run (N.le_trans _ _ _ Le Time))as(L & H & Pass & C).
refine(conj L(conj H(conj _(conj _ C)))).
- intros X G;exact(proj1(Pass X G)).
- intros X G;exact(proj2(Pass X G)).
Qed.
End Q6X.

Module Qa0O.
Import Parameters SourceSemantics.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaw Qit QbI QFM QaxP QccM QcyH QbRN Qc1 QavB QaQR QPr QY QT QQQ QU Qd5 QZ QaE QQ Qab QJ Qq7 QaGZ Qaro QaDZ Qhq Q1D Qhr QaH QaQ QN Qam Qar QaJ Qad QaS Qdp.
Import QbEa Qjw Qa2X Qq1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition journal_row (codeWrite:bool):=if codeWrite then code_row_spec else Build_record_table 16 20 24 32.
Definition journal_input {F}(s:state 64 F)bs tx msg fence first key (codeWrite:bool):Prop:=
if codeWrite then
(exists owns,runtime_tables_owning s bs tx msg fence first owns /\owns key 32) /\
(forall a,query_words key 32 a ->contained_word key 32 a)
else separated_block_account_key bs key \/created_key s bs tx msg fence first key.

Lemma publication_journal {F}(s t:state 64 F) codeWrite bs pl rows n bo arr tx log builder msg fence first tab key value ret:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links s ->journal_input s bs tx msg fence first key codeWrite ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
creation_journal_names s log ->
gas_cell s tx (record_offset (journal_row codeWrite))=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
caller_table_links t /\preserves_reservations s t bs tx msg fence first /\call_records s t tx msg /\
setter_words s t bs tx msg fence first /\(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M R Links Input Before After (J & Cap) Slot T K V Run.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Own:base log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(returning_jset_writer_frame (function_body guestFn_jset) s s t hp log tab key value ret M H Lim Fit J Cap T K V (reached_root _ _) Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
pose proof(path_mapped _ _ _ _ M AtE)as Me.
assert(Hen:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Ge,!FLOOKUP_UPDATE;reflexivity).
assert(BG:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite Ge,!FLOOKUP_UPDATE;reflexivity).
assert(TG:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Ge,!FLOOKUP_UPDATE;reflexivity).
assert(Pre:forall X,runtime_tables_owning s bs tx msg fence first X ->X log journal_bytes ->
runtime_tables_owning en bs tx msg fence first X).
{ intros X Xs O;refine(reserved_tables_across_journal s en bs tx msg fence first hp next X log Xs H Hen Aln Span Before After O BG TG De Be _).
intros a End;apply Jf;left;exact End. }
pose proof(Pre base R Own)as Pen.
pose proof Pen as(h0 & os & fs & ws & Ptr & _ & _ & Bl & Tx & Fm & Mf & Fh & Bs & Ts & _ & _ & _ & _ & _ & Bounds).
assert(L:caller_table_links en).
{ refine(payment_links_window s en bs tx msg fence first hp next base log journal_bytes 0 R H Hen
(proj1 Span) (or_intror(conj Before After)) (or_introl Own) BG TG De Be (N.le_0_l _) (or_introl eq_refl) _ Links).
intros a _ End Away;apply Jf;[now left|lia]. }
assert(Member:List.In (journal_row codeWrite) tx_rows)by(destruct codeWrite;cbn;auto 10).
assert(Se:gas_cell en tx (record_offset (journal_row codeWrite))=Word tab).
{ pose proof R as(h1 & _ & _ & _ & H1 & _ & _ & _ & T1 & F1 & F2 & F3 & _).
unfold heap_ptr_at in H1;rewrite H in H1;injection H1 as <-.
rewrite <-Slot;unfold gas_cell;apply Jf;[left|];destruct codeWrite;cbn[record_offset journal_row code_row_spec];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(proj1(proj2(L bs tx Bs Ts)) (journal_row codeWrite) Member)as(hr & r & Pr & Sr & Tr).
change(gas_cell en tx (record_offset (journal_row codeWrite))=Word(table_address r))in Sr.
assert(A:table_address r=tab)by congruence.
unfold heap_ptr_at in Pr;rewrite Hen in Pr;injection Pr as <-.
assert(Entries:preserves_reservations s en bs tx msg fence first).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(Pre both (combine_runtime_regions s bs tx msg fence first extra base Rt R) (or_intror Own))as P.
exact(runtime_table_restriction en bs tx msg fence first both extra (fun b len I=>or_introl I) P). }
assert(Undo:query_tx_key en tab key).
{ destruct codeWrite.
- destruct Input as((X & Rx & O) & Q).
exact(payment_resident_query en tab key(resident_from_undo en tab key
(hash_undo_key en bs tx msg fence first X tab next r key (Entries X Rx) O Q Se Hen A Tr))).
- exists next,r;refine(conj Hen(conj A(conj Tr _))).
refine(account_query en bs tx msg fence first base tab next r key Pen (proj1(L bs tx Bs Ts)) _ Se Hen A Tr).
destruct Input as[Early|Held];[now left|right;exact(created_key_keep s en bs tx msg fence first key Entries Held)]. }
split.
{ apply(caller_table_links_frame fin t Ft).
refine(payment_runtime_set_by en fin bs tx msg fence first base false (journal_row codeWrite) tab key value rv Pen
ltac:(left;left;left;auto) ltac:(left;right;auto) L ltac:(discriminate 1) Member Se Me Te Ke Ve (or_introl Undo) Ev). }
assert(Post:forall extra,runtime_tables_owning s bs tx msg fence first extra ->runtime_tables_owning fin bs tx msg fence first extra).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(Entries both(combine_runtime_regions s bs tx msg fence first extra base Rt R))as P.
destruct(query_tx_tables en fin bs tx msg fence first (journal_row codeWrite) tab key value rv both
ltac:(right;left;left;left;auto) ltac:(right;left;right;auto) ltac:(right;right;auto)
Me P Member Undo Se Te Ke Ve Ev)as(Fin & _).
exact(runtime_table_restriction fin bs tx msg fence first both extra (fun b len I=>or_introl I) Fin). }
split.
- intros extra Rt;exact(beacon_runtime_frame_only fin t bs tx msg fence first extra Ft(Post extra Rt)).
- split.
+ pose proof Pen as Re.
refine(call_records_trans s en t tx msg
(call_records_journal s en bs pl rows n bo arr tx log builder msg fence first hp next R Re H After De Be Jf) _).
refine(call_records_trans en fin t tx msg _ (call_records_frame fin t tx msg Ft)).
refine(call_records_peer en fin bs pl rows n bo arr tx log builder msg fence first
(journal_row codeWrite) tab rv Re (Post base R)
Member ltac:(intros spec [->| ->];destruct codeWrite;cbn;lia) Se Me Te _).
left;exists key,value;auto.
+ split.
* intros X G b len O Low a C.
exact(packet_jset _ s s t bs pl rows n bo arr tx log builder msg fence first (journal_row codeWrite) tab key ret value a
M R Before After J Cap Member Slot T K V (reached_root _ _) Run (ex_intro _ X(ex_intro _ b(ex_intro _ len(conj G(conj O(conj (or_introl Low) C))))))).
* exact(tx_jset_high _ s s t bs pl rows n bo arr tx log builder msg fence first (journal_row codeWrite) tab key ret value
M R Before After J Cap Member Slot T K V (reached_root _ _) Run).
Qed.
End Qa0O.

Module Qaw8.
Import QaJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaw QbI QaxP Q8v QY QT QU Qd5 QaE QQ Qab QJ Qa0O Qabm Qhq Qhr QaH QN Qam Qke Qad Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma publication_row_effect {F}(s t:state 64 F) codeWrite bs pl rows n bo arr tx log builder msg fence first tab key value ret:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links s ->journal_input s bs tx msg fence first key codeWrite ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
creation_journal_names s log ->
gas_cell s tx (record_offset (journal_row codeWrite))=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
publication_effect bs tx msg fence first s t.
Proof.
intros M R Links Input Before After Names Slot T K V Run.
destruct(publication_journal s t codeWrite bs pl rows n bo arr tx log builder msg fence first tab key value ret
M R Links Input Before After Names Slot T K V Run)as(Lt & Pass & Records & W & High).
refine(conj Lt(conj (setter_full s t _)(conj Pass(conj W Records)))).
destruct Names as(Journal & Cap).
destruct R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & Bs & Ts & _ & _ & _ & Gr & _).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(returning_jset_writer_frame (function_body guestFn_jset) s s t hp log tab key value ret M H Lim Fit Journal Cap T K V (reached_root _ _) Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
pose proof(path_mapped _ _ _ _ M AtE)as Me.
assert(Hen:heap_ptr_at en next).
{ unfold heap_ptr_at;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom & _ & Byt & _).
destruct(setter_layout_globals en fin next rv Me Hen Aln(proj2 Span)Ev)as(Keys & top & P & _ & Grow).
split;[exact High|].

split.
+ intros k I;rewrite(f_equal globals Ft:globals t=globals fin);rewrite Keys by(cbn[setter_layout_keys map List.In];cbn[List.In]in I;tauto).
rewrite Ge,!FLOOKUP_UPDATE.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];repeat destruct(decide _);congruence.
+ split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros low(h & Ph & Rg);unfold heap_ptr_at in H;rewrite H in Ph;injection Ph as <-.
exists top;split;[unfold heap_ptr_at;rewrite(f_equal globals Ft:globals t=globals fin);exact P|lia].
Qed.

Lemma publication_code_effect {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
mapped s ->runtime_message_tables origin bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links s ->hash_reservations origin s bs tx msg fence first key ->
(forall a,query_words key 32 a ->contained_word key 32 a) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
creation_journal_names s log ->
gas_cell s tx 48=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
publication_effect bs tx msg fence first s t.
Proof.
intros M Orig Links Hash Q Before After Names Slot T K V Run.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(both:=fun b len=>base b len \/(b=key /\len=32)).
pose proof(Hash base Orig)as Both.
refine(publication_row_effect s t true bs pl rows n bo arr tx log builder msg fence first tab key value ret M
(runtime_table_restriction s bs tx msg fence first both base (fun b len I=>or_introl I) Both) Links _ Before After Names Slot T K V Run).
split;[exists both;split;[exact Both|right;split;reflexivity]|exact Q].
Qed.
End Qaw8.

Module QaeM.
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
Import QAk QlA QV1 Q0r QmL Qa0J QY QZ Qaq Qih QcQ QpQ QafP QaaT QaP Qhf Qi0 QN Ql7 Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Definition deposit_high {F}(en mid:state 64 F) (child:word 64):=
(forall a,w2n child+280<=w2n a ->memory mid a=memory en a) /\
(forall k,List.In k [strlit "scratch_ptr";strlit "frame_mem_ptr"] ->
FLOOKUP(globals mid)k=FLOOKUP(globals en)k).

Lemma deposit_high_from_record {F}(en mid:state 64 F)child (rec:word 64):
frame_record child ->w2n rec<=w2n child ->
(forall a,w2n rec<=w2n a ->outside_recovery child a ->memory mid a=memory en a) ->
(forall k,List.In k [strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals mid)k=FLOOKUP(globals en)k) ->
deposit_high en mid child.
Proof.
intros Fc Low H K;split;[intros a Above;apply H;[lia|apply recovery_away;auto]|].
intros k I;apply K;cbn in I|-*;tauto.
Qed.

Lemma deposit_packet_frame (en mid:T) child parent prev rest bs tx msg fence first:
(forall p r,List.In(p,r)((parent,prev)::rest) ->
frame_record p /\w2n child+280<=w2n r /\full_packet en p r) ->
deposit_high en mid child ->
memaddrs mid=memaddrs en ->
(forall low,allocated_through low(globals en) ->allocated_through low(globals mid)) ->
preserves_regions en mid bs tx msg fence first ->
(forall p r,List.In(p,r)((parent,prev)::rest) ->parked_words en mid p) ->
pop_transfer en mid parent prev rest bs tx msg fence first /\
forall p r,List.In(p,r)rest ->forall b len,relocated_segment mid p b len ->relocated_segment en p b len.
Proof.
intros Pack (High & _) D Grow Pass Park.
destruct(Pack parent prev (or_introl eq_refl))as(Fr & Low & Full).
assert(Span:pop_span en en mid parent rest).
{ refine(conj D(conj Grow(conj _ (fun p r I b len=>Park p r (or_intror I) b len)))).
pose proof Full as(tab & k & n & o & cap & z & w & _ & Ready & _).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp & H & _).
intros q Q;pose proof(full_pair en parent prev Full)as Pair.
destruct(pair_cells_above en parent prev hp Pair H Fr q Q)as[Below|Above].
- destruct(packet_heap_reserved en parent prev hp q Pair Fr H Q Below)as(b & len & Part & Cell).
exact(Park parent prev (or_introl eq_refl) b len Part q Cell).
- apply High;lia. }
assert(Both:forall p r,List.In(p,r)rest ->forall b len,relocated_segment en p b len <->relocated_segment mid p b len).
{ intros p r I b len.
destruct(Pack p r (or_intror I))as((_ & Roof & _) & Base &
(tab & k & n & o & cap & z & w & Pub & _ & (Lo & ON & NK & KT & TE) & _ & Order & _)).
change scratchEnd with 2965299200 in Roof.
assert(Slot:gas_cell mid p 136=gas_cell en p 136).
{ apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Hdr:forall i,List.In i [32;40;48;80] ->gas_cell mid tab i=gas_cell en tab i).
{ intros i [<-|[<-|[<-|[<-|[]]]]];apply High;
rewrite frame_slot_offset by(pose proof(w2n_lt p);lia);lia. }
split;[exact(relocated_back_five mid en p tab b len (eq_trans Slot Pub) (eq_sym Slot) (fun i J=>eq_sym(Hdr i J)))|
exact(relocated_back_five en mid p tab b len Pub Slot Hdr)]. }
split;[exact(conj Full(conj Span(conj Pass(fun p r I b len=>proj1(Both p r I b len)))))|
exact(fun p r I b len=>proj2(Both p r I b len))].
Qed.

Lemma deposit_entry_packets (x en:T) root stack child rec parent prev rest bs tx msg fence first:
nested_frames root stack ((child,rec)::(parent,prev)::rest) ->
tail_full x ((parent,prev)::rest) ->
epilogue_protected x en ->
pop_transfer x en parent prev rest bs tx msg fence first ->
forall p r,List.In(p,r)((parent,prev)::rest) ->
frame_record p /\w2n child+280<=w2n r /\full_packet en p r.
Proof.
intros N Pack (High & _) (Full & (D & Grow & W & Park) & _) p r I.
destruct(nested_records_above _ _ _ _ _ N p r I)as(L & Fp).
split;[exact Fp|split;[exact L|]].
destruct I as[E|I].
- injection E as <- <-;exact(full_packet_frame x en parent prev Full D Grow W).
- inversion N as[|root0 stack0 parent0 prev0 tail child0 rec0 NP Fr Below Gap];subst.
pose proof Full as(tab & k & n & o & cap & z & w & _ & Ready & _).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp & H & _).
refine(tail_full_reserved x en root stack0 parent prev rest hp NP
(fun a b J=>Pack a b(or_intror J)) H D Grow _
(fun a b c len J=>Park a b J c len) p r I).
intros a A;apply High;change(w2n heap_limit)with scratchStart.
destruct(nested_frame_geometry _ _ _ NP)as(((P & _) & _) & _);lia.
Qed.
End QaeM.

Module QaLE.
Import Qad.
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
Import Q8Q QlA QaaR QagL Q0r Qc1 QbiW Qa0J QY QT QU QcX QZ Qaq Qaw0 QaK QQ QJ Qag Qwm QaeM Qhf Qi0 Qqy QN Qam Qbk Qdp Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Definition publication_frame {F}(en mid:state 64 F) child message bs tx msg fence first (frames:list(word 64*word 64)):=
forall x y rv hp len key,
reached QcX.finish_body en (function_body guestFn_set_code)x ->
table_heap_frame en x hp (heap_next hp (len+n2w 8)%w) ->mapped x ->active_child x child ->
FLOOKUP(globals x)(strlit "scratch_ptr")=FLOOKUP(globals en)(strlit "scratch_ptr") ->
gas_cell x child 160=panSem.Word(n2w 0) ->
has_word x(strlit "code")hp ->has_word x(strlit "code_len")len ->has_word x(strlit "addr")key ->
gas_cell x message 32=panSem.Word key ->
(w2n child+280<=w2n(message+n2w 32)%w ->gas_cell x message 32=gas_cell en message 32) ->w2n len<=65536 ->w2n hp+w2n len<=w2n heap_limit ->
preserves_reservations en x bs tx msg fence first ->caller_table_links x ->
evaluate(function_body guestFn_set_code,x)=(Some(panSem.Return rv),y) ->
memory_globals mid=memory_globals y ->memaddrs mid=memaddrs y ->be mid=be y ->
gas_cell y msg 32=gas_cell x msg 32 /\deposit_high x y child /\preserves_regions x y bs tx msg fence first /\
(forall p r,List.In(p,r)frames ->forall b len,relocated_segment en p b len ->
forall a,contained_word b len a ->memory y a=memory x a) /\
gas_cell y child 160=panSem.Word(n2w 0) /\caller_table_links y.

Lemma published_regions (en mid:T) child message bs tx msg fence first frames:
mapped en ->active_child en child ->frame_record child ->
reserved_chain en bs tx msg fence first frames ->caller_table_links en ->
returned_deposit en en mid child message ->
publication_frame en mid child message bs tx msg fence first frames ->
gas_cell mid msg 32=gas_cell en msg 32 /\deposit_high en mid child /\preserves_regions en mid bs tx msg fence first /\
(forall p r,List.In(p,r)frames ->parked_words en mid p) /\
gas_cell mid child 160=panSem.Word(n2w 0) /\caller_table_links mid.
Proof.
intros M A Fr (owns & R & Seg) Links Ret Publish.
pose proof R as(hp & os & fs & ws & H & Al & Cap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(returned_setter en en mid child message hp M A H Cap Ret)
as(c & x & y & rv & len & key & At & Mc & Mx & Fee & Size & Small & Code & Len & Addr & Cell & Bound & Heap & Gl & High & Body & Back).
pose proof(fee_then_install en c x child _ _ Fr Fee Heap)as Step.
destruct(install_high en c x child _ Fee Gl High)as(Safe & W).
assert(Ax:active_child x child)by(unfold active_child;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:gas_cell x child 160=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L & Roof & _);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite frame_slot_offset by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !frame_slot_offset in Eq by lia;lia. }

assert(Pass:preserves_reservations en x bs tx msg fence first).
{ intros Q Tq;destruct Step as[Ptr P Alx Span Bs Ts D B W0].
exact(reserved_tables_across_fresh_region en x bs tx msg fence first _ _ Q Q
(fun _ _ I=>or_introl I) Tq Ptr P Alx Span Bs Ts D B W0). }
destruct Back as(MG & D & B).
assert(Msg:w2n child+280<=w2n(message+n2w 32)%w ->gas_cell x message 32=gas_cell en message 32).
{ intro Above;unfold gas_cell;apply W.
- pose proof(proj1 Fr);lia.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_ & Roof & _);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite (frame_slot_offset child i) in Eq by lia;lia. }
destruct(Publish x y rv hp len key At Step Mx Ax (proj2 Safe (strlit "scratch_ptr") ltac:(cbn;tauto)) Zero Code Len Addr Cell Msg Small Bound Pass
(payment_runtime_frame en x bs tx msg fence first owns _ _ R Step Links) Body MG D B)
as(Target & (Wy & Ky) & Reg & Park & Flag & L).
pose proof(f_equal fst MG:memory mid=memory y)as Mem.
pose proof(f_equal snd MG:globals mid=globals y)as Glb.
split.
{ unfold gas_cell in Target|-*;rewrite Mem,Target;apply(table_older_words _ _ _ _ Step).
pose proof R as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & Room & Top & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
- split.
+ intros q Above;rewrite Mem,(Wy q Above);apply(proj1 Safe);[pose proof(proj1 Fr);lia|apply recovery_away;auto].
+ intros k I;rewrite Glb,(Ky k I);apply(proj2 Safe);cbn in I|-*;tauto.
- split.
+ intros Q Tq;destruct(Reg Q (Pass Q Tq))as(Q1 & R1 & Sub).
exists Q1;split;[|exact Sub].
exact(runtime_tables_heap_frame y mid bs tx msg fence first Q1 R1 D B ltac:(intros;now rewrite Glb) ltac:(intros;now rewrite Mem)).
+ split.
* intros p r I b len0 Part q Cell0;rewrite Mem,(Park p r I b len0 Part q Cell0).
apply(table_older_words _ _ _ _ Step);destruct(Fit _ _ (proj1(Seg p r I b len0 Part)))as(_ & _ & End).
destruct Cell0;lia.
* split;[unfold gas_cell;now rewrite Mem|exact(caller_table_links_data y mid MG D B L)].
Qed.
End QaLE.

Module QcEA.
Import Q7g.
Import Qan9 Qc1.
Import Q6X Qjw Qq1 Qaz.
Import Qaw8 Qd5 Qab.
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
Import Qaw QbI QY QT QU QcX Qap QZ Qaq QaK QQ QJ QaY QVY QaLE Qabm Qhf Qaa QaH QN Qam QG Qbk Qdp Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation root:=(function_body guestFn_set_code).

Lemma writers_publish {F}(start en mid z:state 64 F) result child message bs pl rows n bo arr tx log builder msg fence first frames:
mapped start ->base_addr start=n2w sourceBase ->w2n sponge_frontier<=w2n bs ->
reached QG.entry_call start QcX.finish_body en ->
evaluate(QcX.finish_body,en)=(result,z) ->
publication_getters start (clock z) ->publication_clears start ->w2n(block_key_address bs)+59<=w2n tx ->
creation_journal_names en log ->(exists floor,creation_journal_bounds bs tx log bo arr floor) ->
frame_record child ->(exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n child) ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
reserved_chain en bs tx msg fence first frames ->
(exists key,gas_cell en message 32=panSem.Word key /\
w2n child+280<=w2n(message+n2w 32)%w /\created_key en bs tx msg fence first key) ->
publication_frame en mid child message bs tx msg fence first frames.
Proof.
intros M Base Low Reach End Get Clear Gap Names (floor & Before & Bo & Arr & Tx & _) Fr (sp & Sp & Bound) R (owns & Rt & Seg) (addr & Target & Above & Held)
x y rv hp len key At Frame Mx A Eq Zero Code Len Addr Cell Msg Small Range Pass Links Run _ _ _.
pose proof(reached_return_time _ _ _ _ At)as Time;rewrite End,Run in Time;cbn[snd]in Time.
pose proof(Pass (message_table_regions bs pl rows n bo arr tx log builder fence first) R)as Rx.
assert(Ident:key=addr)by(rewrite (Msg Above),Target in Cell;congruence).
subst addr.
assert(Readable:separated_block_account_key bs key \/created_key x bs tx msg fence first key)
by(right;exact(created_key_keep en x bs tx msg fence first key Pass Held)).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M Reach).
assert(E:publication_effect bs tx msg fence first x y).
{ refine(publication_updates bs tx msg fence first pl rows n bo arr log builder x y hp len key _ _ _ rv (clock z)
Mx Rx Links Code Len Addr (reached_set_code_workspace start x M Base (reached_trans _ _ _ _ _ _ Reach At))
Low Run Time _ _).
2:{ intros b u v w hash [->| ->] Hit Mu Prog Name Body TimeV.
- pose proof Prog as((Lu & _ & Pu & _) & _).
refine(Get u v key w bs pl rows n bo arr tx log builder msg fence first
(reached_trans _ _ _ _ _ _ Reach (reached_trans _ _ _ _ _ _ At Hit)) Low Gap
(Pu (message_table_regions bs pl rows n bo arr tx log builder fence first) Rx) Lu Name _ Body TimeV).
destruct Readable as[S|N];[now left|right;exact(created_key_keep x u bs tx msg fence first key Pu N)].
- pose proof Prog as((Lu & _ & Pu & _) & _).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
refine(publication_commit bs tx msg fence first u v key w pl rows n bo arr log builder Mu (Pu base Rx) Lu Name Body _ _).
+ intros i j r tab value Site Mi (Li & _ & Pi & _) Slot T K V Ev.
refine(publication_row_effect i j false bs pl rows n bo arr tx log builder msg fence first tab key value r
Mi (Pi base(Pu base Rx)) Li _ Before ltac:(lia) _ Slot T K V Ev).
* destruct Readable as[S|N];[now left|right].
exact(created_key_keep u i bs tx msg fence first key Pi(created_key_keep x u bs tx msg fence first key Pu N)).
* exact(creation_journal_reached QcX.finish_body en _ i log (proj1 Me) ltac:(split;reflexivity)
(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Hit Site)) Names).
+ intros i j r Site Mi Step Ev.
pose proof(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Hit Site))as Path.
destruct Step as(Li & _ & Pi & _).
refine(Clear i j bs pl rows n bo arr tx log builder msg fence first r
(reached_trans _ _ _ _ _ _ Reach Path) Mi (Pi base(Pu base Rx)) Li _ Before ltac:(lia) Ev).
exact(creation_journal_reached QcX.finish_body en _ i log (proj1 Me) ltac:(split;reflexivity) Path Names). }
intros u v w tab desc hash Hit Mu ((Lu & _) & Hash) Q T K V Slot Body _.
refine(publication_code_effect x u v bs pl rows n bo arr tx log builder msg fence first tab hash desc w
Mu Rx Lu Hash Q Before ltac:(lia) _ Slot T K V Body).
exact(creation_journal_reached QcX.finish_body en _ u log (proj1 Me) ltac:(split;reflexivity)
(reached_trans _ _ _ _ _ _ At Hit) Names). }
destruct E as(L & H & P & W & Records).
split;[exact(proj1 Records)|].
destruct(H sp (eq_trans Eq Sp))as(Mem & Keys & _).
destruct Fr as(Floor & Roof & _).
split.
- split;[intros q B;apply Mem;lia|intros k I;apply Keys;cbn in I|-*;tauto].
- split.
+ intros Q T;exists Q;split;[exact(P Q T)|auto].
+ split.
* intros p r I b size B q C;destruct(Seg p r I b size B)as(O & Lo).
exact(W owns (Pass owns Rt) b size O Lo q C).
* split;[|exact L].
rewrite <-Zero;unfold gas_cell;apply Mem;
assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);
rewrite frame_slot_offset by lia;lia.
Qed.
End QcEA.

Module Qaal.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QjD QQ Qac QaP Qsb QN.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma deposit_prefix_growth {F}(en sn mid:state 64 F):
mapped en ->state_frame sn=state_frame en ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->
memaddrs mid=memaddrs en /\
forall low,allocated_through low(globals en) ->allocated_through low(globals mid).
Proof.
intros M Eq Run.
assert(Ms:mapped sn)by(change(mapped(state_frame sn));now rewrite Eq).
split;[exact(eq_trans(proj1(evaluate_invariants _ _ _ _ Run))(f_equal memaddrs Eq))|].
intros low A.
rewrite <-(f_equal globals Eq:globals sn=globals en)in A.
refine(resuming_marked_heap_floor creation_finish_prefix sn mid low _ (proj1 Ms) _ _ _ A Run Logic.I);
vm_compute;reflexivity.
Qed.
End Qaal.

Module QcZP.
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
Import QaOw QafP Qboj Qhf Qi0 QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma deposit_resources (en mid:T) parent prev rest bs tx msg fence first:
pop_transfer en mid parent prev rest bs tx msg fence first ->
(forall p r,List.In(p,r)rest ->forall b len,relocated_segment mid p b len ->relocated_segment en p b len) ->
pop_resources en parent prev rest bs tx msg fence first ->
pop_roots en bs tx msg fence first ->
pop_resources mid parent prev rest bs tx msg fence first /\
pop_roots mid bs tx msg fence first.
Proof.
intros (Full & (_ & _ & Keep & _) & Pass & _) Back ((owns & R & Seg) & Log) (X & RX & Bs & Tx & Msg).
destruct(owned_pop_headers en mid parent prev Full Keep)as(H & Slot & Tab & Vec).
split.
2:{ destruct(Pass X RX)as(Y & RY & Sub).
exists Y;exact(conj RY(conj(Sub _ _ Bs)(conj(Sub _ _ Tx)(Sub _ _ Msg)))). }
split.
- destruct(Pass owns R)as(more & Ru & Sub).
exists more;split;[exact Ru|].
intros p r I b len Part.
assert(Old:relocated_segment en p b len).
{ destruct I as[E|I];[injection E as <- <-|exact(Back p r I b len Part)].
destruct Full as(tab & k & n & o & cap & z & w & Pub & _).
refine(relocated_back_five en mid parent tab b len Pub H _ Part).
intros i J;apply Tab;[now rewrite H|cbn in J;lia]. }
destruct(Seg p r I b len Old)as(O & Low);exact(conj(Sub _ _ O)Low).
- intros l data cap L D C Small Low.
rewrite(Vec l L 0 (or_introl eq_refl))in D.
rewrite(Vec l L 16 (or_intror eq_refl))in C.
rewrite Slot in L.
destruct(Log l data cap L D C Small Low)as(Above & Q & Rq & A).
destruct(Pass Q Rq)as(Y & RY & Sub).
split;[exact Above|exists Y;exact(conj RY(Sub _ _ A))].
Qed.
End QcZP.

Module QcEB.
Import QMe.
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
Import Qb5 Qan QN QT QJ Qaf Qax Q1E Qid Qa7 QaK.

Import Qcm Q96 QcX Ql8.
Local Opaque evaluate guest_table.
Local Example finish_lexical_closure:
forallb(excluded_entry dispatch_finish_mark leaves_active)(functions guestAst)=true /\
forallb(excluded_entry(fun _=>false) leaves_active)(functions guestAst)=true /\
excludes_site(fun _=>false)leaves_active QcX.finish_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma finish_dispatch_lexical {F}(en s:state 64 F):
code en=guest_table ->reached QcX.finish_body en finish_dispatch s ->
lreach QcX.finish_body en finish_dispatch s.
Proof.
intros C At;destruct finish_lexical_closure as(M & G & R).
exact(reached_mark_is_lexical _ _ _ _ _ _ M G R C At eq_refl).
Qed.
End QcEB.

Module QaSS.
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
Import QRh QmL Qgu QyB QY QU QcX Ql8 Qnz QZ Qaq Qdl QaK QaG QQ QIO QsO QdP QnI QzB Qct QJ Qac QcEB QN Qa7 QbD QgD QDP Qad Qae.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition message_support {F}(en:state 64 F) child parent:=
rollback_ready en child /\
(forall ds a,lreach QcX.finish_body en finish_dispatch ds ->memory ds=memory en ->
evaluate(incorporate_success_call,ds)=(None,a) ->
parent_fields ds a parent /\exists hp,heap_ptr_at a hp /\w2n hp<=scratchStart).

Definition parent_output_state {F}(en:state 64 F) parent:=
placed_stack en parent /\gas_cell en parent 216=panSem.Word(n2w 0) /\
exists hp,heap_ptr_at en hp /\w2n hp<=scratchStart.

Lemma parked_output_state {F}(start x en:state 64 F) child rec parent prev rest hp:
banked_buffer_head start x ->current_chain x child rec ((parent,prev)::rest) ->
holds(suspended_output parent rec)(memory x) ->frame_record parent ->w2n child<=w2n parent ->
heap_ptr_at x hp ->w2n hp<=scratchStart ->epilogue_protected x en ->
parent_output_state en parent.
Proof.
intros(c & r & fs & root & stack & Ex & Nested & Chain & _ & Park & _)
(A & B & Ch) (Zero & _) Fr Above Ptr Limit (High & Keys & _ & Grow).
pose proof(proj1 Ex)as(E & R & _ & Pl).
unfold active_child in E;rewrite A in E;injection E as <-.
rewrite B in R;injection R as <-.
pose proof(chain_determined _ _ _ _ Chain _ Ch)as Eq;injection Eq as ->.
apply Bool.andb_true_iff in Park as(Pk & _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Copy:forall i,i<=232 ->gas_cell en parent i=gas_cell x parent i).
{ intros i I;apply High;change(w2n heap_limit)with scratchStart.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- refine(proj1(parked_stack_placement x en child parent prev rest Pl Above Pk _ _)).
+ intros i I;apply Copy;cbn in I;lia.
+ intros k I;apply Keys;cbn in I|-*;tauto.
- split;[rewrite Copy by lia;exact Zero|].
destruct(Grow (w2n hp) (ex_intro _ hp (conj Ptr (conj (N.le_refl _) Limit))))as(h & H & _ & L).
exists h;exact(conj H L).
Qed.

Lemma message_output_fields {F}(en s v:state 64 F) child parent prev p empty:
mapped en ->mapped s ->reached QcX.finish_body en finish_dispatch s ->
frame_record child ->frame_record parent ->w2n child<=w2n parent ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
active_child s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
has_word s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
state_frame s=state_frame(switch_parent en parent prev) ->
parent_output_state en parent ->message_support en child parent ->
(p=failed_message_arm \/p=returned_message_arm) ->evaluate(p,s)=(None,v) ->
forall i,buffer_offset i ->gas_cell v parent i=gas_cell s parent i.
Proof.
intros M Ms At Fc Fr Above Low Gap Ev Cur Ch Empty Frame (Pl & Zero & hp & Ptr & Lim) (Ready & Merge) Which Run.
assert(Mem:memory s=memory en)by exact(f_equal (@memory _ _) Frame).
assert(Dom:memaddrs s=memaddrs en)by exact(f_equal (@memaddrs _ _) Frame).
assert(Byte:be s=be en)by exact(f_equal (@be _ _) Frame).
assert(K:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals s)k=FLOOKUP(globals en)k).
{ intros k E R;rewrite(f_equal (@globals _ _)Frame:globals s=globals(switch_parent en parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Stack:startup_stack s parent prev).
{ refine(conj Ev(conj Cur(conj(ex_intro _ empty Empty)_))).
destruct Pl as(b & h & cap & fp & top & P).
exists b,h,cap,fp,top;unfold gas_cell;rewrite Mem,!K by discriminate;exact P. }
assert(Room:return_room s parent prev)by(left;unfold gas_cell;rewrite Mem;exact Zero).
destruct Which as[->| ->].
- assert(Hp:heap_ptr_at s hp)by(unfold heap_ptr_at;rewrite K by discriminate;exact Ptr).
refine(failed_arm_buffer_room s v parent prev prev hp Ms Fr Stack Room Hp Lim Low Gap _ Run).
intros a Call;exact(rollback_ready_fields s a child parent Ms Ch Fc Fr Above (rollback_ready_frame en s child Mem Dom Byte Ready) Call).
- refine(returned_arm_buffer_room s v parent prev prev Ms Fr Stack Room Low Gap _ Run).
intros a Call;exact(Merge s a (finish_dispatch_lexical en s (proj1 M) At) Mem Call).
Qed.
End QaSS.

Module QaOx.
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
Import QaeM QaNu Qa0K QY Qaq Qih QIO QdP QzB Qac QcZP QaSS QaOw QafP Qbol Qtr Qi0 QN QbD.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Definition deposit_effect {F}(en mid:state 64 F) child parent prev rest bs tx msg fence first:=
deposit_high en mid child /\
pop_transfer en mid parent prev rest bs tx msg fence first /\
forall p r,List.In(p,r)rest ->forall b len,relocated_segment mid p b len ->relocated_segment en p b len.

Lemma switched_deposit_parent (en mid x:S) child parent prev rest bs tx msg fence first:
frame_record child ->frame_record parent ->w2n child+280<=w2n parent ->
deposit_effect en mid child parent prev rest bs tx msg fence first ->
state_frame x=state_frame(switch_parent mid parent prev) ->
parent_output_state en parent ->parent_push_fits en parent ->return_log en parent prev ->
pop_resources en parent prev rest bs tx msg fence first ->pop_roots en bs tx msg fence first ->
parent_push_fits x parent /\return_log x parent prev /\full_packet x parent prev /\
placed_stack x parent /\gas_cell x parent 216=panSem.Word(n2w 0) /\
pop_resources x parent prev rest bs tx msg fence first /\pop_owned x parent prev rest bs tx msg fence first.
Proof.
intros Fc Fr Gap ((High & Keys) & Transfer & Back) Eq ((b & sp & cap & fp & top & W) & Z & _) Fit Log Res Roots.
destruct(deposit_resources en mid parent prev rest bs tx msg fence first Transfer Back Res Roots)as(Rm & Root).
destruct(switched_resources mid x parent prev rest bs tx msg fence first Eq Rm)as(Rx & Own).
pose proof Transfer as(Full & (D & Grow & Cells & _) & _).
assert(Mem:memory x=memory mid)by exact(f_equal memory Eq).
assert(Keep:forall i,i<=232 ->gas_cell x parent i=gas_cell en parent i).
{ intros i I;unfold gas_cell;rewrite Mem;apply High.
rewrite frame_offset by(first[exact Fr|lia]);lia. }
split;[unfold parent_push_fits,cell_nat;rewrite !Keep by lia;exact Fit|split].
- refine(log_slots en x parent prev _ Log);intros;apply Keep;lia.
- split.
+ refine(full_packet_frame en x parent prev Full (eq_trans(f_equal memaddrs Eq)D) _ _).
* intros l A;destruct(Grow l A)as(h & H & B).
exists h;rewrite(f_equal globals Eq:globals x=globals(switch_parent mid parent prev)).
cbn[switch_parent set_global set_globals globals];rewrite !FLOOKUP_UPDATE;auto.
* intros;rewrite Mem;now apply Cells.
+ refine(conj _(conj (eq_trans(Keep 216 ltac:(lia)) Z)(conj Rx (Own Root)))).
exists b,sp,cap,fp,top;rewrite !Keep by lia.
rewrite(f_equal globals Eq:globals x=globals(switch_parent mid parent prev)).
cbn[switch_parent set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
rewrite (Keys(strlit "scratch_ptr")),(Keys(strlit "frame_mem_ptr")) by(cbn;tauto);exact W.
Qed.
End QaOx.

Module Qbad.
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
Import Qaw Qit Qc1 QaXS QIO QjA QxZ Qac QLx QaH QN Qaz QaJ Qad Qb2 Qdp.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Definition pop_handles {F}(en:state 64 F) bs tx msg fence first:=
exists pl rows n bo arr log builder,lookup_handles en bs pl rows n bo arr tx log builder msg fence first.

Lemma switched_handles (en x:S) parent prev bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links en ->w2n(block_key_address bs)+59<=w2n tx ->
state_frame x=state_frame(switch_parent en parent prev) ->
pop_handles x bs tx msg fence first.
Proof.
intros R Links Gap Eq.
set(u:=switch_parent en parent prev).
assert(U:caller_table_links u).
{ intros b t B T;unfold u,switch_parent in B,T;cbn[set_global set_globals globals]in B,T;
rewrite !FLOOKUP_UPDATE in B,T.
destruct(Links b t B T)as(Order & Fields & Block).
assert(Keep:forall h,heap_ptr_at en h ->heap_ptr_at u h).
{ intros h H;unfold heap_ptr_at,u,switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact H. }
split;[exact Order|split].
- intros spec I;destruct(Fields spec I)as(h & r & H & Slot & Tr).
exists h,r;exact(conj(Keep h H)(conj Slot(truncate_row_data en u h r eq_refl eq_refl eq_refl Tr))).
- destruct Block as(h & r & H & Slot & Tr & W).
exists h,r;exact(conj(Keep h H)(conj Slot(conj(truncate_row_data en u h r eq_refl eq_refl eq_refl Tr)W))). }
assert(Rx:runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
{ set(O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
exact(preserve_reservations_frame u x bs tx msg fence first Eq O
(proj1(switch_keeps_reservations en parent prev bs tx msg fence first)O R)). }
exists pl,rows,n,bo,arr,log,builder;split.
- exact(receipt_lookup_indexes x _ _ _ _ _ _ _ _ _ _ _ _ Rx (caller_table_links_frame u x Eq U) Gap).
- split.
+ exact(runtime_handle_order x bs pl rows n bo arr tx log builder msg fence first Rx (Build_record_table 152 20 24 4)(or_introl eq_refl)).
+ exact(runtime_handle_order x bs pl rows n bo arr tx log builder msg fence first Rx (Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))).
Qed.
End Qbad.

Module QcpW.
Import Qae.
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
Import SourceSemantics.
Import QagY Qc1 QaNu Qa0K QY Qaq Qih QaK QQ QzB Qct QbYJ QcEz Qb6e QaaT Qa8B Qtr Qi0 QN QbD QacV Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import lemmas.
Import extra.

Import ListNotations.

Lemma pop_create_result (x s t:S) ev rec rest r hp:
mapped s ->frame_record ev ->startup_stack s ev rec ->
heap_ptr_at s hp ->w2n hp<=scratchStart ->
parent_push_fits s ev ->return_log s ev rec ->full_packet s ev rec ->
pop_older x s rest ->
(forall p q,List.In(p,q)rest ->forall b len,relocated_segment x p b len ->w2n b+len<=scratchStart) ->
evaluate(create_success_tail,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\
pop_span x s t ev rest /\forall bs tx msg fence first,preserves_reservations s t bs tx msg fence first.
Proof.
intros M Fr St Ptr Hi Fit Log Full Old Bound Run Flow.
pose proof St as(Act & Cur & (empty & Emp) & Stack).
destruct(creation_tail_run s t r ev empty (proj1 M) Act Emp Run Flow M)
as(u & z & Mu & G & Du & Bu & Clear & Push & End).
assert(Slots:forall i,i=8 \/ i=16 \/ i=88 \/ i=232 ->gas_cell u ev i=gas_cell s ev i).
{ intros i I;apply Clear;intros j J;apply field_apart;[exact Fr|lia|cbn in J;lia|cbn in J;lia]. }
assert(Su:startup_stack u ev rec).
{ split;[unfold active_child;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base & sp & cap & fp & top & L);exists base,sp,cap,fp,top;rewrite !Slots by tauto;now rewrite G. }
assert(Fu:parent_push_fits u ev)by(unfold parent_push_fits,cell_nat in *;rewrite !Slots by tauto;exact Fit).
assert(Lu:return_log u ev rec)by(refine(log_slots s u ev rec _ Log);intros;apply Slots;tauto).
assert(Pre:pop_tail s u ev rec).
{ apply(pop_tail_keys s u ev rec Du Bu);[intros;now rewrite G|].
intros a A;apply Clear;intros i I;apply(pop_field_apart ev rec a i Fr A);cbn in I;lia. }
pose proof(pop_alloc_span x s u ev rec rest hp Fr Full Ptr Hi Old(fixed_pop_alloc s u ev rec Pre))as Span.
destruct(pop_push_suffix x s u z [Var Local(strlit "av")] ev rec rest r Mu Fr Su Fu Lu Full Bound Span Push Flow)
as(Heap & (D & Grow & W & Park) & Pass).
split.
{ intros a A;rewrite(f_equal memory End:memory t=memory z),Heap by lia.
apply(proj1(proj2(proj2 Pre)));left;lia. }
split.
- unfold pop_span;rewrite(f_equal memaddrs End:memaddrs t=memaddrs z),
(f_equal globals End:globals t=globals z),(f_equal memory End:memory t=memory z).
exact(conj D(conj Grow(conj W Park))).
- intros bs tx msg fence first.
apply(preserve_reservations_trans s z t);[apply(preserve_reservations_trans s u z)|].
+ exact(proj2(proj2(proj2 Pre)) _ _ _ _ _).
+ apply Pass.
+ exact(preserve_reservations_frame z t _ _ _ _ _ End).
Qed.
End QcpW.

Module Qbxk.
Import QZ QY.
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
Import Qc1 QGm Qb5n QbiQ Qt9 QU Qwu QNj Qrh Qnz Qaq Qih Qmg QKc QQ QsO QzB QcpW QblG Qb6e QaaT Qhf Qi0 QN Qam Qatw QacV Qad Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma pop_success_ready (s c:T) child ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->w2n child+280<=w2n ev ->has_word s(strlit "child")child ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
pop_ready s ev rec ->full_packet s ev rec ->
reserved_chain s bs tx msg fence first [(ev,rec)] ->reserved_log s bs tx msg fence first ev ->
evaluate(incorporate_success_call,s)=(None,c) ->
gas_cell c msg 32=gas_cell s msg 32 /\pop_ready c ev rec /\full_packet c ev rec /\
exists hp stop,heap_ptr_at s hp /\heap_ptr_at c stop /\w2n hp<=w2n stop<=scratchStart.
Proof.
intros M Fr Gap Ch I Ready Full Chain Space Run.
destruct(lookup_layout_exists s _ _ _ _ _ _ _ _ _ _ _ _ (proj2 I))as(h & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & Al & Limit & _ & _ & FM & MF & FH & _).
destruct(success_heap_growth s c h M Ptr Al Limit Run)as(stop & H & _ & Span).
change(w2n h<=scratchStart)in Limit.
destruct(reserved_log_facts s bs pl rows n bo arr tx log builder msg fence first ev rec Fr Full FM ltac:(lia) Space)
as(Log & Base).
pose proof(protected_success_word s c child ev rec bs pl rows n bo arr tx log builder msg fence first [(ev,rec)]
Chain (or_introl eq_refl) Full M Fr Gap Ch I Log Base h old fresh warm L Run)as W.
split.
{ unfold gas_cell;apply W;left;left;left;left;right;right;left.
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
split;[|split;[exact(returned_collection_full s c ev rec h child M Fr Gap (proj1(proj1 I)) Ch Ptr Limit Al Full Run)|exists h,stop;auto]].
refine(pop_ready_frame s c ev rec Ready (pre_keys incorporate_success_call s c None (proj1 M) ltac:(cbn;tauto) Run) _ _).
- intros i J;apply W;left;left;left;right;exists i;auto.
- apply W;left;left;now right.
Qed.

Lemma pop_returned_arm (s t:T) p child ev rec rest r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->w2n child+280<=w2n ev ->has_word s(strlit "child")child ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->pop_ready s ev rec ->full_packet s ev rec ->
reserved_chain s bs tx msg fence first ((ev,rec)::rest) ->reserved_log s bs tx msg fence first ev ->
(p=returned_message_arm \/p=successful_create_result) ->
evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
gas_cell t msg 32=gas_cell s msg 32 /\pop_paths s t child ev rec rest bs tx msg fence first.
Proof.
intros M Fr Gap Ch I Low Room Ready Full (owns & R & Seg) Space Which Run Flow.
assert(Arms:exists tail,p=Seq incorporate_success_call tail /\(tail=cleanup_result \/tail=create_success_tail)).
{ destruct Which as[->| ->];[exists cleanup_result|exists create_success_tail];split;auto;reflexivity. }
destruct Arms as(tail & -> & Cases).
destruct(cleanup_step_then incorporate_success_call tail _ _ _
ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto)
(proj1 M) Run Flow)as(c & Merge & Tail).
assert(Chain:reserved_chain s bs tx msg fence first [(ev,rec)]).
{ exists owns;split;[exact R|];intros p q [Eq|[]];apply(Seg p q);now left. }
destruct(pop_success_ready s c child ev rec bs pl rows n bo arr tx log builder msg fence first
M Fr Gap Ch I Ready Full Chain Space Merge)as(Target & (St & Fit & Log & Zero) & Fc & hp & top & Ptr & H & Span).
assert(Bound:forall p q,List.In(p,q)rest ->forall b len,relocated_segment s p b len ->w2n b+len<=w2n hp).
{ destruct R as(h & _ & _ & _ & Hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-.
intros p q J b len L;exact(proj2(proj2(Bounds b len(proj1(Seg p q(or_intror J)b len L))))). }
assert(Old:pop_older s c rest).
{ intros p q J b len L a A;specialize(Bound p q J b len L);unfold contained_word in A.
exists top;split;[exact H|change(w2n heap_limit)with scratchStart;lia]. }
assert(Roof:forall p q,List.In(p,q)rest ->forall b len,relocated_segment s p b len ->w2n b+len<=scratchStart)
by(intros p q J b len L;specialize(Bound p q J b len L);lia).
pose proof(mapped_preserved _ _ _ _ Merge M)as Mc.
assert(Out:(forall a,w2n a+8<=w2n top ->memory t a=memory c a) /\pop_span s c t ev rest /\forall bs tx msg fence first,preserves_reservations c t bs tx msg fence first).
{ destruct Cases as[->| ->].
- exact(pop_message_result s c t cleanup_result ev rec rest r top (or_intror eq_refl)
Mc Fr Low Room St H (proj2 Span) Zero Fit Log Fc Old Roof Tail Flow).
- exact(pop_create_result s c t ev rec rest r top Mc Fr St H (proj2 Span) Fit Log Fc Old Roof Tail Flow). }
destruct Out as(Heap & End & Pass).
split.
{ pose proof R as(h & _ & _ & _ & P & _ & _ & _ & _ & _ & MF & FH & _).
unfold heap_ptr_at in P;rewrite Ptr in P;injection P as <-.
rewrite <-Target;unfold gas_cell;apply Heap;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
right;exists s,c,pl,rows,n,bo,arr,log,builder.
refine(conj M(conj Ch(conj I(conj Merge(conj _ (conj End(conj _ (Pass _ _ _ _ _)))))))).
- unfold pop_span;repeat split;intros;auto.
- intros X RX;exists X;auto.
Qed.
End Qbxk.

Module Qdx3.
Import Qa7.
Import Qcm.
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
Import asm.
Import panLang.
Import QY QU QJj QjD QcX Ql8 QdR Qc6 Ql5 QIO QJ Qac QbE QN.
Open Scope N_scope.


Local Opaque evaluate.


Import alignment.
Local Opaque guest_table.


Lemma decl_result_lexical_frame {F} root (start:state 64 F) key sh e q (s t:state 64 F) r:
r<>Error ->lreach root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some r,t) ->
exists x u,eval s e=Some x /\lreach root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some r,u) /\state_frame t=state_frame u.
Proof.
intros OK At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[x|]eqn:X in E;[|congruence].
destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|congruence].
destruct(evaluate(q,_))as[a u]eqn:B in E;injection E as -> <-.
exists x,u;split;[exact X|split;[eapply lrs;[exact At|apply l_dec;assumption]|auto]].
Qed.
 
Theorem resumed_creation_cut {F} (s t:state 64 F) child rec parent previous msg result :
code s=guest_table ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
FLOOKUP (globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP (globals s) (strlit "ev")=Some(ValWord child) ->
frame_link s rec parent previous (n2w 2) msg ->
evaluate(finish_body,s)=(Some result,t) ->
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord previous) ->
exists en mid,lreach finish_body s creation_finish_prefix en /\ state_frame en=state_frame s /\
has_word en(strlit "kind")(n2w 2) /\has_word en(strlit "child")child /\has_word en(strlit "msg")msg /\
evaluate(creation_finish_prefix,en)=(None,mid) /\
gas_cell mid rec 8=panSem.Word previous /\
exists u last,reached finish_body s finish_dispatch u /\
FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent) /\
FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord previous) /\
has_word u(strlit "child")child /\ has_word u(strlit "kind")(n2w 2) /\ has_word u(strlit "msg")msg /\
state_frame u=state_frame(switch_parent mid parent previous) /\
evaluate(finish_dispatch,u)=(Some result,last) /\ state_frame last=state_frame t /\
has_word u(strlit "child_mark")(load_table(memory s)rec 48) /\
has_word u(strlit "child_mem_mark")(load_table(memory s)rec 56).
Proof.
intros Code Flow Rec Child (Parent & Prev & Kind & Msg) E Out.
assert(OK:result<>Error)by(destruct Flow as[(v & ->)|(v & ->)];discriminate).
pose proof(Qa7.lr0 finish_body s) as Path.
destruct (decl_result_lexical_frame _ _ _ _ _ _ _ _ _ OK Path E) as (r & z & R & Step & Body & M0);clear Path;rename Step into Path;change (FLOOKUP (globals s) (strlit "cur_cont")=Some r) in R;rewrite Rec in R;injection R as <-.
destruct (decl_result_lexical_frame _ _ _ _ _ _ _ _ _ OK Path Body) as (c & z' & C & Step & Body' & M1);clear Path;rename Step into Path;change (FLOOKUP (globals s) (strlit "ev")=Some c) in C;rewrite Child in C;injection C as <-.
assert (P0:gas_cell s rec 0=panSem.Word parent) by (unfold gas_cell;rewrite (proj1 WORD_ADD_0);exact Parent).
Ltac read_saved_binding rec E i cell site ok :=
let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct (decl_result_lexical_frame _ _ _ _ _ _ _ _ _ ok site E) as (val & z & V & Step & T & Mem);clear site;rename Step into site;
lazymatch type of V with eval ?st _=Some _=>
let H:=fresh "record" in assert (H:has_word st (strlit "rec") rec) by
(unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof (record_value st rec i _ val H cell V) as Eq;subst val;clear H V
end;clear E;rename T into E.
read_saved_binding rec Body' 0 P0 Path OK. read_saved_binding rec Body' 16 Kind Path OK. read_saved_binding rec Body' 40 Msg Path OK.
destruct (decl_result_lexical_frame _ _ _ _ _ _ _ _ _ OK Path Body') as (refund & rz & ReadRefund & Step & RefundBody & RM);clear Path;rename Step into Path.
assert (Refund:forall flag,gas_cell s rec 64=panSem.Word flag -> refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>
apply (record_value st rec 64 flag refund);[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund] end. }
clear Body';rename RefundBody into Body'.
read_saved_binding rec Body' 48 (load_cell_word s rec 48) Path OK.
read_saved_binding rec Body' 56 (load_cell_word s rec 56) Path OK.
read_saved_binding rec Body' 72 (load_cell_word s rec 72) Path OK.
read_saved_binding rec Body' 80 (load_cell_word s rec 80) Path OK.
do 1 (let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct (decl_result_lexical_frame _ _ _ _ _ _ _ _ _ OK Path Body') as (val & z & _ & Step & T & Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set (entry:=st) in Body' end.
assert (Words:has_word entry (strlit "rec") rec /\ has_word entry (strlit "child") child /\
has_word entry (strlit "kind") (n2w 2) /\ has_word entry (strlit "msg") msg /\ has_word entry (strlit "parent") parent)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as (Re & Ch & K & M & P).
assert(Site:lreach finish_body s creation_finish_prefix entry)by(exact(lrs _ _ _ _ _ _ Path (l_seql _ _ _))).
lazymatch type of Body' with evaluate(Seq ?q ?rest,_)=_=>change q with creation_finish_prefix in Body' end.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate in Body'.
destruct(evaluate(creation_finish_prefix,entry))as[[r|]mid]eqn:Pre.
{ injection Body' as Eq _;subst r;exfalso.
destruct Flow as[(v & ->)|(v & ->)].
- exact(no_body_return_sound _ creation_prefix_returns _ _ _ Pre).
- exact(creation_prefix_avoids_evm entry mid v Code Pre). }
exists entry,mid;refine(conj Site(conj eq_refl(conj K(conj Ch(conj M(conj Pre _)))))).

pose proof(reached_child _ _ _ _ _ _ (lreach_reached _ _ _ _ Path) (seq_right_run _ _ _ _ Pre))as Visit.
assert(Rm:has_word mid(strlit "rec")rec) by(unfold has_word;rewrite(frame_slot_sound (strlit "rec") creation_finish_prefix eq_refl _ _ _ Pre I);exact Re).
assert(Pm:has_word mid(strlit "parent")parent) by(unfold has_word;rewrite(frame_slot_sound (strlit "parent") creation_finish_prefix eq_refl _ _ _ Pre I);exact P).
rename Body' into After.
lazymatch type of After with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_assignment_result _ _ _ rest mid _ _ OK After) as (u & SetEv & Next);pose proof(reached_child _ _ _ _ _ _ Visit (seq_right_run _ _ _ _ SetEv)) as V1 end.
rewrite evaluate_eqn in SetEv;cbn [evaluate_body eval] in SetEv;rewrite Pm in SetEv;destruct(is_valid_value _ _ _ _) in SetEv;[injection SetEv as <-|discriminate SetEv].
lazymatch type of Next with evaluate(Seq ?q ?rest,?ps)=_=>destruct(seq_assignment_result _ _ _ rest ps _ _ OK Next) as (d & SetRec & Dispatch);
pose proof(reached_child _ _ _ _ _ _ V1 (seq_right_run _ _ _ _ SetRec)) as V2 end.
rewrite evaluate_eqn in SetRec;cbn [evaluate_body] in SetRec.
lazymatch type of SetRec with context[eval ?st ?e]=>destruct(eval st e) as [v|] eqn:Read in SetRec end;[|discriminate SetRec].

destruct(is_valid_value _ _ _ _) in SetRec;[injection SetRec as <-|discriminate SetRec].
lazymatch type of Dispatch with evaluate(_,?ds)=(_,?last)=>
pose proof(proj2(finish_dispatch_globals ds last _ (eq_trans(evaluate_code_invariant _ _ _ _ Pre) Code) Dispatch))as G;
assert(DoneFrame:state_frame t=state_frame last)by congruence;pose proof(f_equal (@globals 64 _)DoneFrame:globals t=globals last)as DoneG;
rewrite DoneG,G in Out end.
cbn[set_kvar set_global set_globals globals]in Out;rewrite FLOOKUP_UPDATE in Out.
change(Some v=Some(ValWord previous))in Out;injection Out as ->.
split.
{ lazymatch type of Read with eval ?ps _=_=>
exact(read_cell_word _ _ _ _ (QU.increment_eval ps _ _ (n2w 8) Rm) Read) end. }
lazymatch type of Dispatch with evaluate(_,?ds)=(_,?z)=>exists ds,z end.
split;[exact V2|];cbn [set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;try congruence.
all:unfold has_word;cbn[set_kvar set_global set_globals locals];
lazymatch goal with |- FLOOKUP _ ?key = _ =>
rewrite(frame_slot_sound key creation_finish_prefix eq_refl _ _ _ Pre I) end;
unfold entry;cbn[set_global set_globals set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qdx3.

Module Qaf9.
Import Qa7.
Import QbE QafO.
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
Import Qdx3 QY QU QMg QjD QcX Ql8 Qc6 QaK QQ QIO Qab QJ Qac QN.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition pop_switch_run {F}(en s:state 64 F) child rec parent prev (kind:word 64) message:=
(kind<>n2w 2 /\state_frame s=state_frame(switch_parent en parent prev) /\
has_word s(strlit "out_start")(load_table(memory en)rec 72) /\
has_word s(strlit "out_size")(load_table(memory en)rec 80)) \/
(kind=n2w 2 /\exists sn mid,
lreach QcX.finish_body en creation_finish_prefix sn /\state_frame sn=state_frame en /\
has_word sn(strlit "kind")(n2w 2) /\has_word sn(strlit "child")child /\has_word sn(strlit "msg")message /\
evaluate(creation_finish_prefix,sn)=(None,mid) /\gas_cell mid rec 8=panSem.Word prev /\
state_frame s=state_frame(switch_parent mid parent prev)).

Lemma pop_switched_empty (x s:S) parent prev empty:
state_frame s=state_frame(switch_parent x parent prev) ->
FLOOKUP(globals x)(strlit "evm_empty")=Some(ValWord empty) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty).
Proof.
intros E H;rewrite(f_equal globals E:globals s=globals(switch_parent x parent prev)).
cbn[switch_parent set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact H.
Qed.

Lemma pop_switch (en z:S) child rec parent prev kind message result empty:
mapped en ->active_child en child ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
frame_link en rec parent prev kind message ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(QcX.finish_body,en)=(Some result,z) ->
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev) ->
exists s last,reached QcX.finish_body en finish_dispatch s /\
active_child s parent /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) /\
has_word s(strlit "child")child /\has_word s(strlit "kind")kind /\has_word s(strlit "msg")message /\
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) /\
pop_switch_run en s child rec parent prev kind message /\
evaluate(finish_dispatch,s)=(Some result,last) /\state_frame last=state_frame z.
Proof.
intros M A R Empty Link Flow Run Keep.
destruct(classical_dec(kind=n2w 2))as[->|NC].
- destruct(resumed_creation_cut en z child rec parent prev message result (proj1 M) Flow R A Link Run Keep)
as(sn & mid & Path & Eq & K & Ch & Msg & Body & Slot & s & last & At & Ev & Cur & C & Kind & Name & Frame & Call & End & _).
exists s,last;refine(conj At(conj Ev(conj Cur(conj C(conj Kind(conj Name(conj _(conj _(conj Call End))))))))).
+ apply(pop_switched_empty mid s parent prev empty Frame).
rewrite(creation_prefix_empty sn mid None (proj1(path_mapped _ _ _ _ M (lreach_reached _ _ _ _ Path))) Body).
now rewrite(f_equal globals Eq:globals sn=globals en).
+ right;split;[reflexivity|exists sn,mid;auto 10].
- assert(OK:result<>Error)by(destruct Flow as[(v & ->)|(v & ->)];discriminate).
destruct(message_parent_saved_words en z child rec parent prev kind message result OK R A Link NC Run)
as(s & last & At & Ev & Cur & C & Kind & Name & Frame & Call & End & _ & _ & _ & _ & Off & Size & _).
exists s,last;exact(conj At(conj Ev(conj Cur(conj C(conj Kind(conj Name(conj
(pop_switched_empty en s parent prev empty Frame Empty)(conj (or_introl(conj NC (conj Frame (conj Off Size))))(conj Call End))))))))).
Qed.
End Qaf9.

Module QbED.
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
Import QlA Qc1 QaXS Qxq QY QwD QIO Qpg Qac QaaT QaP Qi0 QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

 
Lemma switched_paths (en x v:T) child parent prev rest bs tx msg fence first:
state_frame x=state_frame(switch_parent en parent prev) ->
pop_paths x v child parent prev rest bs tx msg fence first ->
pop_paths en v child parent prev rest bs tx msg fence first.
Proof.
intros Frame Paths.
assert(Mem:memory x=memory en)by exact(f_equal memory Frame).
assert(Dom:memaddrs x=memaddrs en)by exact(f_equal memaddrs Frame).
assert(Hp:forall low,allocated_through low(globals en) ->allocated_through low(globals x)).
{ intros low (h & Ptr & Bound);exists h;split;[|exact Bound].
rewrite(f_equal globals Frame:globals x=globals(switch_parent en parent prev)).
cbn[switch_parent set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact Ptr. }
assert(Region:forall t,preserves_regions x t bs tx msg fence first ->preserves_regions en t bs tx msg fence first).
{ intros t Pass owns Rt;apply Pass.
apply(preserve_reservations_frame _ _ bs tx msg fence first Frame).
exact(proj1(switch_keeps_reservations en parent prev bs tx msg fence first)owns Rt). }
assert(Rel:forall p b len,relocated_segment en p b len ->relocated_segment x p b len).
{ unfold relocated_segment,gas_cell;now rewrite Mem. }
assert(Span:forall u,pop_span x x u parent rest ->pop_span en en u parent rest).
{ intros u (D & Grow & Words & Park).
refine(conj(eq_trans D Dom)(conj(fun l A=>Grow l(Hp l A))(conj _ _))).
- intros q Q;rewrite <-Mem;apply Words.
unfold owned_packet_cell,deletion_log_cells,bounded_deletion_cell,gas_cell;now rewrite Mem.
- intros p r I b len L q Q;rewrite <-Mem;exact(Park p r I b len (Rel p b len L) q Q). }
destruct Paths as[(H & R)|(u & z & pl & rows & n & bo & arr & log & builder & M & C & Idx & Run & H & (D & G & W & P) & R & Pass)].
- left;exact(conj(Span v H)(Region v R)).
- right;exists u,z,pl,rows,n,bo,arr,log,builder.
refine(conj M(conj C(conj Idx(conj Run(conj(Span u H)(conj _ (conj(Region u R)Pass))))))).
exact(conj D(conj G(conj W(fun p r I b len L=>P p r I b len (Rel p b len L))))).
Qed.
End QbED.

Module QbtK.
Import QaOx.
Import Qbad.
Import QaOw.
Import QbD.
Import QaNu Qa0K.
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
Import QIP QlA QGm QyB Qc5 QY QU QNj Qaq Qih QaK QQ QIO QsO QjA QdP QnI Qac QblG QaSS QafP Qbxk Qbol QaaT Qaf9 QbED Qtr Qhf Qi0 QaQ QN.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Definition pop_arm_inputs {F}(en x:state 64 F) (kind:word 64) (p:prog 64)
child parent prev (rest:list(word 64*word 64)) bs tx msg fence first:=
kind=n2w 2 ->exists mid,state_frame x=state_frame(switch_parent mid parent prev) /\
gas_cell mid msg 32=gas_cell en msg 32 /\
deposit_effect en mid child parent prev rest bs tx msg fence first /\
((p=failed_message_arm /\rollback_ready mid child /\child_message_links mid child msg) \/
((p=returned_message_arm \/p=successful_create_result) /\pop_handles x bs tx msg fence first)).

Lemma selected_arm_paths (en s x v:S) child rec parent prev rest bs tx msg fence first kind message empty p o:
mapped x ->frame_record child ->frame_record parent ->w2n child+280<=w2n parent ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
active_child s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
pop_switch_run en s child rec parent prev kind message ->state_frame x=state_frame s ->
has_word x(strlit "child")child ->parent_output_state en parent ->message_support en child parent ->
(p=failed_message_arm \/p=returned_message_arm \/p=successful_create_result) ->
evaluate(p,x)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
parent_push_fits en parent ->return_log en parent prev ->full_packet en parent prev ->
pop_resources en parent prev rest bs tx msg fence first ->pop_roots en bs tx msg fence first ->
child_message_links en child msg ->
(forall u:S,state_frame u=state_frame(switch_parent en parent prev) ->pop_handles u bs tx msg fence first) ->
pop_arm_inputs en x kind p child parent prev rest bs tx msg fence first ->
gas_cell v msg 32=gas_cell en msg 32 /\pop_paths en v child parent prev rest bs tx msg fence first.
Proof.
intros M Fc Fr Gap Low Room Ev Cur E Switch Eq Ch Out Support Which Run Flow
Fit0 Log0 Full0 Resources Roots Child0 Handles0 Create.
assert(G:globals x=globals s)by exact(f_equal globals Eq).
assert(Middle:exists mid,state_frame x=state_frame(switch_parent mid parent prev) /\
gas_cell mid msg 32=gas_cell en msg 32 /\
deposit_effect en mid child parent prev rest bs tx msg fence first /\
((p=failed_message_arm /\rollback_ready mid child /\child_message_links mid child msg) \/
((p=returned_message_arm \/p=successful_create_result) /\pop_handles x bs tx msg fence first))).
{ destruct Switch as[(_ & A & _)|(K & _)];[|exact(Create K)].
exists en;split;[exact(eq_trans Eq A)|split;[reflexivity|]].
split.
- split;[split;intros;reflexivity|split;[|intros;assumption]].
split;[exact Full0|split].
+ split;[reflexivity|split;[intros;assumption|split;intros;reflexivity]].
+ split;[intros Q R;exists Q;split;[exact R|intros;assumption]|intros;assumption].
- destruct Which as[F|Gd];[left;exact(conj F(conj(proj1 Support)Child0))|right;exact(conj Gd(Handles0 x (eq_trans Eq A)))]. }
destruct Middle as(mid & Sw & Target & Effect & Arms).
destruct(switched_deposit_parent en mid x child parent prev rest bs tx msg fence first Fc Fr Gap Effect Sw
Out Fit0 Log0 Resources Roots)as(Fit & Log & Full & Pl & Zero & (Chain & Space) & Owned).
assert(Ready:pop_ready x parent prev).
{ refine(conj _(conj Fit(conj Log Zero)));unfold active_child in Ev.
refine(conj _(conj _(conj(ex_intro _ empty _)Pl)));unfold active_child;now rewrite G. }
assert(Body:gas_cell v msg 32=gas_cell x msg 32 /\pop_paths x v child parent prev rest bs tx msg fence first).
{ destruct Arms as[(Bad & R & L)|(Good & Success)].
- pose proof(child_message_links_frame mid x child msg (f_equal memory Sw) L)as Links.
pose proof(rollback_ready_frame mid x child (f_equal memory Sw)(f_equal memaddrs Sw)(f_equal be Sw)R)as Rdy.
pose proof Owned as(_ & (hp & _ & _ & _ & Ptr & _ & Hi & _) & _).
subst p;exact(failed_pop_owned x v child parent prev rest o hp bs tx msg fence first
M Fr Low Room Ptr Hi Ready Full Ch Fc Rdy Links Owned Run Flow).
- destruct Success as(pl & rows & n & bo & arr & log & builder & H).
exact(pop_returned_arm x v p child parent prev rest o bs pl rows n bo arr tx log builder msg fence first
M Fr Gap Ch (conj(proj1 Ready)H) Low Room Ready Full Chain Space Good Run Flow). }
destruct Body as(Final & Body).
split;[rewrite Final,<-Target;unfold gas_cell;now rewrite(f_equal memory Sw:memory x=memory mid)|].
exact(transfer_pop_paths en mid v child parent prev rest bs tx msg fence first (proj1(proj2 Effect))
(switched_paths mid x v child parent prev rest bs tx msg fence first Sw Body)).
Qed.
End QbtK.

Module Qdx4.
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
Import QaW Qrh QZ Qaq Qb5 Qbo QaK QQ QJ Qa8B Qqk QN QLM QbK.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example release_writes_checked:checked_writes cleanup_release=true.
Proof. vm_compute;reflexivity. Qed.

Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)cleanup_copy)registered_handler_keys=true.
Proof. vm_compute;reflexivity. Qed.

Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)cleanup_release)registered_handler_keys=true.
Proof. vm_compute;reflexivity. Qed.

Lemma release_pop_tail (s t:S) ev rec r:
mapped s ->frame_record ev ->active_child s ev ->
evaluate(cleanup_release,s)=(r,t) ->pop_tail s t ev rec.
Proof.
intros M Fe Ev Run.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:table_writes_separate cleanup_release s a).
{ destruct release_checked as(Calls & Glob & Body).
apply(frame_slots_separate _ _ _ _ _ _(proj1 M)Ev(slot_globals_checked _ _ Glob)(slot_calls_checked _ _ Calls)Body).
intros i[<-|[]] E;apply A;rewrite E,Off by lia;lia. }
exact(run_memory_cell cleanup_release s a(proj1 M)Safe(cleanup_release,s)(reached_root _ _)release_writes_checked r t Run). }
refine(pop_tail_keys s t ev rec Dom Be _ _).
- intros k I;exact(full_globals_sound _ _ (preserves_key_sound _ 8) _ ((proj1(forallb_forall _ _))release_registered _ I) s t _ (proj1 M) Run).
- intros a A;apply HK;destruct A as[H|[H|[->| ->]]];try rewrite Off by lia;lia.
Qed.

Lemma copy_pop_tail (s t:S) ev rec:
mapped s ->w2n rec+104<=w2n ev ->selected_output_range s scratchStart (w2n rec) ->
evaluate(cleanup_copy,s)=(None,t) ->frame_record ev ->pop_tail s t ev rec.
Proof.
intros M Gap Range Run (_ & Roof & _).
change scratchEnd with 2965299200 in Roof.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
refine(pop_tail_keys s t ev rec Dom Be _ _).
- intros k I;exact(full_globals_sound _ _ (preserves_key_sound _ 8) _ ((proj1(forallb_forall _ _))copy_registered _ I) s t _ (proj1 M) Run).
- assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
intros a A;apply(selected_copy_frame s t scratchStart (w2n rec)(proj1 M)End Range Run).
destruct A as[H|[H|[->| ->]]];try rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qdx4.

Module QbEE.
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
Import QbSA QY Qt9 Qah QU QNj Qcm QcX Ql8 Qrh Qnz Qaq QaK QEY QQ QsO QnI QJ Qac Qbok Qdx4 Qa8B QN Qux QLM Qcu.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Theorem pop_dispatch_arm (en s last:S) result parent prev kind child empty:
mapped s ->active_child s parent ->
has_word s(strlit "kind")kind ->has_word s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
reached QcX.finish_body en finish_dispatch s ->
frame_record parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(finish_dispatch,s)=(Some result,last) ->
(kind<>n2w 2 ->forall p v,(p=failed_message_arm \/p=returned_message_arm) ->
evaluate(p,s)=(None,v) ->selected_output_range v scratchStart(w2n prev)) ->
exists p x v o,state_frame x=state_frame s /\has_word x(strlit "child")child /\
((kind=n2w 2 /\((gas_cell s child 160<>panSem.Word(n2w 0) /\p=failed_message_arm) \/
(gas_cell s child 160=panSem.Word(n2w 0) /\p=successful_create_result))) \/
(kind<>n2w 2 /\x=s /\(p=failed_message_arm \/p=returned_message_arm))) /\
reached QcX.finish_body en p x /\evaluate(p,x)=(o,v) /\
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) /\
pop_tail v last parent prev.
Proof.
intros M A K Child Empty At Fr Low Gap Result Dispatch Range.
assert(Split:exists t r,evaluate(dispatch_before_release,s)=(r,t) /\
((r=None /\evaluate(cleanup_release,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/
(r=Some result /\t=last /\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq dispatch_before_release cleanup_release,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(dispatch_before_release,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv & ->)|(exn & ->)].
+ exfalso;exact(falls_through_sound dispatch_before_release eq_refl _ _ _ Pref).
+ exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv & ->)|(exn & ->)].
+ exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+ exfalso;exact(cleanup_helpers_avoid_evm cleanup_release ltac:(unfold checked_cleanup_helpers;cbn[List.In];tauto) t last exn (proj1(mapped_preserved _ _ _ _ Pref M)) Dispatch). }
destruct Split as(t & r & Run & Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H & _)|(-> & _ & exn & ->)];[now left|right;now exists exn]. }

assert(Tail:pop_tail t last parent prev).
{ destruct Cases as[(-> & Release & _)|(_ & -> & _)].
- assert(Ev:active_child t parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None t Prefix);exact A. }
exact(release_pop_tail t last parent prev _ (mapped_preserved _ _ _ _ Prefix M) Fr Ev Release).
- exact(catch_tail last last parent prev Fr Low Gap (pop_catch_frame last last parent prev eq_refl)). }
destruct(classical_dec(kind=n2w 2))as[->|NC].
- destruct(creation_arm_at QcX.finish_body en s t child empty r At K Child Empty Run Flow)
as(p & v & C & CasesP & Site & Arm & Frame).
exists p,(set_var(strlit "empty")(ValWord empty)s),v,r.
refine(conj eq_refl(conj C(conj(or_introl(conj eq_refl CasesP))(conj Site(conj Arm(conj Flow _)))))).
exact(pop_tail_join v t last parent prev (catch_tail v t parent prev Fr Low Gap (pop_catch_frame v t parent prev Frame)) Tail).
- specialize(Range NC).
pose proof(reached_child _ _ _ _ _ _ At (seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal (Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
unfold dispatch_before_release in Run;apply(if_zero_enter _ _ _ _ _ _ G)in Run.
pose proof(false_branch_reached _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in * end.

assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
exists p,(p=failed_message_arm \/p=returned_message_arm) /\reached QcX.finish_body en p s /\evaluate(p,s)=(o,u)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn & ->)];discriminate Pick];
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm.
- exists failed_message_arm;split;[now left|];split;assumption.
- exists returned_message_arm;split;[now right|];split;assumption. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
+ injection Run as <- <-.
destruct Cases as[(E & _)|(_ & Eq & _)];[discriminate E|subst last].
destruct(Transfer u (Some q) Pick Flow)as(p & Which & Site & Arm).

exists p,s,u,(Some q);refine(conj eq_refl(conj Child(conj(or_intror(conj NC(conj eq_refl Which)))(conj Site(conj Arm(conj Flow _)))))).
exact(Tail).
+ destruct(Transfer u None Pick (or_introl eq_refl))as(p & Which & Site & Arm).
destruct Flow as[->|(exn & ->)].
2:{ exfalso;exact(cleanup_helpers_avoid_evm cleanup_copy ltac:(unfold checked_cleanup_helpers;cbn[List.In];tauto) u t exn (eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M)) Run). }
exists p,s,u,None;refine(conj eq_refl(conj Child(conj(or_intror(conj NC(conj eq_refl Which)))(conj Site(conj Arm(conj (or_introl eq_refl) _)))))).
exact(pop_tail_join u t last parent prev (copy_pop_tail u t parent prev (mapped_preserved _ _ _ _ Pick M) Gap (Range p u Which Arm) Run Fr) Tail).
Qed.
End QbEE.

Module Qbom.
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
Import QmL Qgu QY Qah QU Qcm QZ Qaq Qdl QaK Ql5 QaG QQ QIO QsO QnI Qac QbE QVm QN QLM QbD QgD QDP Qae.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example arms_keep_ev:keeps_key(strlit "ev")leaves_active failed_message_arm=true /\keeps_key(strlit "ev")leaves_active returned_message_arm=true.
Proof. vm_compute;split;reflexivity. Qed.

Definition output_packet {F}(en:state 64 F) parent prev rec:=
buffer_below_rec en parent prev /\
(load_table(memory en)rec 80=n2w 0 \/
w2n(load_table(memory en)rec 72)+w2n(load_table(memory en)rec 80)<=w2n(load_table(memory en)parent 32)).

Lemma output_at_entry {F}(start x en:state 64 F) child rec parent prev rest:
banked_buffer_head start x ->current_chain x child rec ((parent,prev)::rest) ->
holds(suspended_output parent rec)(memory x) ->scratchStart<=w2n rec ->
frame_record parent ->epilogue_protected x en ->output_packet en parent prev rec.
Proof.
intros(c & r & fs & root & stack & Ex & Nested & Chain & _ & _ & _ & upper & Ptr & Buffers)
(A & B & Ch) (_ & _ & Window) Low Fr (High & _).
pose proof(proj1 Ex)as(E & R & _).
unfold active_child in E;rewrite A in E;injection E as <-.
rewrite B in R;injection R as <-.
pose proof(chain_determined _ _ _ _ Chain _ Ch)as Eq;injection Eq as ->.
destruct(parked_buffers_pop _ _ _ _ _ _ _ Buffers)as(Lo & Size & Fit & Top & _).
destruct Ex as((_ & _ & _ & base & sp & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & _ & P & _ & Le & End) & _).
rewrite P in Ptr;injection Ptr as <-.
inversion Nested as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
destruct Fr as(Floor & Roof & _).
change scratchEnd with 2965299200 in Roof.
destruct Fc as(_ & ChildEnd & _);change scratchEnd with 2965299200 in ChildEnd.
change(w2n heap_limit)with scratchStart in High.
assert(Keep:forall p i,(p=parent \/p=rec) ->i<=80 ->
load_table(memory en)p i=load_table(memory x)p i).
{ intros p i H I;unfold load_table;rewrite High;[reflexivity|].
destruct H as[->| ->];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold output_packet,buffer_below_rec;rewrite !Keep by (auto || lia);split;[lia|exact Window].
Qed.

Lemma output_after_arm {F}(en s v:state 64 F) parent prev rec p:
mapped s ->frame_record parent ->active_child s parent ->
output_packet en parent prev rec ->state_frame s=state_frame(switch_parent en parent prev) ->
has_word s(strlit "out_start")(load_table(memory en)rec 72) ->
has_word s(strlit "out_size")(load_table(memory en)rec 80) ->
(p=failed_message_arm \/p=returned_message_arm) ->evaluate(p,s)=(None,v) ->
(forall i,buffer_offset i ->gas_cell v parent i=gas_cell s parent i) ->
selected_output_range v scratchStart(w2n prev).
Proof.
intros M Fr Act (Below & Window) Eq Off Size Which Arm Bv.
assert(Mem:memory s=memory en)by exact(f_equal (@memory _ _) Eq).
assert(Fields:forall i,buffer_offset i ->gas_cell v parent i=gas_cell en parent i)
by(intros i I;rewrite(Bv i I);unfold gas_cell;now rewrite Mem).
pose proof(mapped_preserved _ _ _ _ Arm M)as Mv.
assert(Ev:active_child v parent).
{ unfold active_child in *;rewrite<-Act.
destruct Which as[->| ->];[exact(run_keeps_key _ _ (proj1 active_writer_table)(failed_message_arm,s)(proj1 M)(proj1 arms_keep_ev)None v Arm)
|exact(run_keeps_key _ _ (proj1 active_writer_table)(returned_message_arm,s)(proj1 M)(proj2 arms_keep_ev)None v Arm)]. }
assert(Words:forall key,(key=strlit "out_start" \/key=strlit "out_size") ->FLOOKUP(locals v)key=FLOOKUP(locals s)key).
{ intros key Keys;refine(frame_slot_sound key p _ s v None Arm Logic.I);destruct Keys as[->| ->],Which as[->| ->];vm_compute;reflexivity. }
apply(arm_exit_copy_range v parent prev (load_table(memory en)rec 80) (load_table(memory en)rec 72) Mv Fr Ev(buffer_below_transfer en v parent prev Fields Below)).
+ unfold has_word;rewrite Words by auto;exact Size.
+ unfold has_word;rewrite Words by auto;exact Off.

+ destruct Window as[Z|Fit];[now left|right;right].
unfold load_table;unfold gas_cell in Fields;rewrite Fields by(unfold buffer_offset;auto);exact Fit.
Qed.
End Qbom.

Module QblH.
Import Qa7.
Import QaeM Qaal Qi0 Qam QlA Qdp.
Import QaOx QyB QjD.
Import Qbad Qc5 QIO.
Import QaOw.
Import Qtr QaNu Qih.
Import QbtK.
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
Import QGL QY QU QNj QcX Ql8 Qc6 Qaq Qdl QaK QQ QsO QnI Qab QJ Qac Qbok QbEE QaSS Qbom QaaT Qaf9 Qa8B QN QLM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition pop_account_sites {F}(en z:state 64 F) child rec parent prev rest bs tx msg fence first:=
forall result message empty,
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(QcX.finish_body,en)=(Some result,z) ->
current_chain en child rec ((parent,prev)::rest) ->
FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
frame_link en rec parent prev (n2w 2) message ->
forall sn mid,lreach QcX.finish_body en creation_finish_prefix sn ->state_frame sn=state_frame en ->
has_word sn(strlit "kind")(n2w 2) ->has_word sn(strlit "child")child ->has_word sn(strlit "msg")message ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->gas_cell mid rec 8=panSem.Word prev ->
gas_cell mid msg 32=gas_cell en msg 32 /\
(deposit_high en mid child /\
preserves_regions en mid bs tx msg fence first /\
(forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,relocated_segment en p b len ->
forall a,contained_word b len a ->memory mid a=memory en a)) /\
(gas_cell mid child 160<>panSem.Word(n2w 0) ->child_message_links mid child msg) /\
(gas_cell mid child 160=panSem.Word(n2w 0) ->caller_table_links mid).

Lemma pop_account_path (en z:S) child rec parent prev rest bs tx msg fence first result empty:
mapped en ->current_chain en child rec ((parent,prev)::rest) ->
FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
frame_record parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(QcX.finish_body,en)=(Some result,z) ->
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev) ->
frame_record child ->w2n child+280<=w2n parent ->parent_output_state en parent ->message_support en child parent ->
parent_push_fits en parent ->return_log en parent prev ->full_packet en parent prev ->
pop_resources en parent prev rest bs tx msg fence first ->pop_roots en bs tx msg fence first ->
child_message_links en child msg ->
(forall u:S,state_frame u=state_frame(switch_parent en parent prev) ->pop_handles u bs tx msg fence first) ->
(forall p r,List.In(p,r)((parent,prev)::rest) ->
frame_record p /\w2n child+280<=w2n r /\full_packet en p r) ->
(forall mid: S,preserves_regions en mid bs tx msg fence first ->caller_table_links mid ->
forall u:S,state_frame u=state_frame(switch_parent mid parent prev) ->pop_handles u bs tx msg fence first) ->
(forall sn mid,lreach QcX.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->evaluate(creation_finish_prefix,sn)=(None,mid) ->rollback_ready mid child) ->
output_packet en parent prev rec ->
pop_account_sites en z child rec parent prev rest bs tx msg fence first ->
exists v,(gas_cell v msg 32=gas_cell en msg 32 /\pop_paths en v child parent prev rest bs tx msg fence first) /\pop_tail v z parent prev.
Proof.
intros M Chain Empty Fr Low Gap Flow Run Prev Fc Above ParentOut Support Fit Log Full Resources Roots Child0 Handles0 Pack Lookup Restore Output Sites.
pose proof Chain as(A & R & Sp).
assert(Link:exists kind message,frame_link en rec parent prev kind message).
{ inversion Sp as[|? ? a b k m fs Kind Saved Rest];subst.
destruct(spill_head _ _ _ _ Rest)as(tail & Eq);injection Eq as <- <- <-;exists k,m;exact Saved. }
destruct Link as(kind & message & Link).
destruct(pop_switch en z child rec parent prev kind message result empty M A R Empty Link Flow Run Prev)
as(s & last & At & Ev & Cur & Ch & K & Msg & E & Switch & Call & End).
assert(Window:kind<>n2w 2 ->forall p v,(p=failed_message_arm \/p=returned_message_arm) ->
evaluate(p,s)=(None,v) ->selected_output_range v scratchStart(w2n prev)).
{ intros NC p v Which Done.
destruct Switch as[(_ & Eq & Off & Size)|(Bad & _)];[|contradiction].
exact(output_after_arm en s v parent prev rec p (path_mapped _ _ _ _ M At) Fr Ev Output Eq Off Size
Which Done (message_output_fields en s v child parent prev p empty M (path_mapped _ _ _ _ M At) At Fc Fr ltac:(lia) Low Gap Ev Cur Ch E Eq ParentOut Support Which Done)). }
destruct(pop_dispatch_arm en s last result parent prev kind child empty (path_mapped _ _ _ _ M At)
Ev K Ch E At Fr Low Gap Flow Call Window)as(p & x & v & o & Eq & C & CaseP & Path & Body & Out & Tail).
assert(Which:p=failed_message_arm \/p=returned_message_arm \/p=successful_create_result)by tauto.
exists v;split.
{ exact(selected_arm_paths en s x v child rec parent prev rest bs tx msg fence first kind message empty p o
(path_mapped _ _ _ _ M Path) Fc Fr Above Low Gap Ev Cur E Switch Eq C ParentOut Support Which Body Out Fit Log Full Resources Roots Child0 Handles0
ltac:(intro Two;subst kind;
destruct Switch as[(Ne & _)|(_ & sn & mid & Path0 & F & K0 & Ch0 & Msg0 & Pre & Saved & Sw)];
[exact(False_rect _ (Ne eq_refl))|];
destruct(Sites result message empty Flow Run Chain Empty Link sn mid Path0 F K0 Ch0 Msg0 Pre Saved)
as(Target & (High & Pass & Park) & Fail & Success);
destruct(deposit_prefix_growth en sn mid M F Pre)as(Dom & Grow);
pose proof(conj High (deposit_packet_frame en mid child parent prev rest bs tx msg fence first Pack High Dom Grow Pass Park))as Effect;
exists mid;split;[exact(eq_trans Eq Sw)|split;[exact Target|split;[exact Effect|]]];
assert(E160:gas_cell s child 160=gas_cell mid child 160)by(unfold gas_cell;now rewrite(f_equal memory Sw:memory s=memory mid));
destruct CaseP as[(_ & [(NZ & Bad)|(Zero & Good)])|(Ne & _)];
[left;split;[exact Bad|split;[exact(Restore sn mid Path0 F Pre)|apply Fail;now rewrite <-E160]]
|right;split;[now right|apply (Lookup mid Pass);[apply Success;now rewrite <-E160|exact(eq_trans Eq Sw)]]
|exact(False_rect _ (Ne eq_refl))])). }
exact(pop_tail_join v last z parent prev Tail
(catch_tail last z parent prev Fr Low Gap (pop_catch_frame last z parent prev (eq_sym End)))).
Qed.
End QblH.

Module QaMQ.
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
Import QaAP QZ8 Q0r Qc5 QY QZ Qaq Qwm Qqy QaQ QN Qam Qad Qdp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma recovery_held (s t:T) child bs tx msg fence first owns:
frame_record child ->recovery_change s t child ->
runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len,owns b len ->forall a,contained_word b len a ->memory t a=memory s a) /\
(caller_table_links s ->caller_table_links t) /\
(child_message_links s child msg ->child_message_links t child msg).
Proof.
intros Fc Change R.
pose proof Change as(G & D & B & Outside).
pose proof(recovery_low _ _ _ Fc Change)as W.
pose proof R as(h & _ & _ & _ & H & Al & Max & _ & _ & _ & Msg & Top & _ & _ & _ & _ & _ & _ & _ & Fit).
split;[exact(runtime_tables_heap_frame s t bs tx msg fence first owns R D B ltac:(intros;now rewrite G) W)|].
change(w2n h<=scratchStart)in Max.
split.
- intros b len O a (_ & End);destruct(Fit _ _ O)as(_ & _ & Bound);apply W;lia.
- split.
+ refine(payment_runtime_frame s t bs tx msg fence first owns h h R _).
constructor;[exact H|unfold heap_ptr_at;now rewrite G|exact Al|split;[lia|exact Max]|
now rewrite G|now rewrite G|exact D|exact B|intros;apply W;lia].
+ assert(Safe:recovery_safe s t child)by(split;[intros a _ Out;exact(Outside a Out)|intros;now rewrite G]).
refine(recovery_links s t child child Safe Fc (or_introl eq_refl) msg _).
intros i I;unfold gas_cell;apply W;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
Qed.
End QaMQ.

Module QbbX.
Import Qa2Y Qc5.
Import Qaj QY QaE4 QaK.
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
Import Qit QaeW Qamg Qc1 QmL Qas QgU QU Qd5 QKR QaRz Qr7 Qaq Qdl QiL QQ Qul Qac Q5B QtK QafP QaaT Qi0 QkA QN Qad Qdp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma pop_restore_started (e last:T):
witer journal_guard journal_body e last ->
last=e \/exists snap count,has_word e(strlit "snap")snap /\
FLOOKUP(globals e)journal_key=Some(ValWord count) /\w2n snap<w2n count.
Proof.
induction 1 as[|w v r u Path IH Guard Nonzero Tick Body Flow];[now left|].
right;destruct IH as[->|Done];[exact(journal_guard_live e v Guard Nonzero)|exact Done].
Qed.

Theorem pop_epilogue_call (start x mid ep en:T) child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor:
mapped x ->current_chain x child rec ((parent,prev)::rest) ->
packet_full_head start x ->packet_owner x bs tx msg fence first ->
frame_record parent ->scratchStart<=w2n prev ->
(forall p r,List.In(p,r)rest ->frame_record p) ->
caller_table_links x ->creation_journal_bounds bs tx log bo arr floor ->
state_frame mid=state_frame x ->
evaluate(QgU.epilogue_call,mid)=(None,ep) ->
state_frame en=state_frame ep ->
(forall snap count,gas_cell x child 160<>panSem.Word(n2w 0) ->
gas_cell x rec 24=panSem.Word snap ->
FLOOKUP(globals x)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,rollback_live x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first) /\
(forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,relocated_segment x p b len ->
journal_separated x tx log b len)) ->
gas_cell en msg 32=gas_cell x msg 32 /\caller_table_links en /\
preserves_reservations x en bs tx msg fence first /\
(frame_record child ->child_message_links x child msg ->child_message_links en child msg) /\
epilogue_protected x en /\
pop_transfer x en parent prev rest bs tx msg fence first.
Proof.
intros M C Full Own Fr Low Older Links Bounds Mid Call End Seed.
assert(Frame:state_frame en=state_frame x ->gas_cell en msg 32=gas_cell x msg 32 /\caller_table_links en /\
preserves_reservations x en bs tx msg fence first /\
(frame_record child ->child_message_links x child msg ->child_message_links en child msg) /\
epilogue_protected x en /\
pop_transfer x en parent prev rest bs tx msg fence first).
{ intro Eq;split;[unfold gas_cell;now rewrite(f_equal memory Eq:memory en=memory x)|].
split;[exact(caller_table_links_frame x en Eq Links)|].
split;[exact(preserve_reservations_frame x en _ _ _ _ _ Eq)|].
split;[intros _;exact(child_message_links_frame x en child msg (f_equal memory Eq))|].
split;[exact(epilogue_frame x en Eq)|].
destruct(proj2 Full _ _ _ C)as((_ & _ & (_ & Packets & _) & _) & _).
refine(pop_epilogue_transfer x en parent prev rest bs tx msg fence first Fr Low
(Packets parent prev (or_introl eq_refl)) (fun p r I=>Packets p r (or_intror I)) Older
(epilogue_frame x en Eq)(preserve_reservations_frame x en _ _ _ _ _ Eq) _).
intros p r Old b len Part q Cell;now rewrite(f_equal memory Eq:memory en=memory x). }
assert(Mm:mapped mid)by(change(mapped(state_frame mid));now rewrite Mid).
destruct(classical_dec(gas_cell x child 160=panSem.Word(n2w 0)))as[Success|FailFlag].
{ assert(Act:active_child mid child)by(unfold active_child;rewrite(f_equal globals Mid:globals mid=globals x);exact(proj1 C)).
assert(Flag:gas_cell mid child 160=panSem.Word(n2w 0))by(unfold gas_cell;rewrite(f_equal memory Mid:memory mid=memory x);exact Success).
apply Frame;rewrite End,(payment_clean_epilogue mid ep child (proj1 Mm) Act Flag Call);exact Mid. }
destruct(epilogue_exit mid ep (proj1 Mm) Call)as[Eq|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
- apply Frame;now rewrite End,Eq,Mid.
- assert(Xe:state_frame e=state_frame x)by(now rewrite Fe,Mid).
assert(Ye:state_frame en=state_frame last)by(now rewrite End,Fl).
destruct(pop_restore_started e last W)as[Eq|(snap & count & S & N & Lt)].
+ apply Frame;now rewrite Ye,Eq,Xe.
+ unfold has_word in Snap,S;rewrite Snap in S;injection S as <-.
change(eval mid restore_arg=Some(ValWord sw))in Arg.
rewrite(f_equal globals Xe:globals e=globals x)in N.
assert(Cur:FLOOKUP(globals mid)(strlit "cur_cont")=Some(ValWord rec))
by(rewrite(f_equal globals Mid:globals mid=globals x);exact(proj1(proj2 C))).
pose proof(read_cell_word _ _ _ _ (gas_address_eval mid _ rec 24 Cur) Arg)as Slot.
rewrite(f_equal memory Mid:memory mid=memory x)in Slot.
destruct(Seed sw count FailFlag Slot N Lt)as((address & Live) & Sep).
assert(Me:mapped e)by(change(mapped(state_frame e));now rewrite Xe).
destruct(payment_restore_iterations e last bs pl rows n bo arr tx log buf address msg fence first floor
Me (caller_table_links_frame x e Xe Links) Bounds
(rollback_live_frame x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live) W)
as(_ & LastLinks & High & Move & Groups).
split.
{ rewrite <-(f_equal(fun a=>gas_cell a msg 32) Xe:gas_cell e msg 32=gas_cell x msg 32).
rewrite(f_equal(fun a=>gas_cell a msg 32) Ye:gas_cell en msg 32=gas_cell last msg 32).
exact(journal_message_words e last bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first
(rollback_live_frame x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live) Groups 32 ltac:(lia)). }
split;[exact(caller_table_links_frame last en Ye LastLinks)|].
split;[exact(preserve_reservations_trans x e en _ _ _ _ _ (preserve_reservations_frame x e _ _ _ _ _ Xe)
(preserve_reservations_trans e last en _ _ _ _ _ Move (preserve_reservations_frame last en _ _ _ _ _ Ye)))|].
split.
{ intros Fc L;apply(child_message_links_frame last en child msg (f_equal memory Ye)).
exact(journal_message_links e last bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first child
(rollback_live_frame x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live) High Groups Fc
(child_message_links_frame x e child msg (f_equal memory Xe) L)). }
split;[exact(epilogue_trans x e en (epilogue_frame x e Xe)(epilogue_trans e last en High (epilogue_frame last en Ye)))|].
refine(pop_journal_transfer start x en child rec parent prev rest bs tx msg fence first log C Full Own Fr Low Older
(epilogue_trans x e en (epilogue_frame x e Xe)(epilogue_trans e last en High (epilogue_frame last en Ye)))
(preserve_reservations_trans x e en _ _ _ _ _ (preserve_reservations_frame x e _ _ _ _ _ Xe)
(preserve_reservations_trans e last en _ _ _ _ _ Move (preserve_reservations_frame last en _ _ _ _ _ Ye))) _ _).
* apply(pass_end x last en log Ye).
intros b len extra Lo Size Fit Gr.
assert(Bound:forall h,heap_ptr_at e h ->w2n b+len<=w2n h).
{ intros h P;apply Fit;unfold heap_ptr_at in P;now rewrite(f_equal globals Xe:globals e=globals x)in P. }
destruct(Groups b len extra Lo Size Bound (QaeW.group_frame x e _ _ _ _ Xe Gr))as(G & Keep).
split;[exact G|intros q Q;rewrite(Keep q Q);now rewrite(f_equal memory Xe:memory e=memory x)].
* intros p r Old b len Part.
destruct Live as(rn & prior & L & R).
destruct Own as(owns & Rt & Seg).
exact(tracked_from_live x bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first prior owns b len
(fun _=>False) (ex_intro _ rn (ex_intro _ L R)) Rt
(Seg child rec _ C p r (or_intror Old) b len (or_introl Part)) (Sep p r Old b len Part)
(fun _ Bad=>False_rect _ Bad) (fun _ _ _ _ Bad=>False_rect _ Bad)).
Qed.
End QbbX.

Module QcpX.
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
Import Qit QaDT QaeW Qamg Qc1 QmL Qa0J Qas Qc5 QY QU Qd5 QjD Qr7 Qre Qaq QiL QQ Qac Q5B QbbX Qa2Y Qhf Qi0 QkA QN Qad Qdp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import QaQ Qam.
Lemma replay_parked_words (origin x e last y:T) bs pl rows n bo arr tx log buf address msg fence first (frames:list(word 64*word 64)):
state_frame e=state_frame x ->state_frame y=state_frame last ->
rollback_live x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first ->
(exists owns,runtime_tables_owning x bs tx msg fence first owns /\
forall p r,List.In(p,r)frames ->forall b len,relocated_segment origin p b len ->owns b len) ->
group_pass e last log ->
(forall p r,List.In(p,r)frames ->forall b len,relocated_segment origin p b len ->journal_separated x tx log b len) ->
forall p r,List.In(p,r)frames ->forall b len,relocated_segment origin p b len ->
forall q,contained_word b len q ->memory y q=memory x q.
Proof.
intros Xe Ye Live (owns & R & Seg) Groups Sep p r I b len Part.
pose proof(Seg p r I b len Part)as O.
destruct(rollback_live_some_p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live)as(prior & L).
pose proof(tracked_from_live x bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first prior owns b len
(fun _=>False) L R O (Sep p r I b len Part)
(fun _ Bad=>False_rect _ Bad) (fun _ _ _ _ Bad=>False_rect _ Bad))as G.
destruct R as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(Fit b len O)as(Base & Size & Roof).
assert(Bound:forall hp,heap_ptr_at e hp ->w2n b+len<=w2n hp).
{ intros hp H;unfold heap_ptr_at in H;rewrite(f_equal globals Xe:globals e=globals x),Ptr in H;injection H as <-;exact Roof. }
intros q Cell.
rewrite(f_equal memory Ye:memory y=memory last).
rewrite(proj2(Groups b len _ Base Size Bound (QaeW.group_frame x e _ _ _ _ Xe G)) q Cell).
now rewrite(f_equal memory Xe:memory e=memory x).
Qed.

Lemma deposit_replay (origin x y:T) child bs pl rows n bo arr tx log buf msg fence first floor (frames:list(word 64*word 64)):
mapped x ->frame_record child ->caller_table_links x ->
creation_journal_bounds bs tx log bo arr floor ->
child_message_links x child msg -> (exists owns,runtime_tables_owning x bs tx msg fence first owns /\
forall p r,List.In(p,r)frames ->forall b len,relocated_segment origin p b len ->owns b len) ->
(exists e last,state_frame e=state_frame x /\witer journal_guard journal_body e last /\state_frame y=state_frame last) ->
(forall e last snap count,state_frame e=state_frame x ->witer journal_guard journal_body e last ->
state_frame y=state_frame last ->has_word e(strlit "snap")snap ->
FLOOKUP(globals x)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,rollback_live x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first) /\
forall p r,List.In(p,r)frames ->forall b len,relocated_segment origin p b len ->journal_separated x tx log b len) ->
gas_cell y msg 32=gas_cell x msg 32 /\epilogue_protected x y /\preserves_reservations x y bs tx msg fence first /\
child_message_links y child msg /\(forall p r,List.In(p,r)frames ->forall b len,relocated_segment origin p b len ->forall q,contained_word b len q ->memory y q=memory x q).
Proof.
intros M Fc Links Bounds Ch Res (e & last & Xe & W & Ye) Seed.
destruct(pop_restore_started e last W)as[Same|(snap & count & S & N & Lt)].
- assert(F:state_frame y=state_frame x)by(now rewrite Ye,Same,Xe).
split;[unfold gas_cell;now rewrite(f_equal memory F:memory y=memory x)|].
refine(conj(epilogue_frame x y F)(conj(preserve_reservations_frame x y _ _ _ _ _ F)
(conj(child_message_links_frame x y child msg (f_equal memory F)Ch)_))).
intros p r Old b len Part q Cell;now rewrite(f_equal memory F:memory y=memory x).
- rewrite(f_equal globals Xe:globals e=globals x)in N.
destruct(Seed e last snap count Xe W Ye S N Lt)as((address & Live) & Sep).
assert(Me:mapped e)by(change(mapped(state_frame e));now rewrite Xe).
pose proof(rollback_live_frame x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)as Le.
destruct(payment_restore_iterations e last bs pl rows n bo arr tx log buf address msg fence first floor
Me (caller_table_links_frame x e Xe Links) Bounds Le W)as(_ & _ & High & Move & Groups).
split.
{ rewrite <-(f_equal(fun a=>gas_cell a msg 32) Xe:gas_cell e msg 32=gas_cell x msg 32).
rewrite(f_equal(fun a=>gas_cell a msg 32) Ye:gas_cell y msg 32=gas_cell last msg 32).
exact(journal_message_words e last bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first Le Groups 32 ltac:(lia)). }
split;[exact(epilogue_trans x e y (epilogue_frame x e Xe)(epilogue_trans e last y High (epilogue_frame last y Ye)))|].
split;[exact(preserve_reservations_trans x e y _ _ _ _ _ (preserve_reservations_frame x e _ _ _ _ _ Xe)
(preserve_reservations_trans e last y _ _ _ _ _ Move (preserve_reservations_frame last y _ _ _ _ _ Ye)))|].
split.
+ apply(child_message_links_frame last y child msg (f_equal memory Ye)).
exact(journal_message_links e last bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first child
Le High Groups Fc (child_message_links_frame x e child msg (f_equal memory Xe) Ch)).
+ exact(replay_parked_words origin x e last y bs pl rows n bo arr tx log buf address msg fence first frames Xe Ye Live Res Groups Sep).
Qed.

Lemma failed_deposit_replay (x sn y:T) child bs pl rows n bo arr tx log buf msg fence first floor (frames:list(word 64*word 64)):
mapped x ->frame_record child ->caller_table_links x ->
creation_journal_bounds bs tx log bo arr floor ->
child_message_links x child msg ->reserved_chain x bs tx msg fence first frames ->
state_frame sn=state_frame x ->has_word sn(strlit "kind")(n2w 2) ->has_word sn(strlit "child")child ->
gas_cell x child 160<>panSem.Word(n2w 0) ->evaluate(creation_finish_prefix,sn)=(None,y) ->
(forall e last snap count,state_frame e=state_frame x ->witer journal_guard journal_body e last ->
state_frame y=state_frame last ->has_word e(strlit "snap")snap ->
FLOOKUP(globals x)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,rollback_live x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first) /\
forall p r,List.In(p,r)frames ->forall b len,relocated_segment x p b len ->journal_separated x tx log b len) ->
gas_cell y msg 32=gas_cell x msg 32 /\epilogue_protected x y /\preserves_reservations x y bs tx msg fence first /\
child_message_links y child msg /\(forall p r,List.In(p,r)frames ->parked_words x y p).
Proof.
intros M Fc Links Bounds Ch Res Eq K C NZ Run Seed.
assert(Ms:mapped sn)by(change(mapped(state_frame sn));now rewrite Eq).
assert(Err:gas_cell sn child 160<>panSem.Word(n2w 0))by(unfold gas_cell;now rewrite(f_equal memory Eq:memory sn=memory x)).
destruct(failed_replay_path sn y child Ms K C Err Run)as(e & last & Fe & W & Ye).
pose proof(eq_trans Fe Eq)as Xe.
destruct Res as(owns & R & Seg).
exact(deposit_replay x x y child bs pl rows n bo arr tx log buf msg fence first floor frames
M Fc Links Bounds Ch
(ex_intro _ owns (conj R (fun p r I b len Part=>proj1(Seg p r I b len Part))))
(ex_intro _ e (ex_intro _ last (conj Xe(conj W Ye)))) Seed).
Qed.
End QcpX.

Module QcZQ.
Import Qae.
Import QZ QaAP.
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
Import QaAP QV1 Qamg QZ8 Q0r Qc1 Qa0J Qas Qc5 QY QT QU QJj Qd5 Q1K QxC QN5 Qr7 Qaq QaK Ql5 QiL QQ Qac QaeM QaMQ QcpX Qhf Qi0 QkA QN Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Theorem caught_deposit_regions (s en z h last t:T) child err empty bs pl rows n bo arr tx log buf msg fence first floor frames:
mapped s ->frame_record child ->active_child s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
caller_table_links s ->creation_journal_bounds bs tx log bo arr floor ->
child_message_links s child msg ->reserved_chain s bs tx msg fence first frames ->
state_frame en=state_frame s ->
evaluate(function_body guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
state_frame h=state_frame z ->has_word h(strlit "err")err ->
evaluate(create_exception_handler,h)=(None,last) ->state_frame t=state_frame last ->
(forall u,evaluate(failed_create_restore,h)=(None,u) ->evaluate(recovery_suffix,u)=(None,last) ->
forall e w snap count,state_frame e=state_frame h ->witer journal_guard journal_body e w ->
state_frame u=state_frame w ->has_word e(strlit "snap")snap ->
FLOOKUP(globals h)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,rollback_live h bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first) /\
forall p r,List.In(p,r)frames ->forall b len,relocated_segment s p b len ->journal_separated h tx log b len) ->
gas_cell t msg 32=gas_cell s msg 32 /\deposit_high s t child /\preserves_reservations s t bs tx msg fence first /\
(forall p r,List.In(p,r)frames ->parked_words s t p) /\
gas_cell t child 160<>panSem.Word(n2w 0) /\child_message_links t child msg.
Proof.
intros M Fr Act Empty Links Bounds Ch (owns & R & Seg) Pre Run Caught Err Handler End Seed.
destruct(caught_before_restore s en z h child err M Act Pre Run Caught)as(NZ & Fee).
destruct(recovery_held s h child bs tx msg fence first owns Fr Fee R)as(Rh & First & Lh & Chh).
assert(Mh:mapped h).
{ change(mapped(state_frame h));rewrite Caught;apply(mapped_preserved _ _ _ _ Run).
change(mapped(state_frame en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(sequence_normal_parts _ _ _ _ Handler)as(u & Restore & Tail).

destruct(deposit_replay s h u child bs pl rows n bo arr tx log buf msg fence first floor frames
Mh Fr (Lh Links) Bounds (Chh Ch)
(ex_intro _ owns (conj Rh (fun p r I b len Part=>proj1(Seg p r I b len Part))))
(handler_replay_path h u Mh Restore)(Seed u Restore Tail))as(Target & High & Move & Child & Park).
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

destruct(recovery_held u t child bs tx msg fence first owns Fr Change (Move owns Rh))as(_ & Final & _ & Ct).
split.
{ pose proof R as(hp & _ & _ & _ & _ & _ & Lim & _ & _ & _ & Room & Top & _).
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart)by
(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);change(w2n heap_limit)with scratchStart in Lim;lia).
unfold gas_cell in Target|-*;now rewrite(recovery_low _ _ _ Fr Change _ Below),Target,(recovery_low _ _ _ Fr Fee _ Below). }
split.
- destruct(recovery_sandwich s h u t child Fee High Change)as(H & K0).
split;[intros a A;apply H;[pose proof(proj1 Fr);lia|apply recovery_away;auto]|].
intros k I;apply K0;cbn in I|-*;tauto.
- split.
+ intros O Q;exact(proj1(recovery_held u t child bs tx msg fence first O Fr Change
(Move O(proj1(recovery_held s h child bs tx msg fence first O Fr Fee Q))))).
+ split.
* intros p r I b len Part q Cell;pose proof(proj1(Seg p r I b len Part))as O.
now rewrite(Final b len O q Cell),(Park p r I b len Part q Cell),(First b len O q Cell).
* split;[|exact(Ct Child)].
unfold gas_cell;rewrite(f_equal memory End:memory t=memory last);unfold gas_cell in Flag.
rewrite Flag;intro Eq;injection Eq as E;exact(NZ E).
Qed.
End QcZQ.

Module QaNF.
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
Import QaAP Qamg QY Qd5 Qr7 QZ Qaq Qjm Qqy QN Qar Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma recovery_seed (x y:T) child bs pl rows n bo arr tx log address builder msg fence first floor:
frame_record child ->recovery_change x y child ->creation_journal_bounds bs tx log bo arr floor ->
rollback_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->
rollback_live y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first /\
forall b len,journal_separated x tx log b len ->journal_separated y tx log b len.
Proof.
intros Fr C (Before & After & Bo & Arr & _) Live.
pose proof C as(G & D & B & _).
pose proof Live as(rn & _ & _ & N & Cap & _ & _ & (h & _ & _ & _ & H & Al & Max & _ & TL & MF & Fst & Limit & _) & _).
assert(Keep:forall a,w2n a+8<=w2n h ->memory y a=memory x a).
{ intros a A;apply(recovery_low _ _ _ Fr C);change(w2n h<=scratchStart)in Max;lia. }
split.
- refine(rollback_live_heap x y h h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first
Live _ ltac:(now rewrite G) ltac:(now rewrite G) ltac:(now rewrite G) Before ltac:(lia)).
constructor;[exact H|unfold heap_ptr_at;now rewrite G|exact Al|split;[lia|exact Max]|
now rewrite G|now rewrite G|exact D|exact B|exact Keep].
- intros b len Sep count i hp r J I Slot Hp Ready NotTx.
rewrite G,N in J;injection J as <-.
unfold heap_ptr_at in Hp;rewrite G,H in Hp;injection Hp as <-.
rewrite(journal_cell_keep x y log tx h i 0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Keep)in Slot.
refine(Sep rn i h r N I Slot H _ _).
+ pose proof Ready as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame y x h h _ _ _ (table_lanes r)_ Content(N.le_refl _)Width eq_refl (eq_sym D)(eq_sym B)).
intros c k a Seg(Lo & Hi);symmetry;apply Keep;pose proof(ready_segments_below y h r c k Ready Seg);lia.
+ intros(off & Io & S);apply NotTx;exists off;split;[exact Io|].
unfold gas_cell in S|-*;rewrite Keep;[exact S|].
rewrite frame_slot_offset by(pose proof(w2n_lt h);cbn in Io;lia);cbn in Io;lia.
Qed.
End QaNF.

Module QcZR.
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
Import QlA Qamg Qas Qc5 QY QU Qd5 QjD QcX Qr7 Qc6 Qaq Qdl QiL QQ QzB Qac QblH QaeM QcpX Qhf Qi0 QkA QN Qam Qa7 Qdp Qae.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition pop_creation_sites {F}(en z:state 64 F) child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first:=
forall result message empty,
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(QcX.finish_body,en)=(Some result,z) ->
current_chain en child rec ((parent,prev)::rest) ->
FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
frame_link en rec parent prev (n2w 2) message ->
forall sn mid,lreach QcX.finish_body en creation_finish_prefix sn ->state_frame sn=state_frame en ->
has_word sn(strlit "kind")(n2w 2) ->has_word sn(strlit "child")child ->has_word sn(strlit "msg")message ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->gas_cell mid rec 8=panSem.Word prev ->
(gas_cell en child 160=panSem.Word(n2w 0) ->
gas_cell mid msg 32=gas_cell en msg 32 /\
(deposit_high en mid child /\
preserves_regions en mid bs tx msg fence first /\
(forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,relocated_segment en p b len ->
forall a,contained_word b len a ->memory mid a=memory en a)) /\
(gas_cell mid child 160<>panSem.Word(n2w 0) ->child_message_links mid child msg) /\
(gas_cell mid child 160=panSem.Word(n2w 0) ->caller_table_links mid)) /\
(gas_cell en child 160<>panSem.Word(n2w 0) ->
(forall e last snap count,state_frame e=state_frame en ->witer journal_guard journal_body e last ->
state_frame mid=state_frame last ->has_word e(strlit "snap")snap ->
FLOOKUP(globals en)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,rollback_live en bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first) /\
forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,relocated_segment en p b len ->journal_separated en tx log b len)).

Lemma creation_sites_account (en z:S) child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor:
mapped en ->frame_record child ->caller_table_links en ->creation_journal_bounds bs tx log bo arr floor ->
child_message_links en child msg ->reserved_chain en bs tx msg fence first ((parent,prev)::rest) ->
pop_creation_sites en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first ->
pop_account_sites en z child rec parent prev rest bs tx msg fence first.
Proof.
intros M Fc Links Bounds Ch Res Sites result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved.
destruct(Sites result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved)as(Clean & Fail).
destruct(classical_dec(gas_cell en child 160=panSem.Word(n2w 0)))as[Z|NZ];[exact(Clean Z)|].
destruct(failed_deposit_replay en sn mid child bs pl rows n bo arr tx log buf msg fence first floor
((parent,prev)::rest) M Fc Links Bounds Ch Res Eq K C NZ Pre (Fail NZ))
as(Target & (High & Keys & _) & Move & Child & Park).
split;[exact Target|].
split.
- split.
+ split.
* intros a A;apply High;change(w2n heap_limit)with scratchStart;pose proof(proj1 Fc);lia.
* intros k I;apply Keys;cbn in I|-*;tauto.
+ split;[intros O R;exists O;split;[exact(Move O R)|intros;assumption]|exact Park].
- split;[intros _;exact Child|].
intro Z;exfalso;apply NZ;rewrite <-Z;unfold gas_cell;symmetry;apply High.
change(w2n heap_limit)with scratchStart;rewrite frame_offset by(first[exact Fc|lia]);pose proof(proj1 Fc);lia.
Qed.
End QcZR.

Module QblI.
Import Qra.
Import Q7g.
Import Q6X Qaz.
Import SourceSemantics Parameters.
Import QcEA QG Qap QaH.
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
Import QaAP Q7w QaaR QV1 Qamg Qas Qc5 QY QT QU QJj Qd5 QxC QjD QcX Qr7 Qc6 Qaq Qdl QiL QQ QJ Qac QblH QcZQ QaLE QaNF QcZR Qhf Qi0 QkA QN Qa7 Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition pop_publication_sites {F}(en z:state 64 F) child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first:=
forall result message empty,
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(QcX.finish_body,en)=(Some result,z) ->
current_chain en child rec ((parent,prev)::rest) ->
FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
frame_link en rec parent prev (n2w 2) message ->
forall sn mid,lreach QcX.finish_body en creation_finish_prefix sn ->state_frame sn=state_frame en ->
has_word sn(strlit "kind")(n2w 2) ->has_word sn(strlit "child")child ->has_word sn(strlit "msg")message ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->gas_cell mid rec 8=panSem.Word prev ->
(gas_cell en child 160=panSem.Word(n2w 0) ->

(forall d done err h last,
reached QcX.finish_body en (function_body guestFn_create_finish)d ->
has_word d(strlit "child")child ->has_word d(strlit "msg")message ->state_frame d=state_frame en ->
evaluate(function_body guestFn_create_finish,d)=(Some(Exception(strlit "EvmErr")(ValWord err)),done) ->
reached QcX.finish_body en create_exception_handler h ->
state_frame h=state_frame done ->has_word h(strlit "err")err ->
evaluate(create_exception_handler,h)=(None,last) ->state_frame mid=state_frame last ->
forall u,evaluate(failed_create_restore,h)=(None,u) ->evaluate(recovery_suffix,u)=(None,last) ->
forall e w snap count,state_frame e=state_frame h ->witer journal_guard journal_body e w ->
state_frame u=state_frame w ->has_word e(strlit "snap")snap ->
FLOOKUP(globals en)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,rollback_live en bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first) /\
forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,relocated_segment en p b len ->journal_separated en tx log b len)) /\
(gas_cell en child 160<>panSem.Word(n2w 0) ->
(forall e last snap count,state_frame e=state_frame en ->witer journal_guard journal_body e last ->
state_frame mid=state_frame last ->has_word e(strlit "snap")snap ->
FLOOKUP(globals en)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,rollback_live en bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first) /\
forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,relocated_segment en p b len ->journal_separated en tx log b len)).

Lemma publication_sites_account (start en z:S) child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor:
mapped start ->base_addr start=n2w sourceBase ->w2n sponge_frontier<=w2n bs ->
reached QG.entry_call start QcX.finish_body en ->
(exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n child) ->
runtime_message_tables en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
publication_getters start (clock z) ->publication_clears start ->w2n(block_key_address bs)+59<=w2n tx ->
creation_journal_names en log ->mapped en ->frame_record child ->caller_table_links en ->creation_journal_bounds bs tx log bo arr floor ->
child_message_links en child msg ->reserved_chain en bs tx msg fence first ((parent,prev)::rest) ->
payment_saved_key bs tx msg fence first en child rec ->
pop_publication_sites en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first ->
pop_account_sites en z child rec parent prev rest bs tx msg fence first.
Proof.
intros Ms Base Low HitEn Cursor Rt Get Clear Gap Names M Fc Links Bounds Ch Res Keys Sites.
refine(creation_sites_account en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
M Fc Links Bounds Ch Res _).
intros result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved.
destruct(Sites result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved)as(Clean & Fail).
split;[|exact Fail].
intro Zero;pose proof(Clean Zero)as Seed.
assert(Z:gas_cell sn child 160=panSem.Word(n2w 0))by(unfold gas_cell;now rewrite(f_equal memory Eq:memory sn=memory en)).
destruct(deposit_frames QcX.finish_body en sn mid child message (lreach_reached _ _ _ _ Path)
(proj1 M) K C Msg Z Pre)as(d & done & At & Kid & Name & Frame & Branch).
pose proof(eq_trans Frame Eq)as F.
destruct Branch as[(rv & Body & End)|(err & h & last & Body & Hit & Err & Caught & Handler & End)].
- assert(Ret:returned_deposit en en mid child message).
{ split;[exact Zero|exists d,done,rv;auto 8]. }
destruct(published_regions en mid child message bs tx msg fence first ((parent,prev)::rest)
M (proj1 Chain) Fc Res Links Ret (writers_publish start en mid z _ child message bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first _
Ms Base Low HitEn Run Get Clear Gap Names (ex_intro _ floor Bounds) Fc Cursor Rt Res (Keys (proj1(proj2(proj2 Link))) message (proj2(proj2(proj2 Link))))))as(Target & H & Pass & Park & Flag & L).
split;[exact Target|].
exact(conj(conj H(conj Pass Park))(conj(fun NZ=>False_rect _ (NZ Flag))(fun _=>L))).
- pose proof(Seed d done err h last At Kid Name F Body Hit Caught Err Handler End)as Dirty.
destruct(caught_before_restore en d done h child err M (proj1 Chain) F Body Caught)as(_ & Fee).
assert(Keep:forall u,evaluate(failed_create_restore,h)=(None,u) ->evaluate(recovery_suffix,u)=(None,last) ->
forall e w snap count,state_frame e=state_frame h ->witer journal_guard journal_body e w ->
state_frame u=state_frame w ->has_word e(strlit "snap")snap ->
FLOOKUP(globals h)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,rollback_live h bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first) /\
forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,relocated_segment en p b len ->journal_separated h tx log b len).
{ intros u Restore Tail e w snap count E W U S0 N Lt.
rewrite(proj1 Fee)in N.
destruct(Dirty u Restore Tail e w snap count E W U S0 N Lt)as((address & Live) & Sep).
destruct(recovery_seed en h child bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first floor
Fc Fee Bounds Live)as(L & Move).
split;[now exists address|intros p r I b len Part;exact(Move b len(Sep p r I b len Part))]. }
destruct(caught_deposit_regions en d done h last mid child err empty bs pl rows n bo arr tx log buf msg fence first floor
((parent,prev)::rest) M Fc (proj1 Chain) Empty Links Bounds Ch Res F Body Caught Err Handler End Keep)
as(Target & H & Pass & Park & NZ & Child).
split;[exact Target|].
split;[split;[exact H|split;[intros O R;exists O;split;[exact(Pass O R)|intros;assumption]|exact Park]]|].
exact(conj(fun _=>Child)(fun E=>False_rect _ (NZ E))).
Qed.
End QblI.

Module QaQd.
Import QaqD QbNK QAH Qgu.
Import Q7g.
Import Q6X.
Import QZc Qa7 QjD QyB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QnG Qgu QY QgU QhB QcX Qqb QeN Qfm Qbf QbF Qaq Qih Qdl QaK QaG Qeq Qa4 Qa0 Qb1 QbA QaR QdF Qul Qai Qct QJ Qac QFm QtK QaSS Q6W QaaT QIC Qaa QN QG QDP Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Definition timed_exit_support {F}(start x y:state 64 F):=
forall child rec parent prev,
active_child x child ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
memory x rec=panSem.Word parent ->gas_cell x rec 8=panSem.Word prev ->frame_record child ->
forall mid ep en r z,reached frame_iteration(dec_clock x)frame_finish_select mid ->state_frame mid=state_frame x ->
evaluate(frame_step_select,before_selection(dec_clock x))=(None,mid) ->evaluate(QgU.epilogue_call,mid)=(None,ep) ->
follows_route finish_edges frame_iteration(dec_clock x)finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep)QcX.finish_body en ->
reached frame_iteration(dec_clock x)QcX.finish_body en ->state_frame en=state_frame ep ->
evaluate(QcX.finish_body,en)=(r,z) ->finish_or_error r ->clock y<=clock z ->
active_child en child ->reached QG.entry_call start QcX.finish_body en /\message_support en child parent /\
forall sn post,lreach QcX.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->evaluate(creation_finish_prefix,sn)=(None,post) ->rollback_ready post child.


Lemma timed_support input ctxt s0 k cut head x y j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(cut+1) ->unpaired_releases_from QG.entry_call start(cut+1) ->
saved_pair_words QG.entry_call start(cut+1) ->clean_residuals start cut ->
reached QG.entry_call start driver head ->Qb1.driver_prefix head x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut+1<=clock y ->banked_buffer_head start x ->cleanup_step(dec_clock x)y j ->timed_exit_support start x y.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Bx Step.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(Saved & _ & Callbacks).
{ intros c r p pr Act Cur Slot Previous Fc mid ep en result z At Mid Sel Call Route Edge Visit End Body Flow Time Active.
assert(Loop:reached QG.entry_call start frame_loop x)by exact(reached_trans _ _ _ _ _ _ H(buffer_prefix_reached head x Pre)).
destruct(frame_loop_enter x On)as(w & G & Pos & Cl).
assert(Iter:reached QG.entry_call start frame_iteration(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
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
End QaQd.

Module Q1y.
Import QAH QaQd.
Import Q7g.
Import Q6X.
Import QZc Qa7 QjD QyB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QnG Qgu QY QgU QhB QcX Qqb QeN Qfm Qbf QbF Qaq Qih Qdl QaK QaG Qeq Qa4 Qa0 Qb1 QbA QaR QdF Qul Qai Qct QJ Qac QFm QtK QaSS Q6W QaaT QIC Qaa QN QG QDP Qay.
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
evaluate(frame_step_select,before_selection(dec_clock x))=(None,mid) ->evaluate(QgU.epilogue_call,mid)=(None,ep) ->
follows_route finish_edges frame_iteration(dec_clock x)finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep)QcX.finish_body en ->
reached frame_iteration(dec_clock x)QcX.finish_body en ->state_frame en=state_frame ep ->
evaluate(QcX.finish_body,en)=(r,z) ->finish_or_error r ->clock y<=clock z ->
active_child en child ->reached QG.entry_call start QcX.finish_body en /\message_support en child parent /\
forall sn post,lreach QcX.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->evaluate(creation_finish_prefix,sn)=(None,post) ->rollback_ready post child.

Definition cleanup_packet_rule (start head:state 64 HostMemory.HostMemory) lower bs tx msg fence first:=
forall x y j,Qb1.driver_prefix head x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<=clock y ->banked_buffer_head start x ->cleanup_step(dec_clock x)y j ->
packet_full_head start x ->receipt_packet_stack x msg ->packet_owner x bs tx msg fence first ->receipt_order x ->
(publication_getters start (clock y) ->publication_clears start ->receipt_saved_output x ->receipt_exit_support start x y ->cleanup_packet_sites start x y bs tx msg fence first) ->
gas_cell y msg 32=gas_cell x msg 32 /\packet_full_head start y /\receipt_packet_stack y msg /\packet_owner y bs tx msg fence first /\receipt_order y.

Lemma cleanup_packet_at input ctxt s0 k cut head bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(cut+1) ->unpaired_releases_from QG.entry_call start(cut+1) ->
saved_pair_words QG.entry_call start(cut+1) ->clean_residuals start cut ->
reached QG.entry_call start driver head ->
(forall x,Qb1.driver_prefix head x ->cut+1<=clock x ->guest_arenas x) ->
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
End Q1y.

Module QbEF.
Import Qa8B.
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
Import Qc1 Qb5n QXT QI1 Qaq Qih Qdl QKc QtK Qbok QaaT Qi0 QN Qam Qatw Qad.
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
End QbEF.

Module Q8w.
Import QYS QKR.
Import Qra Qjw QZ.
Import Q7g.
Import Q6X.
Import Qap.
Import QblI.
Import QaeM Qim.
Import Qbad Qmi Qaz Qaw.
Import QaOw QIC.
Import QkP QvY QafP Qtr QaNu Qa0K Qae QzB QbD QmL.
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
Import QGL QaDX Qamg Qa0I Qgu Qas QY QjH QuZ QgU Qd5 QhB Qh3 QcX Qqb Qr7 QeN Qi2 Qfm Qbf QbF Qaq Qih Qdl QaK Qa4 QiL Qa0 QbA QQ QcQ QdF Qab Qul Qct QJ Qac QtK QblH Qbok QbbX QaSS Qbom Q1y QbEF Qa8B Qi0 QN QbD Ql7 Qdp.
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
assert(Actual:exists result z,evaluate(QcX.finish_body,en)=(Some result,z) /\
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
End Q8w.

Module QaQe.
Import Qa12.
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
Import QIP QlA QcoO QcWl QapP QaBC Qc1 Qa9Y Qgu QY QhB QiZ QaT Qbf QcY Qih Qdl QaK QacT Qom QO8 QQ QcQ QiR Qpg Qul QFm QNx Qi0 QN Qam QbD Qks Qay.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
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
End QaQe.

Module Qai3.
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
Import Qaut QaTQ QY QT QU Qee Qh3 Qiy QaT QZ QbM Qaq Qih Qdl QaK Qjf QQ QbO Qpg Qro QaN QTC QJ Qac QaQe QtK Q3d Qi0 QmC QN QEg QaF Qjt Qad Qae Qa8.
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
End Qai3.

Module Qa4E.
Import Qbfh Qce5 Qtr Qa2a QcpR QbNe Qkz.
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

Import Qc5 QT QazY Qdm QaT Qaq Qb5 Qjf Qcq Qak QaBc Qanm QKd Qs5 QQ QmN Qab Qai Qan QJ Qbt Qac Qag Qai3 QmK Qaa QaH QN QG QgD QadB QoK Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Definition quiet_packet_fields {F} op (a:state 64 F) ev rec tail:=
forall h y result,reached frame_dispatch_call a(function_body(opcode_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(opcode_decl op),h)=(result,y) ->
( (exists r,result=Some(panSem.Return r)) \/ (exists exn,result=Some(Exception(strlit "EvmErr")exn)) ) ->
launch_handler_fields a y ev rec tail.

Lemma quiet_packet_handler tail input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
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
reached QG.entry_call start(function_body f0)e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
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
reached QG.entry_call start(function_body f0)e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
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
End Qa4E.

Module QatV.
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

Import QKV QcVy QaB2 QT QfD Qiy QaT Qaq Qjf Qlo QbC QcP QcQ QbO Qai QJ Qac Qa4E QmK Qtr Qi0 Qaa QN Qam QG Qay.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.

Definition quiet_cells {F}(s pre:state 64 F) ev:=
forall rec a,frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
handler_outside ev rec a ->cellP s ev rec a(memory s a) ->cellP pre ev rec a(memory s a).

 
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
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
End QatV.

Module QbNL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbwT QOU QaXM Qbdm Qiy QcQ QbO Qai3 QatV Qhf QN Qay.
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
End QbNL.

Module Qb6f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QLr QOU Qc1 QnR Qap QuW Qdh QaH QN Qam.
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
End Qb6f.

Module QbJj.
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
Import QlA Qa0B QKV QLr Qbda QOU Qa7b QaqZ QUC Qbof QnR Qap Qaq Qcq Qi5 QbT QaPN QuW Qdh QQ Qab Qb6f QN Qad Qay Qae.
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
assert(Empty:QlA.preserves_regions e z ev ev ev ev ev).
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
End QbJj.

Module Qbds.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QlA QKV QaY9 QpA QY QT Qkz QfD Qig QZ Qaq Qb5 Qcq QEs Qa4 Qlo QbC QQ QmN QqO Qab Qan QJ Qbt Qac Qag QatV QmK QN QG QgD Qao Qay.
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
panSem.code start=guest_table ->reached QG.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec q ->scratch_watch o ev rec q x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
scratch_watch o ev rec q z.
Proof.
intros Cs Root Here Mx Fe Gap (_ & _ & Rx & N32 & N40)((Sx & Bank & Cell) & Bf & Ba) Enter Body Fl.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start expand_body u).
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
mapped start ->reached QG.entry_call start(function_body f)e ->state_frame e=state_frame o ->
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
assert(Empty:forall y:S,QlA.preserves_regions o y ev ev ev ev ev).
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
End Qbds.

Module QbEG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QlA QKV Qbe9 QOU QUC QpA QY Qbjh Qig QZ Qaq QEs Qa4 Qs5 QQ QqO QawH Qan QJ QbJj Qbds QN QG Qao.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma expansion_record (start x z:S) site ev rec args p ls rt r:
panSem.code start=guest_table ->reached QG.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->rjbL x ev rec x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
record_words x z rec.
Proof.
intros Cs Root Here Mx Fr Gap ((Sx & _) & Bf & Ba) Enter Body Fl.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start expand_body u).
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
panSem.code start=guest_table ->reached QG.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec q ->
create_watch e ev rec bs pl rows n bo arr tx log msg fence first sel q builder x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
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
End QbEG.

Module QbS7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QlA QYc QOU QiY QY QT QaX8 QaSR QbtD QaMN Qpy Qap QaT QZ Qaq Qi5 QPS Qs5 QwW QQ Qa6 Qab Qagr Qai Qan QJ Qbt QbJj QaOv Qaa QN QpO QG Qao.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma creation_getter_watch sel q input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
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
End QbS7.

Module QbS8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QlA QKV QYc Qa9O QaDY Q7v QOU QaqZ QUC Q5O QaoB QaMN Qkz QfD Qap QaT Qaq Qi5 Qlo QbT QPS QbC QQ Qa6 Qab Qai QJ QbEG QbS7 QbJj QatV Qaa QN QG Q2C Qa8.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma creation_setup_watch sel input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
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
{ refine(conj K(conj Unt(conj Lev _)));split;intro Alias;apply Qa8.offset_equal in Alias;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Watch _ Cls Hand Cell)as(((_ & Result) & _) & Words).
exact(conj Words Result).
Qed.
End QbS8.

Module QaOy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QYc QOU QiY QUC QaMN Qav Qiy Qap QaT Qcq Qak Qi5 Qavc QbT QbC QNH QKd Qs5 QQ QcQ Qab Qai QJ Qac Qag QbNL Qlo QatV QbS8 Qai3 Qhf Qaa QN QG Q2C Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma creation_packet_prefix_at root stack tail l input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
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
End QaOy.

Module QbEH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QatV QYc QacC QOU QiY QUC QT Qm6 Qdm Qiy QaT Qjf Qcq Qak Qi5 Qa4 QPS QKd QaL QQ QcQ Qab Qai QJ Qac Qag QaOy QaZs Qakf Qai3 Qhf Qaa QN QG Q2C Qay.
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
QJ.entry_call caller(strlit "generic_create")(creation_args d)gc_body ls rt ->
reached(creation_handler d)e gc_body(set_locals ls(dec_clock caller)) ->
creation_outcome caller(set_locals ls(dec_clock caller))mid t r ->
launch_handler_fields a pre ev rec tail ->quiet_cells a pre ev ->record_words e pre rec ->
lookup_indexes pre bs pl rows n bo arr tx log builder msg fence first ->
packet_reservations a pre bs tx msg fence first (fun _ _=>True) ->
launch_handler_fields a t ev rec tail.

Lemma creation_packet_exit root stack tail l input ctxt s0 k lower(a u e t:S) ev rec bs pl rows n bo arr tx log msg fence first builder d r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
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
End QbEH.

Module Qam0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkH QbP QanF QKV Q98 QOU QaE0 QiY QUC QY QT Qm6 QaKe QaSR Qa54 Qa4D Qpy QfD Qap QaT QZ QbM Qaq Qbu QaK QRx Qi5 Qlo Qom QwW QQ Qa6 Qab Qaf7 QaxS Qagr Qai Qan QJ QaOv QlY Qaa QN QpO Qa7 QG Qao.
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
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
End Qam0.

Module Qbae.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaE5 QNH QIP QKV QYc QacC QaDY Q7v QOU QUC Q5O QY QU Qm6 Q17 Qiy QFt Qi5 Qa4 Qlo QWo QPS QbC QaL QQ QcQ Qab QJ Qac Qag QbEH Qai3 QaQe QbNL QatV Qhf QN Q2C Qay Qa8.
Import Qam0 Qa10 QaxN Qamj Qbdm QRx.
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
evaluate(QFt.after_started,post)=(r,w) ->launch_flow r ->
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
{ refine(conj K(conj Unt(conj Lev _)));split;intro Alias;apply Qa8.offset_equal in Alias;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Away:forall i,List.In i refund_frame_fields ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I E0;apply Qa8.offset_equal in E0;change(dimword 64)with 18446744073709551616 in *;cbn[refund_frame_fields List.In]in I;intuition lia. }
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
assert(F:state_frame post=state_frame mid)by exact(Q17.frame_set_var mid _ val _).
apply(creation_fields_frame a w t ev rec tail Back).
destruct(Step _ Call Logic.I)as[(Q & P)|([Eq|(ex & Eq)] & Result)].
+ assert(Mp:mapped post)by exact(mapped_preserved _ _ _ _ Call (path_mapped _ _ _ _ Me At)).
assert(Go:launch_flow r)by(destruct r;[exact Flow|exact Logic.I]).
exact(creation_local_tail root stack tail l a mid post w ev rec bs tx msg fence first r Nest X Arena Chain Q P F Mp Tail Go).
+ injection Eq as E;subst val.
assert(Hs:has_word post(strlit "started")(n2w 1))
by(unfold has_word,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(started_tail_return post w _ Hs Tail)as(ret & ->).
refine(creation_fields_frame a mid w ev rec tail _ Result). rewrite(QFt.started_skip post w ret Hs Tail). exact F.
+ discriminate Eq.
Qed.
End Qbae.

Module Qate.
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
Import Qjw QiY QY QU Qap Qi5 Qaf8 QN Qha Qad.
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
End Qate.

Module Qaqk.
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
Import Qbbz Qjw QbgK Qasf QUj Qavz Qavy QOU QiY QxP Qc1 QfE QT Qyj QU Qal6 Qap QaT Qak QHp Qi5 QQ QcP Qa6 Qab Qai QJ Qac Qag QbL QaOv Qaa QN Qam Qha QG QaJ Qbe QaS.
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
reached QG.entry_call start frame_dispatch_call d ->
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
reached QG.entry_call boot frame_dispatch_call d ->reached frame_dispatch_call d nonce s ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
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
End Qaqk.

Module QaMR.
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
Import Qjw QUj QbSG QOU QxP QaDa QfE QkE QY QU QbbS QaaD QbbT Qap QaT QQ QcP Qab Qai QJ Qaqk Qaa QN Qha QG.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem creation_prelude_packet bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower (d u s z:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d child_prelude s ->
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
End QaMR.

Module Qa2b.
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
Import Qbl Qjw QaPc QaDY Qa4v QOU Q5O Qc1 QT QU Qap Qak Qi5 QQ Qab Qagr Qai QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_alive_packet sel input ctxt s0 k (en z:S) ret lower bs pl rows n bo arr tx log builder msg fence first target sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_is_account_alive)en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached QG.entry_call start(function_body guestFn_get_account_optional)x)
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
End Qa2b.

Module Qbxl.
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
Import Qaw QDI Q1W Qjw QOU Qc1 Qim QY QU QaFE Qbxc Qtk Qaq Qi5 QNH QQ QJI Qbz Qac QN Qar Qad Qb2 Qae.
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
End Qbxl.

Module QblJ.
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
Import QbP QaA Q1W Qjw QOU QY QT QU Qm6 QaFE QavE Qtk Qaq Qbu QNH QwW QQ QlH Qan QJ Qac Qam0 Qbxl QlY QkA QN QpO Qa7 Q3U Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_warm_run (s z:S) p ls rt rv:
mapped s ->QJ.entry_call s(strlit "warm_address")Q1W.warm_args p ls rt ->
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
assert(E:x=s /\args=Q1W.warm_args).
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
End QblJ.

Module Qbaf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaDY QVW QOU Q5O Qas QY QT Qo5 QU QZ Qaq QaI QaC Qb5 QRx QbC Qom QuN QQ Qnb Qgc QawH Qag Qam0 QjC QN Qau Qa8.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context (a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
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
assert(NR:Qau.normal_or_return r).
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
End Qbaf.

Module Qbxm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qas Qaq QRx QTM Qao7 QuN QQ Qab Q6K Qan Qbt Qam0 Qbaf QN Qao.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context (a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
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
End Qbxm.

Module Qbfj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdZ QOU QazX Qas Qaq QuN QQ QawH Qan Qbt Qam0 Qqy QN Qxl Qqd.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context (a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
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
End Qbfj.

Module QbtL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbl QiY Qas QyP Qel Qm6 QaoL Qap QaT Qaq Qbu QPL QbC QuT Qzn QQ Qa6 Qab Qai Qan QJ QaT4 Qam0 Qbxm Qbaf Qbfj QaAq QlY QN Qa7 QG.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context (a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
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
End QbtL.

Module QbtM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiY Qb6 Qqo Qas Qjr QyP Qm6 QaoL Qap QaT Qaq Qbu Qa4 QIN QbC QaL QQ Qa6 Qab Qai Qan QJ Qac Qag QaT4 Qam0 QbtL Qbaf QaAq QlY QN QG QYm.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context (a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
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
End QbtM.

Module QaWL.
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
Import QbP Q1W Qjw QOU Qc1 QT QU Qbhd Qm6 QaoL Qa8z QaAp QaBd QaFE QavE Qpy Qtk QaT Qaq Qbu Qa4 QNH QwW QQ Qab Qai QlH Qan QJ Qac Qa2b Qam0 QblJ QbtM QlY QkA Qaa QN QpO Qa7 QG.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma creation_alive_live input ctxt s0 k lower (a u s o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest1 s ->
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
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")Q1W.warm_args after_alive_cut)w site x)in L.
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
cbn[Q1W.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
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
End QaWL.

Module QbEI.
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
Import Qa19 QbP QanG Q1W Qjw Qasz Qc1 QT QU Qbhd Qap QZ Qaq QaK Qi5 QNH QQ Qa6 Qaf7 Qai QJ QN QG.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma creation_key_after_alive input ctxt s0 k lower (s z:S) b ls rt val ev bs pl rows n bo arr tx log builder msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start b(set_locals ls(dec_clock s)) ->
mapped s ->w2n sponge_frontier<=w2n bs ->lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
created_key s bs tx msg fence first ca ->has_word s(strlit "contract_address")ca ->
storage_key_order bs tx ->active_child s ev ->
QJ.entry_call s(strlit "is_account_alive")Q1W.warm_args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->
let q:=set_var(strlit "alive")val(set_locals(locals s)z) in
active_child q ev /\lookup_indexes q bs pl rows n bo arr tx log builder msg fence first /\
created_key q bs tx msg fence first ca /\has_word q(strlit "contract_address")ca.
Proof.
intros D start U P At M Floor Ix Created K Order Ev (vs & Args & Look & _) Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Q1W.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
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
End QbEI.

Module QbNM.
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
Import Qaw QaUP Qbc8 Qbqh QOU Qc1 Qbc9 Qim Qa7a Qa69 QajL QacQ QT QU Qboe QbEC Qap QaK Qak Qi5 QNH QQ QcP Qab Qai QJ Qg2 Qac Qpa Qaa QN Qam Qke QG Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(function_body guestFn_ws_storage_root_of).

Theorem checks_packet sel input ctxt s0 k (s t:S) ev sp key ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deploy_checks s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
End QbNM.

Module QbEJ.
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
Import QaP2 Qjw QaUP QOU Qc1 QT QU QaSR Qap Q33 QaK Qak Qi5 QNH QQ QcP Qa6 Qab Qagr Qai Qaf QJ QbNM QaOv Qey Qpa Qaa QN QG.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Lemma deploy_entry:function_body guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.

Theorem deploy_post_packet sel input ctxt s0 k (en z:S) ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_account_deployable)en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
active_child en ev ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->has_word en(strlit "addr")target ->
created_key en bs tx msg fence first target ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
packet_reservations en z bs tx msg fence first sel /\
(forall q,w2n sp<=w2n q ->memory z q=memory en q).
Proof.
intros D start Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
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
End QbEJ.

Module QbEK.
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
Import QbP QaNs Q1W Qjw QOU Qc1 QT QU Qm6 QaX7 QblD Qbhe QbqR QaAp QaBd QaFE QavE Qtk QdR QaT Qaq Qbu QaK Qa4 QNH QwW QQ QcP QeT Qab Qai Qbz QlH Qan QJ Qac QaWL QbEI QbEJ Qam0 QbE QlY QkA Qaa QN QpO Qa7 QG.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma creation_deploy_live input ctxt s0 k lower (a u s o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest1 s ->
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
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")Q1W.warm_args after_alive_cut)w site x)in L.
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
cbn[Q1W.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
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
End QbEK.

Module Qa2c.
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
Import QbP Q98 Qjw QUj QOU QiY Qc1 QfE QT QU Qm6 Qal6 QaBD QaqC Qa3m QaWJ QUL Qap QaT Qaq Qbu Qi5 Qom QuN QwW QQ QcP QeT Qab Qai Qan QJ QaB7 Qaqk Qam0 QlY Qaa QN QpO Qha Qa7 QG Qad.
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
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
cbn[Q98.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as <-.
all: destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all: try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;
exact(evm_free_sound(function_body guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl)].
all: set(c:=set_locals ls(dec_clock x))in *;
pose proof(indexed_transfer_tables_same_data x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;
assert(Kc:QiY.readable_key bs tx msg fence first c sender)by
(destruct Key as[Sep|Created];[now left|right];
exact(created_key_keep x c _ _ _ _ _ _ (Qc1.preserve_reservations_frame x c _ _ _ _ _ eq_refl)Created)).
assert(Bz:Qom.qbb o ev rec z).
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
End Qa2c.

Module Qce8.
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
Import Qjw QU Qm6 Qan8 QUL QaBd Qtk QaT Qbu Qa4 QQ Qab Qai Qan QJ Qac QaB7 QbEK Qa2c Qam0 QaPl QaND QlY QN QG.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem creation_body_to_start input ctxt s0 k lower (a u en o e t:S) ev rec r bs pl rows n bo arr tx log builder msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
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
End Qce8.

Module Qa8C.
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
Import QOU QyW QlS Qti QT QbAT Qkz Qav QaT Qaq Qbu Qak QQ QeT Qab QawH Qai QfH Qan QJ Qam0 QlY Qqk Qaa Qqy QN QpO Qa7 QeH QG Qqg.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_child_live input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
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
(Qav.declaration_base _ _ _ D) U P Site R' H' ltac:(lia))as Ga.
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
End Qa8C.

Module Qbdt.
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
Import Qjw Qb6 Qqo Qjr QlG QU Qm6 QaoL Qan8 QUL QaEt Qtk QaT Qbu Qa4 QIN QbC QaL QQ Qab Qai QJ Qac Qag Qce8 Qa8C Qam0 QaWK QbtL Qbaf Qaa QN QG QYm.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation prefix:=(before_mark sc_mark gc_rest2).

Theorem creation_launch_live input ctxt s0 k lower (a u en o e t:S) ev rec r bs pl rows n bo arr tx log builder msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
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
End Qbdt.

Module QbNN.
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
Import Qjw Q8M QU Qm6 QaE5 Qan8 QUL Qtk QaT QuN QQ Qab Qai QJ QaLv Qbdt Qbae Qam0 Qakf Qai3 Qaf8 Qaa QN QG Q2C.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma create_fields_at_start input ctxt s0 k lower (a u e:S) d ev rec tail bs pl rows n bo arr tx log msg fence first builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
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
End QbNN.

Module QcEC.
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
Import QiY QY QUL Qiy Qtk QaT Qcq Qak QKd QQ QcQ Qab Qai QJ Qac QbNN QbEH Qbae Qam0 Qakf QaRW Qai3 Qaf8 Qhf Qaa QN QG Q2C Qgo Qxt QaS Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_handler_from_start root stack tail l input ctxt s0 k lower(a u:S) ev rec bs pl rows n bo arr tx log msg fence first builder op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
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
End QcEC.

Module QbqV.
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
Import QUj QOU QiY QxP QfE QY QU QaaD QaFX QUL Qiy Qtk QaT Qcq Qak QKd QQ QcQ Qab Qai QJ Qac Qate Qbae QaMR Qam0 QcEC Qakf Qai3 Qaf8 Qhf Qaa QN QpO QG Q2C Qgo Qxt QaS Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_throw_fields root stack tail l input ctxt s0 k lower (a u w last e:S) ev rec bs pl rows n bo arr tx log builder msg fence first ex:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a sc_call w ->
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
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
End QbqV.

Module Qa55.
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
Import Qjw QUj QaDb QOU QiY QfE QY Qhb QU Qal6 QaaD QUL Qiy Qtk QaT QZ Qaq Qcq Qak QuN QNH QKd QQ QcQ QaQc Qab Qai QNC QJ Qac Qate Qbae Qaqk QaMR Qam0 QbqV Qakf QaOu Qai3 Qaf8 Qhf Qaa QN QpO QG Qany Q2C Qgo Qxt QaS Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_open_live input ctxt s0 k lower (a u w mid e:S) ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a sc_call w ->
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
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
End Qa55.

Module QbA0.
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
Import QYQ Qjw QasZ Q2V Qa3g Qbn1 Qay5 Q8L QiY QxP Qc1 QLQ Qas QY QT Qd7 Qc8 QdM Qor QZ Qaq QaK Qak QbS QQ QcP Qab Qai QPT Qaf QJ Qac Qaa QN Qha QG QaS.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:Qas.builder_region).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Lemma receipt_creation_child input ctxt s0 k lower (entry final:S) child cr cm sender recipient out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start (function_body guestFn_frame_start)entry ->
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
assert(B:b=function_body guestFn_move_ether)by(rewrite(Qc8.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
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
Context (builder:Qas.builder_region).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Lemma creation_start_packets input ctxt s0 k lower (entry final:S) child cr cm sender recipient out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start (function_body guestFn_frame_start)entry ->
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
End QbA0.

Module QaCz.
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
Import Qb4z QcnA QY Qhb QT QaW QU Qc6 QQ QnJ QNC QJ Qac Qag QnD QN.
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
End QaCz.

Module Qbfk.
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
Import QUj Qave Qavf Q2V QazF Qaq0 QiY QxP Qc1 QfE QY Qhb QU QaaD Qap QaT QZ QbM Qaq Qbg Qak QQ QcP Qab Qai QNC QJ Qac Qate Qam0 QbA0 QaCz Qaf8 Qaa QN Qam QpO QG Qany Qad Qbs Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_open_memory input ctxt s0 k lower (a u e z last:S) ev rec bs pl rows n bo arr tx log builder msg fence first m v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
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
End Qbfk.

Module Qce9.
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
Import QIP QiY QaxN QY Qiy Qtk QaT QZ Qcq QKd QcQ Qai QJ Qac Qbae Qa55 Qbfk Qakf Qai3 Qhf QN QG Q2C Qgo Qxt QaS Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_packet_complete root stack tail l input ctxt s0 k lower(a u:S) ev rec bs pl rows n bo arr tx log msg fence first builder op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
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
End Qce9.

Module QbbY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qmi Qyz QUi QsF QmQ QiY Qc1 Qgu Qayl Qiy QdR QaT Qfm Qbf QbF QcY Qaj Qdl Qcq Qb1 QbA QaR QcQ QiR QxZ Qai QaN Qer QJ Qac Qce9 Qai3 Qra Qnh QMx QOt Qqa Qrz Qhf Qaa QzQ QaQ QN QG QaF QgD QQ2 Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import HostMemory.

Definition packet_create_handler (start head:state 64 HostMemory.HostMemory) lower bs tx msg fence first (Live Aux:state 64 HostMemory.HostMemory->Prop):=
forall x y j,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->Live x ->Aux x ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(b:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached QG.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w b)) ->evaluate(frame_dispatch_call,a)=(None,u) ->
~cleanup_step(dec_clock x)y j ->y=leave_dispatch(dec_clock x)u pc ->
~priced_stack_at a b ->List.In(w2n b)packet_writers ->(w2n b=240 \/w2n b=245) ->guest_arenas a ->
forall ev rec tail root stack l,current_chain x ev rec tail ->xinv ev rec tail l a ->
nested_frames root stack ((ev,rec)::tail) ->placed_frame_buffer x ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
launch_handler_sites (w2n b) frame_dispatch_call a a ev rec tail.

Lemma payment_create_handler input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first (Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start driver head ->bb_aw_head start lower ->all_creation103 start lower ->
(forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->lower<=clock x ->Live x ->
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
End QbbY.

Module Qbon.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmQ Qgu Qiy QaT Qfm Qbf QbF QcY Qaj Qdl Qcq Qb1 QbA QcQ QiR QaN Qer QJ Qai3 Qhf QN QG QaF Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import HostMemory.

Definition packet_paid_handler (start head:state 64 HostMemory.HostMemory) lower bs tx msg fence first (Live Aux:state 64 HostMemory.HostMemory->Prop):=
forall x y j,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->Live x ->Aux x ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(b:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached QG.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w b)) ->evaluate(frame_dispatch_call,a)=(None,u) ->
~cleanup_step(dec_clock x)y j ->y=leave_dispatch(dec_clock x)u pc ->
~priced_stack_at a b ->List.In(w2n b)packet_writers ->(w2n b=241 \/w2n b=242) ->guest_arenas a ->
forall ev rec tail root stack l,current_chain x ev rec tail ->xinv ev rec tail l a ->
nested_frames root stack ((ev,rec)::tail) ->placed_frame_buffer x ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
launch_handler_sites (w2n b) frame_dispatch_call a a ev rec tail.
End Qbon.

Module QbA1.
Import QbC QOU.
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
Import QY QT Qdm QaT Qaq Qb5 QaQb Qjf Qcq Qak Qa4 Qs5 QQ QcP QmN QbO Qab Qai Qan QJ Qbt Qac Qag QbtI QaBF Qboi QaP QmK Qhf Qi0 Qaa QaQ QN Qam QG QgD Qay Qae.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque guest_table guestAst evaluate dispatcher.

Lemma quiet_heap_word input ctxt s0 k lower (a u h y:S) f ev rec result bs tx msg fence first owns (q:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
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
End QbA1.

Module Qcfa.
Import Qa4.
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
Import QT QRm Qpy Qb5Y QaT Qaq Qbu Qak Qa8y Qayj Qs5 QwW QQ Qab Qai Qa2a Qan QJ Qbt Qaa QN QG Qao.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(function_body guestFn_ext_code_of).

Lemma read_record_anch input ctxt s0 k lower(a u e o:S) ev rec mark body site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site f args ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x f args p ls rt ->
code_read_seed(set_locals ls(dec_clock x))) ->
forall x p ls rt r z,reached(before_mark mark body)e site x ->rjbL o ev rec x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->rjbL o ev rec z /\forall q,w2n rec<=w2n q ->memory z q=memory x q.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(light_read_anch input ctxt s0 k lower a u e o ev rec mark body site f args D U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl)|].
destruct(cut_invocation_anchor a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
set(en:=set_locals ls(dec_clock x))in *.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Site Rp)as Re.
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
End Qcfa.

Module QcpY.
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
Import QDI QaA QY QT QU QOk QdR Qaq Qa4 Qom QuN QwW QQ QbO Qab Qbz Qan QJ Qac QbE Qbx QN Qar Qc7 QhI Qad Qao Qb2 Qae.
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
(forall x p ls rt,reached root start site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->warm_seeds rec(set_locals ls(dec_clock x))) ->
forall x p ls rt r z,reached root start site x ->qbb o ev rec x ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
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
End QcpY.

Module Qa4F.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qc5 QT Qrd Qkz QazY Qal7 Qdm QaT Qaq Qb5 QSl Qa4 Qanm QKd Qs5 QwW QQ QcP QmN Qai Qan QJ Qac Qag Qcfa QcpY QmK Qaa QaH QN QG QadB QamM QoK Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma early_record_writer input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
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
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->rjbL x ev rec z /\forall q,w2n rec<=w2n q ->memory z q=memory x q.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba RM Layout Links W1 W2 P Cb W Ne Here
x0 p0 ls0 rt0 r0 z0 At0 I0 Enter0 Run0 Fl0.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ assert(Seeds:forall x p ls rt,reached(started_prefix(function_body f0))e site x ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->warm_seeds rec(set_locals ls(dec_clock x))).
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
End Qa4F.

Module QcED.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QlA QKV QaY9 QpA QY QT Qkz QfD Qig QZ Qaq Qb5 Qcq QEs Qa4 Qlo QbC QQ QmN QqO Qab Qan QJ Qbt Qac Qag QatV QmK QN QG QgD Qao Qay.
Import Qbds QOU QaDY Qbe9 Q7v Q5O QaoB Qayi Qa8 Qdm.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma setup_reservations (start s h pre:S) f0 ev rec r bs tx msg fence first sel:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
mapped start ->reached QG.entry_call start(function_body f0)h ->state_frame h=state_frame s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
placed_frame_buffer s ev ->guest_arenas s ->
let Layout:=fun y=>packet_reservations s y bs tx msg fence first sel in
(forall site name args,member_name setup_writers name=true ->name<>strlit "extend_memory" ->calls_here site name args ->
forall x p ls rt out z,reached(started_prefix(function_body f0))h site x ->
scratch_watch s ev rec (ev+n2w 112)%w x ->Layout x ->
QJ.entry_call x name args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(out,z) ->finish_or_error out ->
scratch_watch s ev rec (ev+n2w 112)%w z /\Layout z) ->
evaluate(started_prefix(function_body f0),h)=(r,pre) ->launch_flow r ->Layout pre.
Proof.
intros Kind M Site Eq Fr Gap Stack Buf Arena Layout Writers Run Flow.
pose proof(path_mapped _ _ _ _ M Site)as Mh.
assert(MG:memory_globals h=memory_globals s)by exact(f_equal(@memory_globals HostMemory.HostMemory)Eq).
assert(Ah:guest_arenas h).
{ unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd MG:globals h=globals s);exact Arena. }
assert(Empty:forall y:S,QlA.preserves_regions s y ev ev ev ev ev).
{ intros y owns (_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro EqAddr;apply Qa8.offset_equal in EqAddr;change(dimword 64)with 18446744073709551616 in *;lia. }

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
End QcED.

Module QcEE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkH Qy0 Qpu QlA QanF QE8 Qas QT QU Qdm QaY3 QaEo Qap Qak QaE Qi5 Qsl QQ QcP Qa6 Qab Qai QJ QhL Qg2 Qac Qaa QaH QN QG Qaz Qao Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Import Qa8s QcWn QOU Qa27 QL7 QL8.
Import QaPc.
Theorem receipt_ext_packet sel input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
(Qaa.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia) RMen Sponge target Kp Kb Kaddr)as CacheZ.
pose proof(packet_reservations_trans ex en z _ _ _ _ _ sel (packet_reservations_frame ex en _ _ _ _ _ _ eq_refl) CacheZ)as PostZ.
destruct(getter_cache_key input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz & Cz & _).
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
End QcEE.

Module QbEL.
Import QpO.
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
Import QbiY QaJw Qas QY QT QU QRm Qb5Y Qap QZ Qaq Qak Qi5 Qanm QuN QaRU Qa8y Qs5 QZV QQ QcP Qa6 Qab Qai QJ QhL Qg2 Qtr Qaa QaH QN QG.
Import QcEE QOU Qbe9 QaDY Q5O Qy0 QaE Qsl Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation ec:=(function_body guestFn_ext_code_of).

Theorem receipt_price_packet sel input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(cost_program)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
pose proof(Qaa.reached_trans _ _ _ _ _ _ At In)as Re.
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
End QbEL.

Module QcpZ.
Import Qa4.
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
Import QT QRm Qpy Qb5Y QaT Qaq Qbu Qak Qa8y Qayj Qs5 QwW QQ Qab Qai Qa2a Qan QJ Qbt Qaa QN QG Qao.
Import QauZ QOU QcEE QbEL Qaz QaE Qac.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(function_body guestFn_ext_code_of).

Lemma read_packet_anch sel input ctxt s0 k lower(a u e o:S) ev rec mark body site f args bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site f args ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x f args p ls rt ->
fixed_read_seed(set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first) ->
forall x p ls rt r z,reached(before_mark mark body)e site x ->rjbL o ev rec x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->packet_reservations x z bs tx msg fence first sel.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
destruct(cut_invocation_anchor a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
set(en:=set_locals ls(dec_clock x))in *.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Site Rp)as Re.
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
End QcpZ.

Module Qbhi.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaEZ QG2 Qas Qrd QU QYD Q6O QRm Qba Qal7 Qaq Qbc QQ Qab Q2n Qacv QJ Qac Qag QbE Q2b QN Qao.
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
match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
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
End Qbhi.

Module QcEF.
Import QG2.
Import QaEZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbYg QOU Qatd Q46 QaH2 QavV Qc5 QT Qrd QaRV QYD Qal7 QaNC Qdm QaT Qaq Qa4 QwW QQ QmN QEK Qauq Qab Qawg Qan QJ Qac Qbhi QmK QaH QN QwA Qao QadB QamM Qajw QoK Qay.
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
QJ.entry_call x(strlit "warm_address")args p ls rt ->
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
End QcEF.

Module Qcfb.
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

Import QOU Qc5 QY QT Qkz QazY Qdm QaT QZ Qaq QSl Qjf Qcq Qak QaE QaBc QbC QKd Qs5 QQ QcP Qab Qai QJ Qac Qag Qa4F QcED QcpZ QcEF QmK Qaa QaH QN QG Qaz QadB QamM QoK Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma quiet_setup_reservations sel input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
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
End Qcfb.

Module Qbxn.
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

Import Qc5 QY QT Qdm QaT QZ Qaq Qjf Qcq Qak QaBc QbC QKd Qs5 QQ Qab Qai QJ Qac QatV Qa4F Qbds QmK Qaa QaH QN QG QadB QoK Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma quiet_setup_cells input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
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
End Qbxn.

Module QbbZ.
Import Qcfb Qmi QxZ Qg2 QOU.
Import QbA1 Qbxn Qhf.
Import QatV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QUi BBCopy QmQ Qgu Qiy QaT Qfm Qbf QbF QcY Qaj Qcq QaO QJu Qeq Qb1 QbA QaR QcQ QiR Qai QaN Qer QJ Qai3 Qa4E QN QG QaF QgD QQ2 Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import HostMemory.

Definition packet_quiet_handler (start head:state 64 HostMemory.HostMemory) lower bs tx msg fence first (Live:state 64 HostMemory.HostMemory->Prop):=
forall x y j,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->Live x ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(b:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached QG.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w b)) ->evaluate(frame_dispatch_call,a)=(None,u) ->
~cleanup_step(dec_clock x)y j ->y=leave_dispatch(dec_clock x)u pc ->
~priced_stack_at a b ->List.In(w2n b)packet_writers ->(w2n b=244 \/w2n b=250) ->guest_arenas a ->
forall ev rec tail root stack l,xinv ev rec tail l a ->
nested_frames root stack ((ev,rec)::tail) ->placed_frame_buffer x ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
launch_handler_sites (w2n b) frame_dispatch_call a a ev rec tail.

Lemma payment_quiet_handler input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first (Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->lower<=clock x ->Live x ->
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
End QbbZ.

Module Qa7i.
Import QJ3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qm9 BBCopy QmQ Qgu Qav Qdm QaT Qfm Qbf QbF QYI QcY Qaj Qdl Qcq Qak Qom QO8 Qb1 QbA QQ QaR QcQ QiR Qai QaN Qer Qaf Qan QJ QNy QRW Qnh Qaa QN QG QaF QUE Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Parameters SourceSemantics.

Definition packet_launch_route (start head:state 64 HostMemory.HostMemory) lower:=
forall x y j,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(b:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached QG.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w b)) ->evaluate(frame_dispatch_call,a)=(None,u) ->
~cleanup_step(dec_clock x)y j ->y=leave_dispatch(dec_clock x)u pc ->
~priced_stack_at a b ->List.In(w2n b)packet_writers ->List.In(w2n b)launch_bytes ->guest_arenas a ->
forall ev rec tail root stack,current_chain x ev rec tail ->executing_stack_state x ev rec ->
nested_frames root stack ((ev,rec)::tail) ->placed_frame_buffer x ev ->
banked_buffer_head start y /\(qbb a ev rec u \/child_publication start a a u ev rec tail lower).

Lemma packet_launch_route_at input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start driver head ->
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
exact(alloc_arenas start s p lower M(declaration_base _ _ _ D)U P Al(Qaa.reached_trans _ _ _ _ _ _ Site Sub)Low). }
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
End Qa7i.

Module Qa56.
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
Import QmO QlA QaA9 QapP Qavd QhB QiZ Qiy Qyb QZ Qaq Qdl QaK Qom QO8 QcQ Qpg QsZ Qro Qac Q4j QUD QFm QtK QIC QN QbD Qks Ql7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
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
End Qa56.

Module Qaql.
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
Import Qaw Qa3 Qb8 Qdh Qa2 Qbh QaH Qqy QaQ Qad Qbe QaS Qae.
Open Scope N_scope.

Import alignment.

 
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
End Qaql.

Module QaI1.
Import QaQ.
Import QFm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qm9 BBCopy QaqY QarV QQJ QaIP Qc1 QGm QY QhB Qiy QdR QaT Qdl Qcq QQ QcQ Qab QsZ Qul QJ Qac Qag Qaql Q4j QUD QtK QIC Qhf Qi0 QN QG Qad Qay.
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
mapped start ->reached QG.entry_call start frame_dispatch_call en ->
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
mapped start ->reached QG.entry_call start frame_dispatch_call a ->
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
End QaI1.

Module QbtN.
Import QFm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QlA QaA9 QhB Qiy Qdl QcQ Qpg QsZ Qul Qac Qag Q4j QUD QtK QIC QN.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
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
End QbtN.

Module QJJ.
Import Qra.
Import Qap.
Import Qmi Qaz Qas.
Import QaOw.
Import Q8w Qd5 Qdp.
Import QbbY.
Import Qbon.
Import QbA1 Qhf QNx.
Import Qc1.
Import QatV QbbZ.
Import Qai3 QsZ Qh3.
Import Q1y.
Import QaQe Qab.
Import Qa7i Qa56 QaK QapP.
Import QFm.
Import QY.
Import QaI1 QQJ QQ Qay.
Import QiR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qm9 BBCopy QlA Qr8 QmQ QsA QGm Qgu QhB Qiy QaT Qfm Qbf QbF QcY Qaj Qdl Qcq Qb1 QbA QaR QcQ Qpg Qul QaN Qer QJ Qac QmD QUD QbtN QtK QIC QNx QN QG QaF.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition packet_writer_regions {F}(head:state 64 F) lower bs tx msg fence first (Live:state 64 F->Prop):=
forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
lower+1<=clock x ->Live x ->live_history Live head x ->
forall a u(op:word 8),state_frame a=state_frame x ->
reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->List.In(w2n op)packet_writers ->evaluate(frame_dispatch_call,a)=(None,u) ->
lower<=clock u ->preserves_regions a u bs tx msg fence first /\
((w2n op=60 \/List.In(w2n op)log_bytes) ->copy_ready a).

 
Import ListNotations.
Definition stationary_writer (v:N):=List.In v [49;59;60;63;71;84;85;93].

 
Definition packet_stationary_step {F}(start head:state 64 F) lower bs tx msg fence first (Live:state 64 F->Prop) (Covered:N->Prop):=
forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->lower<=clock x ->Live x ->
forall a u(op:word 8),state_frame a=state_frame x ->
reached QG.entry_call start frame_dispatch_call a ->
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
forall x y j,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->live_history Live head x ->Live y ->lower<=clock y ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->packet_full_head start x ->receipt_packet_stack x msg ->packet_owner x bs tx msg fence first ->receipt_order x ->
reserved_full_head start x bs tx msg fence first ->
(forall ev rec tail,current_chain x ev rec tail ->forall p r,List.In(p,r)((ev,rec)::tail) ->
reserved_log x bs tx msg fence first p) ->
cleanup_step(dec_clock x)y j ->cleanup_exit_sites x y bs pl rows n bo arr tx log buf msg fence first.

Definition packet_store_step {F}(start head:state 64 F) lower bs tx msg fence first (Live Aux:state 64 F->Prop):=
forall x y j,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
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
reached QG.entry_call start frame_dispatch_call a ->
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
(forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->lower<=clock x ->
Live x ->active_warm_driver bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first x) ->
(forall x,Live x ->caller_table_links x) ->
(forall x,Qb1.driver_prefix head x ->mapped x) ->
(forall x,Qb1.driver_prefix head x ->creation_journal_names x log) ->
mapped start ->base_addr start=n2w sourceBase ->w2n sponge_frontier<=w2n bs ->
(forall x,Qb1.driver_prefix head x ->lower<=clock x ->guest_arenas x) ->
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
destruct(QdF.frame_loop_enter x On)as(_ & _ & _ & Positive).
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
End QJJ.

Module QpP.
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
Import Qcx Qvb Qc1 Qas QY Qre QbF Qdl QaE Qb1 QbA Qahd QFz Qac Qag QSd Qkf QayF QJJ QZF Qhf Qi0 Qjm QaH Qam Qar Qad.
Import QmD.
Import Qyb.
Open Scope N_scope.
Import ListNotations.

Local Opaque evaluate guestAst.

Section StorageHead.
Context {F:Type}(start head:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf msg fence first:word 64)(Live:state 64 F->Prop).

 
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
(forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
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
End QpP.

Module QnH.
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
Import Qcx Qas Qv6 QpJ QaE QbL Qkf QZF QpP Qhf Qi0 Qg7 QaH Qqy Qam Qar Qad QaX.
Open Scope N_scope.

 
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
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold array_capacity,Qar.table_stride in *;nia.
Qed.
End QnH.

Module Qdx5.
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
Import Qcx QmB QhY Qas QY Qv6 QnR Qre QaE QiL Qxu QbL QpP Qhf Qi0 Qjm Qbh QaH Qar Qbk.
Import Qyb.
Open Scope N_scope.
Local Opaque evaluate guestAst.

 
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
End Qdx5.

Module QacE.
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
Import QdZ Qik Qb4G QcmS QFZ Qah QaE QiL QLw Qea QJ QpP Qdx5 Qhf QG.
Import QmO QbAc QMj QbId Qavd QbwE QbDW QXT QI1 QY QhB QiZ QiD Qh3 Qiy QaT QZ Qih Qdl QaK QQ QcQ QbO Qpg Qer Q97 Qct QatC QIC Qlp Qi0 QN Q2u QrS QbD Qks Qad Ql7 Qae.
Import Qro QGD QpQ Qam Qlo.
Import Qyb.
Import Q4j QFm.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst dispatcher.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation F:=HostMemory.HostMemory.

Local Opaque opcode_effect_check stack_effect.

 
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
reached QG.entry_call start frame_dispatch_call a ->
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
(J QiL.journal_key ltac:(cbn;tauto)) (J (strlit "journal") ltac:(cbn;tauto)) (J (strlit "journal_cap") ltac:(cbn;tauto)) Before After _).
- constructor;[exact Hp|unfold heap_ptr_at;rewrite K by(cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Hi)|
apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Byte|exact W].
- exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,a) (proj1 M) eq_refl _ _ Call).
- intros _ p r I b len Seg;left;exact(conj R(Back ev rec tail Cu p r I b len Seg)).
Qed.
End QacE.

Module Qrl.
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
Import QkF Qcx QkM QhY Qalp Qim QE7 Qas Qv6 QpJ Qyb QaE QbL Qkf QZF QnH QpP QacE Qhf QaQ Qam Qar.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition store_bundle {F}(s:state 64 F) bs pl rows n bo arr tx log buf msg fence first ws kb (X:word 64->N->Prop):=
let builder:=BuilderKeyBuffer buf in
runtime_tables_owning s bs tx msg fence first X /\
exists item address inner,
placed_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first /\
cache_record_gaps bs tx msg item /\
(forall c k,instance_segments item c k ->segment_apart log journal_bytes c k) /\
(forall b len,X b len ->forall c k,instance_segments item c k ->segment_apart b len c k) /\
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner /\
(forall q,List.In q inner ->apart_from(fun b len=>X b len \/cache_regions ws item b len)q).

Theorem store_bundle_entry (s:S)bs pl rows n bo arr tx log buf msg fence first frames ws item kb:
let builder:=BuilderKeyBuffer buf in
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
(exists owns,runtime_tables_owning s bs tx msg fence first owns /\
forall p r,List.In(p,r)frames ->forall b len,packet_allocations s p b len ->owns b len /\w2n msg+176<=w2n b) ->
reserved_chain s bs tx msg fence first frames ->w2n bs<=w2n log ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb (chain_regions s frames).
Proof.
intros builder ((w0 & i0 & Gaps & Place & Cache & Tables) & Loc & High & address & lo & prior & Low & R & Fl & Apart)
(owns & Own & Full) Res Before Prefix.
pose proof(proj1 Prefix)as CC.
destruct(live_cache_unique s ws item w0 i0 CC Cache)as(-> & ->).
destruct(gap_rows s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner & Prev & Reg).
pose proof Prev as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & _) & _).
set(X:=fun b len=>(exists p r,List.In(p,r)frames /\packet_allocations s p b len) \/cache_regions ws item b len).
assert(Clear:forall q,List.In q inner ->apart_from X q).
{ intros q I.
pose proof(proj1(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay))as Rq.
intros b len d size Watch Seg.
destruct Watch as[W|Curr].
{ exact(Apart hp q (proj1 Lay) Rq (Reg q I) b len d size (or_introl(conj Res W)) Seg). }
destruct(N.lt_ge_cases lo (w2n b+len))as[Large|Small].
- apply(Apart hp q (proj1 Lay) Rq (Reg q I) b len d size);[|exact Seg].
destruct Curr as[(-> & ->)|S].
+ pose proof(cache_slot_below_block s ws bs item Cache Place);lia.
+ right;split;[exact Large|exists ws,item;auto].
- left;pose proof(Fl _ (Reg q I))as Min.
pose proof(proj1(inner_segment_span s hp q d size Rq Seg));lia. }
assert(Base:floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n tx) inner).
{ destruct Prev as(pr & Data & Floor).
exists pr;split;[exact Data|intros p RegP;exact(N.le_trans _ _ _ Low (Floor p RegP))]. }
split.
- refine(runtime_subset s bs tx msg fence first _ _ Own _).
intros b len (p & r & I & Rel);exact(proj1(Full p r I b len Rel)).
- exists item,address,inner.
refine(conj(conj Place Prefix)(conj Gaps(conj(Loc ws item Cache)(conj _(conj Base Clear))))).
intros b len (p & r & I & Rel) c k Seg.
destruct(proj2(proj2(Gaps c k Seg)))as[Above|Below].
+ exact(High Res ws item Cache p r I b len Rel c k Seg Above).
+ right;pose proof(proj2(Full p r I b len Rel));lia.
Qed.

Theorem store_bundle_exit (t:S)bs pl rows n bo arr tx log buf msg fence first frames ws kb X:
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb X ->
(forall p r,List.In(p,r)frames ->forall b len,packet_allocations t p b len ->X b len) ->
storage_head bs pl rows n bo arr tx log buf msg fence first t frames.
Proof.
intros (RT & item & address & next & (Placed & Prefix) & Gaps & Loc & High & (nextP & (rn & Data) & Floor) & Saved) Back.
pose proof(proj1 Prefix)as Live.
split;[exists ws,item;exact(conj Gaps(conj Placed(conj Live(cache_owns t ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Prefix))))|].
split.
{ intros w q Curr;destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->);exact Loc. }
split.
{ intros _ w q Curr p r I b len Rel.
destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->).
intros c k Seg _;exact(High b len (Back p r I b len Rel) c k Seg). }
exists address,(w2n tx),nextP;split;[apply N.le_refl|split;[exists rn,next;exact Data|split;[exact Floor|]]].
destruct Data as(_ & _ & _ & _ & (top & os & fs & hot & Post) & _ & Et & Cover).
intros h r Ht Ready Registered b len c k Alloc Seg.
destruct(Cover _ Registered)as(q & I & Eq).
destruct(inner_extended_sep t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first next q Et I top os fs hot Post)as(Q & _).
assert(q=r)by exact(reusable_address_unique t top h q r Q Ready Eq);subst q.
apply(Saved r I b len c k);[|exact Seg].
destruct Alloc as[(_ & p & v & Hit & Rel)|(Above & w & it & Now & Part)].
- left;exact(Back p v Hit b len Rel).
- destruct(live_cache_unique t ws item w it Live Now)as(-> & ->).
right;right;exact Part.
Qed.
End Qrl.

Module QDU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import Ast.
Import SourceSemantics.
Import Qaw Qit Qas QY QT QEB QU Qa9r Qbn QbM QgZ QbS QQ Qbi Qab QJ Qac Qdxj QawG QbMb QMT Qhg QYw QgP Qaa QaQ QG Qdp.
Open Scope N_scope.

Import alignment.
Definition sender_aligned {F}(x:state 64 F)msg(base:word 64->N->Prop):=
exists key,gas_cell x msg 16=Word key /\aligned 3 key /\base key 24.

Lemma sender_aligned_keep {F}(x y:state 64 F)msg base:
gas_cell y msg 16=gas_cell x msg 16 ->sender_aligned x msg base ->sender_aligned y msg base.
Proof. intros E (key & Cell & Al);exists key;now rewrite E. Qed.

Import Qrl.
Definition payment_bag {F}(s:state 64 F) bs pl rows n bo arr tx log buf msg fence first:=
exists world kb X,store_bundle s bs pl rows n bo arr tx log buf msg fence first world kb X.

Section Creation.
Context {F:Type}.
Variables (start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition payment_creation_children msg tx log buf dir floor fence first (base:word 64->N->Prop)(watch:word 64->Prop)(seed bridge:state 64 F->word 64->word 64->Prop):=forall en mid child val packet stop,
let owns:=add_interval base packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
((child=function_body guestFn_account_deployable /\seed en packet stop) \/ (child=function_body guestFn_process_create_message /\has_word en(strlit "msg")msg /\bridge en packet stop)) ->
wrapper_packet_origin start lower child en msg packet ->reached QG.entry_call start child en ->evaluate(child,en)=(Some(panSem.Return val),mid) ->
lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
registered en ->registered mid ->caller_table_links en ->sender_aligned en msg base ->
payment_bag en bs pl rows n bo arr tx log buf msg fence first ->
caller_table_links mid /\(child=function_body guestFn_account_deployable ->sender_aligned mid msg base /\payment_bag mid bs pl rows n bo arr tx log buf msg fence first).

Theorem payment_creation_route msg tx log buf dir floor fence first (base:word 64->N->Prop)(watch:word 64->Prop)(seed bridge:state 64 F->word 64->word 64->Prop):
(forall s t packet stop,state_frame t=state_frame s ->bridge s packet stop ->bridge t packet stop) ->
mapped start ->empty_word start ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
payment_creation_children msg tx log buf dir floor fence first base watch seed bridge ->
creation_child_layouts_between start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch seed bridge ->forall route last packet stop,
let owns:=add_interval base packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower route_site route msg packet ->reached QG.entry_call start route_site route ->
evaluate(route_site,route)=(Some(panSem.Return(ValWord packet)),last) ->
lower<=clock last ->has_word route(strlit "msg")msg ->gas_cell route msg 24=Word(n2w 0) ->
has_word route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall ls rt,QJ.entry_call route(strlit "account_deployable")deploy_arguments (function_body guestFn_account_deployable)ls rt ->seed(set_locals ls(dec_clock route)) packet stop) ->
sender_aligned route msg base ->payment_bag route bs pl rows n bo arr tx log buf msg fence first ->
(forall a b:state 64 F,state_frame b=state_frame a ->payment_bag a bs pl rows n bo arr tx log buf msg fence first ->payment_bag b bs pl rows n bo arr tx log buf msg fence first) ->registered route ->registered last /\(caller_table_links route ->caller_table_links last) /\forall a,watch a ->memory last a=memory route a.
Proof.
intros FrameBridge M Empty Included Links Calls route last packet stop owns registered Origin Visit Run Cut Msg Zero Out Room Span Before Seed Align Bag0 BagFrame Init.
set(P:=fun s:state 64 F=>registered s /\(caller_table_links route ->caller_table_links s) /\forall a,watch a ->memory s a=memory route a).
assert(Fr:forall u v,state_frame v=state_frame u ->P u ->P v).
{ intros u v E (T & L & W);split;[exact(registered_message_frame u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns E T)|].
split;[intro X;exact(caller_table_links_frame u v E (L X))|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
assert(I:P route)by(split;[exact Init|split;[auto|reflexivity]]).
pose proof(path_mapped _ _ _ _ M Visit)as Mr.
assert(At:reached route_site route create_branch route).
{ rewrite(proj2 wrapper_route);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
exact(branch_run _ _ _ _ _ (creation_selection route last msg _ Msg Zero Run)). }
assert(Outer:reached QG.entry_call start create_branch route)by(exact(reached_trans _ _ _ _ _ _ Visit At)).
assert(Use:forall p en mid v,((p=function_body guestFn_account_deployable /\seed en packet stop) \/(p=function_body guestFn_process_create_message /\has_word en(strlit "msg")msg /\bridge en packet stop)) ->
reached create_branch route p en ->evaluate(p,en)=(Some(panSem.Return v),mid) ->lower<=clock mid ->P en ->
(caller_table_links route ->sender_aligned en msg base /\payment_bag en bs pl rows n bo arr tx log buf msg fence first) ->
(p=function_body guestFn_account_deployable ->bridge mid packet stop /\(caller_table_links route ->sender_aligned mid msg base /\payment_bag mid bs pl rows n bo arr tx log buf msg fence first)) /\P mid).
{ intros p en mid v Kind To Ev T (Reg & L & W) Al.
assert(ChildOrigin:wrapper_packet_origin start lower p en msg packet).
{ destruct Origin as(site & ls & ret & V & E & R & C & N & Hp & Path);
exists site,ls,ret;exact(conj V(conj E(conj R(conj C(conj N(conj Hp
(reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ At To)))))))). }
destruct(Calls en mid p v packet stop Kind
ChildOrigin
(reached_trans _ _ _ _ _ _ Outer To) Ev T Room Span Before Reg)as(Next & R & K).
pose proof(fun X=>Links en mid p v packet stop Kind ChildOrigin
(reached_trans _ _ _ _ _ _ Outer To) Ev T Room Span Before Reg R (L X) (proj1(Al X))(proj2(Al X)))as Pair.
split;[intro E;split;[exact(Next E)|intro X;exact(proj2(Pair X) E)]|].
split;[exact R|split;[intro X;exact(proj1(Pair X))|]].
intros a A;exact(eq_trans(K a A)(W a A)). }
change(P last).
refine(creation_route_layout route last _ msg packet P Mr Out Msg Zero Run I _ _).
- intros r mid Ev Good Time.
refine(creation_branch_layout_between_calls route packet P Fr Mr Out (fun s=>bridge s packet stop /\(caller_table_links route ->sender_aligned s msg base /\payment_bag s bs pl rows n bo arr tx log buf msg fence first)) mid r
(fun u v E H=>conj(FrameBridge u v packet stop E (proj1 H))
(fun X=>conj(sender_aligned_keep u v msg base (f_equal(fun z=>gas_cell z msg 16)E) (proj1(proj2 H X)))(BagFrame u v E (proj2(proj2 H X))))) Ev Good I _ _ _).
+ intros ls rt z v en Enter To Ex T Live;destruct(Use _ en z v (or_introl(conj eq_refl (Seed ls rt Enter))) To Ex ltac:(lia) Live (fun _=>conj Align (BagFrame route en eq_refl Bag0)))as(Next & Pz);split;[exact Pz|split;[apply Next;reflexivity|]].
exact(global_word_after _ en z _ (strlit "evm_empty")
(reached_global_word _ _ _ _ _ (reached_trans _ _ _ _ _ _ Outer To) Empty) Ex).
+ intros en z v To Ex T Name (Next & Al) Live;exact(proj2(Use _ en z v (or_intror(conj eq_refl(conj(Name msg Msg)Next))) To Ex ltac:(lia) Live Al)).
+ intros en z v To Output E Ex ((Tables & Catalog) & L & W).
destruct(collision_keeps_registered_packet en z packet v bs pl rows n bo arr tx log buf ws dir floor msg fence first owns _
(or_intror(conj eq_refl eq_refl)) ltac:(lia) (path_mapped _ _ _ _ Mr To) Output E Room Tables Catalog Ex)
as(T & C & K);split;[exact(conj T C)|split].
* intro X;exact(payment_collision_links en z packet v bs tx msg fence first owns _
(or_intror(conj eq_refl eq_refl)) ltac:(lia) (path_mapped _ _ _ _ Mr To) Output E Room Tables Ex (L X)).
* intros a A;exact(eq_trans(K a(Before a A))(W a A)).
- intros post To Ex Output ((Tables & Catalog) & L & W).
destruct(wrapper_results_keep_registered_packet post last packet _ bs pl rows n bo arr tx log buf ws dir floor msg fence first owns _
(fun b len R=>or_introl(Included b len R))(or_intror(conj eq_refl eq_refl)) ltac:(lia)
(path_mapped _ _ _ _ Mr To) Output Room Tables Catalog Ex)as(T & C & K).
split;[exact(conj T C)|split].
* intro X;exact(payment_result_links post last packet _ bs tx msg fence first owns _
(or_intror(conj eq_refl eq_refl)) ltac:(lia) (path_mapped _ _ _ _ Mr To) Output Room Tables Ex (L X)).
* intros a A;exact(eq_trans(K a(Before a A))(W a A)).
Qed.

End Creation.
End QDU.
