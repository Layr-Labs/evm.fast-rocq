From Candidate Require Import ProofBatch0022 ProofBatch0021 ProofBatch0009 ProofBatch0003 ProofBatch0006 ProofBatch0000 ProofBatch0014 ProofBatch0013 ProofBatch0018 ProofBatch0002 ProofBatch0004 ProofBatch0001 ProofBatch0010 ProofBatch0012 ProofBatch0005 ProofBatch0007 ProofBatch0011 ProofBatch0020 ProofBatch0017 ProofBatch0019.
From Galette Require Base Classical.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Guest Require Ast GasLimit.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.

Module Qz2e0.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz1bf Qz50 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz17 Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2de Qz2dd Qz18a.
Lemma potential_memory {F} (s t:state 64 F) n:globals t=globals s ->memory t=memory s ->gas_potential s n ->gas_potential t n.
Proof.
intros G M (ev & rec & fs & E & C & Ch & ->);exists ev,rec,fs;rewrite G;split;[exact E|split;[exact C|split]].
- apply(transport_spill_links s t ev rec fs (fun _=>True) Ch);[intros f I i J;exact Logic.I|intros a _;rewrite M;reflexivity].
- symmetry;apply(total_footprint s t fs (fun _=>True));[intros f I;split;intros j J;exact Logic.I|intros a _;rewrite M;reflexivity].
Qed.
Definition base_handler_layout {F} (s:state 64 F):=forall n,gas_potential s n ->exists ev rec empty reg spill spent tail,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) /\w2n rec+104<=w2n ev /\w2n ev+280<=dimword 64 /\
gas_cell s ev 64=panSem.Word reg /\gas_cell s ev 192=panSem.Word spill /\gas_cell s ev 184=panSem.Word spent /\
(forall i,List.In i [64;184;192] ->memaddrs s(ev+n2w i)%w) /\spill_chain s ev rec ((ev,rec)::tail) /\
handler_stack_layout ev rec tail /\runnable_bit s ev rec=1.
Lemma handler_at_rest {F} (s t:state 64 F) n err ret:
code s=guest_table ->base_handler_layout(state_frame s) ->has_word s(strlit "err")err ->gas_potential s n ->
evaluate(exception_fn,s)=(Some(panSem.Return ret),t) ->exists m,gas_potential t m /\m<n.
Proof.
intros C Ready Err Pot E.
destruct(Ready n (potential_memory s (state_frame s) n eq_refl eq_refl Pot))
as (ev & rec & empty & reg & spill & spent & tail & Ev & Cur & Empty & Sep & Room & R & S & P & Dom & Ch & Layout & On).
assert(Chain:spill_chain s ev rec ((ev,rec)::tail)).
{ apply(transport_spill_links (state_frame s) s ev rec _ (fun _=>True) Ch);[intros f I j J;exact Logic.I|auto]. }
destruct(handler_chain_debit s t ev rec empty err reg spill spent ret tail C Ev Cur Empty Sep Room Err R S P Dom Chain Layout On E) as (m & Next & Less).
assert(Weight:gas_potential s (chain_weight s ((ev,rec)::tail))) by(exists ev,rec,((ev,rec)::tail);auto).
rewrite(potential_determined s n _ Pot Weight);exists m;auto.
Qed.
Import Qz2df.
Theorem invalid_opcode_pays {F} (s t:state 64 F) b n:
code s=guest_table ->base_handler_layout(state_frame s) ->gas_potential s n ->
raises_directly b=true ->failed_frame_call s t b ->exists m,gas_potential t m /\m<n.
Proof.
intros C Layout Initial Invalid (pc & u & z & exn & Run & Handler & End).
set(at_call:=frame_call_state(before_selection s)pc) in *.
set(disp:=dispatch_entry at_call (w2w b)) in *.
assert(Op:has_word disp(strlit "op")(w2w b)) by reflexivity.
pose proof(direct_dispatch_frame disp z b _ exn Op Invalid Run) as Frame.
change(state_frame z=state_frame s) in Frame.
set(caught:=set_var(strlit "err")exn(set_locals(locals at_call)z)) in *.
assert(Cz:code caught=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Run) C)).
assert(Ex:FLOOKUP(locals caught)(strlit "err")=Some exn) by(unfold caught;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(caught_handler_body caught u exn Cz Ex Handler) as (err & ls & fin & rv & _ & Slot & Body & Output).
set(inner:=set_locals ls(dec_clock caught)) in *.
assert(Fr:state_frame inner=state_frame s) by exact Frame.
assert(Entry:gas_potential inner n).
{ apply(potential_memory s inner n (f_equal (@globals 64 F) Fr) (f_equal (@memory 64 F) Fr) Initial). }
assert(Ready:base_handler_layout(state_frame inner)) by(rewrite Fr;exact Layout).
destruct(handler_at_rest inner fin n err rv Cz Ready Slot Entry Body) as (m & Gas & Pay).
exists m;split;[|exact Pay];pose proof(eq_trans End Output) as Final.
exact(potential_memory fin t m (f_equal (@globals 64 F) Final) (f_equal (@memory 64 F) Final) Gas).
Qed.
End Qz2e0.

Module Qz2e1.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz1bf Qz50 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2ce Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz17 Qz2c1.
Import Qz2dc.
Import Qz2dd Qz2e0.
Definition unpriced_spill_case e:=match e with
|opcode_returned b _=>raises_directly b=false /\b<>n2w 0 /\b<>n2w 91
|opcode_failed b _ _=>raises_directly b=false
|frame_cleanup _=>True end.
End Qz2e1.

Module Qz2e2.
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
Import Qza4 Qza3 Qz3 Qz63 Qz1 Qz46 Qz8c Qze5 Qz3c Qz5 Qz17 Qza8 Qz7f Qz4c Qz4d Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzc Qz10 Qz1a4 Qz49 Qz183 Qzdb Qz64 Qz1a5 Qz1a8 Qz1a9 Qz1bd Qz1a7 Qz152.
Import Qz1be Qz90 Qz170 Qz18a Qz11.

Import Qz1bf Qz1c0 Qz131.
Import Qz1c1 Qz50 Qz60.
Import Qz2cd Qz1c2 Qz1c5 Qz2c0 Qz251 Qz250.
Lemma select_else_or_done {F} (s t:state 64 F) g p k:
evaluate(If g mark_frame_done p,s)=(None,t) ->source_work statement_steps (If g mark_frame_done p) s=Some k ->
(t=set_var(strlit "done")(ValWord(n2w 1))s /\k=1+operand_steps g+2) \/
(eval s g=Some(ValWord(n2w 0)) /\exists j,evaluate(p,s)=(None,t) /\source_work statement_steps p s=Some j /\k=1+operand_steps g+j).
Proof.
intros E W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite source_work_unfold in W;cbn [work_layer] in W.
destruct(eval s g) as [[[w]| | ]|] eqn:G;try discriminate E;destruct(negb _) eqn:Br in E,W.
- destruct(assignment_state _ _ _ _ E) as (v & [= <-] & ->);left;split;[reflexivity|injection W as <-;change(1+operand_steps g+(2+0)=1+operand_steps g+2);lia].
- apply Bool.negb_false_iff in Br;apply bool_decide_spec in Br;subst w;right;split;[reflexivity|].
destruct(source_work_total statement_steps p s) as (j & J);rewrite <-source_work_unfold,J in W;exists j.
split;[exact E|split;[exact J|injection W as <-;reflexivity]].
Qed.
Definition zero_guard (equal:bool) key off:=Cmp(if equal then asm.Equal else asm.NotEqual)(gas_load key off)(Const(n2w 0)).
Lemma guard_read_false {F} (s:state 64 F) equal key base off:
FLOOKUP(globals s)key=Some(ValWord base) ->eval s(zero_guard equal key off)=Some(ValWord(n2w 0)) ->
(cell_nat s base off=?0)=negb equal.
Proof.
intros Ptr;unfold zero_guard;cbn [eval];unfold gas_load;cbn [eval];rewrite(gas_address_eval _ _ _ _ Ptr).
cbn [ValWord mem_load mem_load_f is_wf_shape];unfold cell_nat,gas_cell;destruct(classical_dec _);[|discriminate].
destruct(memory s (base+n2w off)%w) as [w];destruct equal;cbn [word_cmp];unfold bool_decide;destruct(decide(w=n2w 0)) as [->|Z];try discriminate;try reflexivity.
intros _;apply N.eqb_neq;intro H;apply Z;rewrite <- (n2w_w2n w) at 1;rewrite H;reflexivity.
Qed.
Lemma selection_flags {F} (s t:state 64 F) k:
evaluate(frame_step_select,s)=(None,t) ->source_work statement_steps frame_step_select s=Some k ->
(t=set_var(strlit "done")(ValWord(n2w 1))s /\(k=9 \/k=16)) \/
forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
runnable_bit s ev rec=1.
Proof.
intros E W;destruct(select_else_or_done _ _ _ _ _ E W) as [(-> & ->)|(Done & j & Next & J & ->)].
- left;split;[reflexivity|left;reflexivity].
- destruct(select_else_or_done _ _ _ _ _ Next J) as [(-> & ->)|(Run & h & More & H & ->)].
+ left;split;[reflexivity|right;reflexivity].
+ right;intros ev rec Ev Rec;unfold runnable_bit;rewrite(guard_read_false s false (strlit "cur_cont") rec 32 Rec Done),(guard_read_false s true (strlit "ev") ev 104 Ev Run);reflexivity.
Qed.
Theorem runnable_or_cleanup {F} (s t:state 64 F) k:
evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some k ->
cleanup_step s t k \/forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
runnable_bit s ev rec=1.
Proof.
intros E W;destruct(scoped_step_work _ _ _ _ _ _ _ E W) as (v & u & n & [= <-] & Body & N & -> & K).
destruct(normal_sequence_work _ _ _ _ _ Body N) as (mid & j & h & Sel & J & Fin & H & ->).
destruct(selection_flags (before_selection s) mid j Sel J) as [(-> & Cases)|Live];[left|right;exact Live].
exists (set_var(strlit "done")(ValWord(n2w 1))(before_selection s)),u,h.
split;[exact Sel|split;[apply Qz159.bind_same|split;[reflexivity|split;[exact Fin|split;[exact H|split;[reflexivity|]]]]]].
change(k=2+(1+j+h)) in K;lia.
Qed.
End Qz2e2.

Module Qz2e3.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz1bf Qz50 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2ce Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz17 Qz2c1.
Import Qz2dc.
Import Qz2dd Qz2e0.
Import Qz2e1 Qz2e2 Qz2b2 Qz2de.
Definition current_chain {F} (s:state 64 F) ev rec tail:=
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\spill_chain s ev rec ((ev,rec)::tail).
Definition basic_geometry {F} (s:state 64 F):=forall ev rec tail,current_chain s ev rec tail ->
w2n ev+280<=dimword 64 /\separated_chain ev rec tail.
Definition exception_geometry {F} (s:state 64 F):=empty_word s /\forall ev rec tail,current_chain s ev rec tail ->
w2n rec+104<=w2n ev /\w2n ev+280<=dimword 64 /\
(forall i,List.In i [64;184;192] ->memaddrs s(ev+n2w i)%w) /\handler_stack_layout ev rec tail.
Definition dispatch_flags {F} (s:state 64 F):=forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->runnable_bit s ev rec=1.
Lemma basic_geometry_active {F} (s:state 64 F):dispatch_flags s ->basic_geometry s ->active_spill_layout s.
Proof.
intros Flags Geo ev rec tail E R Ch;destruct(Geo ev rec tail (conj E(conj R Ch))) as [Room Sep];auto.
Qed.
Lemma exception_geometry_active {F} (s:state 64 F):dispatch_flags s ->exception_geometry s ->base_handler_layout s.
Proof.
intros Flags ((empty & Emp) & Geo) n Pot;destruct(potential_head s n Pot) as (ev & rec & tail & E & R & Ch & W).
destruct(Geo ev rec tail (conj E(conj R Ch))) as (Sep & Room & Dom & Stack).
destruct(gas_cell s ev 64) as [reg] eqn:Reg;destruct(gas_cell s ev 192) as [spill] eqn:Sp;destruct(gas_cell s ev 184) as [spent] eqn:Spent.
exists ev,rec,empty,reg,spill,spent,tail;repeat first [assumption|split|exact(Flags ev rec E R)].
Qed.
End Qz2e3.

Module Qz2e4.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz1bf Qz50 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2ce Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz17 Qz2c1.
Import Qz2dc.
Import Qz2dd Qz2e0.
Import Qz2e1 Qz2e2 Qz2b2 Qz2de.
Import alignment.

Import Parameters SourceSemantics.
Import Qz46 Qze5 Qz2e3 Qz2da.
Lemma scalar_frame_access {F} (s:state 64 F) parent i:
mapped s ->frame_record parent ->i<280 ->i mod 8=0 ->memaddrs s(parent+n2w i)%w.
Proof.
intros [_ D] (Low & Hi & Al) Off Div;rewrite D.
change (2952790016<=w2n parent) in Low;change (w2n parent+280<=2965299200) in Hi.
apply aligned_iff in Al;change (w2n parent mod 8=0) in Al.
pose proof (frame_slot_offset parent i ltac:(change (dimword 64) with 18446744073709551616;lia)) as Addr.
unfold ordinaryDomain;apply pan_globalsProof.in_addresses;exists ((w2n parent+i-sourceBase)/8);split.
- change ((parent+n2w i)%w=(n2w sourceBase+n2w ((w2n parent+i-sourceBase)/8)*n2w 8)%w).
rewrite word_mul_n2w,word_add_n2w;rewrite <-(n2w_w2n (parent+n2w i)%w) at 1;rewrite Addr;f_equal;unfold sourceBase;lia.
- change ((w2n parent+i-2701131776)/8<3888119741);lia.
Qed.
Definition separated_records (ev rec:word 64) tail:=
frame_record ev /\w2n rec+104<=w2n ev /\chain_footprint tail (fun a=>outside_live_frame ev a /\w2n rec+104<=w2n a).
Definition frame_chain_layout {F} (s:state 64 F):=forall ev rec tail,current_chain s ev rec tail ->separated_records ev rec tail.
Lemma footprint_implies fs (P Q:word 64->Prop):(forall a,P a->Q a) ->chain_footprint fs P ->chain_footprint fs Q.
Proof.
intros Imp Chain f In;destruct(Chain f In) as [E R];split;intros i I;apply Imp;[apply E|apply R];exact I.
Qed.
Lemma placed_basic ev rec tail:separated_records ev rec tail ->w2n ev+280<=dimword 64 /\separated_chain ev rec tail.
Proof.
intros ((_ & End & _) & Below & Stack);change(w2n ev+280<=2965299200) in End.
assert(Room:w2n ev+280<=dimword 64) by(change(dimword 64) with 18446744073709551616;lia).
split;[exact Room|split].
- intros i I;left;assert(i<=40) by(cbn [record_offsets List.In] in I;intuition lia);rewrite frame_slot_offset by lia;lia.
- refine(footprint_implies _ _ _ _ Stack);intros a H;exact(proj1 H).
Qed.
Lemma placed_exception {F} (s:state 64 F):mapped s ->empty_word s ->frame_chain_layout s ->exception_geometry s.
Proof.
intros M Empty L;split;[exact Empty|intros ev rec tail Ch].
pose proof(L _ _ _ Ch) as Place;pose proof(proj1(placed_basic _ _ _ Place)) as Room;destruct Place as (Frame & Bound & Stack).
split;[exact Bound|split;[exact Room|split]].
- intros i In;apply(scalar_frame_access s ev i M Frame);destruct In as [<-|[<-|[<-|[]]]];vm_compute;congruence.
- unfold handler_stack_layout;refine(footprint_implies _ _ _ _ Stack);intros a (Sep & Above);split.
+ intros i I;apply(separated_live_slot ev a i Sep Room);cbn [List.In] in I;intuition lia.
+ intro Eq;subst a;rewrite frame_slot_offset in Above by lia;lia.
Qed.
End Qz2e4.

Module Qz2e5.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz1bf Qz50 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Theorem handler_preserves_placed_chain {F} (s t:state 64 F) ev rec tail err ret:
mapped s ->empty_word s ->current_chain s ev rec tail ->separated_records ev rec tail ->
has_word s(strlit "err")err ->evaluate(exception_fn,s)=(Some(panSem.Return ret),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)+runnable_bit s ev rec<=chain_weight s ((ev,rec)::tail).
Proof.
intros M [empty Empty] (Ev & Rec & Ch) Place Err Run.
pose proof (proj1 M) as C;pose proof(proj1(placed_basic _ _ _ Place)) as Room.
destruct Place as (Frame & Sep & Anc).
assert(Dom:forall i,List.In i [64;184;192] ->memaddrs s(ev+n2w i)%w).
{ intros i In;apply(scalar_frame_access _ _ _ M Frame);destruct In as [<-|[<-|[<-|[]]]];vm_compute;congruence. }
destruct(gas_cell s ev 64) as [reg] eqn:R;destruct(gas_cell s ev 192) as [spill] eqn:S;destruct(gas_cell s ev 184) as [spent] eqn:P.
pose proof(frame_slot_read s ev 64 reg Ev (Dom 64 ltac:(cbn;auto)) R) as Left.
pose proof(frame_slot_read s ev 192 spill Ev (Dom 192 ltac:(cbn;auto)) S) as Debt.
pose proof(handler_writes_only s t ev rec empty err reg spill spent ret C Ev Rec Empty Sep Room Err Left Debt P (Dom 64 ltac:(cbn;auto)) (Dom 184 ltac:(cbn;auto)) Run) as Safe.
destruct(handler_stops_pc s t ev rec ret C Ev Rec Run) as (Et & Ct & Off).
assert(Head:forall i,List.In i link_offsets ->gas_cell t rec i=gas_cell s rec i).
{ intros i In;unfold gas_cell;apply Safe;split.
+ intros j J Eq;apply(f_equal w2n) in Eq;destruct In as [<-|[<-|[<-|[<-|[]]]]];destruct J as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !frame_address in Eq by lia;lia.
+ intros Eq;apply(f_equal w2n) in Eq;destruct In as [<-|[<-|[<-|[<-|[]]]]];rewrite !frame_address in Eq by lia;lia.
}
assert(Tail:chain_footprint tail (fun a=>memory t a=memory s a)).
{ refine(footprint_implies _ _ _ _ Anc);intros a (Outside & Above);apply Safe;split.
- intros i I;apply(separated_live_slot ev a i Outside Room);cbn [List.In] in I;intuition lia.
- intro Eq;subst a;rewrite frame_slot_offset in Above by lia;lia. }
split.
- split;[exact Et|split;[exact Ct|]].
apply(transport_spill_links s t ev rec _ (fun a=>memory t a=memory s a) Ch);[|auto].
intros f [<-|I] i J;[exact(Head i J)|apply(proj2(Tail f I));destruct J as [<-|[<-|[<-|[<-|[]]]]];cbv [record_offsets List.In];tauto].
- change(frame_weight t (ev,rec)+chain_weight t tail+runnable_bit s ev rec<=frame_weight s (ev,rec)+chain_weight s tail).
rewrite(total_footprint _ _ _ _ Tail (fun a H=>H));unfold frame_weight;cbn [fst snd];rewrite Off.
pose proof(handler_spendable_bound s t ev rec empty err reg spill spent ret C Ev Rec Empty Sep Room Err Left Debt P (Dom 64 ltac:(cbn;auto)) (Dom 184 ltac:(cbn;auto)) Run) as Bound.
rewrite <-(measured_fields s ev _ _ R S) in Bound;unfold spendable in Bound;lia.
Qed.
End Qz2e5.

Module Qz2e6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz2a7 Qz2a8.
Import Qz17.
Import Qz2aa.
Lemma copies_keep_other (fs:list(N*N)) (e msg a:word 64) mem:
(forall d i,List.In(d,i)fs ->a<>(e+n2w d)%w) ->copy_fields_memory e msg fs mem a=mem a.
Proof.
revert mem;induction fs as [|[d i] rest IH];intros mem Sep;[reflexivity|].
change(copy_fields_memory e msg rest (fun x=>if decide(x=(e+n2w d)%w) then mem(msg+n2w i)%w else mem x) a=mem a).
rewrite IH by(intros d' i' In;apply(Sep d' i');right;exact In).
destruct(decide _);[exfalso;apply(Sep d i (or_introl eq_refl));assumption|reflexivity].
Qed.
Theorem header_release_context {F} (s t:state 64 F) e msg sm fm ret:
code s=guest_table ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
has_word s(strlit "mem_mark")fm ->gas_cell s e 208=panSem.Word sm ->w2n e+280<=dimword 64 ->
evaluate(frame_memory_binding,s)=(Some(panSem.Return ret),t) ->
exists u last,gas_cell u e 208=panSem.Word sm /\gas_cell u e 224=panSem.Word fm /\
gas_cell u e 192=gas_cell s e 192 /\(mapped s ->mapped u) /\has_word u(strlit "e") e /\has_word u(strlit "msg")msg /\header_arena_change s u /\
(forall addr,(w2n addr<w2n e \/w2n e+280<=w2n addr) ->memory u addr=memory s addr) /\
t=leave_local s last(strlit "mem") /\evaluate(after_header,u)=(Some(panSem.Return ret),last).
Proof.
intros C De Sr Mark Stack Bounds E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & last & A & L & Call & Body & Finish).
injection A as <-;unfold lookup_code in L;rewrite C in L.
assert (Fn:FLOOKUP guest_table (strlit "frame_mem_alloc")=Some([(strlit "n",One)],(function_body guestFn_frame_mem_alloc,One))) by (vm_compute;reflexivity).
rewrite Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof (evaluate_code_invariant _ _ _ _ E) as Ct;pose proof (proj1 (evaluate_invariants _ _ _ _ E)) as Dt.
apply ordered_frame_mem_return in Call;[|exact C];destruct Call as (p & q & -> & Prev & M & Gl & sp & High & Order).
lazymatch type of Body with evaluate(_,?st)=_=>set (entry:=st) in Body end.
assert (Bind:has_word entry (strlit "e") e /\ has_word entry (strlit "msg") msg /\ has_word entry (strlit "mem_mark") fm /\ has_word entry (strlit "mem") p)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Bind as (De0 & Sr0 & Mk & Mp).
destruct(return_after_store _ _ _ _ _ _ Body) as (v & Put & T1).
destruct(store_keeps_bindings _ _ _ _ Put) as [Lv Gv].
destruct(stored_word entry v _ (local_arg "mem_mark") _ fm (increment_eval _ _ _ (n2w 224) De0) Mk Put) as (_ & W224 & Ov).
assert (Dev:has_word v (strlit "e") e /\ has_word v (strlit "mem") p) by (unfold has_word;rewrite Lv;auto).
destruct Dev as (Dev & Pv).
destruct (header_setup_store 24 (local_arg "mem") _ _ _ e p ret Dev Pv T1) as (w & Lw & Gw & Ow & T2).
assert (Dew:has_word w (strlit "e") e) by (unfold has_word;rewrite Lw;exact Dev).
destruct (header_setup_store 40 (panLang.Const(n2w 1024)) _ _ _ e (n2w 1024) ret Dew eq_refl T2) as (y & Ly & Gy & Oy & T3).
assert (Keys:has_word y (strlit "e") e /\ has_word y (strlit "msg") msg) by (unfold has_word;rewrite Ly,Lw,Lv;auto).
destruct Keys as [DeY SrY].
change(evaluate(copied_header,y)=(Some(panSem.Return ret),last)) in T3;rewrite actual_header_copies in T3.
destruct(message_copies_run header_offsets after_header y last e msg ret DeY SrY T3) as (u & Lu & Gu & Mu & Tail).
assert(Off:forall i,i<=232 ->w2n(e+n2w i)%w=w2n e+i) by(intros;apply frame_slot_offset;lia).
assert(DistinctSlots:forall a b,a<=232 ->b<=232 ->a<>b ->(e+n2w a)%w<>(e+n2w b)%w)
by(intros a b Ha Hb N Eq;apply(f_equal w2n) in Eq;rewrite !Off in Eq by lia;lia).
assert(C208:gas_cell y e 208=panSem.Word sm).
{ unfold gas_cell in *;rewrite Oy,Ow,Ov by(apply DistinctSlots;lia);change(memory z (e+n2w 208)%w=panSem.Word sm);rewrite M;exact Stack. }
assert(C224:gas_cell y e 224=panSem.Word fm).
{ unfold gas_cell;rewrite Oy,Ow by(apply DistinctSlots;lia);exact W224. }
assert(K:forall j,j=208 \/j=224 \/j=192 ->memory u(e+n2w j)%w=memory y(e+n2w j)%w).
{ intros j J;rewrite Mu;apply copies_keep_other;intros d i In.
cbn [header_offsets List.In] in In;destruct In as [H|[H|[H|[H|[]]]]];injection H as <- <-;apply DistinctSlots;lia. }
assert(Map:mapped s ->mapped u).
{ intros [Code Dom];rewrite Finish in Ct,Dt;change(code last=code s) in Ct;change(memaddrs last=memaddrs s) in Dt.
pose proof(evaluate_code_invariant _ _ _ _ Tail) as Lc;pose proof(proj1(evaluate_invariants _ _ _ _ Tail)) as Ld;split;congruence. }
assert(Change:header_arena_change s u) by(exists q,sp;rewrite Gu,Gy,Gw,Gv;repeat split;assumption).
assert(Far:forall a,(w2n a<w2n e \/w2n e+280<=w2n a) ->memory u a=memory s a).
{ intros a Outside;assert(Diff:forall n,n<=224 ->a<>(e+n2w n)%w) by(intros n Lim Eq;subst a;rewrite Off in Outside by lia;lia).
rewrite Mu,copies_keep_other.
- rewrite Oy,Ow,Ov by(apply Diff;lia);exact(f_equal(fun m=>m a) M).
- intros d i In;cbn [header_offsets List.In] in In;destruct In as [H|[H|[H|[H|[]]]]];injection H as <- <-;apply Diff;lia. }
exists u,last;repeat first[assumption|split];try solve[unfold has_word;rewrite Lu;assumption].
- unfold gas_cell;rewrite K by auto;exact C208.
- unfold gas_cell;rewrite K by auto;exact C224.
- unfold gas_cell;rewrite K by auto;rewrite Oy,Ow,Ov by(apply DistinctSlots;lia);exact(f_equal(fun m=>m (e+n2w 192)%w) M).
Qed.
End Qz2e6.

Module Qz2e7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import Qz3 Qz5 Qz1 Qz63 Qz49 Qz2a6 Qz2ad Qz2ae Qz17 Qz70 Qz51 Qz52 Qz31 Qz96 Qz7f Qze5 Qz4d Qz199 Qz2a7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz46 Qz2af Qz4c Qzdb.
Import Qz180 Qz196 Qzd7.
Import Qz2b2.
Definition release_slot (e a:word 64):= w2n e+280<=dimword 64 /\(a=(e+n2w 208)%w \/a=(e+n2w 224)%w \/a=(e+n2w 192)%w).
Lemma slot_above e a:release_slot e a ->w2n e<=w2n a.
Proof. intros (Room & [->|[->| ->]]);rewrite frame_slot_offset by lia;lia. Qed.
Definition tail_keeps_marks {F} keys (p:prog 64):=forall (s t:state 64 F) fp e a ret,
mapped s ->scratch_below s fp e ->empty_word s ->has_word s (strlit "e") e ->
word_locals keys s ->release_slot e a ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Lemma mark_field_tail {F} keys off rhs p: (w2n off<280 /\w2n off<>208 /\w2n off<>224 /\w2n off<>192) ->scalar_field keys rhs ->@tail_keeps_marks F keys p ->
@tail_keeps_marks F keys (Seq(Store(Qz1.increment(strlit "e")off)rhs)p).
Proof.
intros Off Field Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(return_after_store _ _ _ _ _ _ Run) as (u & Store & Tail).
destruct(stored_value _ _ _ _ Store) as (v & V).
destruct(scalar_field_value _ _ _ _ K Empty Field V) as (w & ->).
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ _ off Ptr) V Store) as (_ & _ & Other).
destruct(store_keeps_bindings _ _ _ _ Store) as (L & G).
rewrite(Next u t fp e a ret (mapped_preserved _ _ _ _ Store M)
ltac:(unfold scratch_below;rewrite G;exact Ar) ltac:(unfold empty_word;rewrite G;exact Empty)
ltac:(unfold has_word;rewrite L;exact Ptr) ltac:(unfold word_locals,has_word;rewrite L;exact K) Sep Tail).
apply Other;destruct Sep as (Room & [->|[->| ->]]);intro Eq;apply(f_equal w2n) in Eq;unfold word_add in Eq;rewrite !w2n_n2w in Eq;rewrite !N.mod_small in Eq;cbn in Eq;lia.
Qed.

Lemma returned_mark_field_tail {F} keys k f args p (s u last:state 64 F) vs pc ls sh fp e a ret v :
k<>strlit "e" ->@frame_effect F f args ->@tail_keeps_marks F (k::keys) p ->
mapped s ->scratch_below s fp e ->empty_word s ->has_word s (strlit "e") e ->
word_locals keys s ->release_slot e a ->extra.OPT_MMAP(eval s) args=Some vs ->
lookup_code(code s) f vs=Some(pc,(ls,sh)) -> evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->
evaluate(p,set_var k v (set_locals(locals s)u))=(Some(panSem.Return ret),last) ->memory last a=memory s a.
Proof.
intros Diff Call Next M Ar Empty Ptr K Sep V L B Tail.
destruct(Call s u vs pc ls sh fp e a v M Ar Empty (slot_above _ _ Sep) V L B) as (Au & Eu & Mem & w & ->).
set(st:=set_var k (ValWord w)(set_locals(locals s)u)) in *.
assert(Ke:has_word st (strlit "e") e) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact Ptr).
assert(Kw:word_locals (k::keys) st).
{ intros key H;unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _) as [Eq|D];[exists w;reflexivity|destruct H as [Eq|In];[congruence|exact(K key In)]]. }
exact(eq_trans(Next st last fp e a ret (mapped_preserved _ _ _ _ B M) Au Eu Ke Kw Sep Tail) Mem).
Qed.
Lemma bind_mark_field_tail {F} keys k f args p:k<>strlit "e" ->@frame_effect F f args ->
@tail_keeps_marks F (k::keys) p ->@tail_keeps_marks F keys (DecCall k One f args p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & v & u & last & V & L & B & Tail & ->).
exact(returned_mark_field_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Tail).
Qed.
Lemma assign_mark_field_tail {F} keys k f args p:k<>strlit "e" ->@frame_effect F f args ->
@tail_keeps_marks F (k::keys) p ->@tail_keeps_marks F keys (Seq(Call(Some(Some(Local,k),None))f args)p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
set(c:=panLang.Call(Some(Some(Local,k),None))f args:prog 64) in *.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(c,s)) as [[r|] u] eqn:A;[injection Run as -> ->;exfalso;exact(frame_statement_exit c eq_refl _ _ _ A)|].
unfold c in A;rewrite evaluate_eqn in A;cbn [evaluate_body] in A.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:V in A;[|discriminate A].
destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L in A;[|discriminate A].
destruct(clock s=?0) in A;[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(pc,set_locals ls(dec_clock s))) as [[r|] mid] eqn:B in A;try destruct r;try discriminate A.
destruct(negb _) in A;[discriminate A|];destruct(is_valid_value _ _ _ _) in A;[injection A as <-|discriminate A].
exact(returned_mark_field_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Run).
Qed.
Theorem frame_tail_keeps_marks {F}:@tail_keeps_marks F [strlit "msg"] after_bitmap.
Proof.
apply(bind_mark_field_tail _ (strlit "logs") _ _ _ ltac:(discriminate) (@list_effect F)).
do 3 (apply mark_field_tail;[vm_compute;intuition discriminate|cbn;auto 10|]).
apply(bind_mark_field_tail _ (strlit "del") _ _ _ ltac:(discriminate) (@table_effect F)).
do 3 (apply mark_field_tail;[vm_compute;intuition discriminate|cbn;auto 10|]).
apply(bind_mark_field_tail _ (strlit "acc_n") _ _ _ ltac:(discriminate) (@count_effect F _)).
apply mark_field_tail;[vm_compute;intuition discriminate|cbn;auto|].
apply(assign_mark_field_tail _ (strlit "acc_n") _ _ _ ltac:(discriminate) (@count_effect F _)).
do 4 (apply mark_field_tail;[vm_compute;intuition discriminate|cbn;auto 10|]).
intros s t fp e a ret M Ar Empty Ptr K Sep Run;apply return_local_state in Run;subst;reflexivity.
Qed.
End Qz2e7.

Module Qz2e8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz2a7 Qz2a8.
Import Qz2ac Qz2a9 Qz2ab.
Definition after_bitmap:=match after_header with DecCall _ _ _ _ (Seq _ tail)=>tail|_=>panLang.Skip end.
Import Qz17.
Import Qz2e7 Qz2b2 Qz2af.
Theorem returned_frame_fields_kept {F} (s t:state 64 F) e msg fp sp len ret :
mapped s ->empty_word s ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n e ->w2n e+280<=dimword 64 ->
gas_cell s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
evaluate(after_header,s)=(Some(panSem.Return ret),t) ->
forall i,i=208 \/i=224 \/i=192 ->gas_cell t e i=gas_cell s e i.
Proof.
intros Map Empty De Sr Fp Sp Order Below Room Len Fit E;pose proof(proj1 Map) as C.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & last & Args & L & Call & Tail & ->).
change (extra.OPT_MMAP (eval s) [panLang.Load One (source_slot 112);panLang.Load One (source_slot 120)]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;destruct (eval s (panLang.Load One (source_slot 112))) as [codeval|] in Args;try discriminate Args.
cbn [eval] in Args;unfold source_slot in Args;rewrite (increment_eval s _ _ (n2w 120) Sr) in Args;cbn [ValWord mem_load mem_load_f is_wf_shape] in Args.
destruct (classical_dec _) as [Accessible|] in Args;try discriminate Args;unfold gas_cell in Len;rewrite Len in Args;injection Args as <-.
assert (Fn:FLOOKUP guest_table (strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(function_body guestFn_compute_jumpdests,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set (entry:=st) in Call end.
destruct (compute_jumpdest_footprint entry z len fp sp rv C ltac:(reflexivity) Fit Fp Sp Order Call)
as (bm & -> & Low & Size & Gl & Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set (next:=st) in Tail end.
assert (Ptrs:has_word next (strlit "e") e /\ has_word next (strlit "msg") msg /\ has_word next (strlit "jd") bm)
by (unfold next,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Ptrs as [En [Mn Jd]];destruct (return_after_store _ _ _ _ _ _ Tail) as (u & Put & End).
destruct (stored_word next u _ (local_arg "jd") _ bm (increment_eval next _ _ (n2w 80) En) Jd Put) as (_ & New & Other).
destruct (store_keeps_bindings _ _ _ _ Put) as (Lu & Gu).
assert(Ar:scratch_below u fp e).
{ exists bm;rewrite Gu;change(globals next) with (globals z);rewrite Gl,!FLOOKUP_UPDATE;repeat split;assumption || reflexivity || lia. }
assert(Em:empty_word u).
{ destruct Empty as [v V];exists v;rewrite Gu;change(globals next) with (globals z);rewrite Gl,FLOOKUP_UPDATE;exact V. }
assert(Eu:has_word u (strlit "e")e) by(unfold has_word;rewrite Lu;exact En).
assert(K:word_locals [strlit "msg"] u) by(intros k [<-|[]];exists msg;unfold has_word;rewrite Lu;exact Mn).
assert(MapU:mapped u) by(exact(mapped_preserved _ _ _ _ Put (mapped_preserved _ _ _ _ Call Map:mapped next))).
intros i I;assert(Slot:release_slot e (e+n2w i)%w) by(split;[exact Room|destruct I as [->|[->| ->]];auto]).
unfold gas_cell;change(memory last (e+n2w i)%w=memory s(e+n2w i)%w).
rewrite(frame_tail_keeps_marks u last fp e _ ret MapU Ar Em Eu K Slot End),Other.
- change(memory z(e+n2w i)%w=memory s(e+n2w i)%w);apply Mem;right;rewrite frame_slot_offset by lia;lia.
- intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
Theorem returned_frame_marks {F} (s t:state 64 F) e msg fp sp len sm fm ret :
mapped s ->empty_word s ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n e ->w2n e+280<=dimword 64 ->
gas_cell s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
gas_cell s e 208=panSem.Word sm ->gas_cell s e 224=panSem.Word fm ->
evaluate(after_header,s)=(Some(panSem.Return ret),t) ->
gas_cell t e 208=panSem.Word sm /\gas_cell t e 224=panSem.Word fm.
Proof.
intros M Em E S Fp Sp O B Room Len Fit A B' Run.
pose proof(returned_frame_fields_kept _ _ _ _ _ _ _ _ M Em E S Fp Sp O B Room Len Fit Run) as K.
rewrite !K by auto;auto.
Qed.
End Qz2e8.

Module Qz2e9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz2a7 Qz2a8.
Import Qz2aa Qz29a.
Import Qz17.
Import Qz2b0 Qz2e6 Qz2e8 Qz2b2.
Import Qz29c Qz29b.
Lemma fresh_frame_spill_zero {F} (s z:state 64 F) base pc ls sh value:
code s=guest_table ->lookup_code(code s)(strlit "memzero")[ValWord base;ValWord(n2w 280)]=Some(pc,(ls,sh)) ->
aligned 3 base ->w2n base+280<=dimword 64 ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->gas_cell z base 192=panSem.Word(n2w 0).
Proof.
intros C L A Room E;unfold lookup_code in L;rewrite C,memzero_lookup_region in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
refine(zeroed_word_range 280 _ z base value ltac:(vm_compute;reflexivity) eq_refl _ _ A Room E 24 ltac:(vm_compute;reflexivity)).
all:unfold has_word;change(locals(set_locals _ _)) with (FEMPTY |+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w 280)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz2e9.

Module Qz2ea.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz2a7 Qz2a8.
Import Qz2aa Qz29a.
Import Qz17.
Import Qz2b0 Qz2e6 Qz2e8 Qz2b2.
Import Qz2e9.
Theorem initialized_tail_marks_and_spill {F} (s t:state 64 F) e msg sm fm len ret:
mapped s ->empty_word s ->child_arena s e ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
has_word s(strlit "stack_mark")sm ->has_word s(strlit "mem_mark")fm ->
aligned 3 e ->w2n e+280<=dimword 64 ->(w2n msg+176<=w2n e \/w2n e+280<=w2n msg) ->w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->evaluate(frame_constructor_tail,s)=(Some(panSem.Return ret),t) ->
gas_cell t e 208=panSem.Word sm /\gas_cell t e 224=panSem.Word fm /\gas_cell t e 192=panSem.Word(n2w 0).
Proof.
intros Map Empty Arena De Sr Sm Fm Align Bounds Sep Room Len Fit E;pose proof(proj1 Map) as C.
destruct (call_then_return _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & A & L & Clear & Body).
cbn [extra.OPT_MMAP eval] in A;rewrite De in A;injection A as <-.
pose proof(fresh_frame_spill_zero _ _ _ _ _ _ _ C L Align Bounds Clear) as Fresh.
destruct (clear_word_call s z 280 e _ _ _ _ ltac:(vm_compute;reflexivity) eq_refl C L Align ltac:(lia) Clear) as (Gz & Clean).
pose proof (evaluate_code_invariant _ _ _ _ Clear) as Cz.
change (code z=code s) in Cz.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (args & pc2 & ls2 & sh2 & ptr & v & endstate & A2 & L2 & Alloc & Stores & ->).
change (Some[ValWord(n2w 1024)]=Some args) in A2;injection A2 as <-.
unfold lookup_code in L2;change (code (set_locals (locals s) z)) with (code z) in L2;rewrite Cz,C,scratch_lookup_sized in L2.
destruct (_ && _)%bool in L2;[injection L2 as <- <- <-|discriminate L2].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cv.
apply (scratch_sized_return (n2w 1024) _ _ _) in Alloc;[|exact (eq_trans Cz C)|reflexivity].
destruct Alloc as (hi & low & Hi & Low & Avail & Cap & -> & Mem & Gl).
set (stack:=scratch_base (n2w 1024) hi) in *.
lazymatch type of Stores with evaluate(_,?st)=_=>set (entry:=st) in Stores end.
assert (Keys:has_word entry (strlit "e") e /\ has_word entry (strlit "msg") msg /\
has_word entry (strlit "mem_mark") fm /\ has_word entry (strlit "stack_mark") sm /\ has_word entry (strlit "stk") stack)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as (De0 & Sr0 & Fm0 & Sm0 & Stk).
destruct(return_after_store _ _ _ _ _ _ Stores) as (x & Put & T1).
destruct(store_keeps_bindings _ _ _ _ Put) as [Lx Gx].
destruct(stored_word entry x _ (local_arg "stack_mark") _ sm (increment_eval _ _ _ (n2w 208) De0) Sm0 Put) as (_ & W208 & Ox).
assert (Kx:has_word x (strlit "e") e /\ has_word x (strlit "stk") stack) by (unfold has_word;rewrite Lx;auto).
destruct Kx as [Ex Sx].
destruct (header_setup_store 8 (local_arg "stk") _ _ _ e stack ret Ex Sx T1) as (y & Ly & Gy & Oy & T2).
assert (Ey:has_word y (strlit "e") e) by (unfold has_word;rewrite Ly;exact Ex).
destruct (header_setup_store 232 (panLang.Const(n2w 32)) _ _ _ e (n2w 32) ret Ey eq_refl T2) as (w & Lw & Gw & Ow & Tail).
assert (Keys:has_word w (strlit "e") e /\ has_word w (strlit "msg") msg /\ has_word w (strlit "mem_mark") fm)
by (unfold has_word;rewrite Lw,Ly,Lx;auto).
destruct Keys as (Ew & Sw & Fw).
assert(Cell:gas_cell w e 208=panSem.Word sm).
{ unfold gas_cell;rewrite Ow,Oy;[exact W208|..];intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
assert (Cw:code w=guest_table).
{ pose proof (evaluate_code_invariant _ _ _ _ Tail) as Last.
pose proof (evaluate_code_invariant _ _ _ _ Stores) as Earlier.
rewrite Last in Earlier;exact (eq_trans Earlier (eq_trans Cv (eq_trans Cz C))). }
assert (Far:forall a,(w2n a<w2n e \/w2n e+280<=w2n a) -> memory w a=memory s a).
{ intros a Above;rewrite Ow,Oy,Ox;[|..];try solve [intro Eq;subst a;rewrite !frame_slot_offset in Above by lia;lia].
change (memory v a=memory s a);rewrite Mem;apply Clean;exact Above. }
assert(Mw:mapped w) by(exact(mapped_backward _ _ _ _ Tail (mapped_preserved _ _ _ _ E Map))).
destruct(header_release_context _ _ _ _ _ _ _ Cw Ew Sw Fw Cell Bounds Tail)
as (u & last & R208 & R224 & U192 & MapU & Eu & Mu & (q & sp & Gu & Spw & Order) & Out & -> & End).
assert(Au:child_arena u e).
{ destruct Arena as (oldfp & oldsp & Gfp & Gsp & Ordered & Below).
change (FLOOKUP (globals z) (strlit "scratch_ptr")=Some(ValWord hi)) in Hi.
change (FLOOKUP (globals z) (strlit "frame_mem_ptr")=Some(ValWord low)) in Low.
rewrite Gz,Gsp in Hi;injection Hi as <-;rewrite Gz,Gfp in Low;injection Low as <-.
specialize (Cap Ordered);change (w2n stack+1024<=w2n oldsp) in Cap.
assert (Gs:globals w=globals z |+ (strlit "scratch_ptr",ValWord stack)) by (rewrite Gw,Gy,Gx;exact Gl).
rewrite Gs,FLOOKUP_UPDATE in Spw;injection Spw as <-.
exists q,stack;rewrite Gu,!FLOOKUP_UPDATE,Gs,FLOOKUP_UPDATE;repeat split;try reflexivity;lia. }
assert(EmptyU:empty_word u).
{ destruct Empty as [v0 V0];exists v0;rewrite Gu,FLOOKUP_UPDATE,Gw,Gy,Gx;change(globals entry) with (globals v);rewrite Gl,FLOOKUP_UPDATE;change(globals (set_locals _ (dec_clock _))) with (globals z);rewrite Gz;exact V0. }
assert(Outside:w2n(msg+n2w 120)%w<w2n e \/w2n e+280<=w2n(msg+n2w 120)%w) by(rewrite frame_slot_offset by lia;lia).
assert(LenU:gas_cell u msg 120=panSem.Word len) by(unfold gas_cell;rewrite Out,Far by exact Outside;exact Len).
destruct Au as (lowF & hiF & Fptr & Sptr & Ord & Bound).
assert(W192:gas_cell w e 192=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite Ow,Oy,Ox;[change(memory v (e+n2w 192)%w=panSem.Word(n2w 0));rewrite Mem;exact Fresh|..];
intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
pose proof(returned_frame_fields_kept _ _ _ _ _ _ _ _ (MapU Mw) EmptyU Eu Mu Fptr Sptr Ord Bound Bounds LenU Fit End) as K.
change(gas_cell last e 208=panSem.Word sm /\gas_cell last e 224=panSem.Word fm /\gas_cell last e 192=panSem.Word(n2w 0)).
rewrite !K by auto;rewrite U192;auto.
Qed.
End Qz2ea.

Module Qz2eb.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz2a7 Qz2a8.
Import Qz2aa Qz29a.
Import Qz17.
Import Qz2b0 Qz2ea Qz2b2.
Theorem frame_new_marks_and_spill {F} (s t:state 64 F) msg fp sp len ret:
mapped s ->empty_word s ->has_word s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\w2n fp<=w2n child /\w2n child+280<=w2n sp /\
gas_cell t child 208=panSem.Word sp /\gas_cell t child 224=panSem.Word fp /\gas_cell t child 192=panSem.Word(n2w 0).
Proof.
intros Map Empty Msg Fp Sp Order Sep Bound Len Fit E;pose proof(proj1 Map) as C.
assert (SM:FLOOKUP (code s) (strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One))) by (rewrite C;vm_compute;reflexivity).
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & m & u & last & Args & Look & M & Tail & ->).
injection Args as <-;pose proof (mark_keeps_memory s _ _ _ _ _ _ _ SM Look M) as Mu.
destruct (mark_binding_return _ _ _ _ _ _ _ _ _ SM Sp Look M) as (Gu & Cu & ->).
destruct (returned_bind_state _ _ _ _ _ _ _ _ Tail) as (vs & pc' & ls' & sh' & m & v & last' & Args & Look' & M' & Tail' & ->).
injection Args as <-.
lazymatch type of Look' with lookup_code (code ?st) _ _=_=>set (mid:=st) in Look' end.
assert (FM:FLOOKUP (code mid) (strlit "frame_mem_mark")=Some([],(panLang.Return(Var Global(strlit "frame_mem_ptr")),One))) by (change (code mid) with (code u);rewrite Cu,C;vm_compute;reflexivity).
pose proof (mark_keeps_memory mid _ _ _ _ _ _ _ FM Look' M') as Mv.
assert (FpM:FLOOKUP (globals mid) (strlit "frame_mem_ptr")=Some(ValWord fp)) by (change (globals mid) with (globals u);rewrite Gu;exact Fp).
destruct (mark_binding_return _ _ _ _ _ mid _ _ _ FM FpM Look' M') as (Gv & Cv & ->).
destruct (returned_bind_state _ _ _ _ _ _ _ _ Tail') as (vs & pc'' & ls'' & sh'' & ptr & z & last'' & Args & Look'' & Alloc & Rest & ->).
injection Args as <-;change (code v=code u) in Cv.
unfold lookup_code in Look'';change (code (set_var _ _ _)) with (code v) in Look'';rewrite Cv,Cu,C,scratch_lookup_sized in Look''.
destruct (_ && _)%bool in Look'';[injection Look'' as <- <- <-|discriminate Look''].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cz.
apply (scratch_sized_return (n2w 280) _ _ _) in Alloc;[|exact (eq_trans Cv (eq_trans Cu C))|reflexivity].
destruct Alloc as (p & low & S0 & F0 & Above & Room & -> & Mz & Gz).
change (globals v=globals u) in Gv.
cbn [set_var set_locals globals dec_clock set_clock] in S0,F0;rewrite Gv,Gu,Sp in S0;rewrite Gv,Gu,Fp in F0;injection S0 as <-;injection F0 as <-.
specialize (Room Order);set (e:=scratch_base (n2w 280) sp) in *;change (w2n e+280<=w2n sp) in Room.
lazymatch type of Rest with evaluate(_,?st)=_=>set (entry:=st) in Rest end.
assert (Keys:has_word entry (strlit "e") e /\ has_word entry (strlit "msg") msg /\ has_word entry (strlit "stack_mark") sp /\ has_word entry (strlit "mem_mark") fp)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as (De & Sr & Stack & Mark).
assert (Al:aligned 3 e=true) by (unfold e,scratch_base;change (n2w 0-n2w 8:word 64)%w with ((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align).
change (memory z=memory v) in Mz;change (memory v=memory u) in Mv.
assert (Memory:memory entry=memory s) by (change (memory z=memory s);rewrite Mz,Mv,Mu;reflexivity).
assert (Ret:ret=ValWord e) by (eapply (returns_binding_sound _ _ frame_constructor_returns_allocation);[exact De|exact Rest]).
assert (A0:child_arena entry e).
{ exists fp,e;change (globals entry) with (globals z);rewrite Gz,!FLOOKUP_UPDATE;change (globals (set_locals _ (dec_clock _))) with (globals v);rewrite Gv,Gu;repeat split;try reflexivity;assumption || lia. }
assert(Ma:mapped entry) by(exact(mapped_backward _ _ _ _ Rest (mapped_preserved _ _ _ _ E Map))).
assert(Em:empty_word entry).
{ destruct Empty as [w W];exists w;change(globals entry) with (globals z);rewrite Gz,FLOOKUP_UPDATE;change(globals(set_locals _ (dec_clock _))) with (globals v);rewrite Gv,Gu;exact W. }
assert(L:gas_cell entry msg 120=panSem.Word len) by(unfold gas_cell;rewrite Memory;exact Len).
destruct(initialized_tail_marks_and_spill entry last'' e msg sp fp len ret Ma Em A0 De Sr Stack Mark Al ltac:(pose proof(w2n_lt sp);lia)
ltac:(change(w2n fp<=w2n e) in Above;lia) Bound L Fit Rest) as (S & Fm & Zero).
exists e;repeat split;assumption || reflexivity.
Qed.
End Qz2eb.

Module Qz2ec.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz2a7 Qz2a8.
Import Qz2aa Qz29a.
Import Qz17.
Import Qz2b0 Qz2ea Qz2b2.
Import Qz2a6 Qz2b4 Qz2b3 Qz2a5.
Import Qz2eb Qz150.
Theorem frame_open_marks_and_spill {F} (s t:state 64 F) parent kind msg fp sp len gas bank ret :
mapped s ->empty_word s -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) -> continuation_word s ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
FLOOKUP (globals s) frame_key=Some(ValWord fp) -> FLOOKUP (globals s) scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp -> (w2n msg+176<=w2n fp \/w2n sp<=w2n msg) -> w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len -> w2n len+63<dimword 64 ->
gas_cell s msg 40=panSem.Word gas -> gas_cell s msg 48=panSem.Word bank ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
gas_cell t child 208=panSem.Word sp /\gas_cell t child 224=panSem.Word fp /\gas_cell t child 192=panSem.Word(n2w 0).
Proof.
intros Map Empty Ev Cont K Msg Fp Sp Order Sep Room Len Fit Gas Bank E.
destruct (frame_open_link s t parent kind msg ret Ev Cont K Msg E) as (active & rec & prev & Ret & Global & _).
destruct (returned_decl _ _ _ _ _ _ _ E) as (pv & last & Read & Body & ->).
change (FLOOKUP (globals s) (strlit "ev")=Some pv) in Read;rewrite Ev in Read;injection Read as <-.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (vs & pc & ls & sh & val & u & z & Args & Lookup & New & Tail & ->).
assert (Arg:vs=[ValWord msg]).
{ cbn [extra.OPT_MMAP eval set_var set_locals locals] in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity. }
subst vs.
assert (Fn:FLOOKUP guest_table (strlit "frame_new")=Some([(strlit "msg",One)],(function_body guestFn_frame_new,One))) by (vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn [set_var set_locals code] in Lookup;rewrite (proj1 Map),Fn in Lookup;destruct (_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set (entry:=st) in New end.
destruct (frame_new_disjoint_fields entry u msg fp sp len gas bank val Map eq_refl Fp Sp Order Sep Room Len Fit Gas Bank New) as (child & -> & Gap & Ptr & Reg & Reserve & Arena).
destruct(frame_new_marks_and_spill entry u msg fp sp len (ValWord child) Map Empty eq_refl Fp Sp Order Sep Room Len Fit New) as (actual & Eq & _ & _ & Smark & Fmark & Zero);injection Eq as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set (v:=st) in Tail end.
assert (Ch:has_word v (strlit "child") child) by (unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof (returns_binding_sound _ _ checked_open_return v z child ret Ch Tail) as Result.
rewrite Result in Ret;injection Ret as <-.
assert (Cv:code v=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert (Post:(exists ptr,FLOOKUP (globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n child) /\ (forall a,w2n child<=w2n a -> memory z a=memory u a)).
{ apply (frame_open_tail_memory v z child parent kind msg ret Cv Arena (continuation_word_preserved _ _ _ _ (Cont:continuation_word entry) New));try exact Ch;try exact Tail;
unfold v,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity. }
destruct Post as (Position & Keep).
exists child;split;[exact Result|split;[exact Global|]];split;[|split];
[change(memory z(child+n2w 208)%w=panSem.Word sp)|change(memory z(child+n2w 224)%w=panSem.Word fp)|change(memory z(child+n2w 192)%w=panSem.Word(n2w 0))];
rewrite Keep;try assumption;rewrite frame_slot_offset by(pose proof(w2n_lt sp);lia);lia.
Qed.
Theorem frame_open_saves_arena_marks {F} (s t:state 64 F) parent kind msg fp sp len gas bank ret :
mapped s ->empty_word s -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) -> continuation_word s ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
FLOOKUP (globals s) frame_key=Some(ValWord fp) -> FLOOKUP (globals s) scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp -> (w2n msg+176<=w2n fp \/w2n sp<=w2n msg) -> w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len -> w2n len+63<dimword 64 ->
gas_cell s msg 40=panSem.Word gas -> gas_cell s msg 48=panSem.Word bank ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
gas_cell t child 208=panSem.Word sp /\gas_cell t child 224=panSem.Word fp.
Proof.
intros Map Em Ev C K Msg Fp Sp O Sep Room Len Fit Gas Bank Run.
destruct(frame_open_marks_and_spill _ _ _ _ _ _ _ _ _ _ _ Map Em Ev C K Msg Fp Sp O Sep Room Len Fit Gas Bank Run) as (c & R & Active & S & Fm & _).
exists c;auto.
Qed.
End Qz2ec.

Module Qz2ed.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Definition startup_tail:prog 64:=match function_body guestFn_frame_start with Dec _ _ _ (Dec _ _ _ (Seq _ p))=>p|_=>panLang.Skip end.
Lemma startup_tail_writes {F} (s t:state 64 F) rec ret:
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
evaluate(startup_tail,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\ ((memory t=memory s) \/
(gas_cell t rec 32=panSem.Word(n2w 1) /\forall a,a<>(rec+n2w 32)%w -> memory t a=memory s a)).
Proof.
intros Rec E;cbv [startup_tail function_body guestFn_frame_start body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E.
cbn [evaluate_body] in E.
destruct(eval s _) as [[[w]| | ]|] in E;try discriminate E.
destruct(negb(bool_decide(w=n2w 0))) in E.
- lazymatch type of E with context[evaluate(?p,s)]=> destruct(evaluate(p,s)) as [r u] eqn:Put end.
assert(NoneR:r=None).
{ destruct r as [out|];[injection E as -> _;lazymatch type of Put with evaluate(?p,_) = _ => exact(False_rect _ (falls_through_sound p eq_refl _ _ _ Put)) end|reflexivity]. }
subst r;rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;destruct(_<=?_) in E;try discriminate E;injection E as _ <-.
destruct(store_keeps_bindings _ _ _ _ Put) as [_ G];split;[exact G|right].
destruct(stored_word _ _ _ _ _ _ (gas_address_eval s _ rec 32 Rec) (eq_refl:eval s (panLang.Const(n2w 1))=_) Put) as (_ & Cell & Keep);auto.
- rewrite(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E;rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;destruct(_<=?_) in E;try discriminate E;injection E as _ <-;auto.
Qed.
Import Qz2e4 Qz2d2 Qz2db Qz2cd Qz2ce Qz2e3 Qz2d0 Qz2cf Qz2de.
Theorem startup_tail_preserves_chain {F} (s t:state 64 F) ev rec tail ret:
current_chain s ev rec tail ->separated_records ev rec tail ->
evaluate(startup_tail,s)=(Some(panSem.Return ret),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail).
Proof.
intros (Ev & Cur & Ch) Place Run.
pose proof(proj1(placed_basic _ _ _ Place)) as Room.
destruct Place as (_ & Gap & Anc).
destruct(startup_tail_writes _ _ _ _ Cur Run) as (G & Effect).
assert(Keep:forall a,a<>(rec+n2w 32)%w ->memory t a=memory s a).
{ destruct Effect as [->|[_ Safe]];auto. }
assert(RecOff:forall i,List.In i link_offsets -> (rec+n2w i)%w<>(rec+n2w 32)%w).
{ intros i I Eq;apply(f_equal w2n) in Eq;destruct I as [<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in Eq by lia;lia. }
assert(Tail:chain_footprint tail (fun a=>a<>(rec+n2w 32)%w)).
{ refine(footprint_implies _ _ _ _ Anc);intros a (_ & Bound) ->;rewrite frame_slot_offset in Bound by lia;lia. }
split.
- split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|]].
refine(transport_spill_links _ _ _ _ _ _ Ch _ Keep).
intros f [<-|I] i J;[exact(RecOff i J)|apply(proj2(Tail f I));destruct J as [<-|[<-|[<-|[<-|[]]]]];cbv [record_offsets List.In];tauto].
- change(frame_weight t (ev,rec)+chain_weight t tail<=frame_weight s (ev,rec)+chain_weight s tail).
rewrite(total_footprint _ _ _ _ Tail Keep);unfold frame_weight;cbn [fst snd].
assert(Same:forall i,i<280 ->cell_nat t ev i=cell_nat s ev i).
{ intros i I;unfold cell_nat,gas_cell;rewrite Keep;[reflexivity|intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia]. }
rewrite !Same by lia.
assert(Bit:runnable_bit t ev rec<=runnable_bit s ev rec).
{ destruct Effect as [Mem|[Done _]];unfold runnable_bit,cell_nat,gas_cell;[rewrite Mem;lia|unfold gas_cell in Done;rewrite Done;apply N.le_0_l]. }
lia.
Qed.
End Qz2ed.

Module Qz2ee.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b9 Qz152.
Definition prologue:=function_body guestFn_frame_prologue.
Definition prologue_prefix:=match prologue with Seq _ (Dec _ _ _ (Seq p _))=>p|_=>panLang.Skip end.
Definition prologue_dispatch:=match prologue with Seq _ (Dec _ _ _ (Seq _ p))=>p|_=>panLang.Skip end.
Definition prologue_entry {F} (s:state 64 F) msg:=set_var(strlit "msg")(ValWord msg)s.






Lemma prologue_loads_message {F} (s:state 64 F) ev msg:
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->memaddrs s (ev+n2w 112)%w ->
gas_cell s ev 112=panSem.Word msg ->
eval s (gas_load(strlit "ev")112)=Some(ValWord msg).
Proof. exact(frame_slot_read s ev 112 msg). Qed.
Lemma no_transfer_prefix {F} (s:state 64 F) msg:
memaddrs s (msg+n2w 136)%w ->gas_cell s msg 136=panSem.Word(n2w 0) ->
evaluate(prologue_prefix,prologue_entry s msg)=(None,prologue_entry s msg).
Proof.
intros Domain Cell;set (st:=prologue_entry s msg).
assert(Read:eval st (panLang.Load One (Qz1.increment(strlit "msg")(n2w 136)))=Some(ValWord(n2w 0))).
{ cbn [eval];rewrite(increment_eval st (strlit "msg") msg (n2w 136) eq_refl);cbn [ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _);[change(Some(Val(memory s (msg+n2w 136)%w))=Some(ValWord(n2w 0)));unfold gas_cell in Cell;rewrite Cell;reflexivity|contradiction]. }
assert(Guard:eval st (Cmp NotEqual (panLang.Load One(Qz1.increment(strlit "msg")(n2w 136)))(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ change(match eval st (panLang.Load One(Qz1.increment(strlit "msg")(n2w 136))) with Some(Val(Word w))=>Some(ValWord(if word_cmp NotEqual w (n2w 0) then n2w 1 else n2w 0))|_=>None end=Some(ValWord(n2w 0:word 64)));rewrite Read;reflexivity. }
rewrite evaluate_eqn;cbn [prologue_prefix prologue function_body guestFn_frame_prologue body evaluate_body];unfold Qz1.increment in Guard;rewrite Guard.
change(evaluate(panLang.Skip,st)=(None,st));rewrite evaluate_eqn;reflexivity.
Qed.
Theorem ordinary_prologue_dispatch {F} (s t:state 64 F) ev msg r:
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
memaddrs s (ev+n2w 112)%w ->gas_cell s ev 112=panSem.Word msg ->
memaddrs s (msg+n2w 136)%w ->gas_cell s msg 136=panSem.Word(n2w 0) ->
evaluate(prologue,s)=(r,t) ->
exists last,evaluate(prologue_dispatch,prologue_entry s msg)=(r,last) /\memory_globals t=memory_globals last.
Proof.
intros Ev D Ptr T Zero E.
assert(Read:=prologue_loads_message s ev msg Ev D Ptr).
rewrite evaluate_eqn in E;cbn [prologue function_body guestFn_frame_prologue body evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;unfold gas_load,gas_addr in Read;rewrite Read in E.
assert(Shape:bool_decide(One=shape_of(ValWord msg))=true) by (apply bool_decide_spec;reflexivity);rewrite Shape in E.
change(match evaluate(Seq prologue_prefix prologue_dispatch,prologue_entry s msg) with
|(res,u)=>(res,set_locals(res_var(locals u)(strlit "msg",FLOOKUP(locals s)(strlit "msg")))u) end=(r,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(no_transfer_prefix s msg T Zero) in E.
destruct(evaluate(prologue_dispatch,prologue_entry s msg)) as [out last] eqn:Run;injection E as -> <-;exists last;auto.
Qed.

Lemma inaccessible_slot {F} (s:state 64 F) e p:eval s e=Some(ValWord p) ->~memaddrs s p ->
eval s (panLang.Load One e)=None.
Proof. intros A Out;cbn [eval];rewrite A;cbn [ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[contradiction|reflexivity]. Qed.

Lemma prologue_domains {F} (s t:state 64 F) ev msg r :
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->gas_cell s ev 112=panSem.Word msg ->
evaluate(prologue,s)=(r,t) ->r<>Some Error ->
memaddrs s (ev+n2w 112)%w /\memaddrs s (msg+n2w 136)%w.
Proof.
intros Ev Ptr E Good.
rewrite evaluate_eqn in E;cbn [prologue function_body guestFn_frame_prologue body evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(classical_dec(memaddrs s (ev+n2w 112)%w)) as [DP|Out].
2:{ pose proof(inaccessible_slot s _ _ (gas_address_eval s _ _ 112 Ev) Out) as Bad;unfold gas_addr in Bad;rewrite Bad in E;injection E as <- _;contradiction. }
split;[exact DP|].
pose proof(prologue_loads_message s ev msg Ev DP Ptr) as Read;unfold gas_load,gas_addr in Read;rewrite Read in E.
assert(Shape:bool_decide(One=shape_of(ValWord msg))=true) by (apply bool_decide_spec;reflexivity);rewrite Shape in E.
change(match evaluate(Seq prologue_prefix prologue_dispatch,prologue_entry s msg) with
|(res,u)=>(res,set_locals(res_var(locals u)(strlit "msg",FLOOKUP(locals s)(strlit "msg")))u) end=(r,t)) in E.
destruct(classical_dec(memaddrs s (msg+n2w 136)%w)) as [DT|Out];[exact DT|].
set(st:=prologue_entry s msg) in *.
pose proof(inaccessible_slot st _ _ (increment_eval st (strlit "msg") msg (n2w 136) eq_refl) Out) as Bad.
assert(Err:evaluate(prologue_prefix,st)=(Some Error,st)).
{ rewrite evaluate_eqn;cbn [prologue_prefix prologue function_body guestFn_frame_prologue body evaluate_body].
unfold Qz1.increment in Bad.
lazymatch goal with |-context[eval st (Cmp NotEqual ?e ?z)]=>assert(Fail:eval st (Cmp NotEqual e z)=None) by (change(match eval st e with Some(Val(Word w))=>Some(ValWord(if word_cmp NotEqual w (n2w 0) then n2w 1 else n2w 0))|_=>None end=None :>option(panSem.v 64));rewrite Bad;reflexivity);rewrite Fail end;reflexivity. }
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,Err in E;injection E as <- _;contradiction.
Qed.








Import Qz2b2.
End Qz2ee.

Module Qz2ef.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ed Qz2ee Qz2df Qz1bf Qz50.
Definition startup_catch:prog 64:=Call (Some(None,None)) (strlit "frame_exception") [Var Local(strlit "err")].
Theorem frame_start_path {F} (s t:state 64 F) ret:
code s=guest_table ->evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
exists (entry z before last:state 64 F),state_frame entry=state_frame s /\code entry=guest_table /\
((exists v,evaluate(prologue,entry)=(Some(panSem.Return v),z) /\memory_globals before=memory_globals z) \/
(exists err (handler:state 64 F),evaluate(prologue,entry)=(Some(panSem.Exception (strlit "EvmErr") err),z) /\
FLOOKUP(locals handler)(strlit "err")=Some err /\state_frame handler=state_frame z /\code handler=guest_table /\evaluate(startup_catch,handler)=(None,before))) /\
evaluate(startup_tail,before)=(Some(panSem.Return ret),last) /\memory_globals t=memory_globals last.
Proof.
intros C E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (err & z1 & V & B1 & ->);injection V as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1) as (done & last & V & B2 & ->);injection V as <-.
rewrite evaluate_eqn in B2;cbn [evaluate_body] in B2;rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(?call,?st)]=>rewrite(evaluate_eqn call st) in B2 end.
cbn [evaluate_body extra.OPT_MMAP] in B2;unfold lookup_code in B2;cbn [set_var set_locals code] in B2.
assert(Fn:FLOOKUP guest_table(strlit "frame_prologue")=Some([],(prologue,One))) by (vm_compute;reflexivity).
rewrite C,Fn in B2.
destruct(_ && _)%bool in B2;[|discriminate B2].
destruct(clock _=?0) in B2;[discriminate B2|].
rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(prologue,?st)]=>set(entry:=st) in B2 end.
destruct(evaluate(prologue,entry)) as [r z] eqn:Run in B2.
destruct r as [res|];[destruct res|];try discriminate B2.
all:try (lazymatch type of B2 with context[if bool_decide (?tag=strlit "EvmErr") then _ else _] => destruct(bool_decide(tag=strlit "EvmErr")) eqn:Tag in B2;[apply bool_decide_spec in Tag;subst tag|discriminate B2] end).
all:repeat match type of B2 with context[match FLOOKUP ?m ?k with _=>_ end] =>destruct(FLOOKUP m k) in B2;try discriminate B2 end.
all:repeat match type of B2 with context[if ?b then _ else _]=>destruct b in B2;try discriminate B2 end.
all:try solve[lazymatch type of B2 with evaluate(_,?before)=_=>exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[left;exists v;auto|auto]] ] end].
lazymatch type of B2 with context[evaluate(?p,?st)]=>set(handler:=st) in B2;change p with startup_catch in B2 end.
destruct(evaluate(startup_catch,handler)) as [[o|] before] eqn:Catch in B2.
- injection B2 as -> _;exact(False_rect _ (falls_through_sound startup_catch eq_refl _ _ _ Catch)).
- exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[right|auto]]].
exists v,handler;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[|exact Catch]]]].
exact(eq_trans (evaluate_code_invariant _ _ _ _ Run) C).
Qed.
End Qz2ef.

Module Qz2f0.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz7e Qz3 Qz2b2 Qz150.
Open Scope N_scope.

Definition global_word {F} (s:state 64 F) key:=exists w,FLOOKUP(globals s)key=Some(ValWord w).
Fixpoint declared_word key (prior:bool) (ds:list(decl 64)):=match ds with
| []=>prior
| panLang.Decl sh name _::tail=>declared_word key (if decide(key=name) then match sh with One=>true|_=>false end else prior) tail
| _::tail=>declared_word key prior tail end.
Lemma install_word {F} key ds (s t:state 64 F) prior:
(prior=true -> global_word s key) ->evaluate_decls s ds=Some t ->declared_word key prior ds=true ->global_word t key.
Proof.
revert s prior;induction ds as [|d ds IH];intros s prior Before E Quote.
- injection E as <-;exact(Before Quote).
- rewrite evaluate_decls_cons_cases in E;destruct d;cbn [declared_word] in Quote;
try solve [destruct(andb _ _) in E;[refine(IH _ _ _ E Quote);exact Before|discriminate E]|exact(IH s prior Before E Quote)].
destruct(eval _ _) as [v|] eqn:V in E;[|discriminate E].
destruct(bool_decide _) eqn:Shape in E;[apply bool_decide_spec in Shape|discriminate E].
refine(IH _ _ _ E Quote);cbn [set_globals globals];unfold global_word;cbn [set_globals globals].
destruct(decide _) as [->|Diff].
* rewrite Shape;intro OneShape.
destruct v as [[w]|fs|ty fs];try discriminate OneShape.
exists w;rewrite FLOOKUP_UPDATE;destruct(decide _) as [Yes|No];[reflexivity|contradiction No;reflexivity].
* intro P;destruct(Before P) as [w W];exists w;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma global_word_after {F} p (s t:state 64 F) r key:
global_word s key -> evaluate(p,s)=(r,t) ->global_word t key.
Proof. intros [old P] E;destruct(evaluate_global_shape_invariant _ _ _ _ _ _ (conj E P)) as ([[w]|fs|nm fs] & G & Sh);try discriminate Sh;exists w;exact G. Qed.
Lemma reached_global_word {F} root (s t:state 64 F) p key:
reached root s p t ->global_word s key ->global_word t key.
Proof.
intros R B;induction R;[exact B|];destruct H;try exact IHR;
match goal with E:evaluate(_,?entry)=(_,?mid) |- _=> exact(global_word_after _ entry mid _ key IHR E) end.
Qed.
Example frame_word_declarations:List.forallb (fun key=>declared_word key false guestAst)
[strlit "evm_empty";strlit "cur_cont";strlit "ev";strlit "frame_mem_ptr";strlit "scratch_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem installed_frame_words input ctxt s0 k root p u key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached root (set_clock k s0) p u ->
List.In key [strlit "evm_empty";strlit "cur_cont";strlit "ev";strlit "frame_mem_ptr";strlit "scratch_ptr"] ->
global_word u key.
Proof.
intros D R Key;apply(reached_global_word _ _ _ _ key R);change(global_word s0 key).
refine(install_word key guestAst _ s0 false _ D _);[discriminate|].
exact((proj1(List.forallb_forall _ _)) frame_word_declarations key Key).
Qed.
End Qz2f0.

Module Qz2f1.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Lemma same_memory_chain {F} (s t:state 64 F) ev rec tail:
memory_globals t=memory_globals s ->current_chain s ev rec tail ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)=chain_weight s ((ev,rec)::tail).
Proof.
intros Eq (Ev & Cur & Ch).
pose proof(f_equal fst Eq) as M;change(memory t=memory s) in M.
pose proof(f_equal snd Eq) as G;change(globals t=globals s) in G.
split.
- split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|]].
apply(transport_spill_chain s t ev rec _ (fun _=>True) Ch);[intros f H i In;exact I|intros;rewrite M;reflexivity].
- apply(total_footprint s t _ (fun _=>True));[intros f H;split;intros i In;exact I|intros;rewrite M;reflexivity].
Qed.
End Qz2f1.

Module Qz2f2.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qze9 Qz1d Qz3 Qz17 Qz5f Qz7e Qzf9 Qz230 Qz237 Qz23a Qz23e Qz23c.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz240 Qz23f Qz1c7 Qz241 Qz243 Qz233 Qz235 Qz5.
Import Qz244 Qz245 Qz278 Qz279.
Import Qz27a Qz27f.
Import Qz293 Qz292 Qz294 Qz28f Qz28a.
Import Qz295 Qz296.
Import Qz28c Qz28b Qzfd Qz27c Qz1a2.
Import Qzce Qz2a4 Qz1bb Qz264 Qz277.
Import words.
Import Qz1c6 Qz1c5 Qz2b5 Qz2bb Qzdb Qz7b Qzc Qz7d Qz7e Qzf Qz6f.
Import Qz2c0.
Import Qz2c1 Qz2cd.
Import Qz2c9 Qz2d3 Qz2e1 Qz2dc.
Definition spill_row_cap:N:=200000000+2.




Import Qzd2 Qzfe Qz14b Qzbc.
End Qz2f2.

Module Qz2f3.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qze9 Qz1d Qz3 Qz17 Qz5f Qz7e Qzf9 Qz230 Qz237 Qz23a Qz23e Qz23c.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz240 Qz23f Qz1c7 Qz241 Qz243 Qz233 Qz235 Qz5.
Import Qz244 Qz245 Qz278 Qz279.
Import Qz27a Qz27f.
Import Qz293 Qz292 Qz294 Qz28f Qz28a.
Import Qz295 Qz296.
Import Qz28c Qz28b Qzfd Qz27c Qz1a2.
Import Qzce Qz2a4 Qz1bb Qz264 Qz277.
Import words.
Import Qz1c6 Qz1c5 Qz2b5 Qz2bb Qzdb Qz7b Qzc Qz7d Qz7e Qzf Qz6f.
Import Qz2c0.
Import Qz2c1 Qz2cd.
Import Qz2c9 Qz2d3 Qz2e1 Qz2dc.
Import Qz2e3 Qz2f2 Qzd2 Qzfe Qz14b Qzbc.
Definition funded_root {F} (s:state 64 F):=exists ev rec,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
gas_cell s rec 16=panSem.Word(n2w 0) /\cell_nat s ev 64+cell_nat s ev 192<=200000000.
End Qz2f3.

Module Qz2f4.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d.

Section Exclusion.
Variable marked:prog 64->bool.
Variable allowed:funname->bool.
Fixpoint excludes_site (p:prog 64):bool:=negb(marked p) &&
match p with
|Seq a b|If _ a b=>excludes_site a && excludes_site b
|While _ b|Dec _ _ _ b=>excludes_site b
|DecCall _ _ f _ b=>allowed f && excludes_site b
|Call (Some(_,Some(_,(_,b)))) f _=>allowed f && excludes_site b
|Call _ f _=>allowed f
|_=>true end.
Definition excluded_entry (item:funname*(list(varname*shape)*(prog 64*shape))):=
negb(allowed(fst item)) || excludes_site(fst(snd(snd item))).
Lemma table_entry_ok fs f ps body sh:
forallb excluded_entry fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs) f=Some(ps,(body,sh)) ->
allowed f=true ->excludes_site body=true.
Proof.
intros Closed D A;rewrite FLOOKUP_FUPDATE_LIST in D.
destruct(ALOOKUP _ _) as [v|] eqn:H;[|discriminate];injection D as ->.
apply ALOOKUP_In in H;apply List.in_rev in H.
rewrite forallb_forall in Closed;specialize(Closed _ H).
unfold excluded_entry in Closed;cbn [fst snd] in Closed;rewrite A in Closed;exact Closed.
Qed.
Hypothesis table_closed:forallb excluded_entry(functions guestAst)=true.
Lemma guest_excluded f ps body sh:FLOOKUP guest_table f=Some(ps,(body,sh)) ->
allowed f=true ->excludes_site body=true.
Proof. exact(table_entry_ok (functions guestAst) f ps body sh table_closed). Qed.
Local Opaque guestAst guest_table.
Lemma excluded_body {F} (s:state 64 F) f args b ls rt:
code s=guest_table -> entry_call s f args b ls rt ->allowed f=true ->excludes_site b=true.
Proof.
intros C (vs & _ & L & _) A;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as [[ps [body sh]]|] eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(guest_excluded f ps body sh D A).
Qed.
Local Opaque guest_table.
Lemma exclusion_step {F} p (s:state 64 F) q u:code s=guest_table ->
child_run p s q u ->excludes_site p=true ->excludes_site q=true.
Proof.
intros C Step;destruct Step;cbn [excludes_site];intros Q;
try exact Q;apply andb_true_iff in Q as [_ Q];try exact Q.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;destruct(negb _);tauto.
- eapply excluded_body;[exact C|eassumption|].
destruct kind as [[dst [[tag [k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
- eapply excluded_body;[exact C|eassumption|];apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.
Theorem excluded_reach {F} root (start:state 64 F) q u:code start=guest_table ->
excludes_site root=true ->reached root start q u ->marked q=false.
Proof.
intros C Root R;assert(Q:excludes_site q=true).
{ induction R;[exact Root|eapply exclusion_step;[exact(path_code _ _ C _ _ R)|exact H|exact IHR]]. }
destruct q;cbn [excludes_site] in Q;apply andb_true_iff in Q as [Q _];apply Bool.negb_true_iff;exact Q.
Qed.
End Exclusion.
Definition state_init_mark (p:prog 64):=match p with
|Seq (Call (Some(Some(Global,k),None)) f _) _=>bool_decide(k=strlit "ws") && bool_decide(f=strlit "alloc")
|_=>false end.
Definition state_init_callers:=map strlit ["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt";"state_init"].
Definition outside_state_init f:=negb(existsb(fun k=>bool_decide(f=k))state_init_callers).
Example state_init_signature:state_init_mark(function_body guestFn_state_init)=true.
Proof. reflexivity. Qed.
Example state_init_exclusions:forallb(excluded_entry state_init_mark outside_state_init)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz2f4.

Module Qz2f5.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Section ClosedGlobal.
Variable key:mlstring.
Variable allow:funname->bool.
Definition destination_ok (dst:option(varkind*varname)):=match dst with
|Some(Global,k)=>bool_decide(k<>key)|_=>true end.
Fixpoint keeps_key (p:prog 64):bool:=match p with
| Seq a b|If _ a b=>keeps_key a && keeps_key b
| While _ b|Dec _ _ _ b=>keeps_key b
| DecCall _ _ f _ b=>allow f && keeps_key b
| Call kind f _=>allow f && match kind with
|Some(dst,h)=>destination_ok dst && match h with Some(_,(_,b))=>keeps_key b|None=>true end
|None=>true end
| Primitive _ _ _|ShMemLoad _ Local _ _=>true
| _=>elementary_global_frame key p end.
Definition entry_ok (item:funname*(list(varname*shape)*(prog 64*shape))):=
negb(allow(fst item)) || keeps_key(fst(snd(snd item))).
Lemma lookup_entry_ok fs f xs b rt:
List.forallb entry_ok fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(xs,(b,rt)) ->allow f=true ->keeps_key b=true.
Proof.
intros T B A;rewrite FLOOKUP_FUPDATE_LIST in B;destruct(ALOOKUP _ _) as [v|] eqn:H;[|discriminate B].
injection B as ->;apply ALOOKUP_In in H;apply List.in_rev in H.
rewrite List.forallb_forall in T;specialize(T _ H);unfold entry_ok in T;cbn [fst snd] in T;rewrite A in T;exact T.
Qed.
Lemma lookup_guest_entry f xs b rt:
List.forallb entry_ok (functions guestAst)=true ->FLOOKUP guest_table f=Some(xs,(b,rt)) ->allow f=true ->keeps_key b=true.
Proof. exact(lookup_entry_ok (functions guestAst) f xs b rt). Qed.
Local Opaque guestAst guest_table.
Hypothesis closed:List.forallb entry_ok(functions guestAst)=true.
Lemma allowed_callee {F} (s:state 64 F) f args p ls sh:
code s=guest_table ->entry_call s f args p ls sh ->allow f=true ->keeps_key p=true.
Proof.
intros C (vs & _ & L & _) A;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as [[xs [b rt]]|] eqn:B;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(lookup_guest_entry f xs b rt closed B A).
Qed.
Local Opaque guest_table evaluate.
Lemma child_keeps_key {F} p (s:state 64 F) q u:child_run p s q u ->code s=guest_table ->keeps_key p=true ->keeps_key q=true.
Proof.
intros Step C Q;destruct Step;try exact Q;cbn [keeps_key] in Q;apply Bool.andb_true_iff in Q as [A B];try assumption;try solve[eapply allowed_callee;eassumption].
- destruct(negb _);assumption.
- apply Bool.andb_true_iff in B;tauto.
Qed.
Lemma run_keeps_key {F} (x:prog 64*state 64 F): code(snd x)=guest_table ->keeps_key(fst x)=true ->
forall r t,evaluate x=(r,t) -> FLOOKUP(globals t)key=FLOOKUP(globals(snd x))key.
Proof.
induction x as [[p st] IH] using (well_founded_induction eval_lt_wf);cbn [fst snd];intros Cs Q r t E.
assert(Desc:forall q u,child_run p st q u ->forall rr v,evaluate(q,u)=(rr,v) -> FLOOKUP(globals v)key=FLOOKUP(globals u)key).
{ intros q u Step;exact(IH (q,u) (child_decreases _ _ _ _ Step)
(path_code _ _ Cs _ _ (reached_child _ _ _ _ _ _ (reached_root p st) Step)) (child_keeps_key _ _ _ _ Step Cs Q)). }
clear IH;destruct p;try solve [exact(elementary_globals key _ Q _ _ _ Cs E)|discriminate Q].
all:try lazymatch type of E with evaluate(ShMemLoad ?op ?vk ?k ?a,_)=_=>destruct vk;[rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct(eval st a) as [[[w]| | ]|];try solve[injection E as <- <-;reflexivity];
destruct(lookup_kvar Local k st) as [[[old]| | ]|];try solve[injection E as <- <-;reflexivity];
unfold sh_mem_load in E;repeat match type of E with context [match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;reflexivity|discriminate Q] end.
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
all:try solve [destruct(OPT_MMAP _ _);[destruct(pan_primop _ _);[destruct(is_valid_value _ _ _ _)|]|];injection E as <- <-;reflexivity].
- destruct(eval st e) as [val|] eqn:V;[|injection E as <- <-;reflexivity];destruct(bool_decide _) eqn:S;[apply bool_decide_spec in S|injection E as <- <-;reflexivity].
destruct(evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;exact(Desc _ _ (dec_run _ _ _ _ _ _ V S) _ _ B).
- destruct(evaluate(p1,st)) as [o u] eqn:L;pose proof(Desc _ _ (seq_left_run p1 p2 st) _ _ L) as D.
destruct o;[injection E as <- <-;exact D|rewrite(Desc _ _ (seq_right_run _ _ _ _ L) _ _ E);exact D].
- destruct(eval st e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;reflexivity].
pose proof(branch_run _ p1 p2 _ _ G) as Step;destruct(negb _);exact(Desc _ _ Step _ _ E).
- destruct(eval st e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;reflexivity].
destruct(negb _) eqn:Z;[|injection E as <- <-;reflexivity].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st)) as [o u] eqn:B.
pose proof(Desc _ _ (while_body_run _ _ _ _ G Nz C) _ _ B) as D.
destruct o as [[]|];try solve[injection E as <- <-;exact D].
all:refine(eq_trans (Desc _ _ (while_next_run _ _ _ _ _ _ G Nz C B _) _ _ E) D);auto.
- destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m l b ls sh) by (exists vs;auto).
destruct(evaluate(b,_)) as [o1 u] eqn:B;pose proof(Desc _ _ (called_run o _ _ _ _ _ _ Entry) _ _ B) as D.
destruct o1 as [[| | | |val|tag exn|event]|];try solve[injection E as <- <-;exact D].
+ destruct(negb _) in E;[injection E as <- <-;exact D|].
destruct o as [[[[k name]|] handler]|];try solve[injection E as <- <-;exact D].
destruct(is_valid_value _ _ _ _) in E;injection E as <- <-;try exact D.
destruct k;[exact D|]. cbn [keeps_key destination_ok] in Q;apply Bool.andb_true_iff in Q as [_ H];apply Bool.andb_true_iff in H as [Ne _];apply bool_decide_spec in Ne.
cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _) as [Eq|Diff];try exact D;exfalso;apply Ne;first [exact Eq|symmetry;exact Eq].
+ destruct o as [[dst [[label [binding body]]|]]|];try solve[injection E as <- <-;exact D].
destruct(bool_decide(tag=label)) eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;exact D].
destruct(FLOOKUP(eshapes st)tag) as [shape|] eqn:Sh;[|injection E as <- <-;exact D].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- <-;exact D].
apply Bool.andb_true_iff in Ok as [T V];apply bool_decide_spec in T.
exact(eq_trans(Desc _ _ (handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V) _ _ E) D).
- destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l b ls sh) by (exists vs;auto).
destruct(evaluate(b,_)) as [o u] eqn:B;pose proof(Desc _ _ (bound_run _ _ _ _ _ _ _ _ _ Entry) _ _ B) as D.
destruct o as [[]|];try solve[injection E as <- <-;exact D].
destruct(_ && _)%bool eqn:Sh;[|injection E as <- <-;exact D];apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_)) as [o z] eqn:Tail;injection E as <- <-.
exact(eq_trans(Desc _ _ (continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T) _ _ Tail) D).
Qed.
Theorem reached_keeps_key {F} root (start:state 64 F) p s:
code start=guest_table ->keeps_key root=true ->reached root start p s ->
keeps_key p=true /\ FLOOKUP(globals s)key=FLOOKUP(globals start)key.
Proof.
intros C Good Path;induction Path;[auto|].
destruct IHPath as [Safe At];pose proof(path_code _ _ C _ _ Path) as Cs.
split;[exact(child_keeps_key _ _ _ _ H Cs Safe)|rewrite <-At].
destruct H;try reflexivity.
- exact(run_keeps_key (p,s) Cs (proj1(proj1(Bool.andb_true_iff _ _) Safe)) _ _ H).
- exact(run_keeps_key (p,dec_clock s) Cs Safe _ _ H2).
- pose proof(child_keeps_key _ _ _ _ (called_run _ _ _ _ _ _ _ H) Cs Safe) as B.
exact(run_keeps_key (_,set_locals ls(dec_clock s)) Cs B _ _ H0).
- pose proof(child_keeps_key _ _ _ _ (bound_run _ _ _ _ _ _ _ _ _ H) Cs Safe) as B.
exact(run_keeps_key (_,set_locals ls(dec_clock s)) Cs B _ _ H0).
Qed.
End ClosedGlobal.
End Qz2f5.

Module Qz2f6.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alist.
Import Qz2f5 Qz5 Qz2b7 Qz3.
Open Scope N_scope.
Import Qz2a5 ProtectedGlobal Qz5f Qz19d.
Local Opaque evaluate guest_table.
Fixpoint no_throw_leaf(p:prog 64):bool:=match p with
|Assign _ _ _|panLang.Return _|Skip=>true
|Seq x y|If _ x y=>no_throw_leaf x && no_throw_leaf y
|Dec _ _ _ x=>no_throw_leaf x
|_=>false end.
Lemma no_throw_checked {F} p:no_throw_leaf p=true ->forall(st t:state 64 F) tag thrown,evaluate(p,st)<>(Some(Exception tag thrown),t).
Proof.
induction p;cbn [no_throw_leaf];try discriminate;intros Q st t tag thrown E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
all:try solve[discriminate|destruct(eval st e);try discriminate;destruct(_<=?_);discriminate|destruct(eval st e);try discriminate;destruct(is_valid_value _ _ _ _);discriminate].
- destruct(eval st e) as [x|];[|discriminate];destruct(bool_decide _);[|discriminate];destruct(evaluate(p,_)) as [r u] eqn:B;injection E as -> _;exact(IHp Q _ _ _ _ B).
- apply Bool.andb_true_iff in Q as [A B];rewrite fix_clock_evaluate in E;destruct(evaluate(p1,st)) as [[r|] u] eqn:R;[injection E as -> _;exact(IHp1 A _ _ _ _ R)|exact(IHp2 B _ _ _ _ E)].
- apply Bool.andb_true_iff in Q as [A B];destruct(eval st e) as [[[w]| | ]|];try discriminate;destruct(negb _);[exact(IHp1 A _ _ _ _ E)|exact(IHp2 B _ _ _ _ E)].
Qed.
Definition full_key k p:=call_global_check k (preserves_key k 2) p.
Lemma full_key_kept {F} k p:full_key k p=true ->@global_frame k F p.
Proof. apply(full_globals_sound k _ (preserves_key_sound k 2)). Qed.
Local Opaque full_key no_throw_leaf.
Definition exception_frame {F} k p:=forall (st t:state 64 F) tag val,code st=guest_table ->evaluate(p,st)=(Some(Exception tag val),t) ->
FLOOKUP(globals t)k=FLOOKUP(globals st)k.
Lemma checked_base_frame {F} k p:(no_throw_leaf p ||full_key k p)%bool=true ->@exception_frame F k p.
Proof.
intros OK st t tag val C E;apply Bool.orb_true_iff in OK as [No|Keep].
- exfalso;exact(@no_throw_checked F p No st t tag val E).
- exact(@full_key_kept F k p Keep st t _ C E).
Qed.
Fixpoint before_exception (fuel:nat) k (p:prog 64):bool:=
if no_throw_leaf p || full_key k p then true else match fuel with
| O=>false
| S remaining=>match p with Dec _ _ _ b=>before_exception remaining k b
|Seq a b=>full_key k a && before_exception remaining k b|_=>false end end.
Lemma before_exception_sound {F} fuel k p:before_exception fuel k p=true ->@exception_frame F k p.
Proof.
revert p. induction fuel as [|d IH].
- intro p. cbn [before_exception]. destruct(no_throw_leaf p ||full_key k p)%bool eqn:Base.
+ intro Q;exact(@checked_base_frame F k p Base).
+ intros Q;discriminate Q.
- intro p. cbn [before_exception]. destruct(no_throw_leaf p ||full_key k p)%bool eqn:Base.
+ intro Q;exact(@checked_base_frame F k p Base).
+
destruct p;try solve[intros H;discriminate H].
* intros Q st t tag val C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e) as [x|];[|discriminate];destruct(bool_decide _);[|discriminate];destruct(evaluate(p,_)) as [r u] eqn:B;injection E as -> <-;exact(IH p Q (set_var m x st) u tag val C B).
* intros Q st t tag val C E;apply Bool.andb_true_iff in Q as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st)) as [[r|] u] eqn:R;pose proof(full_key_kept k _ A st u _ C R) as G;[injection E as -> <-;exact G|].
rewrite(IH p2 B u t tag val (eq_trans(evaluate_code_invariant _ _ _ _ R) C) E);exact G.
Qed.
Definition arena_fields:=map strlit ["heap_ptr";"frame_mem_ptr";"scratch_ptr"].
Definition arena_functions:=map strlit ["mem_init";"alloc";"heap_release";"scratch_alloc";"scratch_release";"frame_mem_alloc";"frame_mem_release"].
Definition exception_fields f:=match FLOOKUP guest_table f with Some(_, (p,_))=>forallb(fun k=>before_exception 8 k p)arena_fields|None=>false end.
Example writer_exceptions_checked:forallb exception_fields arena_functions=true.
Proof. vm_compute;reflexivity. Qed.
Theorem writer_exception_arenas {F} (st t:state 64 F) f ps p rt tag x:
List.In f arena_functions ->FLOOKUP guest_table f=Some(ps,(p,rt)) ->code st=guest_table ->guest_arenas st ->
evaluate(p,st)=(Some(Exception tag x),t) ->guest_arenas t.
Proof.
intros I L C (hp & fp & sp & (Hp & Fp & Sp) & Order) E.
pose proof writer_exceptions_checked as All;apply forallb_forall with(x:=f) in All;[|exact I].
unfold exception_fields in All;rewrite L in All;rewrite forallb_forall in All.
assert(Kept:forall k,List.In k arena_fields ->FLOOKUP(globals t)k=FLOOKUP(globals st)k)
by(intros k In;exact(before_exception_sound 8 k p (All k In) st t tag x C E)).
exists hp,fp,sp;split;[unfold arena_pointers;rewrite !Kept by (cbv [arena_fields List.map List.In];tauto);auto|exact Order].
Qed.
End Qz2f6.

Module Qz2f7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz2a7 Qz2a8.
Import Qz17.
Import Qz5f Qz4b.
Import Parameters.
Import Qz1ad.
Definition safe_scratch_mark (fp m:word 64):=w2n fp<=w2n m /\ w2n m<=scratchEnd /\ aligned 3 m.
Definition safe_frame_mark (sp m:word 64):=scratchStart<=w2n m /\ w2n m<=w2n sp /\aligned 3 m.
Theorem restored_scratch_arenas {F} (s t:state 64 F) hp fp sp m rv:
arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "m") m ->safe_scratch_mark fp m ->
evaluate(function_body guestFn_scratch_release,s)=(Some(panSem.Return rv),t) ->
arena_pointers t hp fp m /\ordered_arenas hp fp m.
Proof.
intros (Hp & Fp & Sp) Ord M Safe Run;pose proof(release_updates_pointer s t (strlit "scratch_ptr") m rv M Run) as G.
split;[unfold arena_pointers;rewrite G,!FLOOKUP_UPDATE;auto|unfold ordered_arenas,safe_scratch_mark in *;tauto].
Qed.
Theorem restored_frame_arenas {F} (s t:state 64 F) hp fp sp m rv:
arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "m") m ->safe_frame_mark sp m ->
evaluate(function_body guestFn_frame_mem_release,s)=(Some(panSem.Return rv),t) ->
arena_pointers t hp m sp /\ordered_arenas hp m sp.
Proof.
intros (Hp & Fp & Sp) Ord M Safe Run;pose proof(release_updates_pointer s t (strlit "frame_mem_ptr") m rv M Run) as G.
split;[unfold arena_pointers;rewrite G,!FLOOKUP_UPDATE;auto|unfold ordered_arenas,safe_frame_mark in *;tauto].
Qed.
End Qz2f7.

Module Qz2f8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz2a7 Qz2a8.
Import Qz17.
Import Qz5f Qz4b.
Import Parameters.
Lemma rounded_frame_growth p n sp:w2n p<=w2n sp ->w2n sp<=scratchEnd ->w2n n<=w2n(sp-p)%w ->
w2n p+w2n n<=w2n(heap_next p n).
Proof.
intros P Top Bytes;rewrite word_sub_w2n in Bytes by(apply WORD_LS;assumption).
change scratchEnd with 2965299200 in Top;unfold heap_next;rewrite w2n_align.
unfold word_add;rewrite !w2n_n2w;change(w2n(n2w 7:word 64)) with 7;change(dimword 64) with 18446744073709551616.
rewrite !N.mod_small by lia;change(2^3) with 8;pose proof(N.div_mod(w2n p+(w2n n+7))8 ltac:(discriminate));pose proof(N.mod_lt(w2n p+(w2n n+7))8 ltac:(discriminate));lia.
Qed.
Theorem frame_allocation_ordered {F} (s t:state 64 F) val:code s=guest_table ->guest_arenas s ->
evaluate(function_body guestFn_frame_mem_alloc,s)=(Some(panSem.Return val),t) ->guest_arenas t.
Proof.
intros C (hp & fp & sp & (Hp & Fp & Sp) & Low & Hcap & Floor & Order & End & Ah & Af & As0) E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (pv & u & P & First & ->).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some pv) in P;rewrite Fp in P;injection P as <-.
apply after_trap_guard in First;[|exact C];destruct First as (Test & Next).
destruct(cmp_lower_false _ _ _ Test) as (avail & n & Diff & Narg & Enough).
destruct(subtract_inputs _ _ _ _ Diff) as (lim & p & High & Plocal & ->).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord lim)) in High;rewrite Sp in High;injection High as <-.
cbn [eval set_var set_locals locals] in Plocal,Narg;rewrite FLOOKUP_UPDATE in Plocal,Narg;injection Plocal as <-.
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord n)) in Narg.
destruct(returned_decl _ _ _ _ _ _ _ Next) as (qv & v & Calc & Second & ->).
cbn [eval extra.OPT_MMAP set_var set_locals locals] in Calc;rewrite !FLOOKUP_UPDATE in Calc;cbn in Calc;rewrite Narg in Calc.
assert(Q:qv=ValWord(heap_next fp n)) by(unfold heap_next;rewrite align_bitwise_and;injection Calc as <-;reflexivity).
subst qv;apply after_trap_guard in Second;[|exact C];destruct Second as (Test2 & Done).
destruct(cmp_lower_false _ _ _ Test2) as (z & q & High2 & Qlocal & Cap).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord z)) in High2;rewrite Sp in High2;injection High2 as <-.
cbn [eval set_var set_locals locals] in Qlocal;rewrite FLOOKUP_UPDATE in Qlocal;injection Qlocal as <-.
apply(arena_pointer_finish _ _ _ fp (heap_next fp n) _) in Done;
try solve[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity].
destruct Done as (_ & Mem & G);exists hp,(heap_next fp n),sp;split.
- unfold arena_pointers;cbn [globals set_locals];rewrite G,!FLOOKUP_UPDATE;auto.
- pose proof(rounded_frame_growth fp n sp Order End Enough) as Grow.
unfold ordered_arenas;repeat split;try assumption;try lia;unfold heap_next;apply aligned_align.
Qed.
End Qz2f8.

Module Qz2f9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz2a7 Qz2a8.
Import Qz17.
Import Qz5f Qz4b.
Import Parameters.
Import Qz1ad.
Import Qz2f6 Qz2f7 Qz2f8.
Definition release_mark_ok {F} f (s:state 64 F) :=
forall hp fp sp m,arena_pointers s hp fp sp ->has_word s(strlit "m")m ->
(f=strlit "heap_release" ->valid_heap_mark m) /\
(f=strlit "frame_mem_release" ->safe_frame_mark sp m) /\
(f=strlit "scratch_release" ->safe_scratch_mark fp m).
Import Qz2df.
Lemma unary_entry_value f name (vs:list(panSem.v 64)) pc ls sh expected rt:
FLOOKUP guest_table f=Some([(name,One)],(expected,rt)) ->
lookup_code guest_table f vs=Some(pc,(ls,sh)) ->
exists m,vs=[ValWord m] /\ FLOOKUP ls name=Some(ValWord m) /\ pc=expected.
Proof.
intros D;unfold lookup_code;rewrite D;destruct(_ && _)%bool eqn:A;[|discriminate].
intros [= <- <- <-];apply Bool.andb_true_iff in A as [_ Shape];apply bool_decide_spec in Shape.
destruct vs as [|v [|v' vs]]; try discriminate A.
- inversion Shape.
- destruct (single_arg_word _ _ Shape) as [m ->];exists m;repeat split.
change(FLOOKUP(FEMPTY |+ (name,ValWord m))name=Some(ValWord m));rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence.
- inversion Shape as [|x y xs ys E Tail];subst x y xs ys;inversion Tail.
Qed.
Theorem primitive_return_arenas {F} f vs pc ls sh (s t:state 64 F) value:
List.In f arena_functions ->lookup_code guest_table f vs=Some(pc,(ls,sh)) ->code s=guest_table ->
base_addr s=n2w sourceBase ->guest_arenas s ->release_mark_ok f (set_locals ls s) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),t) ->guest_arenas t.
Proof.
intros Listed L C Base Arenas Marks Run;cbn [arena_functions List.map List.In] in Listed.
destruct Listed as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]].
- assert(D:FLOOKUP guest_table(strlit "mem_init")=Some([],(function_body guestFn_mem_init,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(init_arenas (set_locals ls s)t value Base Run).
- assert(D:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One))) by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ D L) as (n & _ & Arg & ->).
exact(heap_preserves_arenas (set_locals ls s)t n value Arenas C Arg Run).
- destruct(unary_entry_value _ _ _ _ _ _ _ _ heap_release_entry L) as (m & -> & Arg & Body).
destruct Arenas as (hp & fp & sp & P & O).
exact(release_arenas _ _ _ s t m value L (proj1(Marks hp fp sp m P Arg) eq_refl) (ex_intro _ hp(ex_intro _ fp(ex_intro _ sp(conj P O)))) Run).
- assert(D:FLOOKUP guest_table(strlit "scratch_alloc")=Some([(strlit "n",One)],(function_body guestFn_scratch_alloc,One))) by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ D L) as (n & _ & Arg & ->).
exact(scratch_preserves_arenas (set_locals ls s)t n value Arenas C Arg Run).
- assert(D:FLOOKUP guest_table(strlit "scratch_release")=Some([(strlit "m",One)],(function_body guestFn_scratch_release,One))) by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ D L) as (m & _ & Arg & ->).
destruct Arenas as (hp & fp & sp & P & O);exists hp,fp,m.
exact(restored_scratch_arenas (set_locals ls s)t hp fp sp m value P O Arg (proj2(proj2(Marks hp fp sp m P Arg)) eq_refl) Run).
- assert(D:FLOOKUP guest_table(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(function_body guestFn_frame_mem_alloc,One))) by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ D L) as (n & _ & Arg & ->).
exact(frame_allocation_ordered (set_locals ls s)t value C Arenas Run).
- assert(D:FLOOKUP guest_table(strlit "frame_mem_release")=Some([(strlit "m",One)],(function_body guestFn_frame_mem_release,One))) by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ D L) as (m & _ & Arg & ->).
destruct Arenas as (hp & fp & sp & P & O);exists hp,m,sp.
exact(restored_frame_arenas (set_locals ls s)t hp fp sp m value P O Arg (proj1(proj2(Marks hp fp sp m P Arg)) eq_refl) Run).
Qed.
End Qz2f9.

Module Qz2fa.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3c Qz60 Qz13b Qz122 Qz139 Qz13a Qz13c Qz13d.
Open Scope N_scope.
Import Ast.
Import Qz1cd Qz7e Qz14a Qz1d4 Qz149 Qzce Qzbe.
Import Qz1d6 Qz1cf Qz7b Qz10 Qzc Qz17.
Definition euclid_guard:exp 64:=panLang.Const(n2w 1).
Definition euclid_outer:=While euclid_guard euclid_pass.


Definition outer_cost:=statement_steps euclid_outer+(statement_steps euclid_outer+pass_cost)*14.
Lemma divisor_rank_cap {F} (s:state 64 F):divisor_rank s<=13.
Proof. unfold divisor_rank;destruct (FLOOKUP(locals s)(strlit "r1")) as [[[b]|fields|name fields]|];try solve[cbn;lia].
apply polynomial_rank_high;intros j k J K;lia.
Qed.


Local Opaque euclid_pass statement_steps source_work evaluate divisor_rank.
End Qz2fa.

Module Qz2fb.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3c Qz60 Qz13b Qz122 Qz139 Qz13a Qz13c Qz13d.
Open Scope N_scope.
Import Ast.
Import Qz1cd Qz7e Qz14a Qz1d4 Qz149 Qzce Qzbe.
Import Qz1d6 Qz1cf Qz7b Qz10 Qzc Qz17.
Import Qz191 Qz3c Qz2fa.
Import extra.
Fixpoint normal_tail (mark:prog 64->bool) (key:mlstring) (p:prog 64):option(prog 64):=
if mark p then Some p else match p with
| Dec k _ _ q|DecCall k _ _ _ q=>if bool_decide(key=k) then None else normal_tail mark key q
| Seq _ q=>normal_tail mark key q
| _=>None end.
Lemma normal_tail_run {F} mark key p target:normal_tail mark key p=Some target ->
forall root (start s t:state 64 F),reached root start p s ->evaluate(p,s)=(None,t) ->
exists u last,caller_path mark target u p s /\reached root start target u /\
evaluate(target,u)=(None,last) /\ memory t=memory last /\
FLOOKUP(locals t)key=FLOOKUP(locals last)key.
Proof.
induction p;intros Q root start st t Reach E;cbn [normal_tail] in Q;
match type of Q with context [if ?m then _ else _]=>destruct m eqn:Mark end;
try solve [injection Q as <-;exists st,t;split;[apply at_mark;exact Mark|auto]];try discriminate Q.
- destruct (bool_decide _) eqn:Different;[discriminate Q|].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval st e) as [val|] eqn:V;[|discriminate E].
match type of E with context [bool_decide ?test]=>destruct (bool_decide test) eqn:Shape end;[apply bool_decide_spec in Shape|discriminate E].
destruct (evaluate(p,_)) as [r z] eqn:Tail;injection E as -> <-.
destruct(IHp Q _ _ _ _ (reached_child _ _ _ _ _ _ Reach (dec_run _ _ _ _ _ _ V Shape)) Tail)
as (u & last & Path & R & Run & Mem & Loc).
exists u,last;split;[eapply after_dec;eassumption|]. split;[exact R|split;[exact Run|split;[exact Mem|]]].
change (FLOOKUP(res_var (locals z) (m,FLOOKUP(locals st)m))key=FLOOKUP(locals last)key);rewrite FLOOKUP_pan_res_var_thm;destruct(decide _) as [Same|];[subst;assert (B:bool_decide(m=m)=true) by (apply bool_decide_spec;reflexivity);congruence|exact Loc].
- destruct(Qz1b.seq_done _ _ _ _ E) as (z & A & Tail).
destruct(IHp2 Q _ _ _ _ (reached_child _ _ _ _ _ _ Reach (seq_right_run _ _ _ _ A)) Tail)
as (u & last & Path & R & Run & Mem & Loc);exists u,last;split;[eapply after_seq;eassumption|auto].
- destruct (bool_decide _) eqn:Different;[discriminate Q|].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate E].
destruct (lookup_code _ _ _) as [[b [ls rt]]|] eqn:Look;[|discriminate E].
destruct (clock st=?0) eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [[r|] z] eqn:Call;[destruct r|];try discriminate E.
destruct (_ && _)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T.
destruct (evaluate(p,_)) as [r endst] eqn:Tail;injection E as -> <-.
assert (Called:entry_call st m0 l b ls rt) by (exists vs;auto).
destruct(IHp Q _ _ _ _ (reached_child _ _ _ _ _ _ Reach (continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T)) Tail)
as (u & last & Path & R & Run & Mem & Loc).
exists u,last;split;[eapply after_bind;eassumption|]. split;[exact R|split;[exact Run|split;[exact Mem|]]].
change (FLOOKUP(res_var (locals endst) (m,FLOOKUP(locals st)m))key=FLOOKUP(locals last)key);rewrite FLOOKUP_pan_res_var_thm;destruct(decide _) as [Same|];[subst;assert (B:bool_decide(m=m)=true) by (apply bool_decide_spec;reflexivity);congruence|exact Loc].
Qed.
Definition reduction_site_mark (p:prog 64):=match reduction_mark p with Some _=>true|None=>false end.
Example inverse_normal_tail:normal_tail reduction_site_mark (strlit "r1") euclid_pass=Some reduce_then_rotate.
Proof. reflexivity. Qed.
Lemma pass_rotation_run {F} root (start s t:state 64 F):
reached root start euclid_pass s ->evaluate(euclid_pass,s)=(None,t) ->
exists u last,caller_path reduction_site_mark reduce_then_rotate u euclid_pass s /\
reached root start reduce_then_rotate u /\ evaluate(reduce_then_rotate,u)=(None,last) /\
divisor_rank t=divisor_rank last.
Proof.
intros R E;destruct(normal_tail_run _ _ _ _ inverse_normal_tail _ _ _ _ R E) as (u & last & Path & Here & Run & Mem & Loc).
exists u,last;repeat split;try assumption;unfold divisor_rank;rewrite Loc.
destruct (FLOOKUP(locals last)(strlit "r1")) as [[[b]|fields|name fields]|];try reflexivity;exact(rank_same_memory _ _ b Mem).
Qed.
End Qz2fb.

Module Qz2fc.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3c Qz60 Qz13b Qz122 Qz139 Qz13a Qz13c Qz13d.
Open Scope N_scope.
Import Ast.
Import Qz1cd Qz7e Qz14a Qz1d4 Qz149 Qzce Qzbe.
Import Qz1d6 Qz1cf Qz7b Qz10 Qzc Qz17.
Import Qz191 Qz3c Qz2fa.
Import extra.
Import Qz2fb Qz3e Qzba Qzbd.
Definition guard_falls_through (p:prog 64):=match p with If _ panLang.Break panLang.Skip=>true|_=>false end.
Lemma guarded_fallthrough {F} p (s t:state 64 F):guard_falls_through p=true ->evaluate(p,s)=(None,t) ->t=s.
Proof.
destruct p;try discriminate;destruct p1;try discriminate;destruct p2;try discriminate;intros _ E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e) as [[[w]|fs|nm fs]|];try discriminate E.
destruct (negb _) in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;try discriminate E;congruence.
Qed.
Fixpoint incoming_slot (mark:prog 64->bool) key (p:prog 64):bool:=
if mark p then true else match p with
|Dec k _ _ b|DecCall k _ _ _ b=>negb(bool_decide(key=k)) && incoming_slot mark key b
|Seq a b=>(guard_falls_through a || framed key a) && incoming_slot mark key b
|_=>false end.
Lemma incoming_slot_sound {F} mark key target (u:state 64 F) p s :
caller_path mark target u p s ->incoming_slot mark key p=true ->
FLOOKUP(locals u)key=FLOOKUP(locals s)key.
Proof.
induction 1;intros Check;[reflexivity|..];cbn [incoming_slot] in Check;rewrite H in Check;
apply Bool.andb_true_iff in Check as [Left Tail];rewrite (IHcaller_path Tail).
- cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _) as [Eq|];[subst key;exfalso;apply Bool.negb_true_iff in Left;assert(B:bool_decide(k=k)=true) by (apply bool_decide_spec;reflexivity);congruence|reflexivity].
- apply Bool.orb_true_iff in Left as [G|Fr];[rewrite(guarded_fallthrough _ _ _ G H0);reflexivity|exact(framed_sound _ _ Fr _ _ _ H0 Logic.I)].
- cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _) as [Eq|];[subst key;exfalso;apply Bool.negb_true_iff in Left;assert(B:bool_decide(k=k)=true) by (apply bool_decide_spec;reflexivity);congruence|reflexivity].
Qed.
Definition after_divisor_degree:=match euclid_pass with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example pass_initial_degree:euclid_pass=DecCall(strlit "d1") One (strlit "fq_poly_deg")
[Var Local(strlit "r1");Const(n2w 13)] after_divisor_degree.
Proof. reflexivity. Qed.
Example keeps_initial_degree:incoming_slot reduction_site_mark (strlit "d1") after_divisor_degree=true.
Proof. reflexivity. Qed.
Local Opaque after_divisor_degree reduce_then_rotate guest_table evaluate.
Lemma scanned_pass_degree {F} (s u:state 64 F) base n:
code s=guest_table ->has_word s (strlit "r1") base ->accessible_coefficients s base ->
n<13 ->has_word u (strlit "d1")(n2w n) ->
caller_path reduction_site_mark reduce_then_rotate u euclid_pass s ->n<divisor_rank s.
Proof.
intros C B Access Cap D Path;rewrite pass_initial_degree in Path;inversion Path;subst.
pose proof(incoming_slot_sound _ (strlit "d1") _ _ _ _ H10 keeps_initial_degree) as Same.
unfold has_word in D;rewrite Same in D;cbn [set_var set_locals locals] in D;rewrite FLOOKUP_UPDATE in D;injection D as ->.
destruct H5 as (vs & Args & Look & _);cbn [extra.OPT_MMAP eval] in Args;rewrite B in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(function_body guestFn_fq_poly_deg,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
lazymatch type of H7 with evaluate(_,?entry)=_=>set (ent:=entry) in H7 end.
destruct(fq_degree_exact ent mid base _ C eq_refl eq_refl Access H7) as [[Z _]|(d & Small & V & NZ & _)].
- injection Z as Eq;change(n mod dimword 64=18446744073709551615) in Eq;rewrite N.mod_small in Eq by (change(n<18446744073709551616);lia);lia.
- injection V as Eq;change(n mod 18446744073709551616=d mod 18446744073709551616) in Eq;rewrite !N.mod_small in Eq by lia;subst d.
unfold divisor_rank;rewrite B;exact(polynomial_rank_lower s base n Cap NZ).
Qed.
End Qz2fc.

Module Qz2fd.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz32.
Import Qz3f.
Local Opaque evaluate.
Definition digit_nonzero := match digits_head with If g _ _=>g|_=>Const (n2w 0) end.
Lemma digits_step_exit {F} (s t:state 64 F) n exit :
has_word s (strlit "n") n -> evaluate(digits_step,s)=(Some exit,t) -> exit=panSem.Return(ValWord n) \/ exit=Error.
Proof.
intros Nw E;change digits_step with (Seq (If digit_nonzero (panLang.Return (Var Local (strlit "n"))) Skip) (subtract_one (strlit "n"))) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E.
destruct (eval s digit_nonzero) as [[[bit]| | ]|];try solve [injection E as <- <-;auto].
destruct (negb _).
- rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite Nw in E;destruct (_<=?_) in E;injection E as <- <-;auto.
- rewrite (evaluate_eqn Skip) in E;cbn [evaluate_body] in E.
rewrite evaluate_eqn in E;cbn [subtract_one evaluate_body] in E;destruct (eval s _);[destruct (is_valid_value _ _ _ _)| ];try discriminate;injection E as <- <-;auto.
Qed.

Lemma digits_loop_result {F} (s t:state 64 F) n ret :
has_word s (strlit "n") n ->
evaluate(While (positive_guard (strlit "n")) digits_step,s)=(Some(panSem.Return ret),t) ->
exists w,ret=ValWord w /\ w2n w<=w2n n.
Proof.
remember (clock s) as fuel;revert s n Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s n -> Slot E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s _) as [[[bit]| | ]|] eqn:G;try discriminate;destruct (negb _) eqn:Z;[|discriminate].
apply Bool.negb_true_iff in Z;assert (Nz:bit<>n2w 0) by (intro Eq;apply (proj2 (bool_decide_spec _)) in Eq;congruence).
destruct (positive_guard_word _ _ _ G Nz) as (w & W & Pos);unfold has_word in W;rewrite Slot in W;injection W as <-.
destruct (clock s=?0) eqn:C;[discriminate|apply N.eqb_neq in C].
destruct (evaluate(digits_step,dec_clock s)) as [r u] eqn:B.
pose proof (evaluate_clock _ _ _ _ B) as Time;change (clock u<=clock s-1) in Time.
pose proof (digits_effect (dec_clock s) n Slot) as Delta;rewrite B in Delta.
destruct r as [res|].
- destruct (digits_step_exit (dec_clock s) u n res Slot B) as [Good|Bad];subst res;[injection E as <- <-;exists n;split;[reflexivity|lia]|discriminate].
- destruct (IH (clock u) ltac:(lia) u _ eq_refl Delta E) as (v & -> & Bound);exists v;split;[reflexivity|].
all:rewrite word_sub_w2n in Bound;[change (w2n(n2w 1:word 64)) with 1 in Bound;lia|apply WORD_LS;change (1<=w2n n);lia].
Qed.

Theorem digits_length_result {F} (s t:state 64 F) n ret :
has_word s (strlit "n") n -> evaluate(function_body guestFn_digits_len,s)=(Some(panSem.Return ret),t) ->
exists w,ret=ValWord w /\ w2n w<=w2n n.
Proof.
intros Slot E;change (function_body guestFn_digits_len) with (Seq (While (positive_guard (strlit "n")) digits_step) (panLang.Return (Const(n2w 0)))) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(While _ _,s)) as [[res|] u] eqn:L;[destruct res;try discriminate;injection E as -> ->;eapply digits_loop_result;eassumption|].
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;destruct (_<=?_) in E;[injection E as <- <-;exists (n2w 0);split;[reflexivity|apply N.le_0_l]|discriminate].
Qed.

Import Qzc Qz10 Qz91 Qz7c.
Example digits_work_coefficients :
loop_prices statement_steps (function_body guestFn_digits_len)=Some(7,22).
Proof. reflexivity. Qed.

Theorem digits_length_work {F} (s t:state 64 F) n r k :
has_word s (strlit "n") n ->
evaluate(function_body guestFn_digits_len,s)=(r,t) -> r<>Some TimeOut ->
source_work statement_steps (function_body guestFn_digits_len) s=Some k ->
k<=7+22*w2n n.
Proof.
intros Slot Run NT Work;pose proof (reflected_loop_work _ _ _ _ s k digits_work_coefficients Work) as Bound.
rewrite Run in Bound;cbn [snd] in Bound.
assert (Ticks:clock s<=w2n n+clock t).
{ change (function_body guestFn_digits_len) with (Seq (While (positive_guard (strlit "n")) digits_step) (panLang.Return (Const(n2w 0)))) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct (evaluate(While _ _,s)) as [o u] eqn:L.
assert (Good:o<>Some TimeOut) by (intro Eq;subst o;injection Run as <- <-;contradiction).
pose proof (digits_scan _ _ _ L Good) as B;rewrite (ordered_index_word w2n _ _ _ Slot) in B.
destruct o;[injection Run as <- <-;exact B|].
rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;destruct (_<=?_) in Run;injection Run as <- <-;exact B. }
lia.
Qed.

Import Qz7e.
Local Opaque guest_table function_body.
Lemma length_lookup (tab:fmap mlstring (list (mlstring*shape)*(prog 64*shape))) body ptr (n:word 64) prog ls rt :
FLOOKUP tab (strlit "digits_len")=Some([(strlit "p",One);(strlit "n",One)],(body,One)) ->
lookup_code tab (strlit "digits_len") [ptr;ValWord n]=Some(prog,(ls,rt)) ->
prog=body /\ FLOOKUP ls (strlit "n")=Some(ValWord n).
Proof.
intros Decl Look;unfold lookup_code in Look;rewrite Decl in Look.
destruct (_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
split;[reflexivity|]. change (FLOOKUP ((FEMPTY |+ (strlit "p",ptr)) |+ (strlit "n",ValWord n)) (strlit "n")=Some(ValWord n)).
rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma digits_length_entry {F} (s:state 64 F) ptr len n prog ls rt :
code s=guest_table -> eval s len=Some(ValWord n) ->
entry_call s (strlit "digits_len") [ptr;len] prog ls rt ->
prog=function_body guestFn_digits_len /\ has_word (set_locals ls (dec_clock s)) (strlit "n") n.
Proof.
intros Code Len (args & Read & Look & _);cbn [extra.OPT_MMAP] in Read;rewrite Len in Read.
destruct (eval s ptr);[injection Read as <-|discriminate].
assert (Decl:FLOOKUP guest_table (strlit "digits_len")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_digits_len,One))) by (vm_compute;reflexivity).
rewrite Code in Look;exact (length_lookup _ _ _ _ _ _ _ Decl Look).
Qed.
End Qz2fd.

Module Qz2fe.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qz2fd Qz191 Qz194 Qze6 Qz1 Qz7e Qz3 Qz5 Qz19b Qzc Qz10 Qz11.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition scan_body:=function_body guestFn_digits_divmod.
Definition scan_suffix:=match find_binding (strlit "mm") scan_body with
|Some(DecCall _ _ _ _ p)=>p|_=>Skip end.
Definition local_arg k:exp 64:=Var Local (strlit k).
Definition length_bind k ptr len p:prog 64:=
DecCall (strlit k) One (strlit "digits_len") [local_arg ptr;len] p.
Definition scan_pair:=length_bind "n" "v" (Const(n2w 8))
(length_bind "mm" "u" (local_arg "m") scan_suffix).
Definition first_scan (p:prog 64) := match p with DecCall key _ _ _ _=>bool_decide(key=strlit "n")|_=>false end.
Example scan_prefix : prefix_target first_scan [strlit "m"] scan_body=Some scan_pair.
Proof. reflexivity. Qed.







Definition scan_keys:=map strlit ["mm";"n"].
Definition split_site (p:prog 64) := match p with Seq (If _ _ _) _=>true|_=>false end.
Definition below:=Cmp Lower (local_arg "mm") (local_arg "n").
Definition shorter:=If below (Call None (strlit "digits_to_u256") [local_arg "u"]) Skip.
Definition division_tail:=match scan_suffix with Dec _ _ _ (Seq _ (Seq _ p))=>p|_=>Skip end.
Example guard_path : prefix_target split_site scan_keys scan_suffix=Some(Seq shorter division_tail).
Proof. reflexivity. Qed.
Definition division_args:=map local_arg ["q";"r";"u";"mm";"v";"n"].


Definition divide_call:=Call (Some(None,None)) (strlit "divmnu") division_args.
Definition finish_digits:=Call None (strlit "digits_to_u256") [local_arg "r"].


Definition div_params:=map (fun k=>(strlit k,One)) ["q";"r";"u";"m";"v";"n"].
Lemma division_lookup (tab:fmap mlstring (list(mlstring*shape)*(prog 64*shape))) body q r u (mm:word 64) v (n:word 64) pc ls rt :
FLOOKUP tab (strlit "divmnu")=Some(div_params,(body,One)) ->
lookup_code tab (strlit "divmnu") [q;r;u;ValWord mm;v;ValWord n]=Some(pc,(ls,rt)) ->
pc=body /\ FLOOKUP ls (strlit "m")=Some(ValWord mm) /\ FLOOKUP ls (strlit "n")=Some(ValWord n).
Proof.
intros D L;unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate].
set (slots:=((((((FEMPTY |+ (strlit "q",q)) |+ (strlit "r",r)) |+ (strlit "u",u)) |+ (strlit "m",ValWord mm)) |+ (strlit "v",v)) |+ (strlit "n",ValWord n))).
split;[reflexivity|];change (FLOOKUP slots (strlit "m")=Some(ValWord mm) /\ FLOOKUP slots (strlit "n")=Some(ValWord n));unfold slots;rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.

Lemma divide_arguments {F} (s:state 64 F) n m args :
has_word s (strlit "n") n -> has_word s (strlit "mm") m ->
extra.OPT_MMAP (eval s) division_args=Some args ->
exists q r u v,args=[q;r;u;ValWord m;v;ValWord n].
Proof.
intros N M A;change (eval s (local_arg "n")=Some(ValWord n)) in N;change (eval s (local_arg "mm")=Some(ValWord m)) in M.
cbn [division_args map extra.OPT_MMAP] in A;rewrite M,N in A.
destruct (eval s (local_arg "q")), (eval s (local_arg "r")), (eval s (local_arg "u")), (eval s (local_arg "v"));try discriminate.
injection A as <-;eauto 8.
Qed.



Definition scan_params:=[(strlit "u",One);(strlit "m",One);(strlit "d",Comb[One;One;One;One])].
Lemma scan_lookup (tab:fmap mlstring (list(mlstring*shape)*(prog 64*shape))) body u (m:word 64) d pc ls rt :
FLOOKUP tab (strlit "digits_divmod")=Some(scan_params,(body,Comb[One;One;One;One])) ->
lookup_code tab (strlit "digits_divmod") [u;ValWord m;d]=Some(pc,(ls,rt)) ->
pc=body /\ FLOOKUP ls (strlit "m")=Some(ValWord m).
Proof.
intros D L;unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate].
split;[reflexivity|];change (FLOOKUP (((FEMPTY |+ (strlit "u",u)) |+ (strlit "m",ValWord m)) |+ (strlit "d",d)) (strlit "m")=Some(ValWord m)).
rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Definition packed_args:=[local_arg "u";Const(n2w 8);local_arg "b"].


Lemma packed_values {F} (s:state 64 F) args :
extra.OPT_MMAP (eval s) packed_args=Some args ->
exists u d,args=[u;ValWord(n2w 8);d].
Proof.
intro A;cbn [packed_args extra.OPT_MMAP] in A.
change (eval s (Const(n2w 8))) with (Some(ValWord(n2w 8:word 64))) in A.
destruct (eval s (local_arg "u")), (eval s (local_arg "b"));try discriminate.
injection A as <-;eauto.
Qed.
End Qz2fe.

Module Qz2ff.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import Qz32 Qz2 Qz1 Qz5 Qz40 Qz3f Qzc0 Qz7d Qzb Qz7b Qzc Qz3 Qz17 Qz1f Qz7c Qz10.
Open Scope N_scope.

Import asm.
Import Qz1b Qzc2 Qz2fe Qzd2 Qzfe Qz11 Qz5d Qz60 Qz3c.
Local Opaque evaluate.
Definition short_test:exp 64:=Cmp Equal (local_arg "n") (panLang.Const(n2w 1)).
Definition short_assign:prog 64:=Assign Local (strlit "j") (local_arg "m").
Definition short_finish:prog 64:=Seq (panLang.Store (local_arg "r") (local_arg "k")) (panLang.Return (panLang.Const(n2w 0))).
Definition short_case:prog 64:=Dec (strlit "d") One (panLang.Load One (local_arg "v"))
(Dec (strlit "k") One (panLang.Const(n2w 0))
(Seq short_assign (Seq short_division_loop short_finish))).
Definition long_case:=match function_body guestFn_divmnu with Dec _ _ _ (Dec _ _ _ (Seq _ p))=>p|_=>panLang.Skip end.
Definition div_dispatch:=Seq (If short_test short_case panLang.Skip) long_case.
Example div_dispatch_shape : function_body guestFn_divmnu=
Dec (strlit "i") One (panLang.Const(n2w 0)) (Dec (strlit "j") One (panLang.Const(n2w 0)) div_dispatch).
Proof. reflexivity. Qed.

Fixpoint ends_with_return (p:prog 64) := match p with
|panLang.Return _=>true |Dec _ _ _ b|Seq _ b=>ends_with_return b| _=>false end.
Lemma ends_with_return_sound {F} p : ends_with_return p=true -> forall s t:state 64 F,
evaluate(p,s)<>(None,t).
Proof.
induction p;try discriminate;intros Check st fin E.
- destruct (normal_decl _ _ _ _ _ _ E) as (val & u & _ & Body & _);exact (IHp Check _ _ Body).
- destruct (seq_done _ _ _ _ E) as (u & _ & Body);exact (IHp2 Check _ _ Body).
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval st e);[destruct (_<=?_)|];discriminate.
Qed.

















Import Qz7e.
Lemma path_mapped {F} root (s:state 64 F) p t :
mapped s -> reached root s p t -> mapped t.
Proof.
intros M R;induction R;[exact M|];destruct H;try exact IHR;
match goal with E:evaluate(_,?src)=(_,?dst) |- _=>exact (mapped_preserved _ src dst _ E IHR) end.
Qed.
End Qz2ff.
