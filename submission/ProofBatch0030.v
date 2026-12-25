From Candidate Require Import ProofBatch0023 ProofBatch0022 ProofBatch0007 ProofBatch0004 ProofBatch0006 ProofBatch0000 ProofBatch0013 ProofBatch0002 ProofBatch0001 ProofBatch0029 ProofBatch0010 ProofBatch0003 ProofBatch0016 ProofBatch0019 ProofBatch0020 ProofBatch0014 ProofBatch0021 ProofBatch0008 ProofBatch0011 ProofBatch0015 ProofBatch0005 ProofBatch0012 ProofBatch0009.
From Galette Require Base Classical.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Guest Require Ast GasLimit.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require Challenge SourceSemantics NatE SubmissionModel Observations Parameters.
From InitE.Baseline Require Submission.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.

Module Qz3c0.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz1a9 Qz54 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz2e2 Qz1b3 Qz1bd Qz81 Qz18 Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3be Qz3bf.
Definition separated_chain (ev rec:word 64) tail:=protected_offsets rec record_offsets (outside_live_frame ev) /\
chain_footprint tail (outside_live_frame ev).
Lemma active_chain_effect {F} (s t:state 64 F) ev rec tail:
spill_chain s ev rec ((ev,rec)::tail) -> separated_chain ev rec tail ->
inside_frame_effect s t ev ->
spill_chain t ev rec ((ev,rec)::tail) /\chain_weight t tail=chain_weight s tail.
Proof.
intros Chain [Head Rest] (_ & _ & Safe);split.
- apply(transport_spill_chain s t ev rec _ (outside_live_frame ev) Chain);[|exact Safe].
intros f [<-|I];[exact Head|exact(proj2(Rest f I))].
- exact(total_footprint s t tail _ Rest Safe).
Qed.
Lemma jump_unchanged_slot ev i:(i=104 \/i=192) ->outside_jump ev (ev+n2w i)%w.
Proof.
intros D;destruct D as [->| ->];intros j [<-|[<-|[<-|[]]]] Eq;
lazymatch type of Eq with (ev+n2w ?a)%w=(ev+n2w ?b)%w=>pose proof(proj1(offset_equal ev a b ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) Eq);discriminate end.
Qed.
Theorem jump_spill_debit {F} (s t:state 64 F) ev rec tail k:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n ev+280<=dimword 64 ->
spill_chain s ev rec ((ev,rec)::tail) ->separated_chain ev rec tail ->
event_step(dec_clock s)t(opcode_returned(n2w 91) k) ->
exists n,gas_potential t n /\ n+1=chain_weight s ((ev,rec)::tail).
Proof.
intros C Ev Cur Room Chain Sep Step;pose proof(returned_jump_domain s t ev k C Ev Step) as Dom.
pose proof(jump_frame_effect s t ev k C Ev Room Step) as Eff.
destruct(active_chain_effect s t ev rec tail Chain Sep Eff) as (Next & Equal).
destruct Eff as (G & K & Safe).
destruct Step as (pc & z & rv & _ & _ & Work & Run & End).
set(en:=dispatch_entry (frame_call_state (before_selection (dec_clock s)) pc) (w2w(n2w 91:word 8))) in Run,Work.
assert(Op:has_word en (strlit "op")(n2w 91)) by reflexivity.
destruct(gas_cell s ev 64) as [reg] eqn:R.
destruct(jump_dispatch_footprint en z ev reg rv k C Op Ev (frame_slot_read en ev 64 reg Ev Dom R) Run Work)
as (after & New & Debit & Cap & Active & Pointer & Writes).
pose proof(f_equal (@memory 64 F) End) as M;change(memory t=memory z) in M.
exists(chain_weight t ((ev,rec)::tail));split.
- exists ev,rec,((ev,rec)::tail);rewrite G,K;auto.
- change(frame_weight t (ev,rec)+chain_weight t tail+1=frame_weight s (ev,rec)+chain_weight s tail).
rewrite Equal;unfold frame_weight,runnable_bit,cell_nat;cbn [fst snd];unfold gas_cell in *.
rewrite(Safe _ (proj1 Sep 32 ltac:(cbv [record_offsets List.In];tauto))).
rewrite M,New,R.
rewrite(Writes _ (jump_unchanged_slot ev 192 (or_intror eq_refl))),(Writes _ (jump_unchanged_slot ev 104 (or_introl eq_refl))).
change(memory en) with (memory s);lia.
Qed.
End Qz3c0.

Module Qz3c1.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz1a9 Qz54 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz2e2 Qz1b3 Qz1bd Qz81 Qz18 Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3be Qz3bf.
Import Qz3c0.
Lemma stop_clears_running {F} (s t:state 64 F) ev j:
code s=guest_table -> FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
event_step(dec_clock s)t(opcode_returned(n2w 0)j) ->cell_nat t ev 104=0.
Proof.
intros C Ev (pc & z & rv & _ & _ & Work & Run & End).
set(en:=dispatch_entry (frame_call_state(before_selection(dec_clock s))pc)(w2w(n2w 0:word 8))) in Run,Work.
assert(Op:has_word en (strlit "op")(n2w 0)) by reflexivity.
destruct(dispatched_stop_halts en z ev rv j C Op Ev Run Work) as (_ & Zero & _).
pose proof(f_equal (@memory 64 F) End) as M;change(memory t=memory z) in M.
unfold cell_nat,gas_cell;rewrite M,Zero;reflexivity.
Qed.
Lemma stop_unchanged_slot ev i:(i=64 \/i=192) ->outside_stop ev (ev+n2w i)%w.
Proof.
intros D;destruct D as [->| ->];intros j [<-|[<-|[]]] Eq;
lazymatch type of Eq with (ev+n2w ?a)%w=(ev+n2w ?b)%w=>pose proof(proj1(offset_equal ev a b ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) Eq);discriminate end.
Qed.
Theorem stop_spill_debit {F} (s t:state 64 F) ev rec tail k:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n ev+280<=dimword 64 ->
spill_chain s ev rec ((ev,rec)::tail) ->separated_chain ev rec tail ->runnable_bit s ev rec=1 ->
event_step(dec_clock s)t(opcode_returned(n2w 0) k) ->
exists n,gas_potential t n /\ n+1=chain_weight s ((ev,rec)::tail).
Proof.
intros C Ev Cur Room Chain Sep Ready Step;pose proof(stop_frame_effect s t ev k C Ev Room Step) as Eff.
destruct(active_chain_effect s t ev rec tail Chain Sep Eff) as (Next & Equal).
destruct(stop_event_cells s t k ev C Ev Step) as (Glob & Keep).
pose proof(stop_clears_running s t ev k C Ev Step) as Halt.
assert(Off:runnable_bit t ev rec=0) by(unfold runnable_bit;rewrite Halt;destruct(_=?_);reflexivity).
exists(chain_weight t ((ev,rec)::tail));split.
- exists ev,rec,((ev,rec)::tail);rewrite Glob;auto.
- change(frame_weight t (ev,rec)+chain_weight t tail+1=frame_weight s (ev,rec)+chain_weight s tail).
rewrite Equal;unfold frame_weight;cbn [fst snd];rewrite Ready,Off;unfold cell_nat,gas_cell.
rewrite(Keep _ (stop_unchanged_slot ev 64 (or_introl eq_refl))),(Keep _ (stop_unchanged_slot ev 192 (or_intror eq_refl)));lia.
Qed.
End Qz3c1.

Module Qz3c2.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qz208 Qz1e Qz3 Qz18 Qz63 Qz81 Qz218 Qz278 Qz281 Qz285 Qz283.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d Qz5.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz29d Qz1b7 Qz106 Qz290 Qz173.
Import Qzc7 Qz1db Qz1a5 Qz1d7 Qz1ee.
Import words.
Import Qz1b4 Qz1b3 Qz2c9 Qz2c7 Qzd4 Qz7f Qzc Qz80 Qz81 Qzf Qz73.
Import Qz2ca.
Import Qz2e2 Qz3b9.
Definition spill_transitions {F} root (start:state 64 F):=
forall s t n,reached root start frame_loop s ->mapped s ->driver_active s ->clock s<>0 ->
gas_potential s n ->evaluate(frame_iteration,dec_clock s)=(None,t) ->driver_active t ->
exists m,gas_potential t m /\ m<n.
Definition spill_invariant {F} root (start s:state 64 F) j:=
reached root start frame_loop s /\ mapped s /\ ((~driver_active s /\ j=0) \/ gas_potential s j).


Import Qzcb Qz107 Qz147 Qzb5.
End Qz3c2.

Module Qz3c3.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2e2 Qzd4 Qzf2 Qz2ea.
Import Qz3b9 Qz1ae Qz8c Qz3.
Definition spendable {F} (s:state 64 F) ev:=cell_nat s ev 64+cell_nat s ev 192.
Lemma word_add_no_gain (a b:word 64):w2n(a+b)%w<=w2n a+w2n b.
Proof. unfold word_add;rewrite w2n_n2w;apply N.mod_le;discriminate. Qed.
Lemma refill_no_gain {F} (s t:state 64 F) ev reg spill ret:
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
eval s(gas_load(strlit "ev")64)=Some(ValWord reg) ->
eval s(gas_load(strlit "ev")192)=Some(ValWord spill) ->
evaluate(function_body guestFn_refill_frame_state_gas,s)=(Some(panSem.Return ret),t) ->
spendable t ev<=w2n reg+w2n spill.
Proof.
intros Ev G S E;destruct(refill_exception_slots s t ev reg spill ret Ev G S E) as (Sum & Zero & _).
unfold spendable,cell_nat,gas_cell;rewrite Sum,Zero;change(w2n(reg+spill)%w+0<=w2n reg+w2n spill).
rewrite N.add_0_r;apply word_add_no_gain.
Qed.
End Qz3c3.

Module Qz3c4.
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
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.

Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Local Opaque evaluate.

Import Qzde Qzf4 Qz149 Qzd4 Qzd3 Qz4a Qza1.
Import Qz1ae Qz3c3.
Lemma halt_keeps_spill {F} (s t:state 64 F) ev spent left err ret :
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) -> has_word s (strlit "err") err ->
eval s (gas_load (strlit "ev") 184)=Some(ValWord spent) ->
eval s (gas_load (strlit "ev") 64)=Some(ValWord left) ->
evaluate(function_body guestFn_frame_halt,s)=(Some(panSem.Return ret),t) ->
gas_cell t ev 192=gas_cell s ev 192.
Proof.
intros Ev Err Spent Left Run.
destruct (return_after_store _ _ _ _ _ _ Run) as (u & Burn & Tail).
destruct (return_after_store _ _ _ _ _ _ Tail) as (v & Clear & Tail').
destruct (return_after_store _ _ _ _ _ _ Tail') as (z & Flag & End).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_);[injection End as <- <-|discriminate End].
pose proof (gas_address_eval s _ ev 184 Ev) as A.
destruct (stored_word _ _ _ _ _ _ A (sum_of_loads s _ _ _ _ Spent Left) Burn) as (_ & Charged & OtherBurn).
destruct (store_keeps_bindings _ _ _ _ Burn) as (Lu & Gu).
assert (Eu:FLOOKUP (globals u) (strlit "ev")=Some(ValWord ev)) by (rewrite Gu;exact Ev).
destruct (stored_word _ _ _ _ _ _ (gas_address_eval u _ ev 64 Eu) (eq_refl:eval u (panLang.Const(n2w 0))=_) Clear) as (_ & Zero & Other).
destruct (store_keeps_bindings _ _ _ _ Clear) as (Lv & Gv).
assert (Evv:FLOOKUP (globals v) (strlit "ev")=Some(ValWord ev)) by (rewrite Gv;exact Eu).
assert (Er:eval v (Var Local (strlit "err"))=Some(ValWord err)) by (cbn [eval];rewrite Lv,Lu;exact Err).
destruct (stored_word _ _ _ _ _ _ (gas_address_eval v _ ev 160 Evv) Er Flag) as (_ & Error & Rest).
destruct (store_keeps_bindings _ _ _ _ Flag) as (_ & Gz).
change(memory z (ev+n2w 192)%w=memory s (ev+n2w 192)%w);rewrite Rest,Other,OtherBurn by frame_offsets;reflexivity.
Qed.
Lemma scalar_keeps_spill {F} (s t:state 64 F) ev addr value ptr w:
eval s addr=Some(ValWord ptr) ->eval s value=Some(ValWord w) ->(ev+n2w 192)%w<>ptr ->
evaluate(Store addr value,s)=(None,t) ->gas_cell t ev 192=gas_cell s ev 192.
Proof. intros A V D E;exact(proj2(proj2(stored_word _ _ _ _ _ _ A V E)) _ D). Qed.
Lemma done_keeps_spill {F} (s t:state 64 F) ev rec ret:
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->(ev+n2w 192)%w<>(rec+n2w 32)%w ->
evaluate(exception_done,s)=(Some(panSem.Return ret),t) ->gas_cell t ev 192=gas_cell s ev 192.
Proof.
intros C D E;destruct(return_after_store _ _ _ _ _ _ E) as (u & W & End).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_);[injection End as _ <-|discriminate].
exact(scalar_keeps_spill s u ev _ (panLang.Const(n2w 1)) _ (n2w 1) (gas_address_eval s _ rec 32 C) eq_refl D W).
Qed.
Theorem handler_clears_spill {F} (s t:state 64 F) ev rec empty err left spill spent ret :
code s=guest_table -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) ->
FLOOKUP (globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP (globals s) (strlit "evm_empty")=Some(ValWord empty) ->
w2n rec+104<=w2n ev -> w2n ev+280<=dimword 64 ->
has_word s (strlit "err") err -> eval s (frame_slot 64)=Some(ValWord left) ->
eval s (frame_slot 192)=Some(ValWord spill) -> gas_cell s ev 184=panSem.Word spent ->
memaddrs s (ev+n2w 64)%w -> memaddrs s (ev+n2w 184)%w ->
evaluate(function_body guestFn_frame_exception,s)=(Some(panSem.Return ret),t) ->
gas_cell t ev 192=panSem.Word(n2w 0).
Proof.
intros C Ev Rec Empty Sep Room Err Left Spill Spent D64 D184 E.
destruct (call_then_return _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & u & [= <-] & Look & Refill & Body).
assert (Fn:FLOOKUP guest_table (strlit "refill_frame_state_gas")=Some([],(function_body guestFn_refill_frame_state_gas,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct (_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct (refill_exception_slots (set_locals (FEMPTY |++ []) (dec_clock s)) u ev left spill rv Ev Left Spill Refill) as (Credit & Clear & G & Same).
lazymatch type of Body with evaluate(_,?st)=_=>set (v:=st) in Body end.
assert (D:memaddrs v=memaddrs s) by exact (proj1 (evaluate_invariants _ _ _ _ Refill)).
assert (Cu:code v=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ Refill) C).
change (globals v=globals s) in G;change (gas_cell v ev 184=gas_cell s ev 184) in Same.
assert (Reg:exception_slots v ev (left+spill)%w spent) by (split;[exact Credit|rewrite Same;exact Spent]).
assert (Eu:FLOOKUP (globals v) (strlit "ev")=Some(ValWord ev)) by (rewrite G;exact Ev).
assert (Uerr:has_word v (strlit "err") err) by exact Err.
assert (Apart:forall i,i=64 \/ i=184 \/ i=192 -> (ev+n2w i)%w<>(rec+n2w 32)%w).
{ intros i Range Eq;apply (f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
rewrite (evaluate_eqn (Seq _ _)) in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body.
cbn [evaluate_body eval] in Body;rewrite Uerr in Body;cbn [ValWord word_cmp] in Body.
destruct (bool_decide (err=n2w 1)) eqn:Eq.
- cbn [negb] in Body;change (negb (bool_decide(n2w 0=n2w 0:>word 64))) with false in Body;cbn iota in Body.
lazymatch type of Body with context [evaluate(?p,v)]=>set (write:=p) in Body end.
destruct (evaluate(write,v)) as [[r|] z] eqn:Store in Body.
{ injection Body as -> ->;exfalso;exact (Qzde.frame_statement_exit write eq_refl _ _ _ Store). }
destruct (scalar_write_slots v z ev (left+spill)%w spent _ (Var Local (strlit "err")) _ err (gas_address_eval _ _ _ 160 Eu) Uerr ltac:(frame_offsets) ltac:(frame_offsets) Reg Store) as (Slots & Gz).
rewrite(done_keeps_spill z t ev rec ret ltac:(rewrite Gz,G;exact Rec) (Apart 192 ltac:(auto)) Body).
rewrite(scalar_keeps_spill v z ev _ (Var Local(strlit "err")) _ err (gas_address_eval _ _ _ 160 Eu) Uerr ltac:(frame_offsets) Store);exact Clear.
- cbn [negb] in Body;change (negb (bool_decide(n2w 1=n2w 0:>word 64))) with true in Body;cbn iota in Body.
lazymatch type of Body with context [evaluate(?p,v)]=>set (branch:=p) in Body end.
assert (Run:evaluate(Seq branch exception_done,v)=(Some(panSem.Return ret),t)).
{ rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate;exact Body. }
unfold branch in Run;rewrite reassociate_seq in Run.
destruct (call_then_return _ _ _ _ _ _ Run) as (vs & pc & ls & sh & rv' & z & A & L & Halt & Clean).
cbn [extra.OPT_MMAP eval] in A;rewrite Uerr in A;injection A as <-.
assert (H:FLOOKUP guest_table (strlit "frame_halt")=Some([(strlit "err",One)],(function_body guestFn_frame_halt,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cu,H in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Halt with evaluate(_,?st)=_=>set (entry:=st) in Halt end.
destruct (halt_exception_slots entry z ev spent (left+spill)%w err rv' Eu eq_refl) as (Zero & Charged & _ & Gz).
+ apply (frame_slot_read _ ev);[exact Eu|change (memaddrs v (ev+n2w 184)%w);rewrite D;exact D184|exact (proj2 Reg)].
+ apply (frame_slot_read _ ev);[exact Eu|change (memaddrs v (ev+n2w 64)%w);rewrite D;exact D64|exact (proj1 Reg)].
+ exact Halt.
+ lazymatch type of Clean with evaluate(_,?st)=_=>set (w:=st) in Clean end.
change (globals w=globals v) in Gz.
rewrite reassociate_seq in Clean.
destruct (return_after_store _ _ _ _ _ _ Clean) as (x & Put & Tail).
assert (Ew:FLOOKUP (globals w) (strlit "ev")=Some(ValWord ev)) by (rewrite Gz;exact Eu).
assert (Em:eval w (Var Global (strlit "evm_empty"))=Some(ValWord empty)) by (cbn [eval];rewrite Gz,G;exact Empty).
destruct (scalar_write_slots w x ev (n2w 0) _ _ (Var Global (strlit "evm_empty")) _ empty (gas_address_eval _ _ _ 120 Ew) Em ltac:(frame_offsets) ltac:(frame_offsets) (conj Zero Charged) Put) as (Sx & Gx).
destruct (return_after_store _ _ _ _ _ _ Tail) as (y & Put2 & End).
assert (Ex:FLOOKUP (globals x) (strlit "ev")=Some(ValWord ev)) by (rewrite Gx;exact Ew).
destruct (scalar_write_slots x y ev _ _ _ (panLang.Const(n2w 0)) _ (n2w 0) (gas_address_eval _ _ _ 128 Ex) eq_refl ltac:(frame_offsets) ltac:(frame_offsets) Sx Put2) as (Sy & Gy).
rewrite(done_keeps_spill y t ev rec ret ltac:(rewrite Gy,Gx,Gz,G;exact Rec) (Apart 192 ltac:(auto)) End).
rewrite(scalar_keeps_spill x y ev _ (panLang.Const(n2w 0)) _ (n2w 0) (gas_address_eval _ _ _ 128 Ex) eq_refl ltac:(frame_offsets) Put2).
rewrite(scalar_keeps_spill w x ev _ (Var Global(strlit "evm_empty")) _ empty (gas_address_eval _ _ _ 120 Ew) Em ltac:(frame_offsets) Put).
change(gas_cell z ev 192=panSem.Word(n2w 0)).
rewrite(halt_keeps_spill entry z ev spent (left+spill)%w err rv' Eu eq_refl).
* exact Clear.
* apply(frame_slot_read _ ev);[exact Eu|change(memaddrs v (ev+n2w 184)%w);rewrite D;exact D184|exact(proj2 Reg)].
* apply(frame_slot_read _ ev);[exact Eu|change(memaddrs v (ev+n2w 64)%w);rewrite D;exact D64|exact(proj1 Reg)].
* exact Halt.
Qed.

Theorem handler_spendable_bound {F} (s t:state 64 F) ev rec empty err left spill spent ret :
code s=guest_table -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) ->
FLOOKUP (globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP (globals s) (strlit "evm_empty")=Some(ValWord empty) ->
w2n rec+104<=w2n ev -> w2n ev+280<=dimword 64 ->
has_word s (strlit "err") err -> eval s (frame_slot 64)=Some(ValWord left) ->
eval s (frame_slot 192)=Some(ValWord spill) -> gas_cell s ev 184=panSem.Word spent ->
memaddrs s (ev+n2w 64)%w -> memaddrs s (ev+n2w 184)%w ->
evaluate(function_body guestFn_frame_exception,s)=(Some(panSem.Return ret),t) ->
spendable t ev<=w2n left+w2n spill.
Proof.
intros C Ev Rec Empty Sep Room Err Left Spill Spent D64 D184 Run.
pose proof(frame_exception_result s t ev rec empty err left spill spent ret C Ev Rec Empty Sep Room Err Left Spill Spent D64 D184 Run) as Result.
pose proof(handler_clears_spill s t ev rec empty err left spill spent ret C Ev Rec Empty Sep Room Err Left Spill Spent D64 D184 Run) as Clear.
unfold exception_result in Result;destruct(bool_decide _) in Result;destruct Result as [Reg _];
unfold spendable,Qz3b9.cell_nat;rewrite Reg,Clear.
- change(w2n(left+spill)%w+0<=w2n left+w2n spill);rewrite N.add_0_r;apply word_add_no_gain.
- change(0<=w2n left+w2n spill);lia.
Qed.
End Qz3c4.

Module Qz3c5.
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
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.

Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Local Opaque evaluate.
Import Qzd2.


Import Qzd3.


Import Qzd4 Qz149 Qze4 Qz54 Qz40 Qzd0.
Local Opaque guest_table.


Definition state_charge_tail := match function_body guestFn_charge_state_gas with
| Dec _ _ _ (Dec _ _ _ q)=>q | _=>panLang.Skip end.
Definition spill_stores := match state_charge_tail with
| Seq _ (DecCall _ _ _ _ (Seq (If _ (Dec _ _ _ q) _) _))=>q | _=>panLang.Skip end.
Definition state_gas_fields {F} (s:state 64 F) ev reg bank debt :=
gas_cell s ev 64=panSem.Word reg /\ gas_cell s ev 72=panSem.Word bank /\ gas_cell s ev 192=panSem.Word debt.

Lemma state_spill_stores {F} (s t:state 64 F) ev gl rem debt ret :
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
has_word s (strlit "gl") gl -> has_word s (strlit "rem") rem ->
eval s (frame_slot 192)=Some(ValWord debt) ->
evaluate(spill_stores,s)=(Some(panSem.Return ret),t) ->
state_gas_fields t ev (gl-rem)%w (n2w 0) (debt+rem)%w.
Proof.
intros G Gas Rem D Run.
destruct (return_after_store _ _ _ _ _ _ Run) as (u & Reset & More).
destruct (return_after_store _ _ _ _ _ _ More) as (v & Pay & Rest).
destruct (return_after_store _ _ _ _ _ _ Rest) as (z & Owe & End).
pose proof(gas_address_eval s _ ev 72 G) as P.
assert(Z:eval s (Const(n2w 0))=Some(ValWord(n2w 0))) by reflexivity.
destruct(stored_word _ _ _ _ _ _ P Z Reset) as (_ & Zero & _).
destruct(store_keeps_bindings _ _ _ _ Reset) as (Lu & Gu).
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev)) by (rewrite Gu;exact G).
assert(Du:eval u (frame_slot 192)=Some(ValWord debt)) by
(eapply other_slot_load;[exact G|exact P|exact D|exact Reset|frame_offsets|eauto]).
assert(X:eval u (Op Sub [Var Local(strlit "gl");Var Local(strlit "rem")])=Some(ValWord(gl-rem)%w))
by (cbn [eval extra.OPT_MMAP];rewrite Lu,Gas,Rem;reflexivity).
pose proof(gas_address_eval u _ ev 64 Eu) as Q.
destruct(stored_word _ _ _ _ _ _ Q X Pay) as (_ & Paid & Keep).
destruct(store_keeps_bindings _ _ _ _ Pay) as (Lv & Gv).
assert(Ev:FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev)) by (rewrite Gv;exact Eu).
assert(Dv:eval v (frame_slot 192)=Some(ValWord debt)) by
(eapply other_slot_load;[exact Eu|exact Q|exact Du|exact Pay|frame_offsets|eauto]).
assert(V:eval v (Var Local(strlit "rem"))=Some(ValWord rem)) by (cbn [eval];rewrite Lv,Lu;exact Rem).
pose proof(sum_of_loads v _ _ _ _ Dv V) as Sum.
destruct(stored_word _ _ _ _ _ _ (gas_address_eval v _ ev 192 Ev) Sum Owe) as (_ & Added & Keep').
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;injection End as _ <-.
unfold state_gas_fields,gas_cell;change(memory(empty_locals z)) with (memory z).
split;[rewrite Keep' by frame_offsets;exact Paid|split;[rewrite Keep',Keep by frame_offsets;exact Zero|exact Added]].
Qed.

Lemma add_sat_no_overflow {F} (s t:state 64 F) x y out :
has_word s (strlit "a") x -> has_word s (strlit "b") y -> w2n x+w2n y<dimword 64 ->
evaluate(function_body guestFn_add_sat,s)=(Some(panSem.Return out),t) -> out=ValWord(x+y)%w.
Proof.
intros X Y Fit Run;destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & u & V & B & _).
cbn [eval extra.OPT_MMAP] in V;rewrite X,Y in V;injection V as <-;rewrite (proj1 WORD_ADD_0) in B.
set(st:=set_var (strlit "s") (ValWord(x+y)%w) s) in *.
assert(A:has_word st (strlit "a") x) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(S:has_word st (strlit "s") (x+y)%w) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Sum:w2n(x+y)%w=w2n x+w2n y) by (unfold word_add;rewrite w2n_n2w,N.mod_small by assumption;reflexivity).
assert(G:eval st (Cmp Lower (Var Local(strlit "s")) (Var Local(strlit "a")))=Some(ValWord(n2w 0))).
{ cbn [eval];rewrite S,A;cbn [ValWord word_cmp];rewrite word_lo_w2n,Sum;destruct (N.ltb_spec (w2n x+w2n y) (w2n x));[lia|reflexivity]. }
pose proof (guard_return _ _ _ _ _ _ _ G B) as R.
change(evaluate(panLang.Return (Var Local(strlit "s")),st)=(Some(panSem.Return out),u)) in R.
apply returned_expression in R;change(FLOOKUP(locals st)(strlit "s")=Some out) in R;rewrite S in R;congruence.
Qed.

Fixpoint always_leaves (p:prog 64):bool:=match p with
| panLang.Return _|Raise _ _=>true|Seq _ b|Dec _ _ _ b=>always_leaves b|_=>false end.
Lemma always_leaves_sound {F} p:always_leaves p=true -> forall (s t:state 64 F),evaluate(p,s)<>(None,t).
Proof.
induction p;try discriminate;intros Q st t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
- destruct(eval st e) as [v|];[|discriminate];destruct(bool_decide _);[|discriminate].
destruct(evaluate(p,_)) as [o u] eqn:B;injection E as -> _;eapply IHp;eauto.
- rewrite fix_clock_evaluate in E;destruct(evaluate(p1,st)) as [[r|] u];[discriminate|eapply IHp2;eauto].
- repeat match type of E with context [match ?v with _=>_ end]=>destruct v eqn:? in E end;discriminate E.
- repeat match type of E with context [match ?v with _=>_ end]=>destruct v eqn:? in E end;discriminate E.
Qed.

Lemma charge_guard {F} yes tail k a (s t:state 64 F) x y ret :
has_word s k x ->has_word s a y ->always_leaves yes=true ->
evaluate(Seq (If (Cmp NotLower (Var Local k) (Var Local a)) yes panLang.Skip) tail,s)=(Some(panSem.Return ret),t) ->
if w2n x <? w2n y then evaluate(tail,s)=(Some(panSem.Return ret),t)
else evaluate(yes,s)=(Some(panSem.Return ret),t).
Proof.
intros X Y Q E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E.
cbn [evaluate_body eval] in E;rewrite X,Y in E;cbn [ValWord word_cmp] in E;rewrite word_lo_w2n in E.
destruct(w2n x <? w2n y);cbn iota in E.
- change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in E;rewrite (evaluate_eqn panLang.Skip) in E;exact E.
- change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
destruct(evaluate(yes,s)) as [[r|] u] eqn:B;[exact E|exfalso;exact(always_leaves_sound _ Q _ _ B)].
Qed.
End Qz3c5.

Module Qz3c6.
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
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.

Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Local Opaque evaluate.
Import Qzd2.


Import Qzd3.


Import Qzd4 Qz149 Qze4 Qz54 Qz40.
Local Opaque guest_table.

Definition refund_stores := match function_body guestFn_credit_state_gas_refund with
| Dec _ _ _ (DecCall _ _ _ _ q)=>q | _=>panLang.Skip end.
Definition local_word k : exp 64:=Var Local (strlit k).

Lemma refund_store_cells {F} (s t:state 64 F) ev reg bank spill amount part ret :
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
has_word s (strlit "amount") amount -> has_word s (strlit "spilled") spill ->
has_word s (strlit "from_gl") part -> eval s (frame_slot 64)=Some(ValWord reg) ->
eval s (frame_slot 72)=Some(ValWord bank) ->
evaluate(refund_stores,s)=(Some(panSem.Return ret),t) ->
gas_cell t ev 64=panSem.Word(reg+part)%w /\
gas_cell t ev 192=panSem.Word(spill-part)%w /\
gas_cell t ev 72=panSem.Word(bank+(amount-part))%w /\
(forall a,a<>(ev+n2w 64)%w -> a<>(ev+n2w 192)%w -> a<>(ev+n2w 72)%w -> memory t a=memory s a).
Proof.
intros G A S P R B Run.
destruct (return_after_store _ _ _ _ _ _ Run) as (u & Pay & Rest).
destruct (return_after_store _ _ _ _ _ _ Rest) as (v & Clear & Later).
destruct (return_after_store _ _ _ _ _ _ Later) as (z & Save & End).
assert (X:eval s (Op Add [frame_slot 64;local_word "from_gl"])=Some(ValWord(reg+part)%w))
by (apply sum_of_loads;[exact R|exact P]).
pose proof(gas_address_eval s _ ev 64 G) as Ptr.
destruct (stored_word _ _ _ _ _ _ Ptr X Pay) as (_ & Up & Keep).
destruct (store_keeps_bindings _ _ _ _ Pay) as (Lu & Gu).
assert (Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev)) by (rewrite Gu;exact G).
assert (Bu:eval u (frame_slot 72)=Some(ValWord bank)) by
(eapply other_slot_load;[exact G|exact Ptr|exact B|exact Pay|frame_offsets|eauto]).
assert (Y:eval u (Op Sub [local_word "spilled";local_word "from_gl"])=Some(ValWord(spill-part)%w))
by (cbn [local_word eval extra.OPT_MMAP];rewrite Lu,S,P;reflexivity).
pose proof(gas_address_eval u _ ev 192 Eu) as Pu.
destruct (stored_word _ _ _ _ _ _ Pu Y Clear) as (_ & Down & Keep').
destruct (store_keeps_bindings _ _ _ _ Clear) as (Lv & Gv).
assert (Ev:FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev)) by (rewrite Gv;exact Eu).
assert (Bv:eval v (frame_slot 72)=Some(ValWord bank)) by
(eapply other_slot_load;[exact Eu|exact Pu|exact Bu|exact Clear|frame_offsets|eauto]).
assert (Diff:eval v (Op Sub [local_word "amount";local_word "from_gl"])=Some(ValWord(amount-part)%w))
by (cbn [local_word eval extra.OPT_MMAP];rewrite Lv,Lu,A,P;reflexivity).
pose proof(sum_of_loads v _ _ _ _ Bv Diff) as Z.
destruct (stored_word _ _ _ _ _ _ (gas_address_eval v _ ev 72 Ev) Z Save) as (_ & Added & Keep'').
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;injection End as _ <-.
unfold gas_cell;change (memory (empty_locals z)) with (memory z);split;[rewrite Keep'',Keep' by frame_offsets;exact Up|].
split;[rewrite Keep'' by frame_offsets;exact Down|split;[exact Added|]].
intros a D1 D2 D3;rewrite Keep'',Keep',Keep by assumption;reflexivity.
Qed.

Theorem refund_frame_credit {F} (s t:state 64 F) ev reg bank spill amount ret :
code s=guest_table -> FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
has_word s (strlit "amount") amount -> (forall i,List.In i [64;72;192] -> memaddrs s (ev+n2w i)%w) ->
gas_cell s ev 64=panSem.Word reg -> gas_cell s ev 72=panSem.Word bank -> gas_cell s ev 192=panSem.Word spill ->
evaluate(function_body guestFn_credit_state_gas_refund,s)=(Some(panSem.Return ret),t) ->
let part:=select_word true amount spill in
gas_cell t ev 64=panSem.Word(reg+part)%w /\ gas_cell t ev 192=panSem.Word(spill-part)%w /\
gas_cell t ev 72=panSem.Word(bank+(amount-part))%w /\
(forall a,a<>(ev+n2w 64)%w -> a<>(ev+n2w 192)%w -> a<>(ev+n2w 72)%w -> memory t a=memory s a).
Proof.
intros C Ev Amount Dom Reg Bank Spill Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (v & last & Read & Bind & ->).
pose proof (frame_slot_read s ev 192 spill Ev (Dom _ ltac:(cbn;auto)) Spill) as S.
change (eval s (frame_slot 192)=Some v) in Read;rewrite S in Read;injection Read as <-.
set (entry:=set_var (strlit "spilled") (ValWord spill) s) in *.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Bind) as (vs & b & ls & sh & val & z & u & Args & Look & Call & Body & ->).
assert (A:has_word entry (strlit "amount") amount) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Amount).
assert (Sp:has_word entry (strlit "spilled") spill) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn [extra.OPT_MMAP eval] in Args;rewrite A,Sp in Args;injection Args as <-.
change (code entry) with (code s) in Look;rewrite C in Look.
pose proof(guest_select true _ _ _ _ _ (dec_clock entry) z _ Look Call) as ->.
change (strlit "min") with (select_name true) in Look;unfold lookup_code in Look;rewrite select_lookup in Look;
destruct (_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof(@read_only_observation F _ (fun x=>x) (fun _=>false) ltac:(intros f Bad;discriminate Bad)
(function_body guestFn_min) eq_refl (set_locals ls (dec_clock entry)) z _ C Call) as Fr.
lazymatch type of Body with evaluate(_,?st)=_=>set (st0:=st) in Body end.
assert (Mem:memory st0=memory s) by exact(f_equal (@memory 64 F) Fr).
assert (Gl:globals st0=globals s) by exact(f_equal (@globals 64 F) Fr).
assert (D:memaddrs st0=memaddrs s) by exact(f_equal (@memaddrs 64 F) Fr).
assert (G:FLOOKUP(globals st0)(strlit "ev")=Some(ValWord ev)) by (rewrite Gl;exact Ev).
destruct (refund_store_cells st0 u ev reg bank spill amount (select_word true amount spill) ret G)
as (R & Down & B & Other).
- unfold st0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A.
- unfold st0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sp.
- unfold st0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- apply(frame_slot_read _ _ _ _ G);[rewrite D;apply Dom;cbn;auto|unfold gas_cell;rewrite Mem;exact Reg].
- apply(frame_slot_read _ _ _ _ G);[rewrite D;apply Dom;cbn;auto|unfold gas_cell;rewrite Mem;exact Bank].
- exact Body.
- split;[exact R|split;[exact Down|split;[exact B|]]].
intros addr X Y Z;change (memory u addr=memory s addr);rewrite (Other _ X Y Z),Mem;reflexivity.
Qed.
End Qz3c6.

Module Qz3c7.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2e2 Qzd4 Qzf2 Qz2ea.
Import Qz3b9 Qz1ae Qz8c Qz3.
Import Qz3c3 Qz3c5 Qz3c6 Qze4 Qz5 Qz1.
Lemma measured_fields {F} (s:state 64 F) ev reg spill:gas_cell s ev 64=panSem.Word reg ->gas_cell s ev 192=panSem.Word spill ->
spendable s ev=w2n reg+w2n spill.
Proof. intros A B;unfold spendable,cell_nat;rewrite A,B;reflexivity. Qed.
Theorem refund_cannot_mint_credit {F} (s t:state 64 F) ev reg bank spill amount ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->has_word s(strlit "amount")amount ->
(forall i,List.In i [64;72;192] ->memaddrs s(ev+n2w i)%w) ->
state_gas_fields s ev reg bank spill ->
evaluate(function_body guestFn_credit_state_gas_refund,s)=(Some(panSem.Return ret),t) ->
spendable t ev<=spendable s ev.
Proof.
intros C Ev A Dom (Reg & Bank & Spill) Run.
destruct(refund_frame_credit s t ev reg bank spill amount ret C Ev A Dom Reg Bank Spill Run) as (Up & Down & _).
rewrite(measured_fields s ev _ _ Reg Spill),(measured_fields t ev _ _ Up Down).
set(part:=select_word true amount spill) in *.
assert(L:w2n part<=w2n spill) by(unfold part;rewrite selected_nat;apply N.le_min_r).
pose proof(word_add_no_gain reg part);rewrite word_sub_w2n by(apply WORD_LS;lia);lia.
Qed.
End Qz3c7.

Module Qz3c8.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz1a9 Qz54 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3be Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz18 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Definition exception_fn:=function_body guestFn_frame_exception.
Lemma exception_pointer_checks:
(call_global_check(strlit "ev")(preserves_key(strlit "ev") 2)exception_fn,
call_global_check(strlit "cur_cont")(preserves_key(strlit "cur_cont") 2)exception_fn)=(true,true).
Proof. vm_compute;reflexivity. Qed.
Lemma handler_stops_pc {F} (s t:state 64 F) ev rec rv:
code s=guest_table -> FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->
FLOOKUP(globals t)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ runnable_bit t ev rec=0.
Proof.
intros C E R Run.
pose proof(full_globals_sound _ _ (preserves_key_sound (strlit "ev") 2) _ (f_equal fst exception_pointer_checks) s t _ C Run) as Et.
pose proof(full_globals_sound _ _ (preserves_key_sound (strlit "cur_cont") 2) _ (f_equal snd exception_pointer_checks) s t _ C Run) as Rt.
rewrite E in Et;rewrite R in Rt;split;[exact Et|split;[exact Rt|]].
pose proof(exception_marks_done s t rv Run) as D;unfold frame_stopped,gas_load in D;cbn [eval] in D.
rewrite(gas_address_eval t _ _ 32 Rt) in D;cbn [ValWord mem_load mem_load_f is_wf_shape] in D.
destruct(classical_dec _) in D;[|discriminate D];destruct(memory t(rec+n2w 32)%w) as [w] eqn:W;injection D as ->.
unfold runnable_bit,cell_nat,gas_cell;rewrite W;reflexivity.
Qed.
End Qz3c8.

Module Qz3c9.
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
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.

Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Local Opaque evaluate.

Import Qzde Qzf4 Qz149 Qzd4 Qzd3 Qz4a Qza1.
Import Qz1ae.
Lemma refill_frame_writes {F} (s t:state 64 F) ev left spill ret :
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) ->
eval s (gas_load (strlit "ev") 64)=Some(ValWord left) ->
eval s (gas_load (strlit "ev") 192)=Some(ValWord spill) ->
evaluate(function_body guestFn_refill_frame_state_gas,s)=(Some(panSem.Return ret),t) ->
forall addr,(forall i,List.In i [64;72;192] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr.
Proof.
intros Ev Left Spill Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (msg & last & _ & Body & ->).
set (entry:=set_var (strlit "msg") msg s) in *.
destruct (return_after_store _ _ _ _ _ _ Body) as (u & Add & Tail).
destruct (return_after_store _ _ _ _ _ _ Tail) as (v & Copy & Tail').
destruct (return_after_store _ _ _ _ _ _ Tail') as (z & Clear & End).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_);[injection End as <- <-|discriminate End].
assert (L:eval entry (gas_load (strlit "ev") 64)=Some(ValWord left)) by exact Left.
assert (S:eval entry (gas_load (strlit "ev") 192)=Some(ValWord spill)) by exact Spill.
destruct (stored_word _ _ _ _ _ _ (gas_address_eval entry _ ev 64 Ev) (sum_of_loads entry _ _ _ _ L S) Add) as (_ & Credit & OtherAdd).
destruct (store_keeps_bindings _ _ _ _ Add) as (_ & Gu).
assert (Eu:FLOOKUP (globals u) (strlit "ev")=Some(ValWord ev)) by (rewrite Gu;exact Ev).
destruct (store_keeps_bindings _ _ _ _ Copy) as (_ & Gv).
assert (Evv:FLOOKUP (globals v) (strlit "ev")=Some(ValWord ev)) by (rewrite Gv;exact Eu).
destruct (stored_word _ _ _ _ _ _ (gas_address_eval v _ ev 192 Evv) (eq_refl:eval v (panLang.Const(n2w 0))=_) Clear) as (_ & Zero & Other).
destruct (store_keeps_bindings _ _ _ _ Clear) as (_ & Gz).
assert (G:globals z=globals s) by (rewrite Gz,Gv,Gu;reflexivity).
pose proof (copy_slot_other _ _ _ _ _ (gas_address_eval u _ ev 72 Eu) Copy) as OtherCopy.
intros addr Sep;change(memory z addr=memory s addr).
rewrite Other by(apply Sep;cbn;auto).
rewrite(copy_slot_other _ _ _ _ _ (gas_address_eval u _ ev 72 Eu) Copy) by(apply Sep;cbn;auto).
rewrite OtherAdd by(apply Sep;cbn;auto);reflexivity.
Qed.
Lemma halt_frame_writes {F} (s t:state 64 F) ev spent left err ret :
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) -> has_word s (strlit "err") err ->
eval s (gas_load (strlit "ev") 184)=Some(ValWord spent) ->
eval s (gas_load (strlit "ev") 64)=Some(ValWord left) ->
evaluate(function_body guestFn_frame_halt,s)=(Some(panSem.Return ret),t) ->
forall addr,(forall i,List.In i [64;160;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr.
Proof.
intros Ev Err Spent Left Run.
destruct (return_after_store _ _ _ _ _ _ Run) as (u & Burn & Tail).
destruct (return_after_store _ _ _ _ _ _ Tail) as (v & Clear & Tail').
destruct (return_after_store _ _ _ _ _ _ Tail') as (z & Flag & End).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_);[injection End as <- <-|discriminate End].
pose proof (gas_address_eval s _ ev 184 Ev) as A.
destruct (stored_word _ _ _ _ _ _ A (sum_of_loads s _ _ _ _ Spent Left) Burn) as (_ & Charged & OtherBurn).
destruct (store_keeps_bindings _ _ _ _ Burn) as (Lu & Gu).
assert (Eu:FLOOKUP (globals u) (strlit "ev")=Some(ValWord ev)) by (rewrite Gu;exact Ev).
destruct (stored_word _ _ _ _ _ _ (gas_address_eval u _ ev 64 Eu) (eq_refl:eval u (panLang.Const(n2w 0))=_) Clear) as (_ & Zero & Other).
destruct (store_keeps_bindings _ _ _ _ Clear) as (Lv & Gv).
assert (Evv:FLOOKUP (globals v) (strlit "ev")=Some(ValWord ev)) by (rewrite Gv;exact Eu).
assert (Er:eval v (Var Local (strlit "err"))=Some(ValWord err)) by (cbn [eval];rewrite Lv,Lu;exact Err).
destruct (stored_word _ _ _ _ _ _ (gas_address_eval v _ ev 160 Evv) Er Flag) as (_ & Error & Rest).
destruct (store_keeps_bindings _ _ _ _ Flag) as (_ & Gz).
intros addr Sep;change(memory z addr=memory s addr);rewrite Rest,Other,OtherBurn by(apply Sep;cbn;auto);reflexivity.
Qed.
Definition handler_outside (ev rec addr:word 64):=
(forall i,List.In i [64;72;120;128;160;184;192] ->addr<>(ev+n2w i)%w) /\ addr<>(rec+n2w 32)%w.
Lemma done_keeps_address {F} (s t:state 64 F) rec ret addr:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
addr<>(rec+n2w 32)%w ->evaluate(exception_done,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros Cur D E;destruct(return_after_store _ _ _ _ _ _ E) as (u & W & End).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_);[injection End as _ <-|discriminate].
exact(proj2(proj2(stored_word _ _ _ _ _ _ (gas_address_eval s _ rec 32 Cur) (eq_refl:eval s (panLang.Const(n2w 1))=_) W)) addr D).
Qed.
Theorem handler_writes_only {F} (s t:state 64 F) ev rec empty err left spill spent ret :
code s=guest_table -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) ->
FLOOKUP (globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP (globals s) (strlit "evm_empty")=Some(ValWord empty) ->
w2n rec+104<=w2n ev -> w2n ev+280<=dimword 64 ->
has_word s (strlit "err") err -> eval s (frame_slot 64)=Some(ValWord left) ->
eval s (frame_slot 192)=Some(ValWord spill) -> gas_cell s ev 184=panSem.Word spent ->
memaddrs s (ev+n2w 64)%w -> memaddrs s (ev+n2w 184)%w ->
evaluate(function_body guestFn_frame_exception,s)=(Some(panSem.Return ret),t) ->
forall addr,handler_outside ev rec addr ->memory t addr=memory s addr.
Proof.
intros C Ev Rec Empty Sep Room Err Left Spill Spent D64 D184 E addr (Outside & DoneAway).
destruct (call_then_return _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & u & [= <-] & Look & Refill & Body).
assert (Fn:FLOOKUP guest_table (strlit "refill_frame_state_gas")=Some([],(function_body guestFn_refill_frame_state_gas,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct (_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct (refill_exception_slots (set_locals (FEMPTY |++ []) (dec_clock s)) u ev left spill rv Ev Left Spill Refill) as (Credit & Clear & G & Same).
lazymatch type of Body with evaluate(_,?st)=_=>set (v:=st) in Body end.
assert (D:memaddrs v=memaddrs s) by exact (proj1 (evaluate_invariants _ _ _ _ Refill)).
assert (Cu:code v=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ Refill) C).
change (globals v=globals s) in G;change (gas_cell v ev 184=gas_cell s ev 184) in Same.
assert(Initial:memory v addr=memory s addr).
{ exact(refill_frame_writes (set_locals (FEMPTY |++ []) (dec_clock s)) u ev left spill rv Ev Left Spill Refill addr ltac:(intros i H;apply Outside;cbn [List.In] in H |- *;tauto)). }
assert (Reg:exception_slots v ev (left+spill)%w spent) by (split;[exact Credit|rewrite Same;exact Spent]).
assert (Eu:FLOOKUP (globals v) (strlit "ev")=Some(ValWord ev)) by (rewrite G;exact Ev).
assert (Uerr:has_word v (strlit "err") err) by exact Err.
assert (Apart:forall i,i=64 \/ i=184 \/ i=192 -> (ev+n2w i)%w<>(rec+n2w 32)%w).
{ intros i Range Eq;apply (f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
rewrite (evaluate_eqn (Seq _ _)) in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body.
cbn [evaluate_body eval] in Body;rewrite Uerr in Body;cbn [ValWord word_cmp] in Body.
destruct (bool_decide (err=n2w 1)) eqn:Eq.
- cbn [negb] in Body;change (negb (bool_decide(n2w 0=n2w 0:>word 64))) with false in Body;cbn iota in Body.
lazymatch type of Body with context [evaluate(?p,v)]=>set (write:=p) in Body end.
destruct (evaluate(write,v)) as [[r|] z] eqn:Store in Body.
{ injection Body as -> ->;exfalso;exact (Qzde.frame_statement_exit write eq_refl _ _ _ Store). }
destruct (scalar_write_slots v z ev (left+spill)%w spent _ (Var Local (strlit "err")) _ err (gas_address_eval _ _ _ 160 Eu) Uerr ltac:(frame_offsets) ltac:(frame_offsets) Reg Store) as (Slots & Gz).
rewrite(done_keeps_address z t rec ret addr ltac:(rewrite Gz,G;exact Rec) DoneAway Body).
rewrite(proj2(proj2(stored_word _ _ _ _ _ _ (gas_address_eval v _ ev 160 Eu) (Uerr:eval v (Var Local(strlit "err"))=Some(ValWord err)) Store)) addr ltac:(apply Outside;cbn;auto 10));exact Initial.
- cbn [negb] in Body;change (negb (bool_decide(n2w 1=n2w 0:>word 64))) with true in Body;cbn iota in Body.
lazymatch type of Body with context [evaluate(?p,v)]=>set (branch:=p) in Body end.
assert (Run:evaluate(Seq branch exception_done,v)=(Some(panSem.Return ret),t)).
{ rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate;exact Body. }
unfold branch in Run;rewrite reassociate_seq in Run.
destruct (call_then_return _ _ _ _ _ _ Run) as (vs & pc & ls & sh & rv' & z & A & L & Halt & Clean).
cbn [extra.OPT_MMAP eval] in A;rewrite Uerr in A;injection A as <-.
assert (H:FLOOKUP guest_table (strlit "frame_halt")=Some([(strlit "err",One)],(function_body guestFn_frame_halt,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cu,H in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Halt with evaluate(_,?st)=_=>set (entry:=st) in Halt end.
destruct (halt_exception_slots entry z ev spent (left+spill)%w err rv' Eu eq_refl) as (Zero & Charged & _ & Gz).
+ apply (frame_slot_read _ ev);[exact Eu|change (memaddrs v (ev+n2w 184)%w);rewrite D;exact D184|exact (proj2 Reg)].
+ apply (frame_slot_read _ ev);[exact Eu|change (memaddrs v (ev+n2w 64)%w);rewrite D;exact D64|exact (proj1 Reg)].
+ exact Halt.
+ lazymatch type of Clean with evaluate(_,?st)=_=>set (w:=st) in Clean end.
change (globals w=globals v) in Gz.
rewrite reassociate_seq in Clean.
destruct (return_after_store _ _ _ _ _ _ Clean) as (x & Put & Tail).
assert (Ew:FLOOKUP (globals w) (strlit "ev")=Some(ValWord ev)) by (rewrite Gz;exact Eu).
assert (Em:eval w (Var Global (strlit "evm_empty"))=Some(ValWord empty)) by (cbn [eval];rewrite Gz,G;exact Empty).
destruct (scalar_write_slots w x ev (n2w 0) _ _ (Var Global (strlit "evm_empty")) _ empty (gas_address_eval _ _ _ 120 Ew) Em ltac:(frame_offsets) ltac:(frame_offsets) (conj Zero Charged) Put) as (Sx & Gx).
destruct (return_after_store _ _ _ _ _ _ Tail) as (y & Put2 & End).
assert (Ex:FLOOKUP (globals x) (strlit "ev")=Some(ValWord ev)) by (rewrite Gx;exact Ew).
destruct (scalar_write_slots x y ev _ _ _ (panLang.Const(n2w 0)) _ (n2w 0) (gas_address_eval _ _ _ 128 Ex) eq_refl ltac:(frame_offsets) ltac:(frame_offsets) Sx Put2) as (Sy & Gy).
rewrite(done_keeps_address y t rec ret addr ltac:(rewrite Gy,Gx,Gz,G;exact Rec) DoneAway End).
rewrite(proj2(proj2(stored_word _ _ _ _ _ _ (gas_address_eval x _ ev 128 Ex) (eq_refl:eval x (panLang.Const(n2w 0))=_) Put2)) addr ltac:(apply Outside;cbn;auto 10)).
rewrite(proj2(proj2(stored_word _ _ _ _ _ _ (gas_address_eval w _ ev 120 Ew) Em Put)) addr ltac:(apply Outside;cbn;auto 10)).
change(memory z addr=memory s addr).
rewrite(halt_frame_writes entry z ev spent (left+spill)%w err rv' Eu eq_refl).
* exact Initial.
* apply(frame_slot_read _ ev);[exact Eu|change(memaddrs v (ev+n2w 184)%w);rewrite D;exact D184|exact(proj2 Reg)].
* apply(frame_slot_read _ ev);[exact Eu|change(memaddrs v (ev+n2w 64)%w);rewrite D;exact D64|exact(proj1 Reg)].
* exact Halt.
* intros i I;apply Outside;cbn [List.In] in I |- *;tauto.
Qed.
End Qz3c9.

Module Qz3ca.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2e2 Qz2ea.
Import Qz3b9 Qz2ec Qzf2 Qzd4.
Import Qz3be Qz3c3.
Definition link_offsets:list N:=[0;8;16;40].
Lemma transport_spill_links {F} (s t:state 64 F) ev rec fs P:
spill_chain s ev rec fs ->
(forall f,List.In f fs ->protected_offsets (snd f) link_offsets P) ->
(forall a,P a ->memory t a=memory s a) ->spill_chain t ev rec fs.
Proof.
intros Chain;induction Chain;intros Fields Safe.
- constructor;unfold gas_cell in *;rewrite Safe;[assumption|exact(Fields (ev,rec)(or_introl eq_refl) 16 ltac:(cbv [link_offsets List.In];tauto))].
- apply(spill_child t ev rec parent prev kind msg tail);[assumption| |apply IHChain;[intros f I;exact(Fields f (or_intror I))|exact Safe]].
unfold frame_link,gas_cell in *;specialize(Fields (ev,rec) (or_introl eq_refl));cbn [snd] in Fields.
assert(R:memory t rec=memory s rec).
{ apply Safe;specialize(Fields 0 ltac:(left;reflexivity));now rewrite (proj1 WORD_ADD_0) in Fields. }
rewrite R;repeat rewrite Safe by(apply Fields;cbv [link_offsets List.In];tauto);assumption.
Qed.
Theorem stopped_chain_debit {F} (s t:state 64 F) ev rec tail:
FLOOKUP(globals t)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->
spill_chain s ev rec ((ev,rec)::tail) ->
(forall i,List.In i link_offsets ->gas_cell t rec i=gas_cell s rec i) ->
chain_footprint tail (fun a=>memory t a=memory s a) ->
spendable t ev<=spendable s ev ->runnable_bit s ev rec=1 ->runnable_bit t ev rec=0 ->
exists m,gas_potential t m /\m<chain_weight s ((ev,rec)::tail).
Proof.
intros E C Ch Head Tail Sum On Off.
assert(Keep:spill_chain t ev rec ((ev,rec)::tail)).
{ apply(transport_spill_links s t ev rec _ (fun a=>memory t a=memory s a) Ch);[|auto].
intros f [<-|I] i J;[exact(Head i J)|].
apply(proj2(Tail f I));destruct J as [<-|[<-|[<-|[<-|[]]]]];cbv [record_offsets List.In];tauto. }
assert(T:chain_weight t tail=chain_weight s tail) by exact(total_footprint s t tail _ Tail (fun a H=>H)).
exists(chain_weight t ((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|].
change(frame_weight t (ev,rec)+chain_weight t tail<frame_weight s (ev,rec)+chain_weight s tail).
unfold frame_weight;cbn [fst snd];rewrite T,On,Off;unfold spendable in Sum;lia.
Qed.
End Qz3ca.

Module Qz3cb.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz1a9 Qz54 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3be Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz18 Qz2e2.
Definition active_spill_layout {F} (s:state 64 F):=forall ev rec tail,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
spill_chain s ev rec ((ev,rec)::tail) ->w2n ev+280<=dimword 64 /\ separated_chain ev rec tail /\runnable_bit s ev rec=1.
Lemma potential_head {F} (s:state 64 F) n:gas_potential s n ->exists ev rec tail,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
spill_chain s ev rec ((ev,rec)::tail) /\ n=chain_weight s ((ev,rec)::tail).
Proof.
intros (ev & rec & fs & E & R & C & ->);inversion C;subst;eexists _,_,_;repeat split;eassumption.
Qed.
Lemma basic_event_debit {F} (s t:state 64 F) b k n:code s=guest_table ->
(b=n2w 0 \/b=n2w 91) ->active_spill_layout s ->gas_potential s n ->
event_step(dec_clock s)t(opcode_returned b k) ->exists m,gas_potential t m /\m<n.
Proof.
intros C Kind L P Step;destruct(potential_head s n P) as (ev & rec & tail & Ev & Cur & Ch & ->).
destruct(L ev rec tail Ev Cur Ch) as (Room & Sep & Ready);destruct Kind as [->| ->].
- destruct(stop_spill_debit s t ev rec tail k C Ev Cur Room Ch Sep Ready Step) as (m & Next & Paid);exists m;split;[exact Next|lia].
- destruct(jump_spill_debit s t ev rec tail k C Ev Cur Room Ch Sep Step) as (m & Next & Paid);exists m;split;[exact Next|lia].
Qed.
End Qz3cb.

Module Qz3cc.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz1a9 Qz1b3 Qz1bd Qz54 Qz2c Qzc Qz40.
Import extra.
Import Qz1bd Qz2c Qzc Qz10.
Import Qz2ed Qz54 Qz1b4 Qz1b9 Qz1af Qz18d Qz1b2.
Lemma direct_dispatch_frame {F} (s t:state 64 F) op tag exn:
has_word s(strlit "op")(w2w op) ->raises_directly op=true ->
evaluate(dispatcher,s)=(Some(Exception tag exn),t) ->state_frame t=state_frame s.
Proof.
intros Op;unfold raises_directly;destruct(dispatch_route (w2w op) dispatcher) as [[n [leaf|]]|] eqn:R;try discriminate.
destruct leaf;try discriminate;intros _ Run;destruct(dispatch_route_sound _ _ _ R s Op) as (_ & Route & _);rewrite Route in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(FLOOKUP _ _),(eval s e);try discriminate;destruct(_ && _)%bool;try discriminate;inversion Run;subst;reflexivity.
Qed.
Definition failed_frame_call {F} (s t:state 64 F) (byte:word 8):=
exists pc u z exn,let at_call:=frame_call_state(before_selection s)pc in
let entry:=dispatch_entry at_call (w2w byte) in
evaluate(dispatcher,entry)=(Some(Exception(strlit "EvmErr")exn),z) /\
evaluate(frame_error_call,set_var(strlit "err")exn(set_locals(locals at_call)z))=(None,u) /\state_frame t=state_frame u.
Theorem detailed_frame_row {F} (s t:state 64 F) k:
code s=guest_table ->evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some k ->
cleanup_step s t k \/ (exists b j,event_step s t (opcode_returned b j)) \/
(exists b j h,event_step s t (opcode_failed b j h) /\failed_frame_call s t b).
Proof.
intros C E W;destruct(frame_iteration_split s t k C E W) as [Done|(pc & u & b & n & Pc & Byte & Call & N & End & ->)];[left;exact Done|right].
set(at_call:=frame_call_state(before_selection s)pc) in *.
destruct(frame_call_execution at_call u _ n C Byte Call N) as (z & j & J & [(rv & Run & -> & ->)|(exn & h & Run & Handler & H & ->)]).
- left;exists b,j,pc,z,rv;auto.
- right;exists b,j,h;split.
+ exists pc,z,exn;split;[exact Pc|split;[exact Byte|split;[exact J|split;[exact Run|]]]].
assert(Cz:code z=guest_table) by(rewrite(evaluate_code_invariant _ _ _ _ Run);exact C).
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st) in * end.
split;[apply(frame_stopped_transfer u t End);exact(frame_error_call_stops caught u Cz Handler)|].
exact(Qz2b.guest_quote_sound statement_steps 3 _ _ frame_handler_quote caught h Cz H).
+ exists pc,u,z,exn;auto.
Qed.
End Qz3cc.

Module Qz3cd.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz1a9 Qz54 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz18 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Definition handler_stack_layout ev rec tail:=chain_footprint tail (handler_outside ev rec).
Theorem handler_chain_debit {F} (s t:state 64 F) ev rec empty err reg spill spent ret tail:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
w2n rec+104<=w2n ev ->w2n ev+280<=dimword 64 ->has_word s(strlit "err")err ->
gas_cell s ev 64=panSem.Word reg ->gas_cell s ev 192=panSem.Word spill ->gas_cell s ev 184=panSem.Word spent ->
(forall i,List.In i [64;184;192] ->memaddrs s(ev+n2w i)%w) ->
spill_chain s ev rec ((ev,rec)::tail) ->handler_stack_layout ev rec tail ->runnable_bit s ev rec=1 ->
evaluate(exception_fn,s)=(Some(panSem.Return ret),t) ->
exists m,gas_potential t m /\m<chain_weight s ((ev,rec)::tail).
Proof.
intros C Ev Rec Empty Sep Room Err R S P Dom Ch Layout On Run.
pose proof(frame_slot_read s ev 64 reg Ev (Dom 64 ltac:(cbn;auto)) R) as Left.
pose proof(frame_slot_read s ev 192 spill Ev (Dom 192 ltac:(cbn;auto)) S) as Debt.
pose proof(handler_writes_only s t ev rec empty err reg spill spent ret C Ev Rec Empty Sep Room Err Left Debt P (Dom 64 ltac:(cbn;auto)) (Dom 184 ltac:(cbn;auto)) Run) as Safe.
destruct(handler_stops_pc s t ev rec ret C Ev Rec Run) as (Et & Ct & Off).
apply(stopped_chain_debit s t ev rec tail Et Ct Ch).
- intros i In;unfold gas_cell;apply Safe;split.
+ intros j J Eq;apply(f_equal w2n) in Eq;destruct In as [<-|[<-|[<-|[<-|[]]]]];destruct J as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !frame_address in Eq by lia;lia.
+ intros Eq;apply(f_equal w2n) in Eq;destruct In as [<-|[<-|[<-|[<-|[]]]]];rewrite !frame_address in Eq by lia;lia.
- intros f I;destruct(Layout f I) as [A B];split;intros j J;apply Safe;[exact(A j J)|exact(B j J)].
- rewrite(measured_fields s ev _ _ R S);exact(handler_spendable_bound s t ev rec empty err reg spill spent ret C Ev Rec Empty Sep Room Err Left Debt P (Dom 64 ltac:(cbn;auto)) (Dom 184 ltac:(cbn;auto)) Run).
- exact On.
- exact Off.
Qed.
End Qz3cd.

Module Qz3ce.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz1a9 Qz54 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz18 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3cd Qz3cc Qz18d.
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
Import Qz2ee.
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
End Qz3ce.

Module Qz3cf.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz1a9 Qz54 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3be Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz18 Qz2e2.
Import Qz3cb.
Import Qz3cc Qz3ce.
Definition unpriced_spill_case e:=match e with
|opcode_returned b _=>raises_directly b=false /\b<>n2w 0 /\b<>n2w 91
|opcode_failed b _ _=>raises_directly b=false
|frame_cleanup _=>True end.
End Qz3cf.

Module Qz3d0.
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
Import Qz9d Qz9c Qz3 Qz67 Qz1 Qz4a Qz8f Qzde Qz40 Qz5 Qz18 Qza1 Qz8c Qz50 Qz51 Qz150.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzc Qz10 Qz17d Qz4d Qz184 Qzd4 Qz68 Qz185 Qz190 Qz191 Qz1a7 Qz18f Qz149.
Import Qz1a8 Qz2c Qz167 Qz18d Qz11.

Import Qz1a9 Qz1ae Qzf0.
Import Qz1af Qz54 Qz64.
Import Qz3b9 Qz1b0 Qz1b3 Qz2ca Qz1bd Qz1b9.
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
split;[exact Sel|split;[apply Qz150.bind_same|split;[reflexivity|split;[exact Fin|split;[exact H|split;[reflexivity|]]]]]].
change(k=2+(1+j+h)) in K;lia.
Qed.
End Qz3d0.

Module Qz3d1.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz1a9 Qz54 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3be Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz18 Qz2e2.
Import Qz3cb.
Import Qz3cc Qz3ce.
Import Qz3cf Qz3d0 Qz2c2 Qz3cd.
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
End Qz3d1.

Module Qz3d2.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz1a9 Qz54 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3be Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz18 Qz2e2.
Import Qz3cb.
Import Qz3cc Qz3ce.
Import Qz3cf Qz3d0 Qz2c2 Qz3cd.
Import alignment.

Import Parameters SourceSemantics.
Import Qz4a Qzde Qz3d1 Qz3c9.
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
End Qz3d2.

Module Qz3d3.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz1a9 Qz54 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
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
End Qz3d3.

Module Qz3d4.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz2b7 Qz2b8.
Import Qz18.
Import Qz2ba.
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
End Qz3d4.

Module Qz3d5.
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
Import Qz3 Qz5 Qz1 Qz67 Qz4d Qz2b6 Qz2bd Qz2be Qz18 Qz74 Qz55 Qz56 Qz26 Qz89 Qz8c Qzde Qz51 Qzf5 Qz2b7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz4a Qz2bf Qz50 Qzd4.
Import Qz16d Qzef Qzd0.
Import Qz2c2.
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
End Qz3d5.

Module Qz3d6.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz2b7 Qz2b8.
Import Qz2bc Qz2b9 Qz2bb.
Definition after_bitmap:=match after_header with DecCall _ _ _ _ (Seq _ tail)=>tail|_=>panLang.Skip end.
Import Qz18.
Import Qz3d5 Qz2c2 Qz2bf.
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
End Qz3d6.

Module Qz3d7.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz2b7 Qz2b8.
Import Qz2ba Qz1bf.
Import Qz18.
Import Qz2c0 Qz3d4 Qz3d6 Qz2c2.
Import Qz1c1 Qz1c0.
Lemma fresh_frame_spill_zero {F} (s z:state 64 F) base pc ls sh value:
code s=guest_table ->lookup_code(code s)(strlit "memzero")[ValWord base;ValWord(n2w 280)]=Some(pc,(ls,sh)) ->
aligned 3 base ->w2n base+280<=dimword 64 ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->gas_cell z base 192=panSem.Word(n2w 0).
Proof.
intros C L A Room E;unfold lookup_code in L;rewrite C,memzero_lookup_region in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
refine(zeroed_word_range 280 _ z base value ltac:(vm_compute;reflexivity) eq_refl _ _ A Room E 24 ltac:(vm_compute;reflexivity)).
all:unfold has_word;change(locals(set_locals _ _)) with (FEMPTY |+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w 280)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz3d7.

Module Qz3d8.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz2b7 Qz2b8.
Import Qz2ba Qz1bf.
Import Qz18.
Import Qz2c0 Qz3d4 Qz3d6 Qz2c2.
Import Qz3d7.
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
End Qz3d8.

Module Qz3d9.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz2b7 Qz2b8.
Import Qz2ba Qz1bf.
Import Qz18.
Import Qz2c0 Qz3d8 Qz2c2.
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
End Qz3d9.

Module Qz3da.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz2b7 Qz2b8.
Import Qz2ba Qz1bf.
Import Qz18.
Import Qz2c0 Qz3d8 Qz2c2.
Import Qz2b6 Qz2c4 Qz2c3 Qz2b5.
Import Qz3d9 Qzf2.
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
End Qz3da.

Module Qz3db.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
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
Import Qz3d2 Qz3c1 Qz3ca Qz3b9 Qz3be Qz3d1 Qz3c0 Qz3bf Qz3cd.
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
End Qz3db.

Module Qz3dc.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c5 Qz149.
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








Import Qz2c2.
End Qz3dc.

Module Qz3dd.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3db Qz3dc Qz2ee Qz1a9 Qz54.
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
End Qz3dd.

Module Qz3de.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz81 Qz3 Qz2c2 Qzf2.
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
End Qz3de.

Module Qz3df.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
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
End Qz3df.
