From Candidate Require Import ProofBatch0006 ProofBatch0000 ProofBatch0005 ProofBatch0004 ProofBatch0009 ProofBatch0012 ProofBatch0003 ProofBatch0007 ProofBatch0015 ProofBatch0013 ProofBatch0014 ProofBatch0001 ProofBatch0008 ProofBatch0011 ProofBatch0010.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words byte alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics Require ast.
From Galette.HOL.src.coretypes Require option.

Module Qz200.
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
Import Qzd5 Qzd4 Qzd Qzb0 Qzb Qz96 Qzc7 Qz136 Qz8a Qzf Qz1e Qzd9 Qzc4 Qz9c Qz9d Qz197.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz6f Qzeb Qz1e4 Qz99 Qz1bd Qz12c Qzb4 Qz1e5 Qz1e8 Qz1e9 Qz1fe Qz1e7 Qz190.
Import Qz1ff Qzfa Qz1ae Qz1c4 Qzec.

Definition frame_opcode_fetch:exp 64:=LoadByte(Op Add [gas_load(strlit "ev")48;Var Local(strlit "pc")]).
Definition frame_error_call:prog 64:=Call(Some(None,None))(strlit "frame_exception")[Var Local(strlit "err")].
Definition frame_dispatch_call:prog 64:=Call(Some(None,Some(strlit "EvmErr",(strlit "err",frame_error_call))))
(strlit "op_dispatch")[frame_opcode_fetch].




Definition dispatch_entry {F} (s:state 64 F) op:=set_locals (FEMPTY |+ (strlit "op",ValWord op)) (dec_clock s).
Lemma frame_call_execution {F} (s t:state 64 F) op k:
code s=guest_table -> eval s frame_opcode_fetch=Some(ValWord op) ->
evaluate(frame_dispatch_call,s)=(None,t) -> source_work statement_steps frame_dispatch_call s=Some k ->
let entry:=dispatch_entry s op in
exists z j,source_work statement_steps dispatcher entry=Some j /\
((exists rv,evaluate(dispatcher,entry)=(Some(panSem.Return rv),z) /\ t=set_locals(locals s) z /\ k=8+j) \/
(exists exn h,evaluate(dispatcher,entry)=(Some(Exception(strlit "EvmErr")exn),z) /\
let u:=set_var(strlit "err")exn(set_locals(locals s)z) in
evaluate(frame_error_call,u)=(None,t) /\ source_work statement_steps frame_error_call u=Some h /\ k=8+j+h)).
Proof.
intros Code Fetch E W entry.
assert (Fn:FLOOKUP guest_table(strlit "op_dispatch")=Some([(strlit "op",One)],(dispatcher,One))) by (vm_compute;reflexivity).
assert (L:lookup_code(code s)(strlit "op_dispatch")[ValWord op]=Some(dispatcher,((FEMPTY |+ (strlit "op",ValWord op)),One))).
{ unfold lookup_code;rewrite Code,Fn;match goal with |-context [bool_decide ?P]=>assert (B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity. }
rewrite evaluate_eqn in E;cbn [frame_dispatch_call evaluate_body extra.OPT_MMAP] in E;rewrite Fetch in E.
rewrite source_work_unfold in W;cbn [frame_dispatch_call work_layer] in W;unfold call_work in W;
cbn [extra.OPT_MMAP] in W;rewrite Fetch in W.
change (extra.OPT_MMAP (eval s) []) with (@Some (list(panSem.v 64)) []) in E,W.
cbn [option.OPTION_BIND] in E,W.
lazymatch type of E with context [lookup_code _ _ ?vs]=>change vs with [ValWord op] in E end.
lazymatch type of W with context [lookup_code _ _ ?vs]=>change vs with [ValWord op] in W end.
rewrite L in E,W;destruct (clock s=?0);try discriminate E;rewrite fix_clock_evaluate in E.
change (set_locals (FEMPTY |+ (strlit "op",ValWord op)) (dec_clock s)) with entry in E,W.
destruct (evaluate(dispatcher,entry)) as [[r|] z] eqn:Run;[destruct r|];try discriminate E.
all:destruct (source_work_total statement_steps dispatcher entry) as (j & J);rewrite J in W;exists z,j;split;[exact J|].
- destruct (negb _) in E;[discriminate E|];injection E as <-;left;eexists;split;[reflexivity|split;[reflexivity|]];injection W as <-;change (8+(j+0)=8+j);lia.
- destruct (bool_decide _) eqn:Tag in E,W;[|discriminate E];apply bool_decide_spec in Tag;subst.
destruct (FLOOKUP _ _) in E,W;[|discriminate E];destruct (_ && _)%bool in E,W;[|discriminate E].
lazymatch type of E with evaluate(_,?st)=_=>destruct(source_work_total statement_steps frame_error_call st) as (h & H) end.
rewrite H in W;injection W as <-;right;eexists _,h;split;[reflexivity|split;[exact E|split;[exact H|]]];change (8+(j+h)=8+j+h);lia.
Qed.
End Qz200.

Module Qz201.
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
Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.

Import Qz122 Qzf6 Qz127 Qz117 Qz116 Qz6f Qzeb Qzfc.
Import Qz99 Qzb0 Qza8 Qzc4 Qz9c.
Import Qz9d Qzb4.
Import Qz129.
Local Opaque evaluate.

Import Qz136 Qz13a Qz190 Qz12c Qz12b Qz96 Qzd9.
Theorem refill_exception_slots {F} (s t:state 64 F) ev left spill ret :
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) ->
eval s (gas_load (strlit "ev") 64)=Some(ValWord left) ->
eval s (gas_load (strlit "ev") 192)=Some(ValWord spill) ->
evaluate(function_body guestFn_refill_frame_state_gas,s)=(Some(panSem.Return ret),t) ->
memory t (ev+n2w 64)%w=panSem.Word(left+spill)%w /\
memory t (ev+n2w 192)%w=panSem.Word(n2w 0) /\ globals t=globals s /\ gas_cell t ev 184=gas_cell s ev 184.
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
change (memory z (ev+n2w 64)%w=panSem.Word(left+spill)%w /\ memory z (ev+n2w 192)%w=panSem.Word(n2w 0) /\ globals z=globals s /\ memory z (ev+n2w 184)%w=memory s (ev+n2w 184)%w).
split;[rewrite Other,OtherCopy by frame_offsets;exact Credit|].
split;[exact Zero|split;[exact G|rewrite Other,OtherCopy,OtherAdd by frame_offsets;reflexivity]].
Qed.

Theorem halt_exception_slots {F} (s t:state 64 F) ev spent left err ret :
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) -> has_word s (strlit "err") err ->
eval s (gas_load (strlit "ev") 184)=Some(ValWord spent) ->
eval s (gas_load (strlit "ev") 64)=Some(ValWord left) ->
evaluate(function_body guestFn_frame_halt,s)=(Some(panSem.Return ret),t) ->
memory t (ev+n2w 64)%w=panSem.Word(n2w 0) /\
memory t (ev+n2w 184)%w=panSem.Word(spent+left)%w /\
memory t (ev+n2w 160)%w=panSem.Word err /\ globals t=globals s.
Proof.
intros Ev Err Spent Left Run.
destruct (return_after_store _ _ _ _ _ _ Run) as (u & Burn & Tail).
destruct (return_after_store _ _ _ _ _ _ Tail) as (v & Clear & Tail').
destruct (return_after_store _ _ _ _ _ _ Tail') as (z & Flag & End).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_);[injection End as <- <-|discriminate End].
pose proof (gas_address_eval s _ ev 184 Ev) as A.
destruct (stored_word _ _ _ _ _ _ A (sum_of_loads s _ _ _ _ Spent Left) Burn) as (_ & Charged & _).
destruct (store_keeps_bindings _ _ _ _ Burn) as (Lu & Gu).
assert (Eu:FLOOKUP (globals u) (strlit "ev")=Some(ValWord ev)) by (rewrite Gu;exact Ev).
destruct (stored_word _ _ _ _ _ _ (gas_address_eval u _ ev 64 Eu) (eq_refl:eval u (panLang.Const(n2w 0))=_) Clear) as (_ & Zero & Other).
destruct (store_keeps_bindings _ _ _ _ Clear) as (Lv & Gv).
assert (Evv:FLOOKUP (globals v) (strlit "ev")=Some(ValWord ev)) by (rewrite Gv;exact Eu).
assert (Er:eval v (Var Local (strlit "err"))=Some(ValWord err)) by (cbn [eval];rewrite Lv,Lu;exact Err).
destruct (stored_word _ _ _ _ _ _ (gas_address_eval v _ ev 160 Evv) Er Flag) as (_ & Error & Rest).
destruct (store_keeps_bindings _ _ _ _ Flag) as (_ & Gz).
change (memory z (ev+n2w 64)%w=panSem.Word(n2w 0) /\ memory z (ev+n2w 184)%w=panSem.Word(spent+left)%w /\ memory z (ev+n2w 160)%w=panSem.Word err /\ globals z=globals s).
split;[rewrite Rest;[exact Zero|frame_offsets]|split;[rewrite Rest,Other;[exact Charged|frame_offsets|frame_offsets]|split;[exact Error|rewrite Gz,Gv,Gu;reflexivity]]].
Qed.

Definition exception_slots {F} (s:state 64 F) ev balance spent :=
gas_cell s ev 64=panSem.Word balance /\ gas_cell s ev 184=panSem.Word spent.
Lemma scalar_write_slots {F} (s t:state 64 F) ev balance spent addr value ptr w :
eval s addr=Some(ValWord ptr) -> eval s value=Some(ValWord w) ->
(ev+n2w 64)%w<>ptr -> (ev+n2w 184)%w<>ptr ->
exception_slots s ev balance spent -> evaluate(Store addr value,s)=(None,t) ->
exception_slots t ev balance spent /\ globals t=globals s.
Proof.
intros A V D1 D2 [L B] E.
destruct (stored_word _ _ _ _ _ _ A V E) as (_ & _ & Other).
unfold exception_slots,gas_cell in *;rewrite !Other by assumption.
split;[auto|exact (proj2 (store_keeps_bindings _ _ _ _ E))].
Qed.
Definition exception_done:prog 64:=Seq (Store (gas_addr (strlit "cur_cont") 32) (panLang.Const(n2w 1)))
(panLang.Return (panLang.Const(n2w 0))).
Lemma exception_done_slots {F} (s t:state 64 F) ev rec balance spent ret :
FLOOKUP (globals s) (strlit "cur_cont")=Some(ValWord rec) ->
(ev+n2w 64)%w<>(rec+n2w 32)%w -> (ev+n2w 184)%w<>(rec+n2w 32)%w ->
exception_slots s ev balance spent -> evaluate(exception_done,s)=(Some(panSem.Return ret),t) ->
exception_slots t ev balance spent.
Proof.
intros Rec D1 D2 Slots E;destruct (return_after_store _ _ _ _ _ _ E) as (u & Mark & End).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_) in End;[injection End as _ <-|discriminate End].
exact (proj1 (scalar_write_slots s u ev balance spent _ (panLang.Const(n2w 1)) _ (n2w 1) (gas_address_eval _ _ _ _ Rec) eq_refl D1 D2 Slots Mark)).
Qed.
Lemma reassociate_seq {F} (s:state 64 F) a b c :
evaluate(Seq (Seq a b) c,s)=evaluate(Seq a (Seq b c),s).
Proof.
rewrite !(evaluate_eqn (Seq _ _) s);cbn [evaluate_body];rewrite !fix_clock_evaluate.
rewrite (evaluate_eqn (Seq a b));cbn [evaluate_body];rewrite fix_clock_evaluate.
destruct (evaluate(a,s)) as [[v|] u];[reflexivity|].
rewrite (evaluate_eqn (Seq b c));cbn [evaluate_body];rewrite fix_clock_evaluate;reflexivity.
Qed.
Definition exception_result {F} (s:state 64 F) ev err left spill spent :=
if bool_decide(err=n2w 1:>word 64)
then exception_slots s ev (left+spill)%w spent
else exception_slots s ev (n2w 0) (spent+(left+spill))%w.
Theorem frame_exception_result {F} (s t:state 64 F) ev rec empty err left spill spent ret :
code s=guest_table -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) ->
FLOOKUP (globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP (globals s) (strlit "evm_empty")=Some(ValWord empty) ->
w2n rec+104<=w2n ev -> w2n ev+280<=dimword 64 ->
has_word s (strlit "err") err -> eval s (frame_slot 64)=Some(ValWord left) ->
eval s (frame_slot 192)=Some(ValWord spill) -> gas_cell s ev 184=panSem.Word spent ->
memaddrs s (ev+n2w 64)%w -> memaddrs s (ev+n2w 184)%w ->
evaluate(function_body guestFn_frame_exception,s)=(Some(panSem.Return ret),t) ->
exception_result t ev err left spill spent.
Proof.
intros C Ev Rec Empty Sep Room Err Left Spill Spent D64 D184 E.
destruct (call_then_return _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & u & [= <-] & Look & Refill & Body).
assert (Fn:FLOOKUP guest_table (strlit "refill_frame_state_gas")=Some([],(function_body guestFn_refill_frame_state_gas,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct (_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct (refill_exception_slots (set_locals (FEMPTY |++ []) (dec_clock s)) u ev left spill rv Ev Left Spill Refill) as (Credit & _ & G & Same).
lazymatch type of Body with evaluate(_,?st)=_=>set (v:=st) in Body end.
assert (D:memaddrs v=memaddrs s) by exact (proj1 (evaluate_invariants _ _ _ _ Refill)).
assert (Cu:code v=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ Refill) C).
change (globals v=globals s) in G;change (gas_cell v ev 184=gas_cell s ev 184) in Same.
assert (Reg:exception_slots v ev (left+spill)%w spent) by (split;[exact Credit|rewrite Same;exact Spent]).
assert (Eu:FLOOKUP (globals v) (strlit "ev")=Some(ValWord ev)) by (rewrite G;exact Ev).
assert (Uerr:has_word v (strlit "err") err) by exact Err.
assert (Apart:forall i,i=64 \/ i=184 -> (ev+n2w i)%w<>(rec+n2w 32)%w).
{ intros i Range Eq;apply (f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
rewrite (evaluate_eqn (Seq _ _)) in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body.
cbn [evaluate_body eval] in Body;rewrite Uerr in Body;cbn [ValWord word_cmp] in Body.
unfold exception_result;destruct (bool_decide (err=n2w 1)) eqn:Eq.
- cbn [negb] in Body;change (negb (bool_decide(n2w 0=n2w 0:>word 64))) with false in Body;cbn iota in Body.
lazymatch type of Body with context [evaluate(?p,v)]=>set (write:=p) in Body end.
destruct (evaluate(write,v)) as [[r|] z] eqn:Store in Body.
{ injection Body as -> ->;exfalso;exact (Qz136.frame_statement_exit write eq_refl _ _ _ Store). }
destruct (scalar_write_slots v z ev (left+spill)%w spent _ (Var Local (strlit "err")) _ err (gas_address_eval _ _ _ 160 Eu) Uerr ltac:(frame_offsets) ltac:(frame_offsets) Reg Store) as (Slots & Gz).
apply (exception_done_slots z t ev rec _ _ ret);[rewrite Gz,G;exact Rec|apply Apart;auto|apply Apart;auto|exact Slots|exact Body].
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
eapply (exception_done_slots y t ev rec);[rewrite Gy,Gx,Gz,G;exact Rec|apply Apart;auto|apply Apart;auto|exact Sy|exact End].
Qed.

(** The parent incorporates exactly the child's unused gas on error.
    Slot 184 receives the child's accounting counter, including the
    additional debit performed by frame_halt. *)
End Qz201.

Module Qz202.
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
Import Qzd5 Qzd4 Qzd Qzb0 Qzb Qz96 Qzc7 Qz136 Qz8a Qzf Qz1e Qzd9 Qzc4 Qz9c Qz9d Qz197.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz6f Qzeb Qz1e4 Qz99 Qz1bd Qz12c Qzb4 Qz1e5 Qz1e8 Qz1e9 Qz1fe Qz1e7 Qz190.
Import Qz1ff Qzfa Qz1ae Qz1c4 Qzec.

Import Qz200 Qz201 Qz171.
Definition frame_stopped {F} (s:state 64 F):=eval s (gas_load(strlit "cur_cont")32)=Some(ValWord(n2w 1)).
Lemma read_stored_scalar {F} (s:state 64 F) e p w:eval s e=Some(ValWord p) ->
memaddrs s p -> memory s p=panSem.Word w -> eval s (panLang.Load One e)=Some(ValWord w).
Proof.
intros A D M;cbn [eval];rewrite A;cbn [ValWord mem_load mem_load_f is_wf_shape].
destruct (classical_dec _);[rewrite M;reflexivity|contradiction].
Qed.
Lemma exception_marks_done {F} (s t:state 64 F) ret:
evaluate(function_body guestFn_frame_exception,s)=(Some(panSem.Return ret),t) -> frame_stopped t.
Proof.
intros E;cbv [function_body guestFn_frame_exception body] in E.
do 2 (lazymatch type of E with evaluate(Seq ?a _,_)=_ =>
destruct (seq_return_after _ _ _ _ _ (fun st en v H=>falls_through_sound a eq_refl st en _ H) E) as (? & _ & Tail);clear E;rename Tail into E end).
destruct (return_after_store _ _ _ _ _ _ E) as (u & Write & End).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_);try discriminate End;injection End as _ <-.
lazymatch type of Write with evaluate(_,?st)=_=>rename st into z end.
assert (Rec:exists rec,FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ pose proof Write as Check;rewrite evaluate_eqn in Check;cbn [evaluate_body eval extra.OPT_MMAP] in Check.
destruct (FLOOKUP _ _) as [[[rec]| | ]|] eqn:R;try discriminate Check;try (eexists;reflexivity). }
destruct Rec as (rec & R).
destruct (stored_word z u (gas_addr(strlit "cur_cont")32) (Const(n2w 1)) _ (n2w 1) (gas_address_eval _ _ _ _ R) eq_refl Write) as (D & Cell & _).
destruct (store_keeps_bindings _ _ _ _ Write) as (_ & G).
assert (R':FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec)) by (rewrite G;exact R).
assert (Du:memaddrs u (rec+n2w 32)%w) by (rewrite (proj1(evaluate_invariants _ _ _ _ Write));exact D).
exact (read_stored_scalar u _ _ _ (gas_address_eval u _ rec 32 R') Du Cell).
Qed.
Lemma frame_error_call_stops {F} (s t:state 64 F):
code s=guest_table -> evaluate(frame_error_call,s)=(None,t) -> frame_stopped t.
Proof.
intros Code E;destruct(source_work_total statement_steps frame_error_call s) as (k & W).
destruct (discard_returned_grade _ _ _ _ _ E W) as (vs & b & ls & sh & rv & z & j & _ & L & Call & _ & -> & _).
assert (Fn:FLOOKUP guest_table(strlit "frame_exception")=Some([(strlit "err",One)],(function_body guestFn_frame_exception,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L;destruct (_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
unfold frame_stopped;exact(exception_marks_done _ _ _ Call).
Qed.

Definition frame_step_select:prog 64:=
match function_body guestFn_run_frames with Dec _ _ _ (Seq (While _ (Dec _ _ _ (Seq p _))) _) => p | _=>panLang.Skip end.
Lemma stopped_frame_select {F} (s t:state 64 F) k:
frame_stopped s -> evaluate(frame_step_select,s)=(None,t) -> source_work statement_steps frame_step_select s=Some k ->
t=set_var(strlit "done")(ValWord(n2w 1)) s /\ k=9.
Proof.
intros St E W;cbv [frame_step_select function_body guestFn_run_frames body] in E,W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite source_work_unfold in W;cbn [work_layer] in W.
lazymatch type of E with context [eval s ?g]=>assert (On:eval s g=Some(ValWord(n2w 1))) by
(change (eval s (Cmp NotEqual (gas_load(strlit "cur_cont")32) (Const(n2w 0)))=Some(ValWord(n2w 1)));
unfold frame_stopped in St;cbn [eval] in *;rewrite St;reflexivity);rewrite On in E,W end.
change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in E,W.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;destruct (is_valid_value _ _ _ _) in E;try discriminate E;injection E as <-.
split;[reflexivity|injection W as <-;reflexivity].
Qed.
End Qz202.

Module Qz203.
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
Import Qzd5 Qzd4 Qzd Qzb0 Qzb Qz96 Qzc7 Qz136 Qz8a Qzf Qz1e Qzd9 Qzc4 Qz9c Qz9d Qz197.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz6f Qzeb Qz1e4 Qz99 Qz1bd Qz12c Qzb4 Qz1e5 Qz1e8 Qz1e9 Qz1fe Qz1e7 Qz190.
Import Qz1ff Qzfa Qz1ae Qz1c4 Qzec.

Import Qz200 Qz201 Qz171.
Import Qz202 Qza0 Qzb1.
Definition mark_frame_done:prog 64:=Assign Local(strlit "done")(Const(n2w 1)).
Lemma choose_frame_step {F} (s t:state 64 F) g p k:
evaluate(If g mark_frame_done p,s)=(None,t) ->
source_work statement_steps (If g mark_frame_done p) s=Some k ->
(t=set_var(strlit "done")(ValWord(n2w 1)) s /\ k=1+operand_steps g+2) \/
(exists j,evaluate(p,s)=(None,t) /\ source_work statement_steps p s=Some j /\ k=1+operand_steps g+j).
Proof.
intros E W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite source_work_unfold in W;cbn [work_layer] in W.
destruct (eval s g) as [[[w]| | ]|];try discriminate E;destruct (negb _) in E,W.
- destruct (assignment_state _ _ _ _ E) as (v & [= <-] & ->);left;split;[reflexivity|].
injection W as <-;change (1+operand_steps g+(2+0)=1+operand_steps g+2);lia.
- destruct(source_work_total statement_steps p s) as (j & J);rewrite <-source_work_unfold,J in W.
right;exists j;split;[exact E|split;[exact J|injection W as <-;reflexivity]].
Qed.

Lemma scoped_step_work {F} (s t:state 64 F) key sh e p k:
evaluate(Dec key sh e p,s)=(None,t) -> source_work statement_steps (Dec key sh e p) s=Some k ->
exists v u j,eval s e=Some v /\ evaluate(p,set_var key v s)=(None,u) /\
source_work statement_steps p (set_var key v s)=Some j /\ t=leave_local s u key /\ k=1+operand_steps e+j.
Proof.
intros E W;destruct (normal_decl _ _ _ _ _ _ E) as (v & u & V & Run & ->).
rewrite source_work_unfold in W;cbn [work_layer] in W;rewrite V in W.
assert (Shape:bool_decide(sh=shape_of v)=true).
{ rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite V in E;destruct (bool_decide _);[reflexivity|discriminate E]. }
rewrite Shape,<-source_work_unfold in W;destruct (source_work_total statement_steps p (set_var key v s)) as (j & J).
change (set_locals (locals s |+ (key,v)) s) with (set_var key v s) in W;rewrite J in W.
exists v,u,j;repeat split;assumption || (injection W as <-;reflexivity).
Qed.
Definition frame_call_state {F} (s:state 64 F) pc:=set_var(strlit "err")(ValWord(n2w 0))(set_var(strlit "pc")pc s).
Theorem frame_step_selection {F} (s t:state 64 F) k:
evaluate(frame_step_select,s)=(None,t) -> source_work statement_steps frame_step_select s=Some k ->
(has_word t (strlit "done")(n2w 1) /\ state_frame t=state_frame s /\ (k=9 \/ k=16 \/ k=28)) \/
(exists pc u j,eval s (gas_load(strlit "ev")0)=Some pc /\
evaluate(frame_dispatch_call,frame_call_state s pc)=(None,u) /\
source_work statement_steps frame_dispatch_call (frame_call_state s pc)=Some j /\
t=leave_local s (leave_local (set_var(strlit "pc")pc s) u (strlit "err")) (strlit "pc") /\ k=28+j).
Proof.
intros E W.
destruct (choose_frame_step _ _ _ _ _ E W) as [(-> & ->)|(j & Next & J & ->)].
{ left;split;[apply bind_same|split;[reflexivity|left;reflexivity]]. }
destruct (choose_frame_step _ _ _ _ _ Next J) as [(-> & ->)|(h & More & H & ->)].
{ left;split;[apply bind_same|split;[reflexivity|right;left;reflexivity]]. }
destruct (scoped_step_work _ _ _ _ _ _ _ More H) as (pc & z & g & Pc & Select & G & -> & ->).
destruct (choose_frame_step _ _ _ _ _ Select G) as [(-> & ->)|(a & Execute & A & ->)].
{ left;split;[|split;[reflexivity|right;right;reflexivity]].
unfold has_word,leave_local;cbn [set_var set_locals locals res_var];destruct (FLOOKUP(locals s)(strlit "pc"));
rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;reflexivity. }
destruct (scoped_step_work _ _ _ _ _ _ _ Execute A) as (v & u & n & [= <-] & Call & N & -> & ->).
right;exists pc,u,n;repeat split;assumption || (change (7+(7+(5+(7+(2+n))))=28+n);lia).
Qed.
End Qz203.

Module Qz204.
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
Import Qzd5 Qzd4 Qzd Qzb0 Qzb Qz96 Qzc7 Qz136 Qz8a Qzf Qz1e Qzd9 Qzc4 Qz9c Qz9d Qz197.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz6f Qzeb Qz1e4 Qz99 Qz1bd Qz12c Qzb4 Qz1e5 Qz1e8 Qz1e9 Qz1fe Qz1e7 Qz190.
Import Qz1ff Qzfa Qz1ae Qz1c4 Qzec.
Definition balance_call:prog 64:=Call(Some(None,None))(strlit "op_balance") [].
Definition balance_leaf:=Seq balance_call (panLang.Return(Const(n2w 0))).
Lemma balance_route:dispatch_route(n2w 49) dispatcher=Some(33,Some balance_leaf).
Proof. vm_compute;reflexivity. Qed.
End Qz204.

Module Qz205.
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
Import Qzd5 Qzd4 Qzd Qzb0 Qzb Qz96 Qzc7 Qz136 Qz8a Qzf Qz1e Qzd9 Qzc4 Qz9c Qz9d Qz197.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz6f Qzeb Qz1e4 Qz99 Qz1bd Qz12c Qzb4 Qz1e5 Qz1e8 Qz1e9 Qz1fe Qz1e7 Qz190.
Import Qz1ff Qzfa Qz1ae Qz1c4 Qzec.

Import Qz200 Qz204 Qzf9 Qz1fd Qz116.





Lemma frame_handler_quote:guest_quote statement_steps 3 frame_error_call=Some 95.
Proof. vm_compute;reflexivity. Qed.
End Qz205.

Module Qz206.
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
Import Qzd5 Qzd4 Qzd Qzb0 Qzb Qz96 Qzc7 Qz136 Qz8a Qzf Qz1e Qzd9 Qzc4 Qz9c Qz9d Qz197.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz6f Qzeb Qz1e4 Qz99 Qz1bd Qz12c Qzb4 Qz1e5 Qz1e8 Qz1e9 Qz1fe Qz1e7 Qz190.
Import Qz1ff Qzfa Qz1ae Qz1c4 Qzec.

Import Qz200 Qz201 Qz171.
Import Qz202 Qza0 Qzb1.
Import Qz203 Qz205 Qz22.
Definition frame_iteration:=match function_body guestFn_run_frames with Dec _ _ _ (Seq(While _ p)_)=>p|_=>panLang.Skip end.
Definition frame_finish_select:=match frame_iteration with Dec _ _ _ (Seq _ p)=>p|_=>panLang.Skip end.
Definition before_selection {F}(s:state 64 F):=set_var(strlit "done")(ValWord(n2w 0))s.
Lemma normal_sequence_work {F} (s t:state 64 F) p q k:
evaluate(Seq p q,s)=(None,t) -> source_work statement_steps (Seq p q) s=Some k ->
exists u j h,evaluate(p,s)=(None,u) /\ source_work statement_steps p s=Some j /\
evaluate(q,u)=(None,t) /\ source_work statement_steps q u=Some h /\ k=1+j+h.
Proof.
intros E W;destruct (seq_done _ _ _ _ E) as (u & P & Q).
rewrite source_work_unfold in W;cbn [work_layer] in W;rewrite P,<-!source_work_unfold in W.
destruct(source_work_total statement_steps p s) as (j & J),(source_work_total statement_steps q u) as (h & H).
rewrite J,H in W;injection W as <-;exists u,j,h;repeat split;assumption || (change (1+(j+h)=1+j+h);lia).
Qed.
Lemma finish_skipped {F} (s t:state 64 F) k:
has_word s (strlit "done")(n2w 0) -> evaluate(frame_finish_select,s)=(None,t) ->
source_work statement_steps frame_finish_select s=Some k -> t=s /\ k=5.
Proof.
intros D E W;cbv [frame_finish_select frame_iteration function_body guestFn_run_frames body] in E,W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite source_work_unfold in W;cbn [work_layer] in W.
lazymatch type of E with context [eval s ?g]=>assert (Off:eval s g=Some(ValWord(n2w 0))) by
(cbn [eval];rewrite D;reflexivity);rewrite Off in E,W end.
change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in E,W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;injection E as <-;split;[reflexivity|injection W as <-;reflexivity].
Qed.
Lemma frame_fetch_byte {F} (s t:state 64 F):
evaluate(frame_dispatch_call,s)=(None,t) ->
exists b:word 8,eval s frame_opcode_fetch=Some(ValWord(w2w b)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [frame_dispatch_call evaluate_body extra.OPT_MMAP] in E.
destruct(eval s frame_opcode_fetch) as [v|] eqn:V;[|discriminate E].
assert (ByteVal:forall a,eval s (LoadByte a)=Some v -> exists b:word 8,v=ValWord(w2w b)).
{ intro a;cbn [eval];destruct(eval s a) as [[[p]| | ]|];try discriminate;destruct(mem_load_byte _ _ _ _) as [b|];try discriminate;intros [= <-];eexists;reflexivity. }
destruct (ByteVal _ V) as (b & ->);exists b;reflexivity.
Qed.
Lemma frame_call_preserves_done {F} (s t:state 64 F) k:
code s=guest_table -> evaluate(frame_dispatch_call,s)=(None,t) -> source_work statement_steps frame_dispatch_call s=Some k ->
FLOOKUP(locals t)(strlit "done")=FLOOKUP(locals s)(strlit "done").
Proof.
intros C E W;destruct(frame_fetch_byte s t E) as (b & B).
destruct(frame_call_execution _ _ _ _ C B E W) as (z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- reflexivity.
- destruct (discard_returned_grade _ _ _ _ _ Handler H) as (vs & pc & ls & sh & rv & fin & n & _ & _ & _ & _ & -> & _).
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem frame_iteration_split {F} (s t:state 64 F) k:
code s=guest_table -> evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some k ->
((exists mid u j,evaluate(frame_step_select,before_selection s)=(None,mid) /\ has_word mid (strlit "done")(n2w 1) /\ state_frame mid=state_frame s /\
evaluate(frame_finish_select,mid)=(None,u) /\ source_work statement_steps frame_finish_select mid=Some j /\
state_frame t=state_frame u /\ (k=12+j \/ k=19+j \/ k=31+j)) \/
(exists pc u (b:word 8) j,let entry:=frame_call_state (before_selection s) pc in
eval s (gas_load(strlit "ev")0)=Some pc /\ eval entry frame_opcode_fetch=Some(ValWord(w2w b)) /\
evaluate(frame_dispatch_call,entry)=(None,u) /\ source_work statement_steps frame_dispatch_call entry=Some j /\
state_frame t=state_frame u /\ k=36+j)).
Proof.
intros C E W.
destruct (scoped_step_work _ _ _ _ _ _ _ E W) as (v & fin & b & [= <-] & Body & B & -> & K).
destruct (normal_sequence_work _ _ _ _ _ Body B) as (mid & j & h & Select & J & Finish & H & ->).
destruct (frame_step_selection _ _ _ Select J) as [(D & Data & Choices)|(pc & u & n & Pc & Call & N & -> & ->)].
- left;exists mid,fin,h;split;[exact Select|];split;[exact D|split;[exact Data|split;[exact Finish|split;[exact H|split;[reflexivity|]]]]].
change (k=2+(1+j+h)) in K;lia.
- right;destruct (frame_fetch_byte _ _ Call) as (byte & Byte).
assert (D:has_word u (strlit "done")(n2w 0)).
{ unfold has_word;rewrite (frame_call_preserves_done (frame_call_state (before_selection s) pc) u n C Call N).
unfold frame_call_state,before_selection;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Finish with evaluate(_,?st)=_=>set (last:=st) in * end.
assert (Dl:has_word last (strlit "done")(n2w 0)).
{ unfold last,leave_local,has_word;cbn [set_locals set_var locals res_var].
repeat match goal with |- context [match ?x with Some _=>_ | None=>_ end]=>destruct x end;
rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
destruct (finish_skipped last fin h Dl Finish H) as (-> & ->).
exists pc,u,byte,n;split;[exact Pc|split;[exact Byte|split;[exact Call|split;[exact N|split;[reflexivity|]]]]].
change (k=2+(1+(28+n)+5)) in K;lia.
Qed.
End Qz206.

Module Qz207.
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
Import Qzd5 Qzd4 Qzd Qzb0 Qzb Qz96 Qzc7 Qz136 Qz8a Qzf Qz1e Qzd9 Qzc4 Qz9c Qz9d Qz197.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz6f Qzeb Qz1e4 Qz99 Qz1bd Qz12c Qzb4 Qz1e5 Qz1e8 Qz1e9 Qz1fe Qz1e7 Qz190.
Import Qz1ff Qzfa Qz1ae Qz1c4 Qzec.

Import Qz200 Qz201 Qz171.
Import Qz202 Qza0 Qzb1.
Import Qz203 Qz205 Qz22.
Import Qz206 Qzbf Qz70.
Definition ordinary_run {F} (p:prog 64):=forall (s t:state 64 F) r,evaluate(p,s)=(r,t) -> ordinary_exit r.
Fixpoint handler_flow (depth:nat) (p:prog 64):bool:=
if falls_through p then true else
match depth with O=>false|S d=>match p with
| Dec _ _ _ q=>handler_flow d q
| Seq a b | If _ a b=>handler_flow d a && handler_flow d b
| Call(Some(None,Some(_,(_,handler)))) _ _=>handler_flow d handler
| _=>false end end.
Lemma catching_flow {F} tag key h f args:
@ordinary_run F h -> @ordinary_run F (Call(Some(None,Some(tag,(key,h)))) f args).
Proof.
intros IH st t r E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _);[|injection E as <- _;exact I];destruct (lookup_code _ _ _) as [[pc [ls sh]]|];[|injection E as <- _;exact I].
destruct (clock st=?0);[injection E as <- _;exact I|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[res|] u];[destruct res|];try solve [injection E as <- _;exact I].
- destruct (negb _) in E;injection E as <- _;exact I.
- destruct (bool_decide _) in E;[|injection E as <- _;exact I].
destruct (FLOOKUP _ _) in E;[|injection E as <- _;exact I];destruct (_ && _)%bool in E;[exact (IH _ _ _ E)|injection E as <- _;exact I].
Qed.
Lemma handler_flow_sound {F} depth p:handler_flow depth p=true -> @ordinary_run F p.
Proof.
revert p;induction depth as [|d IH];intros p H;cbn [handler_flow] in H;destruct(falls_through p) eqn:Flow;try discriminate H;try exact (falls_through_sound p Flow).
destruct p;try discriminate H.
- intros st t r E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval st e);[destruct (bool_decide _)|];try solve [injection E as <- _;exact I].
destruct (evaluate(p,_)) as [o u] eqn:R;injection E as <- _;exact (IH _ H _ _ _ R).
- apply Bool.andb_true_iff in H as (A & B);intros st t r E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st)) as [[res|] u] eqn:R;[injection E as <- _;exact(IH _ A _ _ _ R)|exact(IH _ B _ _ _ E)].
- apply Bool.andb_true_iff in H as (A & B);intros st t r E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e) as [[[w]| | ]|];try solve [injection E as <- _;exact I].
destruct(negb _) in E;[exact(IH _ A _ _ _ E)|exact(IH _ B _ _ _ E)].
- destruct o as [[[dst|] [[tag [key h]]|]]|];try discriminate H;apply catching_flow;exact(IH _ H).
Qed.
Lemma frame_iteration_flow {F}:@ordinary_run F frame_iteration.
Proof. apply (handler_flow_sound 16);vm_compute;reflexivity. Qed.

Definition frame_guard:exp 64:=Cmp NotEqual (Var Local(strlit "go")) (Const(n2w 0)).
Definition frame_loop:prog 64:=While frame_guard frame_iteration.
Inductive frame_trace {F}:state 64 F -> state 64 F -> N -> Prop:=
| frames_finished s:eval s frame_guard=Some(ValWord(n2w 0)) -> frame_trace s s 4
| frames_stepped s u t j rest:enters_loop frame_guard s=true ->
evaluate(frame_iteration,dec_clock s)=(None,u) -> source_work statement_steps frame_iteration (dec_clock s)=Some j ->
frame_trace u t rest -> frame_trace s t (4+(j+rest)).
Lemma frame_loop_run {F} (s t:state 64 F) r k:
evaluate(frame_loop,s)=(r,t) -> source_work statement_steps frame_loop s=Some k ->
ordinary_exit r /\ (r=None -> frame_trace s t k).
Proof.
remember (clock s) as fuel eqn:Rank;revert s t r k Rank.
induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0);intros s t r k -> E W.
unfold frame_loop in E,W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold enters_loop in W.
destruct(eval s frame_guard) as [[[w]| | ]|] eqn:Guard;try solve [injection E as <- <-;split;[exact I|discriminate]].
destruct (bool_decide(w=n2w 0)) eqn:Z;cbn [negb] in E,W.
- apply bool_decide_spec in Z;subst w;injection E as <- <-;injection W as <-;split;[exact I|intros _;apply frames_finished;exact Guard].
- destruct (clock s=?0) eqn:Clock;[injection E as <- <-;split;[exact I|discriminate]|].
rewrite fix_clock_evaluate in E;destruct (evaluate(frame_iteration,dec_clock s)) as [[v|] u] eqn:Run.
{ pose proof(frame_iteration_flow _ _ _ Run) as Exit;destruct v;try contradiction;injection E as <- <-;split;try exact I;discriminate. }
cbn [negb andb repeats_loop] in W;rewrite <-source_work_unfold in W.
destruct (source_work_total statement_steps frame_iteration (dec_clock s)) as (j & J).
destruct (source_work_total statement_steps frame_loop u) as (rest & H).
fold frame_loop in W;rewrite J,H in W;injection W as <-.
pose proof(evaluate_clock _ _ _ _ Run) as Less;cbn [clock dec_clock set_clock] in Less;apply N.eqb_neq in Clock.
destruct (IH (clock u) ltac:(lia) u t r rest eq_refl E H) as (Exit & Rec);split;[exact Exit|intro NoneR].
apply (frames_stepped s u t j rest);[unfold enters_loop;rewrite Guard,Z;apply N.eqb_neq in Clock;rewrite Clock;reflexivity|exact Run|exact J|exact(Rec NoneR)].
Qed.

Import Qz1ad.
Theorem run_frames_trace {F} (s t:state 64 F) rv k:
evaluate(function_body guestFn_run_frames,s)=(Some(panSem.Return rv),t) ->
source_work statement_steps (function_body guestFn_run_frames) s=Some k ->
exists fin j,frame_trace (set_var(strlit "go")(ValWord(n2w 1))s) fin j /\ state_frame t=state_frame fin /\ k=5+j.
Proof.
intros E W.
destruct (returned_decl _ _ _ _ _ _ _ E) as (v & u & [= <-] & Body & ->).
destruct (returned_decl_grade _ _ _ _ _ _ _ _ E W) as (v & u' & n & [= <-] & Body' & N & K).
rewrite Body in Body';injection Body' as <-.
assert (NoReturn:forall (a b:state 64 F) x,evaluate(frame_loop,a)<>(Some(panSem.Return x),b)).
{ intros a b x R;destruct(source_work_total statement_steps frame_loop a) as (g & G);exact(proj1(frame_loop_run a b _ g R G)). }
destruct (returned_seq_grade _ _ _ _ _ _ NoReturn Body N) as (fin & j & h & Loop & J & End & H & ->).
exists fin,j;split;[exact(proj2(frame_loop_run _ _ _ j Loop J) eq_refl)|].
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_);try discriminate End;injection End as _ <-.
split;[reflexivity|rewrite source_work_unfold in H;injection H as <-;change (k=2+(1+(j+2))) in K;lia].
Qed.
(** The potential may count regular gas, outstanding frame completions, or
    any other resource proved to decrease across an actual iteration. *)
End Qz207.

Module Qz208.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d1 Qz1d5 Qz1e2 Qz6f Qzeb Qza1 Qzec Qzf Qzb Qzd Qz1d0 Qz1e3 Qz70.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition block_body:=function_body guestFn_execute_block.
Definition tx_guard:exp 64:=Cmp Less (loc "i") (loc "ntx").
Definition tx_call:prog 64:=Call(Some(None,None))(strlit "process_transaction")[loc "tx";loc "i"].
Definition tx_advance:prog 64:=Assign Local (strlit "i") (increment (strlit "i")(n2w 1)).
Definition scaled_index:exp 64:=Panop Mul [loc "i";Const(n2w 16)].
Definition decode_args:list(exp 64):=[panLang.Load One(Op Add [loc "ptxs";scaled_index]);
panLang.Load One(Op Add [loc "ptxs";scaled_index;Const(n2w 8)])].
Definition tx_cont:=Seq Skip (Seq tx_call (Seq Skip tx_advance)).
Definition tx_iteration:=DecCall(strlit "tx") One (strlit "decode_transaction") decode_args tx_cont.
Definition tx_loop:=While tx_guard tx_iteration.
Definition tx_loop_tail:=match declaration_named (strlit "ptxs") block_body with
| Some(Dec _ _ _ (Dec _ _ _ (Seq _ q)))=>q | _=>Skip end.
Definition tx_loop_mark (p:prog 64):=match p with
| Seq (While _ (DecCall _ _ f _ _)) _=>bool_decide(f=strlit "decode_transaction") | _=>false end.



Lemma completed_tx_call {F} (s t:state 64 F) k :
code s=guest_table -> evaluate(tx_call,s)=(None,t) ->
source_work statement_steps tx_call s=Some k ->
exists (entry z:state 64 F) ret j, evaluate(tx_body,entry)=(Some(panSem.Return ret),z) /\
memaddrs entry=memaddrs s /\ memory_globals entry=memory_globals s /\ memory_globals t=memory_globals z /\
code entry=guest_table /\ source_work statement_steps tx_body entry=Some j /\ reached tx_call s tx_body entry /\ k=3+j.
Proof.
intros C E W;unfold tx_call in E,W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate E].
destruct (lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|discriminate E].
assert (Fn:FLOOKUP guest_table(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(tx_body,One))) by (vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ C Fn L) as ->.
destruct (clock s=?0) eqn:Clock;[discriminate E|];rewrite fix_clock_evaluate in E.
set(entry:=set_locals ls (dec_clock s)) in *.
destruct(evaluate(tx_body,entry)) as [[r|] z] eqn:B;[destruct r|];try discriminate E.
destruct(source_work_total statement_steps tx_body entry) as (j & J);rewrite J in W.
destruct(negb _) in E;[discriminate E|];injection E as <-.
assert (Enter:entry_call s (strlit "process_transaction") [loc "tx";loc "i"] tx_body ls rt) by (exists vs;split;[exact Args|split;[exact L|apply N.eqb_neq,Clock]]).
assert (R:reached tx_call s tx_body entry) by (eapply reached_child;[apply reached_root|exact (called_run _ _ _ _ _ _ _ Enter)]).
exists entry,z,v,j;split;[exact B|];split;[reflexivity|];split;[reflexivity|];split;[reflexivity|];split;[exact C|];split;[exact J|];split;[exact R|];injection W as <-;change (3+(j+0)=3+j);lia.
Qed.

Lemma completed_tx_cont {F} (s t:state 64 F) k :
code s=guest_table -> evaluate(tx_cont,s)=(None,t) ->
source_work statement_steps tx_cont s=Some k ->
exists (entry z:state 64 F) ret j, evaluate(tx_body,entry)=(Some(panSem.Return ret),z) /\
memaddrs entry=memaddrs s /\ memory_globals entry=memory_globals s /\ memory_globals t=memory_globals z /\
code entry=guest_table /\ source_work statement_steps tx_body entry=Some j /\ reached tx_cont s tx_body entry /\ k=12+j.
Proof.
intros C E W;unfold tx_cont in E,W.
assert (Sk:forall u:state 64 F,evaluate(Skip,u)=(None,u)) by (intro u;rewrite evaluate_eqn;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,Sk,evaluate_eqn in E.
cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite source_work_unfold in W;cbn [work_layer] in W;rewrite Sk in W.
destruct(evaluate(tx_call,s)) as [[r|] u] eqn:Call;[discriminate E|].
rewrite Sk in W;rewrite <-source_work_unfold in W.
destruct(source_work_total statement_steps tx_call s) as (j & J);rewrite J in W.
destruct(completed_tx_call _ _ _ C Call J) as (entry & z & ret & h & B & EntryDom & InMem & OutMem & Code & H & Rc & ->).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,Sk,evaluate_eqn in E;cbn [tx_advance evaluate_body] in E.
destruct(eval u _) as [v|];[|discriminate E];destruct(is_valid_value _ _ _ _);[|discriminate E];injection E as <-.
assert (CallReached:reached tx_cont s tx_call s).
{ eapply reached_child;[eapply reached_child;[apply reached_root|exact (seq_right_run _ _ _ _ (Sk s))]|apply seq_left_run]. }
pose proof (reached_trans _ _ _ _ _ _ CallReached Rc) as EntryReached.
exists entry,z,ret,h;repeat (split;[assumption|]);injection W as <-;change (1+(1+(1+((3+h)+(1+(1+4)))))=12+h);lia.
Qed.

Definition iteration_overhead:=statement_steps tx_iteration+12.
Theorem completed_tx_iteration {F} (s t:state 64 F) k :
code s=guest_table -> evaluate(tx_iteration,s)=(None,t) ->
source_work statement_steps tx_iteration s=Some k ->
exists (decode decode_end entry z:state 64 F) tx ret d j,
evaluate(function_body guestFn_decode_transaction,decode)=(Some(panSem.Return tx),decode_end) /\
source_work statement_steps (function_body guestFn_decode_transaction) decode=Some d /\
memaddrs entry=memaddrs s /\ memaddrs decode=memaddrs s /\ code decode=code s /\ memory_globals decode=memory_globals s /\ memory_globals entry=memory_globals decode_end /\
memory_globals t=memory_globals z /\ evaluate(tx_body,entry)=(Some(panSem.Return ret),z) /\ code entry=guest_table /\
source_work statement_steps tx_body entry=Some j /\ reached tx_iteration s tx_body entry /\ k=iteration_overhead+d+j.
Proof.
intros C E W;unfold tx_iteration in E,W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|discriminate E].
assert (Fn:FLOOKUP guest_table(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_decode_transaction,One))) by (vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ C Fn L) as ->.
destruct(clock s=?0) eqn:Clock;[discriminate E|];rewrite fix_clock_evaluate in E.
set(decode:=set_locals ls (dec_clock s)) in *.
destruct(evaluate(function_body guestFn_decode_transaction,decode)) as [[r|] z] eqn:B;[destruct r|];try discriminate E.
destruct (_ && _)%bool eqn:Shapes;[|discriminate E].
lazymatch type of E with context[evaluate(tx_cont,?st)]=>set(cont:=st) in * end.
destruct(evaluate(tx_cont,cont)) as [o u] eqn:T;injection E as -> <-.
destruct(source_work_total statement_steps (function_body guestFn_decode_transaction) decode) as (d & D);rewrite D in W.
destruct(source_work_total statement_steps tx_cont cont) as (h & H);rewrite H in W.
assert (Cc:code cont=guest_table) by (change(code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ B);exact C).
destruct(completed_tx_cont _ _ _ Cc T H) as (entry & last & ret & j & Run & EntryDom & InMem & OutMem & Code & J & Rc & ->).
assert (Me:memaddrs entry=memaddrs s) by (rewrite EntryDom;exact(proj1(evaluate_invariants _ _ _ _ B))).
assert (Enter:entry_call s (strlit "decode_transaction") decode_args (function_body guestFn_decode_transaction) ls rt)
by (exists vs;split;[exact Args|split;[exact L|apply N.eqb_neq,Clock]]).
apply Bool.andb_true_iff in Shapes as [Sh Rt];apply bool_decide_spec in Sh,Rt.
assert (Cont:reached tx_iteration s tx_cont cont) by
(eapply reached_child;[apply reached_root|eapply continuation_run;[exact Enter|exact B|exact Sh|exact Rt]]).
pose proof (reached_trans _ _ _ _ _ _ Cont Rc) as EntryReached.
exists decode,z,entry,last,v,ret,d,j;repeat (split;[assumption || reflexivity|]);injection W as <-;change (statement_steps tx_iteration+(d+(12+j))=iteration_overhead+d+j);unfold iteration_overhead;lia.
Qed.

Import Qz207 Qzbf.
Lemma tx_iteration_flow {F}:@ordinary_run F tx_iteration.
Proof. apply (handler_flow_sound 16);vm_compute;reflexivity. Qed.

(** The two lists align each transaction's evaluation with the cost of decoding it. *)
Inductive block_transactions {F}:state 64 F -> state 64 F -> list N -> list N -> Prop:=
| transactions_finished s:eval s tx_guard=Some(ValWord(n2w 0)) -> block_transactions s s [] []
| transactions_stepped (s u t decode dz entry z:state 64 F) tx ret d j decoded processed :
enters_loop tx_guard s=true -> evaluate(tx_iteration,dec_clock s)=(None,u) ->
evaluate(function_body guestFn_decode_transaction,decode)=(Some(panSem.Return tx),dz) ->
source_work statement_steps (function_body guestFn_decode_transaction) decode=Some d ->
memaddrs entry=memaddrs s -> memaddrs decode=memaddrs s -> code decode=code s -> memory_globals decode=memory_globals s -> memory_globals entry=memory_globals dz -> memory_globals u=memory_globals z ->
evaluate(tx_body,entry)=(Some(panSem.Return ret),z) -> code entry=guest_table ->
source_work statement_steps tx_body entry=Some j ->
reached tx_iteration (dec_clock s) tx_body entry ->
block_transactions u t decoded processed -> block_transactions s t (d::decoded) (j::processed).

Definition loop_total decoded processed:=
4+(4+iteration_overhead)*N.of_nat(List.length decoded)+fold_right N.add 0 decoded+fold_right N.add 0 processed.
Lemma tx_loop_run {F} (s t:state 64 F) r k :
code s=guest_table -> evaluate(tx_loop,s)=(r,t) -> source_work statement_steps tx_loop s=Some k ->
ordinary_exit r /\ (r=None -> exists decoded processed,block_transactions s t decoded processed /\ k=loop_total decoded processed).
Proof.
remember (clock s) as fuel eqn:Rank;revert s t r k Rank.
induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0);intros s t r k -> C E W.
unfold tx_loop in E,W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold enters_loop in W.
destruct(eval s tx_guard) as [[[w]| | ]|] eqn:Guard;try solve [injection E as <- <-;split;[exact I|discriminate]].
destruct (bool_decide(w=n2w 0)) eqn:Z;cbn [negb] in E,W.
- apply bool_decide_spec in Z;subst w;injection E as <- <-;injection W as <-;split;[exact I|intros _;exists [],[];split;[constructor;exact Guard|reflexivity]].
- destruct (clock s=?0) eqn:Clock;[injection E as <- <-;split;[exact I|discriminate]|].
rewrite fix_clock_evaluate in E;destruct (evaluate(tx_iteration,dec_clock s)) as [[v|] u] eqn:Run.
{ pose proof(tx_iteration_flow _ _ _ Run) as Exit;destruct v;try contradiction;injection E as <- <-;split;try exact I;discriminate. }
cbn [negb andb repeats_loop] in W;rewrite <-source_work_unfold in W.
destruct (source_work_total statement_steps tx_iteration (dec_clock s)) as (j & J).
destruct (source_work_total statement_steps tx_loop u) as (rest & H).
fold tx_loop in W;rewrite J,H in W;injection W as <-.
pose proof(evaluate_clock _ _ _ _ Run) as Less;cbn [clock dec_clock set_clock] in Less;apply N.eqb_neq in Clock.
destruct (IH (clock u) ltac:(lia) u t r rest eq_refl (eq_trans (evaluate_code_invariant _ _ _ _ Run) C) E H) as (Exit & Rec);split;[exact Exit|intro NoneR].
destruct (completed_tx_iteration (dec_clock s) u j C Run J) as
(decode & dz & entry & z & tx & ret & d & h & D & DW & EntryDom & Dom & DecCode & Begin & Middle & End & Tx & Code & TW & EntryReached & ->).
destruct (Rec NoneR) as (decoded & processed & Tail & Cost).
exists (d::decoded),(h::processed);split.
+ econstructor;[unfold enters_loop;rewrite Guard,Z;apply N.eqb_neq in Clock;rewrite Clock;reflexivity|exact Run|exact D|exact DW|exact EntryDom|exact Dom|exact DecCode|exact Begin|exact Middle|exact End|exact Tx|exact Code|exact TW|exact EntryReached|exact Tail].
+ change (4+((iteration_overhead+d+h)+rest)=loop_total (d::decoded) (h::processed));rewrite Cost;unfold loop_total;cbn [List.length fold_right];rewrite Nat2N.inj_succ;nia.
Qed.


Import Qz1db Qz1ae.
End Qz208.

Module Qz209.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Qz208 Qzb Qz76 Qz8b Qzaa Qz1c Qz1e Qz1d0 Qz1db Qz6f Qzeb.
Open Scope N_scope.
Definition transaction_rank {F}:state 64 F -> N:=index_rank (strlit "ptxs") (strlit "i") 16 1.

Lemma transaction_rank_step {F} (s u:state 64 F) :
memaddrs s=ordinaryDomain -> evaluate(tx_iteration,dec_clock s)=(None,u) ->
transaction_rank u<transaction_rank s.
Proof.
intros Dom Run.
set (base:=strlit "ptxs");set (key:=strlit "i").
assert (Read:head_read tx_iteration=Some(false,indexed_address base key 16)) by reflexivity.
destruct(head_read_active _ _ _ _ _ _ Read Run (or_introl eq_refl)) as (v & V).
destruct(loaded_inside _ _ (dec_clock s) _ Dom V) as (w & A & Inside).
destruct(indexed_inputs _ _ _ _ _ A) as (p & i & P & I & Eq);injection Eq as ->.
pose proof(nested_stride_sound base tx_iteration 0 eq_refl (dec_clock s) p P) as B.
pose proof(nested_stride_sound key tx_iteration 1 eq_refl (dec_clock s) i I) as J.
rewrite Run,(proj1 WORD_ADD_0) in B;rewrite Run in J.
unfold transaction_rank,index_rank;fold base key.
rewrite (indexed_eval _ _ _ _ _ 16 B J),indexed_addr_advance.
unfold dec_clock in A;rewrite eval_set_clock in A;rewrite A.
apply arena_rank_decreases;[split;reflexivity || discriminate|exact Inside].
Qed.




Lemma reached_domain {F} root (s:state 64 F) p t :
reached root s p t -> memaddrs t=memaddrs s.
Proof.
intro R;induction R;[reflexivity|];rewrite <-IHR;destruct H;try reflexivity;
match goal with E:evaluate(_,?st)=(_,?z) |- _=>exact (proj1(evaluate_invariants _ _ _ _ E)) end.
Qed.

Definition transaction_capacity:=(heapEnd-sourceBase+15)/16.
Lemma transaction_rank_cap {F} (s:state 64 F):transaction_rank s<=transaction_capacity.
Proof.
unfold transaction_rank,index_rank,transaction_capacity.
destruct (eval s _) as [[[w]| | ]|];try lia.
unfold arena_rank;apply N.Div0.div_le_mono;lia.
Qed.
Example transaction_capacity_value:transaction_capacity=1944059871.
Proof. vm_compute;reflexivity. Qed.
End Qz209.

Module Qz20a.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import Qz117 Qz116.
Open Scope N_scope.
Import Qza9 Qz106 Qzfc Qzf Qzd.
Import Ast.
Definition decoder_names:=transaction_dependencies ++ map strlit ["decode_access_list";"decode_authorizations";"decode_transaction_rlp";"decode_transaction"].
Definition decoder_table:=fold_left add_with_ticks decoder_names (affine_prices 1).

Import panLang.
Import panSem.
Import Qzf6 Qz6f Qzeb Qz1d0 Qz1e Qz209 Qz208.


Lemma decoder_table_sound {F}:@normal_env F (normal_lookup decoder_table).
Proof.
unfold decoder_table;generalize (@affine_prices_sound F 1);generalize (affine_prices 1).
induction decoder_names as [|f fs IH];intros m Env;cbn [fold_left];[exact Env|apply IH,add_with_ticks_sound,Env].
Qed.
End Qz20a.

Module Qz20b.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import Qz1cf Qz20a Qzfc Qz16 Qz116 Qz127 Qzf Qzd Qz6f Qzf6.
Open Scope N_scope.
Definition reprice_decoder (m:summary_map) f:summary_map:=
match FLOOKUP guest_table f with Some(_,(body,_))=>
match descriptor_quote (normal_lookup m) body with Some price=>m |+ (f,price)|None=>m end
|None=>m end.
Definition bounded_decoders:=map strlit ["decode_access_list";"decode_authorizations";"decode_blob_hashes";"decode_transaction_rlp";"decode_transaction"].
Definition bounded_table:=fold_left reprice_decoder bounded_decoders decoder_table.

Lemma reprice_decoder_sound {F} m f: @normal_env F (normal_lookup m) -> List.In f bounded_decoders ->
@normal_env F (normal_lookup (reprice_decoder m f)).
Proof.
intros Env InF;unfold reprice_decoder.
destruct(FLOOKUP guest_table f) as [[ps [body sh]]|] eqn:D;[|exact Env].
destruct(descriptor_quote (normal_lookup m) body) as [n|] eqn:Q;[|exact Env].
apply (put_body_bound m f ps body sh n Env D).
unfold bounded_decoders in InF;cbn [map List.In] in InF.
destruct InF as [<- | [<- | [<- | [<- | [<- | []]]]]].
all:lazymatch type of D with FLOOKUP guest_table (strlit ?key)=_ =>
let decl:=lazymatch key with
| "decode_access_list"=>constr:(guestFn_decode_access_list)
| "decode_authorizations"=>constr:(guestFn_decode_authorizations)
| "decode_blob_hashes"=>constr:(guestFn_decode_blob_hashes)
| "decode_transaction_rlp"=>constr:(guestFn_decode_transaction_rlp)
| "decode_transaction"=>constr:(guestFn_decode_transaction) end in
assert (Body:body=function_body decl) by
(let project:=constr:(fun row:option (list(mlstring*shape)*(prog 64*shape))=>match row with Some(_, (p,_))=>p|None=>Skip end) in
change (project (Some(ps,(body,sh)))=function_body decl);rewrite <-D;vm_compute;reflexivity);
subst body end.
1-3:eapply access_descriptor_budget;[exact Env|auto|exact Q].
all:refine (normal_quote_using_sound _ _ Env _ _ _ Q);
unfold function_body;cbn [guestFn_decode_transaction_rlp guestFn_decode_transaction panLang.body loop_obligations];
repeat split.
Qed.

Lemma fold_selected {A B:Type} (step:A->B->A) (P:A->Prop) (selected:list B) :
(forall a b,P a -> List.In b selected -> P(step a b)) ->
forall xs a,(forall b,List.In b xs -> List.In b selected) -> P a -> P(fold_left step xs a).
Proof.
intros S xs;induction xs as [|x xs IH];intros a Sub H;[exact H|].
cbn [fold_left];apply IH;[intros b Member;apply Sub;right;exact Member|apply S;[exact H|apply Sub;left;reflexivity]].
Qed.


Definition bounded_decode_price:=3416181482492218807043679984839084058151677260038763581040568869306845348784890.


Local Opaque bounded_table normal_lookup bounded_decode_price.


Local Transparent bounded_decode_price.
End Qz20b.

Module Qz20c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import Qz11 Qzb Qzd Qz19 Qzfc Qz1ae Qz145 Qz119 Qz6f Qz1e Qzf Qz16.
Open Scope N_scope.
Import list.
Import ffi.
Import GasLimit HostMemory.
Import Parameters SourceSemantics.
Import Qz139 Qz11a Qz104 Qz116 Qz175.
Import panProps.
Import Qz1af Qz99 Qzb0 Qzc7 Qz18d Qz125 Qz18.
Local Opaque evaluate guest_table.
Import Qz138 Qz70 Qzf6 Qz121 Qzeb Qzc Qz6f Qzec.
Import Qz1c9 Qz1ca Qz117 Qzfc.
Definition host_helpers:=map strlit ["trap_with";"alloc";"ssz_fail";"ssz_split_var_list";
"decode_bytes_list";"ssz_check_offsets";"ssz_fixed_list_count";"decode_payload";"decode_requests";"decode_stateless_input"].
Definition host_decoders:=fold_left add_with_ticks host_helpers FEMPTY.
Import Qz1c5 Qz20b.
Definition host_decoders_sound {F}:@normal_env F (normal_lookup host_decoders):=
fold_selected add_with_ticks (fun m=>@normal_env F (normal_lookup m)) host_helpers
(fun a b H _=>add_with_ticks_sound a b H) host_helpers FEMPTY (fun b H=>H) normal_seed_sound.
Definition decoder_call:=match host_binding with DecCall _ _ _ _ tail=>tail|_=>panLang.Skip end.
Definition decoder_call_price:=14554481074156836243531.
Example decoder_call_quote:normal_quote (normal_lookup host_decoders) decoder_call=Some decoder_call_price.
Proof. vm_compute;reflexivity. Qed.
Definition mapped_host_price:=1+((statement_steps pre_call+1823)+(statement_steps host_binding+(mapped_blob_price+decoder_call_price))).
Theorem mapped_host_decoder_work {F} (s:state 64 F):
mapped s -> sh_memaddrs s=sharedDomain ->
Qz119.work_at s (function_body guestFn_decode_host_input) mapped_host_price.
Proof.
intros M Dom;change (function_body guestFn_decode_host_input) with (Seq pre_call host_binding).
apply seq_after_work.
- apply discard_call_work;intros vs p ls sh [= <-] L;unfold lookup_code in L;rewrite (proj1 M),precheck_lookup in L;
destruct (_ && _)%bool in L;[injection L as <- _ _|discriminate].
intros r t k;exact(ssz_header_work (set_locals ls(dec_clock s)) r t k M).
- intros mid A;pose proof(mapped_preserved _ _ _ _ A M) as Mm;destruct(evaluate_invariants _ _ _ _ A) as (_ & Sh & _).
unfold host_binding;apply declaration_call_work_at with (post:=fun _=>True);[exact Mm| |].
+ intros ps p ret ls D;rewrite input_blob_decl in D;injection D as <- <- <-;split;[|auto].
exact(mapped_input_blob_work (set_locals ls(dec_clock mid)) Mm (eq_trans Sh Dom)).
+ intros u ls Mu _ r t k;exact(normal_quote_sound _ host_decoders_sound _ _ decoder_call_quote (set_locals ls u) r t k Mu).
Qed.
End Qz20c.

Module Qz20d.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qz11 Qzb Qzd Qzfc Qz145 Qz119 Qz6f Qz1e Qzf Qz16 Qz116 Qz175 Qz18d Qz125 Qzf6 Qz13 Qz14 Qz1eb Qzc Qzf7 Qzec Qzeb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Lemma returned_binding_work_at {F} key sh f args tail a b (s:state 64 F) (post:panSem.v 64 ->state 64 F -> Prop) :
mapped s ->
(forall params body ret ls, FLOOKUP guest_table f=Some(params,(body,ret)) ->
let entry:=set_locals ls (dec_clock s) in Qz119.work_at entry body a /\
forall v u,evaluate(body,entry)=(Some(panSem.Return v),u) -> post v u) ->
(forall (u:state 64 F) v, mapped u -> post v u -> Qz119.work_at (set_var key v (set_locals (locals s) u)) tail b) ->
Qz119.work_at s (DecCall key sh f args tail) (statement_steps (DecCall key sh f args tail)+(a+b)).
Proof.
intros M call cont r t k E good W.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (OPT_MMAP _ _) as [vs|];[|injection W as <-;lia].
unfold lookup_code in W,E;rewrite (proj1 M) in W,E.
destruct (FLOOKUP guest_table f) as [[ps [body ret]]|] eqn:L;[|injection W as <-;lia].
destruct (andb _ _);[|injection W as <-;lia];destruct (clock s=?0);[injection W as <-;lia|].
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context [evaluate (?callee_body,?entry)] =>
destruct (evaluate(callee_body,entry)) as [res u] eqn:R;
assert (ok:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction);
destruct (source_work_total statement_steps callee_body entry) as [j J];rewrite J in W;
lazymatch entry with set_locals ?ls _ => destruct (call ps body ret ls eq_refl) as [paid returns] end;
pose proof (paid res u j R ok J) as body_bound;
pose proof (mapped_preserved _ _ _ _ R (M:mapped entry)) as mid end.
destruct res as [res|];[destruct res|];cbn beta iota in W;try solve [injection W as <-;lia].
destruct (andb _ _);[|injection W as <-;lia].
match type of W with context [source_work _ tail ?entry] =>
destruct (source_work_total statement_steps tail entry) as [z H];rewrite H in W;
destruct (evaluate(tail,entry)) as [o final] eqn:T;injection E as <- _;
pose proof (cont u _ mid (returns _ _ R) o final z T good H) end.
injection W as <-;lia.
Qed.
Definition result_prices:=add_normal (add_normal FEMPTY (strlit "st_le32")) (strlit "st_le64").
Lemma result_env {F}:@normal_env F (normal_lookup result_prices).
Proof. repeat apply add_normal_sound;exact normal_seed_sound. Qed.
Definition serializer_quote:=scan_site_quote (normal_lookup result_prices) serializer.
Definition writer_quote:=loop_prices statement_steps (function_body guestFn_output_write).
Example output_prices_checked:(serializer_quote,writer_quote)=(Some 531,Some(9,17)).
Proof. vm_compute;reflexivity. Qed.
Lemma output_site_fine {F} (s:state 64 F) src len w:
mapped s -> eval s len=Some(ValWord w) -> let site:=discard "output_write" [src;len] in
Qz119.work_at s site (statement_steps site+(9+17*w2n w)).
Proof.
intros M Len site;apply discard_call_work;intros vs b ls sh Args L.
cbn [OPT_MMAP] in Args;rewrite Len in Args;destruct(eval s src) as [v|];[|discriminate Args];injection Args as <-.
unfold lookup_code in L;rewrite (proj1 M),(proj1 output_code_lookup) in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
intros r t k E Nt W.
lazymatch type of W with source_work _ _ ?st=Some k=>set(entry:=st) in * end.
pose proof(output_write_cost entry w eq_refl) as Clock.
pose proof(reflected_loop_work statement_steps _ _ _ entry k (f_equal snd output_prices_checked) W) as Bound.
change(clock entry<=w2n w+clock(snd(evaluate(function_body guestFn_output_write,entry)))) in Clock.
nia.
Qed.
Definition write_result:=discard "output_write" [local_arg "out";increment(strlit "n")(n2w 1)].
Definition serialized_fine_price args st halt a b:=
statement_steps(DecCall(strlit "n") One (strlit "serialize_result") args (output_sequence st halt))+
(531+(1+(a+(1+((statement_steps write_result+(9+17*44))+b))))).
Lemma serialized_fine_work {F} args st halt a b:
normal_quote no_prices st=Some a ->counter_effect(strlit "n") st=Some 0 ->normal_quote no_prices halt=Some b ->
@fine_budget F statement_steps (DecCall(strlit "n") One (strlit "serialize_result") args (output_sequence st halt))
(serialized_fine_price args st halt a b).
Proof.
intros S Keeps H s r t k M;apply returned_binding_work_at with (post:=fun v _=>v=ValWord(n2w 43));[exact M| |].
- intros ps p sh ls D;rewrite (proj2 output_code_lookup) in D;injection D as <- <- <-;split.
+ intros o u j;exact(scan_site_quote_sound _ result_env _ _ (f_equal fst output_prices_checked) (set_locals ls(dec_clock s)) o u j M).
+ intros v u;exact(returns_literal_sound _ _ serializer_result _ u v).
- intros u v Mu ->;unfold output_sequence;apply seq_after_work.
+ intros o last j;exact(normal_quote_sound _ empty_prices_sound _ _ S (set_var (strlit "n")(ValWord(n2w 43))(set_locals(locals s)u)) o last j Mu).
+ intros z R;pose proof(mapped_preserved _ _ _ _ R Mu) as Mz.
lazymatch type of R with evaluate(_,?start)=_=>assert(N:has_word start(strlit "n")(n2w 43)) by (unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
pose proof(counter_effect_sound _ _ _ Keeps start _ N) as Preserve end.
rewrite R,(proj1 WORD_ADD_0) in Preserve.
apply sequence_work_at;[exact Mz| |exact(@normal_quote_sound F _ empty_prices_sound _ _ H)].
exact(output_site_fine z _ _ (n2w 44) Mz (increment_eval _ _ _ (n2w 1) Preserve)).
Qed.
Definition failed_output_price:=serialized_fine_price
[local_arg "out";local_arg "z32";panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]
(fst(fst error_path)) (snd error_path) (statement_steps(fst(fst error_path))) 8.
Lemma failed_output_work {F}:@fine_budget F statement_steps decode_handler failed_output_price.
Proof. exact(@serialized_fine_work F [local_arg "out";local_arg "z32";panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)] (fst(fst error_path)) (snd error_path) 5 8 eq_refl eq_refl eq_refl). Qed.
Definition successful_output_price:=serialized_fine_price (fst(fst success_parts)) (snd(fst success_parts)) (snd success_parts) (statement_steps(snd(fst success_parts))) 8.
Lemma successful_output_work {F}:@fine_budget F statement_steps success_output successful_output_price.
Proof. exact(@serialized_fine_work F (fst(fst success_parts)) (snd(fst success_parts)) (snd success_parts) 5 8 eq_refl eq_refl eq_refl). Qed.
End Qz20d.

Module Qz20e.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qz11 Qzb Qzd Qzfc Qz145 Qz119 Qz6f Qz1e Qzf Qz16 Qz116 Qz175 Qz18d Qz125 Qzf6 Qz13 Qz14 Qz1eb Qzc Qzf7 Qzec Qzeb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz20c Qz20d Qz117 Qz20b Qz124 Qz1c8 Qz1c7 Qz1ae Qz104.
Definition startup_helpers:=map strlit ["mem_init";"trap_with";"alloc";"sha256_init";"keccak_init";"ssz_init";"memzero";"keccak_f1600";"keccak_absorb_block";"memcpy";"keccak256";"mpt_init";"u256_ws_init";"secp256k1_init";"bn254_init";"bls_consts_init";"bls_lib_init";"bls_precompiles_init";"ripemd160_init";"blake2_init";"header_init";"heap_mark";"heap_release";"evm_init";"st_be32";"bswap64";"st_be64";"addr_from_words";"fork_init"].
Definition entry_prices:=fold_left add_with_ticks startup_helpers FEMPTY.
Definition entry_prices_sound {F}:@normal_env F (normal_lookup entry_prices):=
fold_selected add_with_ticks (fun m=>@normal_env F (normal_lookup m)) startup_helpers
(fun a b H _=>add_with_ticks_sound a b H) startup_helpers FEMPTY (fun b H=>H) normal_seed_sound.
Definition shared_work_budget {F} p n:=forall s:state 64 F,mapped s ->sh_memaddrs s=sharedDomain ->Qz119.work_at s p n.
Fixpoint fine_prefix (fuel:nat) prices (p:prog 64):option N*prog 64:=
match fuel,p with S d,Seq a b=>let '(n,tail):=fine_prefix d prices b in
(prefix_grade 1 (sum_grades (normal_quote prices a) n),tail)
|_,_ =>(Some 0,p) end.


Definition startup_quote:=fine_prefix 14 (normal_lookup entry_prices) (function_body guestFn_main).
Definition startup_fine_price:=3262348592921021522241898629782.
Example checked_startup_prefix:startup_quote=(Some startup_fine_price,main_work).
Proof. vm_compute;reflexivity. Qed.
Definition caught_decode_price:=statement_steps input_call+(mapped_host_price+failed_output_price).
Lemma caught_decoder_work {F}:@shared_work_budget F input_call caught_decode_price.
Proof.
intros s M D;apply handled_call_work;[exact M| |exact failed_output_work].
intros ps p ret ls Fn.
assert(Decl:FLOOKUP guest_table(strlit "decode_host_input")=Some([], (function_body guestFn_decode_host_input,One))) by (vm_compute;reflexivity).
rewrite Decl in Fn;injection Fn as _ <- _;exact(mapped_host_decoder_work (set_locals ls(dec_clock s)) M D).
Qed.
End Qz20e.

Module Qz20f.
Import Base.
Import panSem.
Import ffi.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import Qz1e Qz16 Qzf Qzd Qz119 Qz139 Qz1c5 Qz20c.
Open Scope N_scope.

Import Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panProps.
Import extra.
Import Qz20e Qz14 Qz6f Qz13 Qz20d Qz124 Qzd2 Qze Qz145.
Local Opaque guest_table evaluate.
Lemma host_decode_decl:FLOOKUP guest_table(strlit "decode_host_input")=Some([], (function_body guestFn_decode_host_input,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma oversized_input_call_stops input (s t:state 64 HostMemory):
mapped s ->oversized_host input s ->evaluate(input_call,s)<>(None,t).
Proof.
intros M Big E;unfold input_call in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
rewrite (proj1 M) in E;destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];try lazymatch type of E with (Some _,_)=(None,_)=>discriminate E end.
- unfold lookup_code in L;rewrite host_decode_decl in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
eapply(oversized_decode_no_return input (set_locals ls(dec_clock s)));[exact M|exact Big|exact B].
- destruct(bool_decide _);[|discriminate];destruct(FLOOKUP _ _);[|discriminate];destruct(_ && _)%bool;[|discriminate].
eapply(ends_path_sound decode_handler);[reflexivity|exact E].
Qed.
Definition oversized_main_suffix_price:=1+(statement_steps input_call+(oversized_host_price+failed_output_price)+0).
Lemma oversized_main_suffix_work input (s:state 64 HostMemory) tail:
mapped s ->oversized_host input s -> work_at s (Seq input_call tail) oversized_main_suffix_price.
Proof.
intros M Big;apply seq_after_work.
- apply handled_call_work;[exact M| |exact failed_output_work].
intros ps p ret ls Fn;rewrite host_decode_decl in Fn;injection Fn as _ <- _.
exact(oversized_decode_host_work input (set_locals ls(dec_clock s)) M Big).
- intros mid E;exact(False_rect _ (oversized_input_call_stops input s mid M Big E)).
Qed.
End Qz20f.

Module Qz210.
Import Base Classical.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qzf Qz1e Qzaf Qzc1.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Definition host_effect {F} (initial:ffi.ffi_state F) p := forall (s t:state 64 F) r,mapped s -> panSem.ffi s=initial ->
evaluate(p,s)=(r,t) -> successful r -> panSem.ffi t=initial.
Definition host_call_effect {F} (initial:ffi.ffi_state F) f := forall (vs:list (panSem.v 64)) p ls sh,lookup_code guest_table f vs=Some(p,(ls,sh)) ->
forall (s t:state 64 F) v,mapped s -> panSem.ffi s=initial -> evaluate(p,set_locals ls s)=(Some(panSem.Return v),t) -> panSem.ffi t=initial.
Definition host_env {F} initial allow := forall f,allow f=true -> @host_call_effect F initial f.
Import finite_map.
Import string.

Definition inert_primitive (p:prog 64) := match p with
| Assign _ _ _|panLang.Skip|panLang.Primitive _ _ _|panLang.Store _ _|panLang.Store32 _ _|panLang.StoreByte _ _|
panLang.Return _|Raise _ _|panLang.Break|panLang.Continue=>true|_=>false end.
Fixpoint host_check (allow:mlstring->bool) (p:prog 64) := match p with
| Seq a b|If _ a b=>host_check allow a && host_check allow b
| Dec _ _ _ b|While _ b=>host_check allow b
| DecCall _ _ f _ b=>allow f && host_check allow b
| panLang.Call (Some(None,None)) f _|panLang.Call None f _=>allow f
| panLang.Call (Some(Some(k,key),None)) f _=>allow f
| _=>inert_primitive p end.
Lemma inert_host {F} initial p : inert_primitive p=true -> @host_effect F initial p.
Proof.
destruct p;cbn [inert_primitive];try discriminate;
intros H s t r M A E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
repeat first [solve [injection E as <- <-;exact A]|

match type of E with context [match ?x with _=>_ end]=>destruct x end].
all: injection E as <- <-;destruct v;exact A.
Qed.

Lemma while_host {F} initial g b : @host_effect F initial b -> @host_effect F initial (While g b).
Proof.
intros P s;remember (clock s) as fuel eqn:K;revert s K;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> t r M A E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]| | ]|];try solve [injection E as <- <-;exact A].
destruct (bool_decide _);[injection E as <- <-;exact A|].
destruct (clock s=?0) eqn:Z;[injection E as <- <-;exact A|apply N.eqb_neq in Z].
destruct (evaluate(b,dec_clock s)) as [o u] eqn:B;pose proof (evaluate_clock _ _ _ _ B) as Le;cbn [dec_clock clock set_clock] in Le.
destruct o as [exit|];[destruct exit|];try solve [injection E as <- <-;eapply (P (dec_clock s) _ _ M A B);exact Ok || exact I];try solve [injection E as <- <-;contradiction].
all: exact (IH (clock u) ltac:(lia) u eq_refl t r (mapped_preserved _ _ _ _ B M) (P (dec_clock s) _ _ M A B I) E Ok).
Qed.

Lemma host_check_sound {F} initial allow : @host_env F initial allow -> forall p,host_check allow p=true -> @host_effect F initial p.
Proof.
intros Env p;induction p;cbn [host_check];try apply inert_host;try apply IHp;try (intros Check;apply while_host,IHp,Check).
all: intros Check st t r M A E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct (eval st e);[|injection E as <- <-;exact A];destruct (bool_decide _);[|injection E as <- <-;exact A].
destruct (evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;match type of B with evaluate(_,?u0)=_=>exact (IHp Check u0 _ _ M A B Ok) end.
- apply Bool.andb_true_iff in Check as [CL CR];destruct (evaluate(p1,st)) as [[r1|] u] eqn:B;[injection E as <- <-;exact (IHp1 CL _ _ _ M A B Ok)|].
exact (IHp2 CR _ _ _ (mapped_preserved _ _ _ _ B M) (IHp1 CL _ _ _ M A B I) E Ok).
- apply Bool.andb_true_iff in Check as [CL CR];destruct (eval st e) as [[[w]| | ]|];try solve [injection E as <- <-;exact A].
destruct (negb _);[exact (IHp1 CL _ _ _ M A E Ok)|exact (IHp2 CR _ _ _ M A E Ok)].
- destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;exact A];rewrite (proj1 M) in E;destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;exact A].
destruct (clock st=?0);[injection E as <- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct o as [[[[kind key]|] [handler|]]|];try destruct handler as [tag [slot handler]];cbn [inert_primitive] in Check;try discriminate Check.
all: destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];try solve [injection E as <- <-;contradiction].
all: pose proof (Env _ Check _ _ _ _ L (dec_clock st) u _ M A B) as Post;destruct (negb _);try destruct (is_valid_value _ _ _ _);injection E as <- <-;first [exact Post|destruct kind;exact Post].
- apply Bool.andb_true_iff in Check as [C1 C2];destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;exact A].
rewrite (proj1 M) in E;destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;exact A].
destruct (clock st=?0);[injection E as <- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];try solve [injection E as <- <-;contradiction].
destruct (_ && _)%bool;[|injection E as <- <-;contradiction];destruct (evaluate(p,_)) as [o z] eqn:Tail;injection E as <- <-.
match type of Tail with evaluate(_,?tail_state)=_=>exact (IHp C2 tail_state _ _ (mapped_preserved _ _ _ _ B M) (Env _ C1 _ _ _ _ L (dec_clock st) _ _ M A B) Tail Ok) end.
Qed.

Import finite_map.
Import string.
Definition add_host_routine (allow:mlstring->bool) f :=
match FLOOKUP guest_table f with
| Some (_,(p,_))=>if host_check allow p then fun name=>if decide (name=f) then true else allow name else allow
| None=>allow end.
Lemma extend_host_env {F} initial allow f : @host_env F initial allow -> @host_env F initial (add_host_routine allow f).
Proof.
intros Env;unfold add_host_routine;destruct (FLOOKUP guest_table f) as [[args [body sh]]|] eqn:Decl;[|exact Env].
destruct (host_check allow body) eqn:Check;[|exact Env].
intros name;destruct (decide (name=f)) as [->|];[|apply Env].
intros _ vs p ls rt L s t v M A Run;unfold lookup_code in L;rewrite Decl in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>exact (host_check_sound initial allow Env body Check st t _ M A Run I) end.
Qed.
End Qz210.

Module Qz211.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz210 Qzed Qz95 Qz20e Qz14 Qzd Qzf.
Open Scope N_scope.
Definition startup_host_allow:=fold_left add_host_routine startup_helpers (fun f=>bool_decide(f=strlit "trap_with")).
Lemma startup_host_sound {F} initial:@host_env F initial startup_host_allow.
Proof.
apply(fold_property add_host_routine (@host_env F initial) (extend_host_env initial)).
intros f T;apply bool_decide_spec in T;subst f;intros vs p ls sh L s t v M H R.
unfold lookup_code in L;rewrite trap_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
exfalso;exact(trap_excludes_return _ _ _ R).
Qed.
Fixpoint prefix_host_check fuel (p:prog 64):=match fuel,p with
|S n,Seq a b=>host_check startup_host_allow a && prefix_host_check n b
|_,_=>true end.
Example startup_host_checked:prefix_host_check 14 (function_body guestFn_main)=true.
Proof. vm_compute;reflexivity. Qed.
Example clear_host_checked:host_check startup_host_allow clear_z32=true.
Proof. vm_compute;reflexivity. Qed.
End Qz211.

Module Qz212.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6 Qzf7.
Open Scope N_scope.

Import Qzfc.
Import Qz1d0.
Section Regions.
Variable marks:prog 64->option N.
Variable loop:exp 64->prog 64->option N.
Variable callee:mlstring->option N.
Fixpoint region_quote (p:prog 64) :=
match marks p with Some n=>Some n|None=>
prefix_grade (statement_steps p) (match p with
| Dec _ _ _ b=>region_quote b
| Seq a b=>sum_grades (region_quote a) (region_quote b)
| If _ a b=>both_cost N.max (region_quote a) (region_quote b)
| DecCall _ _ f _ b|panLang.Call (Some(_,Some(_,(_,b)))) f _=>sum_grades (callee f) (region_quote b)
| panLang.Call _ f _=>callee f
| While g b=>loop g b
| _=>Some 0 end) end.
Lemma region_quote_sound {F} valid safe
(step:forall p (s:state 64 F) q u,safe p=true -> mapped s -> valid p s -> child_run p s q u -> valid q u):
contextual_env valid callee -> forall p n, region_checks valid marks p -> context_checks valid safe loop p ->
region_quote p=Some n -> contextual_budget valid p n.
Proof. apply (contextual_quote_core valid safe step marks loop callee region_quote);intros [];reflexivity. Qed.
End Regions.
Fixpoint marked_regions (marks:prog 64->option N) (p:prog 64) : list (prog 64*N) :=
match marks p with Some n=>[(p,n)]|None=>match p with
| Seq a b|If _ a b=>marked_regions marks a++marked_regions marks b
| Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call (Some(_,Some(_,(_,b)))) _ _=>marked_regions marks b
| _=>[] end end.
Lemma listed_regions_sound {F} (valid:prog 64->state 64 F->Prop) marks :
forall p,(forall q n,In (q,n) (marked_regions marks p) -> contextual_budget valid q n) ->
region_checks valid marks p.
Proof.
fix IH 1;intros p;destruct p;cbn [marked_regions region_checks];destruct(marks _) eqn:M;intros All;
try solve [apply All;left;reflexivity|exact I|apply IH,All|split;apply IH;intros;apply All,in_or_app;auto].
destruct o as [[dst [[tag [key h]]|]]|];try exact I;apply IH,All.
Qed.
End Qz212.

Module Qz213.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz8a Qzb1 Qz17d Qz162 Qz17b Qz17c Qz17e Qz17f.
Open Scope N_scope.
Fixpoint find_swap (p:prog 64):option(prog 64):=match p with
|Dec k _ _ q=>if bool_decide(k=strlit "t") then Some p else find_swap q
|DecCall _ _ _ _ q|While _ q=>find_swap q
|Seq a b=>match find_swap a with Some s=>Some s|None=>find_swap b end
|_=>None end.
Definition swap_local dst src:prog 64:=Assign Local (strlit dst) (Var Local(strlit src)).
Definition polynomial_swap:=Dec(strlit "t") One (Var Local(strlit "r0"))
(Seq(swap_local "r0" "r1")(Seq(swap_local "r1" "t")(Seq(swap_local "t" "s0")
(Seq(swap_local "s0" "s1")(Seq(swap_local "s1" "tmp")(swap_local "tmp" "t")))))).



Import Qz22 Qz99.
Local Opaque evaluate.
Lemma swap_step {F} dst src w (s t:state 64 F):
has_word s (strlit src) w ->evaluate(swap_local dst src,s)=(None,t) ->
t=set_var(strlit dst)(ValWord w)s.
Proof. intros W E;destruct(assignment_state _ _ _ _ E) as (v & Read & ->);change (FLOOKUP(locals s)(strlit src)=Some v) in Read;rewrite W in Read;congruence. Qed.
Ltac swap_lookup:=unfold has_word in *;cbn [set_var upd_locals locals set_locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity.
Lemma polynomial_swap_result {F} (s t:state 64 F) a b x y temp :
has_word s (strlit "r0") a ->has_word s (strlit "r1") b ->has_word s (strlit "s0") x ->
has_word s (strlit "s1") y ->has_word s (strlit "tmp") temp ->
evaluate(polynomial_swap,s)=(None,t) ->
has_word t (strlit "r0") b /\has_word t (strlit "r1") a /\has_word t (strlit "s0") y /\
has_word t (strlit "s1") temp /\has_word t (strlit "tmp") x /\ memory t=memory s.
Proof.
intros A B X Y Tmp E;destruct(normal_decl _ _ _ _ _ _ E) as (v & u & V & Steps & ->).
change (FLOOKUP(locals s)(strlit "r0")=Some v) in V;rewrite A in V;injection V as <-.
repeat lazymatch type of Steps with evaluate(Seq (swap_local ?dst ?src) ?tail,?st)=(None,?last)=>
let mid:=fresh "mid" in let Step:=fresh "Step" in let Tail:=fresh "Tail" in destruct(seq_done _ _ _ _ Steps) as (mid & Step & Tail);clear Steps;rename Tail into Steps;
let w:=lazymatch src with "r1"=>constr:(b)|"t"=>constr:(a)|"s0"=>constr:(x)|"s1"=>constr:(y)|"tmp"=>constr:(temp) end in
let L:=fresh in assert(L:has_word st (strlit src) w) by swap_lookup;
rewrite(swap_step dst src w st mid L Step) in Steps;clear Step L end.
lazymatch type of Steps with evaluate(swap_local ?dst ?src,?st)=(None,u)=>
let L:=fresh in assert(L:has_word st (strlit src) x) by swap_lookup;
rewrite(swap_step dst src x st u L Steps) end.
unfold has_word,leave_local;cbn [locals set_locals];repeat split;
rewrite FLOOKUP_pan_res_var_thm;cbn [locals set_var upd_locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Definition polynomial_rank {F} (s:state 64 F) base:=
match highest_slot s base 13 with Some j=>j+1|None=>0 end.
Lemma polynomial_rank_high {F} (s:state 64 F) base cutoff : zero_suffix s base cutoff ->polynomial_rank s base<=cutoff.
Proof.
intros High;unfold polynomial_rank;pose proof(highest_slot_spec s base 13) as Spec.
destruct(highest_slot s base 13) as [d|];[destruct Spec as (Small & Nonzero & _)|lia].
change (d<13) in Small;destruct(N.lt_ge_cases d cutoff);[lia|];exfalso;apply Nonzero;intros k K;apply High;lia.
Qed.
Lemma polynomial_rank_lower {F} (s:state 64 F) base n : n<13 -> ~empty_slot s base n ->n<polynomial_rank s base.
Proof.
intros Small NZ;unfold polynomial_rank;pose proof(highest_slot_spec s base 13) as Spec.
destruct(highest_slot s base 13) as [d|].
- destruct Spec as (_ & _ & High);destruct(N.le_gt_cases n d);[lia|];contradiction(NZ (High n ltac:(change(d<n<13);lia))).
- exact(False_rect _ (NZ (Spec n Small))).
Qed.
Lemma certified_remainder_rank {F} (s:state 64 F) base n v :
degree_certificate s base n v ->polynomial_rank s base<=n.
Proof.
intros [(_ & Zero)|(d & Smaller & _ & _ & High)].
- pose proof(polynomial_rank_high _ _ _ Zero);lia.
- pose proof(polynomial_rank_high _ _ _ High);lia.
Qed.
Definition divisor_rank {F} (s:state 64 F):=match FLOOKUP(locals s)(strlit "r1") with
|Some(Val(Word b))=>polynomial_rank s b|_=>0 end.
Lemma rank_same_memory {F} (s t:state 64 F) base:memory s=memory t ->polynomial_rank s base=polynomial_rank t base.
Proof.
intro Mem;unfold polynomial_rank;assert(E:forall n,highest_slot s base n=highest_slot t base n).
{ induction n;[reflexivity|];cbn [highest_slot];destruct(decide(empty_slot s base (N.of_nat n))) as [Es|Ns], (decide(empty_slot t base (N.of_nat n))) as [Et|Nt];try congruence.
- exfalso;apply Nt;intros k K;specialize(Es k K);unfold coefficient_cell in Es|-*;rewrite <-Mem;exact Es.
- exfalso;apply Ns;intros k K;specialize(Et k K);unfold coefficient_cell in Et|-*;rewrite Mem;exact Et. }
rewrite E;reflexivity.
Qed.
(** Inner division produces a remainder of degree below the current divisor.
    After the register rotation that remainder becomes the next divisor. *)
End Qz213.

Module Qz214.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz8a Qzb1 Qz17d Qz162 Qz17b Qz17c Qz17e Qz17f.
Open Scope N_scope.
Import Qz170 Qz172 Qz169 Qz171 Qz8e Qz17f Qz22 Qzd9 Qz213.
Local Opaque evaluate guest_table.
Lemma bounded_submul_preserves {F} (s t:state 64 F) dst shift n ret addr :
code s=guest_table ->has_word s (strlit "a") dst ->has_word s (strlit "s")(n2w shift) ->
has_word s (strlit "db")(n2w n) ->shift+n<13 ->
(forall j,j<13 ->outside_slot dst addr j) ->
evaluate(function_body guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros C A S Db Cap Away E.
set(P:=fun (_:N)(u:state 64 F)=>code u=guest_table /\ has_word u (strlit "a") dst /\
has_word u (strlit "s")(n2w shift) /\ memory u addr=memory s addr).
assert(Start:P 0 (set_var(strlit "i")(ValWord(n2w 0))s)).
{ unfold P,has_word;cbn [set_var upd_locals set_locals locals code];try rewrite !FLOOKUP_UPDATE;auto. }
assert(Step:forall i (u v:state 64 F),i<=n ->has_word u (strlit "i")(n2w i) ->P i u ->
evaluate(snd submul_loop,dec_clock u)=(None,v) ->P(i+1)v).
{ intros i u v Le Idx (Cod & Ptr & Sh & Keep) Run;unfold P.
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run) Cod)|].
split;[unfold has_word;rewrite(framed_sound (strlit "a") (snd submul_loop) eq_refl _ _ _ Run Logic.I);exact Ptr|].
split;[unfold has_word;rewrite(framed_sound (strlit "s") (snd submul_loop) eq_refl _ _ _ Run Logic.I);exact Sh|].
rewrite <-Keep;exact(submul_iteration_other (dec_clock u) v dst shift i Cod Ptr Sh Idx Run addr (Away (shift+i) ltac:(lia))). }
destruct(submul_routine_fold n P s t ret ltac:(lia) Db Start Step E) as (last & (_ & _ & _ & K) & Mem);rewrite Mem;exact K.
Qed.

Import asm.

Import lemmas.
Import extra.
Import Qzc7 Qz135.
Definition update_submul:prog 64:=panLang.Call (Some(None,None))(strlit "fq_poly_submul")
[Var Local(strlit "tmp");Var Local(strlit "s1");Var Local(strlit "qj");Var Local(strlit "j");
Op asm.Sub [panLang.Const(n2w 12);Var Local(strlit "j")]].
Lemma update_submul_other {F} (s t:state 64 F) tmp j addr :
code s=guest_table ->has_word s (strlit "tmp") tmp ->has_word s (strlit "j")(n2w j) ->j<13 ->
(forall i,i<13 ->outside_slot tmp addr i) ->evaluate(update_submul,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros C Tmp Idx Cap Away Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)
as (vs & p & ls & sh & ret & mid & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Tmp,Idx in Args.
destruct(FLOOKUP(locals s)(strlit "s1")) as [s1|],(FLOOKUP(locals s)(strlit "qj")) as [qj|];try discriminate Args;injection Args as <-.
assert (Sub:(n2w 12-n2w j:word 64)%w=n2w(12-j)) by (replace 12 with ((12-j)+j) at 1 by lia;rewrite <-word_add_n2w;stack_removeProof.wring).
assert (Decl:FLOOKUP guest_table(strlit "fq_poly_submul")=Some([(strlit "a",One);(strlit "b",One);(strlit "q",Comb [One;One;One;One]);(strlit "s",One);(strlit "db",One)],(function_body guestFn_fq_poly_submul,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct (_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>refine(bounded_submul_preserves entry mid tmp j (12-j) ret addr C eq_refl eq_refl _ ltac:(lia) Away Body) end.
change (Some(@ValWord 64 (n2w 12-n2w j)%w)=Some(ValWord(n2w(12-j))));rewrite Sub;reflexivity.
Qed.

Import Qz163 Qza1 Qz12e Qzf6.
Fixpoint find_j_loop (p:prog 64):option(prog 64):=match p with
|While (Cmp asm.Lower (Var Local k) _) b=>if bool_decide(k=strlit "j") then Some p else find_j_loop b
|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>find_j_loop b
|Seq a b=>match find_j_loop a with Some q=>Some q|None=>find_j_loop b end|_=>None end.
Definition update_test:=Cmp asm.Equal (Var Local(strlit "qz")) (panLang.Const(n2w 0)):exp 64.
Definition update_guard:=Cmp asm.Lower (Var Local(strlit "j")) (panLang.Const(n2w 13)):exp 64.
Definition update_increment:=panLang.Assign Local (strlit "j") (Op asm.Add [Var Local(strlit "j");panLang.Const(n2w 1)]):prog 64.
Definition update_body:=Dec(strlit "qj")(Comb [One;One;One;One])
(panLang.Load (Comb [One;One;One;One])(Op asm.Add [Var Local(strlit "q");Panop Mul [Var Local(strlit "j");panLang.Const(n2w 32)]]))
(DecCall(strlit "qz") One (strlit "u256_is_zero") [Var Local(strlit "qj")]
(Seq(If update_test update_submul panLang.Skip) update_increment)).


Lemma update_body_other {F} (s t:state 64 F) tmp j addr:
code s=guest_table ->has_word s (strlit "tmp") tmp ->has_word s (strlit "j")(n2w j) ->j<13 ->
(forall i,i<13 ->outside_slot tmp addr i) ->evaluate(update_body,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros C Tmp Idx Cap Away E.
destruct(normal_decl _ _ _ _ _ _ E) as (val & z & Read & Bind & ->).
destruct(normal_bind _ _ _ _ _ _ _ Bind) as (vs & b & ls & rt & zero & mid & last & Args & Look & Test & Tail & ->).
lazymatch type of Test with evaluate(_,?entry)=_=>set (st:=entry) in * end.
change (code (set_var (strlit "qj") val s)) with (code s) in Look;rewrite C in Look.
assert(Mid:memory mid=memory s).
{ pose proof(@arithmetic_functions_sound F 2 (strlit "u256_is_zero") eq_refl vs b ls rt Look st mid _ C Test) as P;exact (f_equal fst P). }
lazymatch type of Tail with evaluate(_,?entry)=_=>set (cont:=entry) in * end.
assert(Cc:code cont=guest_table) by (change (code mid=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Test);exact C).
assert(D:has_word cont (strlit "tmp") tmp /\ has_word cont (strlit "j")(n2w j)) by
(unfold cont,has_word;cbn [locals upd_locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto).
destruct D as (T & J);destruct(seq_done _ _ _ _ Tail) as (u & Guard & Inc).
destruct(assignment_state _ _ _ _ Inc) as (v & _ & ->);change (memory u addr=memory s addr);rewrite <-Mid.
change (memory u addr=memory cont addr).
destruct(if_or_skip _ _ _ _ Guard) as [(w & _ & _ & Step)| ->];[exact(update_submul_other _ _ _ _ _ Cc T J Cap Away Step)|reflexivity].
Qed.

Import Qzc Qz173.
Theorem update_loop_other {F} (s t:state 64 F) tmp addr :
code s=guest_table ->has_word s (strlit "tmp") tmp ->(forall i,i<13 ->outside_slot tmp addr i) ->
evaluate(While update_guard update_body,s)=(None,t) ->memory t addr=memory s addr.
Proof.
remember(clock s) as fuel eqn:Fuel;revert s t Fuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t Fuel C Tmp Away E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s update_guard) as [[[w]| | ]|] eqn:G;try discriminate E.
destruct(negb(bool_decide(w=n2w 0))) eqn:Active;[|injection E as <-;reflexivity].
assert(NZ:w<>n2w 0) by (intro Z;subst w;discriminate Active).
destruct(lower_true _ _ _ _ G NZ) as (index & upper & Idx & [= <-] & Less).
change (w2n index<13) in Less;pose proof Idx as J;rewrite <-(n2w_w2n index) in J.
destruct(clock s=?0) eqn:Empty;[discriminate|apply N.eqb_neq in Empty];rewrite fix_clock_evaluate in E.
destruct(evaluate(update_body,dec_clock s)) as [[res|] mid] eqn:Step.
{ pose proof(falls_through_sound update_body eq_refl _ _ _ Step);destruct res;contradiction || discriminate E. }
assert(Keep:has_word mid (strlit "tmp") tmp) by (unfold has_word;rewrite(framed_sound (strlit "tmp") update_body eq_refl _ _ _ Step Logic.I);exact Tmp).
pose proof(evaluate_clock _ _ _ _ Step) as Bound;cbn [clock dec_clock set_clock] in Bound.
rewrite(IH (clock mid) ltac:(lia) mid t eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Step) C) Keep Away E).
exact(update_body_other (dec_clock s) mid tmp (w2n index) addr C Tmp J Less Away Step).
Qed.
Corollary update_preserves_array {F} (s t:state 64 F) tmp base :
code s=guest_table ->has_word s (strlit "tmp") tmp ->array_disjoint tmp base ->
evaluate(While update_guard update_body,s)=(None,t) ->
forall j k,j<13 ->k<4 ->coefficient_cell t base j k=coefficient_cell s base j k.
Proof.
intros C T Apart Loop j k J K;apply(update_loop_other _ _ tmp _ C T);[|exact Loop].
intros i I;exact(Apart i j k I J K).
Qed.
End Qz214.

Module Qz215.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz13c Qz13d Qzb Qz14a.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz152 Qz14f Qz151 Qz14d Qz14b Qz11b Qz147 Qz12e Qz133 Qz132.
Import Qz153 Qzf Qzd Qz135 Qz94 Qz13f.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qz133 Qz134 Qz140 Qz149 Qz13e Qz131.
Import Qz154 Qz147.
Import Qz155 Qz158 Qz148 Qz159.
Import Qz157 Qz15a Qz146.
Import Qz15b Qz15e Qz156.
Import Qz128 Qz15f Qz160 Qz15c Qz15d.
Import Qz22 Qz161 Qz162 Qz163 Qza1 Qz8a Qz169 Qz8b Qza2.
Import Qz16a Qz16e Qz16d.
Import Qz16f Qzb4 Qz76.
Import Qz99 Qz170 Qz8e Qz171 Qzbf.
Import Qz172 Qz96.
Import Qz123 Qz173 Qz177 Qz178 Qzba Qzb9 Qz176 Qz174.
Import byte alignment.
Import Qz17a Qz17b.
Import Qz17c.

Import Qz17d Qzc7.
Import Qz17e Qz9d.
Import Qz17f Qz18b Qz127 Qzfc Qzf6 Qz6f Qzeb Qz119 Qz1e Qz116 Qz171.
Import Qz18c Qz175 Qz125 Qzec.
Lemma fixed_degree_call_work {F} key : @fine_budget F statement_steps (degree_call key)
(statement_steps(degree_call key)+degree_work 13).
Proof.
intros s r t k M E Nt W;unfold degree_call in W,E;rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
cbn [extra.OPT_MMAP eval] in E,W;destruct (FLOOKUP(locals s) key) as [ptr|];[|injection W as <-;change (4<=4+degree_work 13);vm_compute;discriminate || reflexivity].
assert (D:FLOOKUP guest_table (strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(function_body guestFn_fq_poly_deg,One))) by (vm_compute;reflexivity).
unfold lookup_code in E,W;rewrite (proj1 M),D in E,W;cbn [option.OPTION_BIND Basics.compose] in E,W;match type of W with context [if (?a && ?b)%bool then _ else _]=>destruct (a && b)%bool end;[|injection W as <-;change (4<=4+degree_work 13);vm_compute;discriminate || reflexivity].
destruct (clock s=?0);[injection W as <-;change (4<=4+degree_work 13);vm_compute;discriminate || reflexivity|];rewrite fix_clock_evaluate in E.
lazymatch type of W with context [evaluate(?body,?st)]=>set (entry:=st) in *;destruct (evaluate(body,entry)) as [out u] eqn:B;
destruct (source_work_total statement_steps body entry) as [h H];rewrite H in W end.
assert (Ok:out<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
assert (Nn:has_word entry (strlit "n") (n2w 13)) by reflexivity.
pose proof(fq_poly_degree_work entry (n2w 13) M Nn out u h B Ok H) as Cost.
destruct out as [res|];[destruct res|];injection W as <-;change (statement_steps(degree_call key)+(h+0)<=statement_steps(degree_call key)+degree_work 13).
all:change (h<=degree_work 13) in Cost;lia.
Qed.
Definition cf_store:=panLang.Store quotient_address (Var Local(strlit "cf")).
Definition cf_bind:=match division_iteration with Dec _ _ _ bind=>bind|_=>panLang.Skip end.
Definition degree13_price:=statement_steps(degree_call(strlit "r0"))+degree_work 13.
End Qz215.

Module Qz216.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz13c Qz13d Qzb Qz14a.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz152 Qz14f Qz151 Qz14d Qz14b Qz11b Qz147 Qz12e Qz133 Qz132.
Import Qz153 Qzf Qzd Qz135 Qz94 Qz13f.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qz133 Qz134 Qz140 Qz149 Qz13e Qz131.
Import Qz154 Qz147.
Import Qz155 Qz158 Qz148 Qz159.
Import Qz157 Qz15a Qz146.
Import Qz15b Qz15e Qz156.
Import Qz128 Qz15f Qz160 Qz15c Qz15d.
Import Qz22 Qz161 Qz162 Qz163 Qza1 Qz8a Qz169 Qz8b Qza2.
Import Qz16a Qz16e Qz16d.
Import Qz16f Qzb4 Qz76.
Import Qz99 Qz170 Qz8e Qz171 Qzbf.
Import Qz172 Qz96.
Import Qz123 Qz173 Qz177 Qz178 Qzba Qzb9 Qz176 Qz174.
Import byte alignment.
Import Qz17a Qz17b.
Import Qz17c.

Import Qz17d Qzc7.
Import Qz17e Qz9d.
Import Qz17f Qz18b Qz127 Qzfc Qzf6 Qz6f Qzeb Qz119 Qz1e Qz116 Qz171.
Import Qz18c Qz175 Qz125 Qzec.
Import Qz215 Qz18d Qz145.
Definition bounded_body_quote:=option_map (fun mul=>(1+operand_steps top_load)+(statement_steps cf_bind+(mul+
(1+(statement_steps cf_store+(1+((statement_steps poly_submul_call+44027)+degree13_price))))))) (normal_lookup scalar_table (strlit "fq_mul")).
Lemma bounded_division_body {F} (s:state 64 F) n price : bounded_body_quote=Some price -> n<13 ->
mapped s -> has_word s (strlit "d1") (n2w n) -> Qz119.work_at s division_iteration price.
Proof.
unfold bounded_body_quote;destruct (normal_lookup scalar_table (strlit "fq_mul")) as [mul|] eqn:Mq;[|discriminate];intros [= <-] Cap M D1.
set (rest:=1+(statement_steps cf_store+(1+((statement_steps poly_submul_call+44027)+degree13_price)))).
refine (checked_declare (strlit "top") quad_shape top_load cf_bind s (statement_steps cf_bind+(mul+rest)) _).
intros v V Shape;set (st:=set_var (strlit "top") v s).
refine (scoped_cost st (strlit "cf") quad_shape (strlit "fq_mul") [Var Local(strlit "top");Var Local(strlit "linv")] (Seq cf_store division_tail) mul rest M _).
intros vs p ls sh Args Look entry.
assert (Decl:FLOOKUP guest_table (strlit "fq_mul")=Some([(strlit "a",quad_shape);(strlit "b",quad_shape)],(function_body guestFn_fq_mul,quad_shape))) by (vm_compute;reflexivity).
unfold lookup_code in Look;change (code st) with (code s) in Look;rewrite (proj1 M),Decl in Look;destruct (_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
split;[intros r t k;exact (@scalar_table_sound F _ _ _ _ _ Decl Mq entry r t k M)|].
intros ret u Run;set (mid:=set_var (strlit "cf") ret (set_locals (locals st) u)).
assert (Mu:mapped mid) by exact (mapped_preserved _ entry u _ Run M).
apply (seq_after_work mid cf_store division_tail (statement_steps cf_store) (1+((statement_steps poly_submul_call+44027)+degree13_price))).
- intros r t k;exact (@normal_quote_sound F no_prices empty_prices_sound cf_store _ eq_refl mid r t k Mu).
- intros z Store;assert (Mz:mapped z) by exact (mapped_preserved _ mid z _ Store Mu).
assert (Dz:has_word z (strlit "d1") (n2w n)).
{ unfold has_word;rewrite (proj1(store_keeps_bindings _ _ _ _ Store));unfold mid,st;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact D1. }
apply sequence_work_at;[exact Mz|exact (submul_site_work z n Mz Cap Dz)|exact (@fixed_degree_call_work F (strlit "r0"))].
Qed.
End Qz216.

Module Qz217.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz13c Qz13d Qzb Qz14a.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz152 Qz14f Qz151 Qz14d Qz14b Qz11b Qz147 Qz12e Qz133 Qz132.
Import Qz153 Qzf Qzd Qz135 Qz94 Qz13f.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qz133 Qz134 Qz140 Qz149 Qz13e Qz131.
Import Qz154 Qz147.
Import Qz155 Qz158 Qz148 Qz159.
Import Qz157 Qz15a Qz146.
Import Qz15b Qz15e Qz156.
Import Qz128 Qz15f Qz160 Qz15c Qz15d.
Import Qz22 Qz161 Qz162 Qz163 Qza1 Qz8a Qz169 Qz8b Qza2.
Import Qz16a Qz16e Qz16d.
Import Qz16f Qzb4 Qz76.
Import Qz99 Qz170 Qz8e Qz171 Qzbf.
Import Qz172 Qz96.
Import Qz123 Qz173 Qz177 Qz178 Qzba Qzb9 Qz176 Qz174.
Import byte alignment.
Import Qz17a Qz17b.
Import Qz17c.

Import Qz17d Qzc7.
Import Qz17e Qz9d.
Import Qz17f Qz18b Qz127 Qzfc Qzf6 Qz6f Qzeb Qz119 Qz1e Qz116 Qz171.
Import Qz18c Qz175 Qz125 Qzec.
Import Qz215 Qz18d Qz145.
Import Qz216.
Lemma ranked_degree_weaken {F} (s:state 64 F) base a b v : a<=b -> degree_certificate s base a v -> degree_certificate s base b v.
Proof. intros Le [Z|(d & D & E & NZ & H)];[left;exact Z|right;exists d;split;[lia|auto]]. Qed.
Lemma small_signed_guard {F} (s:state 64 F) d n : d<13 -> n<13 ->
has_word s (strlit "d0") (n2w d) -> has_word s (strlit "d1") (n2w n) ->
eval s division_guard=Some(ValWord(if n<=?d then n2w 1 else n2w 0)).
Proof.
intros D Nn L R;cbn [division_guard eval];rewrite L,R;cbn [word_cmp ValWord];rewrite word_lt_Zs;unfold Zs.
rewrite !w2n_n2w,!N.mod_small by (change (dimword 64) with 18446744073709551616;lia).
change (INT_MIN 64) with 9223372036854775808;destruct (N.leb_spec 9223372036854775808 d);[lia|];destruct (N.leb_spec 9223372036854775808 n);[lia|].
destruct (Z.ltb_spec (Z.of_N d) (Z.of_N n)),(N.leb_spec n d);lia || reflexivity.
Qed.
Lemma sentinel_guard {F} (s:state 64 F) n : n<13 ->
has_word s (strlit "d0") (n2w 0-n2w 1)%w -> has_word s (strlit "d1") (n2w n) ->
eval s division_guard=Some(ValWord(n2w 0)).
Proof.
intros Nn L R;cbn [division_guard eval];rewrite L,R;cbn [word_cmp ValWord];rewrite word_lt_Zs.
change (Zs (n2w 0-n2w 1:word 64)%w) with (-1)%Z;unfold Zs;rewrite w2n_n2w,N.mod_small by (change (n<18446744073709551616);lia).
change (INT_MIN 64) with 9223372036854775808;destruct (N.leb_spec 9223372036854775808 n);[lia|].
destruct (Z.ltb_spec (-1) (Z.of_N n));[reflexivity|lia].
Qed.
Theorem division_exit {F} (s t:state 64 F) dst src qb n lead inverse value :
n<13 -> lead<bn_prime -> fq_inv_result lead inverse -> array_disjoint dst src -> array_disjoint qb dst -> array_disjoint qb src ->
division_context s dst src qb n lead inverse -> FLOOKUP(locals s)(strlit "d0")=Some value -> degree_certificate s dst 13 value ->
evaluate(While division_guard division_iteration,s)=(None,t) ->
division_context t dst src qb n lead inverse /\ exists v,FLOOKUP(locals t)(strlit "d0")=Some v /\ degree_certificate t dst n v.
Proof.
intros Cap Lb Inv Apart Qd Qs;remember (clock s) as fuel eqn:Fuel;revert s value Fuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s value Fuel Ctx D0 Cert E;destruct Ctx as (M & D & S & Q & D1 & LX & Lead & Rd & Rs & Ac).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct Cert as [(-> & Zero)|(d & Db & -> & NZ & High)].
- rewrite (sentinel_guard s n Cap D0 D1) in E;change ((@None (result 64),s)=(None,t)) in E;injection E as <-;split;[exact (conj M (conj D (conj S (conj Q (conj D1 (conj LX (conj Lead (conj Rd (conj Rs Ac)))))))))|eexists;split;[exact D0|left;auto]].
- rewrite (small_signed_guard s d n Db Cap D0 D1) in E;destruct (N.leb_spec n d) as [Active|Exit].
2:{ change ((@None (result 64),s)=(None,t)) in E;injection E as <-;split;[exact (conj M (conj D (conj S (conj Q (conj D1 (conj LX (conj Lead (conj Rd (conj Rs Ac)))))))))|exists (ValWord(n2w d));split;[exact D0|right;exists d;auto]]. }
change (negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
destruct (clock s=?0) eqn:Live;[discriminate E|apply N.eqb_neq in Live];rewrite fix_clock_evaluate in E.
destruct (evaluate(division_iteration,dec_clock s)) as [[res|] u] eqn:Run.
{ pose proof (falls_through_sound division_iteration eq_refl (dec_clock s) u (Some res) Run) as No;destruct res;contradiction || discriminate E. }
destruct (division_iteration_result (dec_clock s) u dst src qb d n lead inverse (proj1 M) D S Q D0 D1 LX Inv (conj Active Db) Lead Lb Rd Rs Apart Qd Qs Ac High Run) as (v & V & Next & Du & Su & Lu).
pose proof(evaluate_clock _ _ _ _ Run) as Time;cbn [clock dec_clock set_clock] in Time.
apply (IH (clock u) ltac:(lia) u v eq_refl);[|exact V|apply (ranked_degree_weaken u dst d 13 v);[lia|exact Next]|exact E].
split;[exact (mapped_preserved _ _ _ _ Run M)|].
repeat match goal with |- has_word _ ?key _ /\ _ =>split;[unfold has_word;rewrite (framed_sound key division_iteration eq_refl _ _ _ Run Logic.I);assumption|] end.
split;[rewrite (framed_sound (strlit "linv") division_iteration eq_refl _ _ _ Run Logic.I);exact LX|].
split;[exact Lu|split;[exact Du|split;[exact Su|]]].
destruct (evaluate_invariants _ _ _ _ Run) as (Dom & _);unfold accessible_coefficients;rewrite Dom;exact Ac.
Qed.
End Qz217.

Module Qz218.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz8a Qzb1 Qz17d Qz162 Qz17b Qz17c Qz17e Qz17f.
Open Scope N_scope.
Import Qz170 Qz172 Qz169 Qz171 Qz8e Qz17f Qz22 Qzd9 Qz213.
Local Opaque evaluate guest_table.
Import Qz214 Qz13b Qzd5 Qz173 Qz96.
Import lemmas.
Import extra.
Import Qzc7.
Definition temporary_copy:=panLang.Call (Some(None,None))(strlit "memcpy")
[Var Local(strlit "tmp");Var Local(strlit "s0");Const(n2w 416)]:prog 64.
Definition rotate_after_division:=Seq temporary_copy (Dec(strlit "j") One (Const(n2w 0))
(Seq(While update_guard update_body) polynomial_swap)).
Fixpoint after_division (p:prog 64):option(prog 64):=match p with
|Seq(While (Cmp _ (Var Local k) (Var Local l)) _) q =>
if bool_decide(k=strlit "d0") && bool_decide(l=strlit "d1") then Some q else after_division q
|Seq a b=>match after_division a with Some q=>Some q|None=>after_division b end
|Dec _ _ _ q|DecCall _ _ _ _ q|While _ q=>after_division q|_=>None end.


Definition separated_ranges (a b:word 64):=w2n a+416<=w2n b \/ w2n b+416<=w2n a.
Lemma temporary_copy_cells {F} (s t:state 64 F) tmp base :
code s=guest_table ->has_word s (strlit "tmp") tmp ->
w2n tmp+416<dimword 64 ->w2n base+416<dimword 64 ->separated_ranges tmp base ->
evaluate(temporary_copy,s)=(None,t) ->forall j k,j<13 ->k<4 ->
coefficient_cell t base j k=coefficient_cell s base j k.
Proof.
intros C T Room Broom Sep E j k J K;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)
as (vs & p & ls & sh & ret & mid & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args.
destruct(FLOOKUP(locals s)(strlit "s0")) as [src|];[injection Args as <-|discriminate Args].
assert(D:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look. rewrite C,D in Look. destruct (_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(copied_range st mid tmp 416 ret eq_refl eq_refl ltac:(vm_compute;reflexivity) ltac:(lia) Body) as Copy end.
apply Copy;rewrite frame_slot_offset by lia;unfold separated_ranges in Sep;lia.
Qed.

Definition stable_coefficients {F} (s t:state 64 F) base:=forall j k,j<13 ->k<4 ->
coefficient_cell t base j k=coefficient_cell s base j k.
Lemma rank_stable {F} (s t:state 64 F) base : stable_coefficients s t base ->polynomial_rank t base=polynomial_rank s base.
Proof.
intro Cells;unfold polynomial_rank.
assert(E:forall n,(n<=13)%nat ->highest_slot t base n=highest_slot s base n).
{ induction n;intro B;[reflexivity|];cbn [highest_slot].
assert(L:N.of_nat n<13) by lia.
destruct(decide(empty_slot t base (N.of_nat n))) as [T|T],(decide(empty_slot s base (N.of_nat n))) as [S|S];try reflexivity;try solve[apply IHn;lia].
- exfalso;apply S;intros k K;rewrite <-(Cells _ _ L K);exact(T k K).
- exfalso;apply T;intros k K;rewrite (Cells _ _ L K);exact(S k K). }
rewrite E by lia;reflexivity.
Qed.
Theorem euclid_rotation_result {F} (s t:state 64 F) a b x y tmp :
code s=guest_table ->has_word s (strlit "r0") a ->has_word s (strlit "r1") b ->
has_word s (strlit "s0") x ->has_word s (strlit "s1") y ->has_word s (strlit "tmp") tmp ->
w2n tmp+416<dimword 64 ->evaluate(rotate_after_division,s)=(None,t) ->
has_word t (strlit "r0") b /\has_word t (strlit "r1") a /\has_word t (strlit "s0") y /\
has_word t (strlit "s1") tmp /\has_word t (strlit "tmp") x /\
(forall base,w2n base+416<dimword 64 ->separated_ranges tmp base ->stable_coefficients s t base).
Proof.
intros C A B X Y Tmp Room E;destruct(seq_done _ _ _ _ E) as (v & Copy & Decl).
destruct(normal_decl _ _ _ _ _ _ Decl) as (j & z & [= <-] & Tail & ->).
set(st:=set_var (strlit "j") (ValWord(n2w 0)) v) in *.
destruct(seq_done _ _ _ _ Tail) as (u & Loop & Swap).
assert(Cv:code v=guest_table) by (rewrite(evaluate_code_invariant _ _ _ _ Copy);exact C).
assert(Loc:forall k,framed k (While update_guard update_body)=true -> k<>strlit "j" ->
FLOOKUP(locals u)k=FLOOKUP(locals s)k).
{ intros k Fr Diff;rewrite(framed_sound _ _ Fr _ _ _ Loop Logic.I);unfold st;cbn [locals set_var upd_locals set_locals];rewrite FLOOKUP_UPDATE.
destruct(decide _) as [Same|_];[congruence|];exact(framed_sound k temporary_copy eq_refl _ _ _ Copy Logic.I). }
assert(U:has_word u (strlit "r0") a /\has_word u (strlit "r1") b /\has_word u (strlit "s0") x /\has_word u (strlit "s1") y /\has_word u (strlit "tmp") tmp).
{ unfold has_word;repeat split;rewrite Loc by (reflexivity || discriminate);assumption. }
destruct U as (Au & Bu & Xu & Yu & Tu);destruct(polynomial_swap_result _ _ _ _ _ _ _ Au Bu Xu Yu Tu Swap) as (A' & B' & X' & Y' & T' & Mem).
repeat split;try solve[eapply leave_word;[discriminate|assumption]].
intros base R Sep i k I K;change (coefficient_cell z base i k=coefficient_cell s base i k).
unfold coefficient_cell at 1;rewrite Mem;fold(coefficient_cell u base i k).
assert(Tst:has_word st (strlit "tmp") tmp).
{ unfold has_word,st;cbn [locals set_var upd_locals set_locals];rewrite FLOOKUP_UPDATE.
rewrite(framed_sound (strlit "tmp") temporary_copy eq_refl _ _ _ Copy Logic.I);exact Tmp. }
assert(D:array_disjoint tmp base) by (apply array_disjoint_ranges;unfold separated_ranges in *;lia).
rewrite(update_preserves_array st u tmp base Cv Tst D Loop i k I K).
exact(temporary_copy_cells s v tmp base C Tmp Room R Sep Copy i k I K).
Qed.

Import Qz217 Qz18c Qz16e Qz13c Qz17a.
Definition reduce_then_rotate:=Seq(While division_guard division_iteration) rotate_after_division.
Lemma stable_reduced_array {F} (s t:state 64 F) base:
stable_coefficients s t base ->reduced_array s base ->reduced_array t base.
Proof.
intros Same Valid i I;destruct(Valid i I) as (x & Slot & Bound);exists x;split;[|exact Bound].
exact(slot_cells_transfer s t base i x (fun k K=>Same i k I K) Slot).
Qed.
End Qz218.

Module Qz219.
Import Base.
Import finite_map.
Import string.
Import words.
Import mlstring.
Import panSem.
Import Qz218 Qz17f Qz18c Qz216 Qz17e Qz17d Qz16e Qz173 Qz13c Qz18b Qz116 Qz106 Qzfc Qz6f Qzf6 Qz125 Qz119 Qzb.
Open Scope N_scope.
Abbreviation rotate_quote := (counted_quote(normal_lookup scalar_table) 2 rotate_after_division).






Lemma division_start_index {F} (s:state 64 F) base v :
FLOOKUP(locals s)(strlit "d0")=Some v -> degree_certificate s base 13 v ->
exists fuel,division_index s base fuel.
Proof.
intros D [(-> & _)|(j & Small & -> & _ & High)];[exists 0;left;auto|exists(j+1);right;exists j;auto].
Qed.
End Qz219.

Module Qz21a.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz8a Qzb1 Qz17d Qz162 Qz17b Qz17c Qz17e Qz17f.
Open Scope N_scope.
Import Ast.
Import Qz212 Qz1d0 Qz18c Qz218 Qz18b Qz116 Qz106.
Definition euclid_pass:=match first_while(function_body guestFn_fq12_inv) with Some(While _ b)=>b|_=>Skip end.
Definition reduction_mark (p:prog 64):option N:=match p with
|Seq (While (Cmp _ (Var Local a)(Var Local b)) _) _=>if bool_decide(a=strlit "d0") && bool_decide(b=strlit "d1") then Some 46612724385215 else None
|_=>None end.


Abbreviation euclid_pass_quote := (region_quote reduction_mark (fun _ _=>None) (normal_lookup scalar_table) euclid_pass).
Import Qz219 Qzf6 Qz6f Qz1e Qzfc Qz127 Qz13c Qz173 Qz16e.
Definition pass_cost:=12250165209153784684497018476009841210141.


Lemma no_loop_checks {F} (valid:prog 64->state 64 F->Prop) p:
context_checks valid (fun _=>true)(fun _ _=>None) p.
Proof.
revert p;fix rec 1;intro p;destruct p;cbn [context_checks];split;try reflexivity;try exact Logic.I;try apply rec;try solve[split;apply rec|intros;discriminate].
destruct o as [[dst [[tag [key h]]|]]|];cbn;try apply rec;exact Logic.I.
Qed.




Local Opaque region_quote normal_lookup scalar_table euclid_pass reduce_then_rotate.
End Qz21a.

Module Qz21b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qz11 Qzb Qzd Qzfc Qz145 Qz119 Qz6f Qz1e Qzf Qz16 Qz116 Qz175 Qz18d Qz125 Qzf6 Qz13 Qz14 Qz1eb Qzc Qzf7 Qzec Qzeb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz20c Qz20d Qz117 Qz20b Qz124 Qz1c8 Qz1c7 Qz1ae Qz104.
Import Qz1d0 Qz212 Qz20e Qz21a.
Lemma reached_prefix_sound {F} root (start:state 64 F) fuel prices :@normal_env F prices ->forall p tail a b,
fine_prefix fuel prices p=(Some a,tail) ->reached_budget root start tail b ->reached_budget root start p (a+b).
Proof.
intro Env;induction fuel as [|d IH];intros p tail a b Q Right.
- injection Q as <- <-;exact Right.
- destruct p;try (injection Q as <- <-;exact Right).
cbn [fine_prefix] in Q;destruct(fine_prefix d prices p2) as [[n|] q] eqn:T;
destruct(normal_quote prices p1) as [v|] eqn:V;try discriminate Q;injection Q as <- <-.
change (reached_budget root start (Seq p1 p2) (1+(v+n)+b)).
replace (1+(v+n)+b) with (1+(v+(n+b))) by lia;intros s r t k Reach M;apply seq_after_work.
+ intros o u h;exact(normal_quote_sound _ Env _ _ V s o u h M).
+ intros mid E o u h;exact(IH _ _ _ _ T Right mid o u h (reached_child _ _ _ _ _ _ Reach (seq_right_run _ _ _ _ E)) (mapped_preserved _ _ _ _ E M)).
Qed.
Lemma reached_shared_addresses {F} root (s:state 64 F) p t:reached root s p t ->sh_memaddrs t=sh_memaddrs s.
Proof.
intros R;induction R;[reflexivity|];rewrite <-IHR;destruct H;try reflexivity;
match goal with E:evaluate(_,?st)=(_,?z) |- _=>destruct(evaluate_invariants _ _ _ _ E) as (_ & Sh & _);exact Sh end.
Qed.
Definition main_marks (p:prog 64):option N:=match p with
| panLang.Call (Some(_,Some _)) _ _=>Some caught_decode_price
| panLang.Call (Some(None,None)) f _=>if bool_decide(f=strlit "memzero") then literal_scan_site p else None
| DecCall _ _ f _ _=>if bool_decide(f=strlit "serialize_result") then Some successful_output_price else None
| _=>None end.
Definition main_clear_price:=statement_steps clear_z32+scan_steps 36 65 32.
Example main_sites:marked_regions main_marks main_work=
[(clear_z32,main_clear_price);(input_call,caught_decode_price);(success_output,successful_output_price)].
Proof. vm_compute;reflexivity. Qed.
Definition main_callees hash verify f:=
if bool_decide(f=strlit "htr_new_payload_request") then Some hash else
if bool_decide(f=strlit "verify_stateless_new_payload") then Some verify else normal_lookup entry_prices f.
Definition main_tail_quote hash verify:=region_quote main_marks (fun _ _=>None) (main_callees hash verify) main_work.
Definition main_tail_fixed:=14554481074157155015782.
Lemma main_tail_affine h v:main_tail_quote h v=Some(main_tail_fixed+h+v).
Proof.
change (Some (2+(84+(2+(84+(1+(299+(2+(2+(1+(caught_decode_price+(2+(84+(1+((3+h)+(2+(v+successful_output_price))))))))))))))))=Some(main_tail_fixed+h+v)).
f_equal;change caught_decode_price with 14554481074157155013896;change successful_output_price with 1317.
unfold main_tail_fixed;lia.
Qed.
Definition main_body_price h v:=startup_fine_price+(main_tail_fixed+h+v).
Local Opaque normal_lookup entry_prices main_marks caught_decode_price startup_fine_price mapped_host_price.
Theorem main_reached_work {F} root (start:state 64 F) hash verify:
sh_memaddrs start=sharedDomain ->
reached_budget root start (function_body guestFn_htr_new_payload_request) hash ->
reached_budget root start (function_body guestFn_verify_stateless_new_payload) verify ->
reached_budget root start (function_body guestFn_main) (main_body_price hash verify).
Proof.
intros Shared Hash Verify;unfold main_body_price;apply(reached_prefix_sound root start 14 _ entry_prices_sound _ _ _ _ checked_startup_prefix).
apply(region_quote_sound main_marks (fun _ _=>None) (main_callees hash verify) (reached root start) (fun _=>true)).
- intros;eapply reached_child;eassumption.
- intros f ps p sh n D Q;unfold main_callees in Q;destruct(bool_decide(f=strlit "htr_new_payload_request")) eqn:H.
+ apply bool_decide_spec in H;subst f;injection Q as <-.
assert(Fn:FLOOKUP guest_table(strlit "htr_new_payload_request")=Some([(strlit "si",One);(strlit "out",One)],(function_body guestFn_htr_new_payload_request,One))) by (vm_compute;reflexivity).
rewrite Fn in D;injection D as _ <- _;exact Hash.
+ destruct(bool_decide(f=strlit "verify_stateless_new_payload")) eqn:V.
* apply bool_decide_spec in V;subst f;injection Q as <-.
assert(Fn:FLOOKUP guest_table(strlit "verify_stateless_new_payload")=Some([(strlit "si",One)],(function_body guestFn_verify_stateless_new_payload,One))) by (vm_compute;reflexivity).
rewrite Fn in D;injection D as _ <- _;exact Verify.
* apply everywhere_reached;exact(entry_prices_sound _ _ _ _ _ D Q).
- apply listed_regions_sound;intros q n Member;rewrite main_sites in Member.
destruct Member as [Eq|[Eq|[Eq|[]]]];injection Eq as <- <-.
+ apply everywhere_reached;intros s r t k M;exact(clear_call_steps s (local_arg "z32") (panLang.Const(n2w 32)) 32 M eq_refl ltac:(vm_compute;reflexivity) r t k).
+ intros s r t k Reach M;exact(caught_decoder_work s M (eq_trans(reached_shared_addresses _ _ _ _ Reach) Shared) r t k).
+ apply everywhere_reached,successful_output_work.
- apply no_loop_checks.
- exact(main_tail_affine hash verify).
Qed.
End Qz21b.

Module Qz21c.
Import Base.
Import panSem.
Import ffi.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import Qz1e Qz16 Qzf Qzd Qz119 Qz139 Qz1c5 Qz20c.
Open Scope N_scope.

Import Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panProps.
Import extra.
Import Qz20e Qz14 Qz6f Qz13 Qz20d Qz124 Qzd2 Qze Qz145.
Local Opaque guest_table evaluate.
Import Qz20f Qz211 Qz210 Qz21b Qz1af Qz20e Qzfc Qz116 Qzf6 Qzc1 Qz1e Qz11 Qz104 Qz125 Qz1fc Qz1eb Qz1c7 Qz139 Qzb0 Qz18d Qz1ae.
Lemma same_oversize input (s t:state 64 HostMemory):oversized_host input s ->
panSem.ffi t=panSem.ffi s ->sh_memaddrs t=sh_memaddrs s ->oversized_host input t.
Proof. intros (O & H & D & B) E S;unfold oversized_host;rewrite E,S;auto. Qed.
Definition oversized_at input p n:=forall s,mapped s ->oversized_host input s ->work_at s p n.
Lemma host_prefix_work input fuel p tail a b:
prefix_host_check fuel p=true ->fine_prefix fuel (normal_lookup entry_prices) p=(Some a,tail) ->
oversized_at input tail b ->oversized_at input p (a+b).
Proof.
revert p tail a b;induction fuel as [|n IH];intros p tail a b Safe Q Right.
- injection Q as <- <-;exact Right.
- destruct p;try(injection Q as <- <-;exact Right).
cbn [prefix_host_check] in Safe;apply Bool.andb_true_iff in Safe as [Left Rest].
cbn [fine_prefix] in Q;destruct(fine_prefix n (normal_lookup entry_prices) p2) as [[v|] q] eqn:T;
destruct(normal_quote (normal_lookup entry_prices) p1) as [w|] eqn:V;try discriminate Q;injection Q as <- <-.
change(oversized_at input (Seq p1 p2) (1+(w+v)+b)).
replace(1+(w+v)+b) with (1+(w+(v+b))) by lia.
intros s M Big;apply seq_after_work.
+ intros r t k;exact(normal_quote_sound _ entry_prices_sound _ _ V s r t k M).
+ intros u E;destruct(evaluate_invariants _ _ _ _ E) as (_ & Sh & _).
apply(IH _ _ _ _ Rest T Right u (mapped_preserved _ _ _ _ E M)).
apply(same_oversize _ s u Big);[exact(host_check_sound _ _ (startup_host_sound (panSem.ffi s)) p1 Left s u None M eq_refl E I)|exact Sh].
Qed.
Lemma oversized_alloc_prefix input key args tail n:
oversized_at input tail n -> oversized_at input (DecCall key One (strlit "alloc") args tail)
(statement_steps(DecCall key One (strlit "alloc") args tail)+(84+n)).
Proof.
intros Tail s M H;apply declaration_call_work_at with (post:=oversized_host input);[exact M| |].
- intros ps p ret ls D;rewrite alloc_lookup_fields in D;injection D as <- <- <-;split.
+ intros r t k;exact(normal_quote_sound _ trap_price_sound (function_body guestFn_alloc) 84 eq_refl (set_locals ls(dec_clock s)) r t k M).
+ intros v u E;destruct(evaluate_invariants _ _ _ _ E) as (_ & Sh & _).
apply(same_oversize input s u H);[exact(alloc_return_ffi (set_locals ls(dec_clock s)) u v (proj1 M) E)|exact Sh].
- intros u ls Mu Hu;exact(Tail (set_locals ls u) Mu Hu).
Qed.
Lemma oversized_local_prefix input key tail n:
oversized_at input tail n ->oversized_at input (Dec key One (panLang.Const(words.n2w 0)) tail) (2+n).
Proof. intros Tail s M H r t k E G W;refine(fine_decl_at _ _ _ _ _ _ _ _ _ _ E G W);intros v _ u o j;exact(Tail (set_var key v s) M H o u j). Qed.
Lemma full_oversized_main input:oversized_at input (function_body guestFn_main) (startup_fine_price+1845).
Proof.
apply(host_prefix_work input 14 _ _ _ _ startup_host_checked checked_startup_prefix).
change(oversized_at input main_work (2+(84+(2+(84+(1+(299+(2+(2+oversized_main_suffix_price))))))))).
unfold main_work;apply oversized_alloc_prefix,oversized_alloc_prefix.
intros s M Big;apply(seq_after_work _ _ _ 299 (2+(2+oversized_main_suffix_price))).
- exact(clear_call_steps s (local_arg "z32") (panLang.Const(words.n2w 32)) 32 M eq_refl ltac:(vm_compute;reflexivity)).
- intros u E;destruct(evaluate_invariants _ _ _ _ E) as (_ & Sh & _).
pose proof(same_oversize input s u Big (host_check_sound _ _ (startup_host_sound (panSem.ffi s)) _ clear_host_checked s u None M eq_refl E I) Sh) as Hu.
exact(oversized_local_prefix input _ _ _ (oversized_local_prefix input _ _ _ (fun st Map B=>oversized_main_suffix_work input st after_decode Map B)) u (mapped_preserved _ _ _ _ E M) Hu).
Qed.
End Qz21c.

Module Qz21d.
Import Base.
Import words.
Import list.
Import extra.
Import option.
Import finite_map alist.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qz6f Qza Qz70 Qzeb.
Open Scope N_scope.

Import mlstring.
(** An empty argument list contributes no operand work. Reserve one unit at
    a nullary entry when its callee starts with a different kind of statement. *)
Definition nullary_head (p:prog 64) :=
match p with Call _ f [] | DecCall _ _ f [] _ => Some f | _ => None end.
Definition head_bonus f : N :=
match FLOOKUP guest_table f with
| Some (_, (p,_)) => match nullary_head p with None=>1 | Some _=>0 end
| None=>0 end.
Definition entry_credit (p:prog 64) :=
match nullary_head p with None=>2 | Some f=>head_bonus f end.
Fixpoint paired_body (p:prog 64) : bool :=
match p with
| Tick => false
| Seq a b | If _ a b => paired_body a && paired_body b
| Dec _ _ _ b | While _ b | DecCall _ _ _ _ b
| Call (Some (_,Some (_,(_,b)))) _ _ => paired_body b
| _ => true end.










Local Opaque guest_table.














Local Opaque head_bonus entry_credit statement_steps evaluate.
(** Three units per fine source step pay four per clock tick. The entry
    credit is kept on the left so a caller can use its callee's surplus. *)
Section Simulation.
Context {F:Type}.






End Simulation.

Definition clock_quote fine := (3*fine)/4.
End Qz21d.

Module Qz21e.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qz21d Qzf Qz6f Qza Qz70 Qzeb.
Open Scope N_scope.

Fixpoint segment_base (p:prog 64):N:=statement_steps p+match p with
|Seq x y=>segment_base x+segment_base y|If _ x y=>N.max(segment_base x)(segment_base y)
|Dec _ _ _ q|DecCall _ _ _ _ q|Call (Some(_,Some(_,(_,q)))) _ _=>segment_base q
|_=>0 end.
Fixpoint loop_maximum (p:prog 64):N:=match p with
|Seq x y|If _ x y=>N.max(loop_maximum x)(loop_maximum y)
|Dec _ _ _ q|DecCall _ _ _ _ q|Call(Some(_,Some(_,(_,q)))) _ _=>loop_maximum q
|While _ q=>N.max (statement_steps p+segment_base q) (loop_maximum q)
|_=>0 end.




Local Abbreviation rate:=13580.
Fixpoint segments_ok (p:prog 64):bool:=match p with
|Seq x y|If _ x y=>segments_ok x && segments_ok y
|Dec _ _ _ q|DecCall _ _ _ _ q|Call(Some(_,Some(_,(_,q)))) _ _=>segments_ok q
|While _ q=>(statement_steps p+segment_base q<=?rate)&&segments_ok q
|_=>true end.
Definition function_ok (fn:funname*(list(varname*shape)*(prog 64*shape))):=
let '(_,(_, (p,_))):=fn in segments_ok p && (segment_base p<=?rate).
Example guest_segments_checked:List.forallb function_ok (functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma segment_lookup fs f args p sh:List.forallb function_ok fs=true ->
FLOOKUP (FUPDATE_LIST FEMPTY fs) f=Some(args,(p,sh)) ->segments_ok p=true /\ segment_base p<=rate.
Proof.
intros H;rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _) as [v|] eqn:A;[|discriminate].
intros [= ->];apply ALOOKUP_In in A;apply List.in_rev in A;rewrite List.forallb_forall in H.
specialize(H _ A);apply Bool.andb_true_iff in H as [Ok B];split;[exact Ok|apply N.leb_le,B].
Qed.
Lemma guest_segment_lookup f args p sh:FLOOKUP guest_table f=Some(args,(p,sh)) ->segments_ok p=true /\ segment_base p<=rate.
Proof. exact(segment_lookup (functions guestAst) f args p sh guest_segments_checked). Qed.
Local Opaque guest_table guestAst.
Lemma segment_callee {F} (s:state 64 F) f (vs:list(panSem.v 64)) p ls rt:code s=guest_table ->lookup_code(code s) f vs=Some(p,(ls,rt)) ->
segments_ok p=true /\ segment_base p<=rate.
Proof.
intros C;unfold lookup_code;rewrite C;destruct(FLOOKUP guest_table f) as [[args [q sh]]|] eqn:L;[|discriminate].
destruct(andb _ _);[|discriminate];intros [= <- _ <-].
exact(guest_segment_lookup f args q sh L).
Qed.
Local Opaque evaluate guest_table statement_steps.
Section Work.
Context {F:Type}.
Definition segment_run (f:@subrun F) p:=forall (st:state 64 F) k,segments_ok p=true ->code st=guest_table -> f p st=Some k ->
k+rate*clock(snd(evaluate(p,st)))<=segment_base p+rate*clock st.
Lemma segment_layer lower:(forall p,segment_run lower p)->forall p,segment_run(work_layer statement_steps lower)p.
Proof.
intros low p;induction p;intros st k V M W.
all:try solve [cbn [work_layer] in W;injection W as <-;lazymatch goal with |-context[evaluate(?q,?state0)]=>
destruct(evaluate(q,state0)) as [outcome_ final_] eqn:E;pose proof(evaluate_clock _ _ _ _ E) end;cbn [segment_base snd];lia].
all:lazymatch type of W with work_layer _ _ ?q _ = _=>assert(Own:statement_steps q<=segment_base q) by (cbn [segment_base];lia) end.
all:pose proof V as Whole;cbn [segments_ok] in V;try apply Bool.andb_true_iff in V as [V1 V2].
all:try match type of V1 with (_<=?_)=true=>apply N.leb_le in V1 end.
all:rewrite evaluate_eqn;cbn [evaluate_body];rewrite ?fix_clock_evaluate;cbn [work_layer] in W.

- destruct (eval st e) as [v|]; [destruct (bool_decide _)|]; try (try injection W as <-; cbn [snd]; cbn [segment_base]; lia).
destruct (work_layer statement_steps lower p _) as [n|] eqn:A; [|discriminate W].
pose proof (IHp (set_locals (locals st |+ (m,v)) st) _ V M A) as C. destruct (evaluate (p,_)); injection W as <-.
cbn [snd clock set_locals] in *; cbn [segment_base]; lia.
- destruct (work_layer statement_steps lower p1 st) as [n|] eqn:A;
destruct (evaluate (p1,st)) as [[r|] t] eqn:E; try discriminate W;
pose proof (IHp1 _ _ V1 M A) as C; rewrite E in C; cbn [snd] in *.
+ injection W as <-; cbn [segment_base]; lia.
+ destruct (work_layer statement_steps lower p2 t) as [more|] eqn:B; [|discriminate].
pose proof (IHp2 _ _ V2 (eq_trans (evaluate_code_invariant _ _ _ _ E) M) B); injection W as <-; cbn [segment_base]; lia.
- destruct (eval st e) as [[[w]|fs|name fs]|]; try (try injection W as <-; cbn [snd]; cbn [segment_base]; lia).
destruct (negb _); match type of W with context [work_layer _ _ ?q ?t] =>
destruct (work_layer statement_steps lower q t) eqn:A; [|discriminate W];
match goal with IH : segment_run _ q |- _ => pose proof (IH _ _ ltac:(assumption) M A) end end;
injection W as <-; cbn [segment_base]; lia.
- unfold enters_loop in W. destruct (eval st e) as [[[w]|fs|name fs]|]; try (try injection W as <-; cbn [snd]; cbn [segment_base]; lia).
destruct (negb (bool_decide _)); [|try injection W as <-; cbn [snd]; cbn [segment_base]; lia].
destruct (clock st =? 0) eqn:Z; [apply N.eqb_eq in Z; injection W as <-;cbn [snd clock empty_locals set_locals];cbn [segment_base]; lia|apply N.eqb_neq in Z].
cbn [negb andb] in W. rewrite ?fix_clock_evaluate.
destruct (work_layer statement_steps lower p (dec_clock st)) as [n|] eqn:A;
destruct (evaluate (p,dec_clock st)) as [r t] eqn:E; try discriminate W.
pose proof (IHp (dec_clock st) _ V2 M A) as C. rewrite E in C. change (n+rate*clock t<=segment_base p+rate*(clock st-1)) in C.
destruct r as [[]|]; cbn [repeats_loop] in W;
try solve [injection W as <-; cbn [snd clock empty_locals set_locals]; cbn [segment_base]; lia].
all: destruct (lower (While e p) t) as [more|] eqn:B; [|discriminate W];
pose proof (low (While e p) t _ Whole (eq_trans (evaluate_code_invariant _ _ _ _ E) M) B) as Tail;cbn [segment_base] in Tail; injection W as <-; cbn [segment_base]; lia.
- unfold call_work in W.
destruct (OPT_MMAP _ _) as [vs|]; [|try injection W as <-; cbn [snd];cbn [segment_base]; lia].
destruct (lookup_code _ _ _) as [[body [ls sh]]|] eqn:L; [|try injection W as <-; cbn [snd];cbn [segment_base]; lia].
destruct (clock st =? 0) eqn:Z; [apply N.eqb_eq in Z; injection W as <-;cbn [snd clock empty_locals set_locals];cbn [segment_base]; lia|apply N.eqb_neq in Z].
rewrite ?fix_clock_evaluate.
set (entry:=set_locals ls (dec_clock st)) in *.
destruct (lower body entry) as [n|] eqn:A; [|destruct (evaluate (body,entry)); discriminate W].
destruct (segment_callee _ _ _ _ _ _ M L) as [valid credit].
pose proof (low _ entry _ valid M A) as C.
destruct (evaluate (body,entry)) as [r t] eqn:E. change (n+rate*clock t<=segment_base body+rate*(clock st-1)) in C.
destruct r as [[]|]; destruct o as [[dest [[tag [var h]]|]]|]; cbn beta iota in W,V;
try solve [injection W as <-; cbn [snd clock empty_locals set_locals]; cbn [segment_base]; lia].
all: repeat match goal with
| |- context [if ?test then _ else _] => destruct test
| dest : option (varkind * _) |- _ => destruct dest as [[? ?]|]
| |- context [FLOOKUP ?m ?v] => destruct (FLOOKUP m v)
end; try match goal with |- context [set_kvar ?vk _ _ _] => destruct vk end;
try solve [injection W as <-; cbn [snd clock set_kvar set_var set_global upd_locals set_locals set_globals empty_locals]; cbn [segment_base]; lia].
all: match goal with |- context [evaluate (?h,?u)] =>
destruct (lower h u) as [more|] eqn:B; [|discriminate W];
pose proof (low h u _ V (eq_trans (evaluate_code_invariant _ _ _ _ E) M) B) as D end;
injection W as <-; cbn [clock set_var upd_locals set_locals] in D; cbn [segment_base]; lia.
- unfold call_work in W.
destruct (OPT_MMAP _ _) as [vs|]; [|try injection W as <-; cbn [snd];cbn [segment_base]; lia].
destruct (lookup_code _ _ _) as [[body [ls sh]]|] eqn:L; [|try injection W as <-; cbn [snd];cbn [segment_base]; lia].
destruct (clock st =? 0) eqn:Z; [apply N.eqb_eq in Z; injection W as <-;cbn [snd clock empty_locals set_locals];cbn [segment_base]; lia|apply N.eqb_neq in Z].
rewrite ?fix_clock_evaluate.
set (entry:=set_locals ls (dec_clock st)) in *.
destruct (lower body entry) as [n|] eqn:A; [|destruct (evaluate (body,entry)); discriminate W].
destruct (segment_callee _ _ _ _ _ _ M L) as [valid credit].
pose proof (low _ entry _ valid M A) as C.
destruct (evaluate (body,entry)) as [r t] eqn:E. change (n+rate*clock t<=segment_base body+rate*(clock st-1)) in C.
destruct r as [[]|]; cbn beta iota in W;
try solve [injection W as <-; cbn [snd clock empty_locals set_locals]; cbn [segment_base]; lia].
destruct (andb _ _); [|injection W as <-; cbn [snd]; cbn [segment_base]; lia].
match type of W with context [lower ?q ?u] =>
destruct (lower q u) as [more|] eqn:B; [|discriminate W];
pose proof (low q u _ V (eq_trans (evaluate_code_invariant _ _ _ _ E) M) B) as D; destruct (evaluate (q,u)) end.
injection W as <-; cbn [snd clock set_var upd_locals set_locals] in *; cbn [segment_base]; lia.
Qed.
Theorem source_segment_bound p (s:state 64 F) k:
segments_ok p=true ->code s=guest_table ->source_work statement_steps p s=Some k ->
k+rate*clock(snd(evaluate(p,s)))<=segment_base p+rate*clock s.
Proof.
assert(H:forall d p,segment_run(work_at statement_steps d)p).
{ induction d;apply segment_layer;[intros q st n V M bad;discriminate bad|exact IHd]. }
apply H.
Qed.
End Work.
End Qz21e.

Module Qz21f.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qz11 Qzb Qzd Qzfc Qz145 Qz119 Qz6f Qz1e Qzf Qz16 Qz116 Qz175 Qz18d Qz125 Qzf6 Qz13 Qz14 Qz1eb Qzc Qzf7 Qzec Qzeb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz20c Qz20d Qz20b Qz124 Qz1c8 Qz1c7 Qz1ae Qz104.
Import Qz20e.
Import Qz21e Qz25 Qz117 Qz73 Qz24.
Import list.
Definition segment_price p ticks:=segment_base p+13580*ticks.
Lemma tick_work {F} p n:segments_ok p=true ->@terminating_budget F p n ->@fine_budget F statement_steps p (segment_price p n).
Proof.
intros Checked Budget s r t k M E Nt W;pose proof(source_segment_bound p s k Checked (proj1 M) W) as Bound;
rewrite E in Bound;cbn [snd] in Bound;specialize(Budget s r t M E Nt);unfold segment_price;lia.
Qed.
Lemma tick_callee_work {F} f args p ret ticks:
FLOOKUP guest_table f=Some(args,(p,ret)) ->ALL_DISTINCT(List.map fst args)=true ->
@terminating_callee F f ticks ->@fine_budget F statement_steps p (segment_price p ticks).
Proof.
intros Decl Distinct Paid;set(vs:=List.map(fun arg:mlstring*shape=>shape_argument(snd arg))args).
assert(L:lookup_code guest_table f vs=Some(p,(FEMPTY |++ ZIP(List.map fst args,vs),ret))).
{ unfold lookup_code;rewrite Decl,Distinct;match goal with |-context[bool_decide ?P]=>assert(B:bool_decide P=true) by
(apply bool_decide_spec;unfold vs;clear;induction args;constructor;auto;symmetry;apply shape_argument_ok);rewrite B end;reflexivity. }
apply tick_work;[exact(proj1(guest_segment_lookup f args p ret Decl))|exact(Paid vs _ _ _ L)].
Qed.
Definition merkle_segment_price:=segment_price (function_body guestFn_htr_new_payload_request) hash_ticks.
Lemma merkle_segments_work {F}:@fine_budget F statement_steps (function_body guestFn_htr_new_payload_request) merkle_segment_price.
Proof.
eapply(tick_callee_work (strlit "htr_new_payload_request") [(strlit "si",One);(strlit "out",One)] _ One);[vm_compute;reflexivity|reflexivity|].
intros vs p ls sh L;apply terminating_of_mapped;exact(@full_hash_cost F _ _ _ _ L).
Qed.
End Qz21f.
