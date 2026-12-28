From Candidate Require Import ProofBatch0092 ProofBatch0090 ProofBatch0066 ProofBatch0058 ProofBatch0016 ProofBatch0019 ProofBatch0006 ProofBatch0054 ProofBatch0057 ProofBatch0003 ProofBatch0000 ProofBatch0022 ProofBatch0023 ProofBatch0007 ProofBatch0077 ProofBatch0083 ProofBatch0014 ProofBatch0005 ProofBatch0015 ProofBatch0027 ProofBatch0009 ProofBatch0084 ProofBatch0067 ProofBatch0035 ProofBatch0063 ProofBatch0045 ProofBatch0042 ProofBatch0086 ProofBatch0004 ProofBatch0041 ProofBatch0043 ProofBatch0055 ProofBatch0080 ProofBatch0047 ProofBatch0012 ProofBatch0013 ProofBatch0062 ProofBatch0001 ProofBatch0061 ProofBatch0056 ProofBatch0036 ProofBatch0011 ProofBatch0082 ProofBatch0091 ProofBatch0081 ProofBatch0073 ProofBatch0018 ProofBatch0071 ProofBatch0046 ProofBatch0089 ProofBatch0030 ProofBatch0069 ProofBatch0051 ProofBatch0079 ProofBatch0074 ProofBatch0070 ProofBatch0064 ProofBatch0059 ProofBatch0037 ProofBatch0033 ProofBatch0044 ProofBatch0025 ProofBatch0034 ProofBatch0008 ProofBatch0021 ProofBatch0052 ProofBatch0049 ProofBatch0024 ProofBatch0072 ProofBatch0065 ProofBatch0076 ProofBatch0053 ProofBatch0039 ProofBatch0026 ProofBatch0060 ProofBatch0038 ProofBatch0048 ProofBatch0028 ProofBatch0010 ProofBatch0029 ProofBatch0017 ProofBatch0031 ProofBatch0032 ProofBatch0075 ProofBatch0085 ProofBatch0068 ProofBatch0020 ProofBatch0078.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Stdlib.Logic Require FunctionalExtensionality.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Stdlib.Sorting Require Permutation.

Module QC8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaKG QBn Qy1 QqJ QaPZ QmQ QXy Qa5G Qgu QhB Qdm Qkp QaT Qfm Qbf QbF QcY Qaj QaK Qeq Qb1 QbA QQ QaR QcQ QdF QbO Qab QaN Qer QrD QJ Qac Qag Qaa QRR QN QrS QG QaF QhV Qay.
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
mapped start ->reached QG.entry_call start frame_loop s ->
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
assert(Iter:reached QG.entry_call start frame_iteration(dec_clock s)).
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
forall x y,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut<clock y ->banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
forall j,source_work statement_steps frame_iteration (dec_clock x)=Some j ->
funded_pending(dec_clock x)y j ->aligned_at y base /\uncovered_debit x y credit.


Theorem writer_meter_sound input ctxt s0 k head cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver head ->
(forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->local_block x) ->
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
End QC8.

Module QGe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaKG QBn QEO Qr8 QqJ QaPZ QRN QC8 Qgu Qas QY Qm6 QhB QiD Qdm Qap Qkp QaT Qfm Qbf QbF QcY Qaj Qdl QaK Qmg Qeq Qb1 QbA QQ QcP QaR QcQ QdF QbO Qab Qai QaN QrD QJ Qac Qag Qaa QRR QN QG QaF QhV Qay.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.


Import Qcq.
Lemma writer_meter_event {F}(start s t:state 64 F) base credit j pc (b:word 8):
mapped start ->reached QG.entry_call start frame_loop s ->
enters_loop frame_guard s=true ->evaluate(frame_iteration,dec_clock s)=(None,t) ->
banked_buffer_head start s ->guest_arenas s ->metered_frame s base credit ->credit<=30000002 ->
source_work statement_steps frame_iteration(dec_clock s)=Some j ->~cleanup_step(dec_clock s)t j ->
eval(dec_clock s)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock s))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
(forall en u root stack ev rec tail,
reached QG.entry_call start frame_dispatch_call en ->reached frame_iteration (dec_clock s) frame_dispatch_call en ->placed_frame_buffer s ev ->state_frame en=state_frame s ->
clock t<=clock u ->nested_frames root stack((ev,rec)::tail) ->current_chain s ev rec tail ->
executing_stack_state s ev rec ->len_aligned s ev ->
eval en frame_opcode_fetch=Some(ValWord(w2w b)) ->evaluate(frame_dispatch_call,en)=(None,u) ->
bank_words en u ev rec /\len_aligned u ev /\spendable u ev<=spendable en ev) ->aligned_at t base /\uncovered_debit s t credit.
Proof.
intros M At On Run (ev & rec & tail & root & stack & Live & Nest & Spill & _ & _ & Buf & _) Arena Meter Limit Work NC Pc Fetch Rule.
destruct(frame_loop_enter s On)as(w & G & Pos & Tick).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Iter:reached QG.entry_call start frame_iteration(dec_clock s)).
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
forall x y,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut<clock y ->banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
forall j,source_work statement_steps frame_iteration (dec_clock x)=Some j ->
self_pending(dec_clock x)y j bs tx ->aligned_at y base /\uncovered_debit x y credit.



Theorem self_meter_sound input ctxt s0 k head lower cut bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver head ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
End QGe.

Module QOh.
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
Import QpE QaA Qpu Qas QY QT QU QOk QdR QZ Qaq QaK QQ QcQ QbO Qbz Qac QbE Qbx Quz QzQ QN Qar Qc7 QhI Qad Qb2 Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.

Import alignment.

Lemma warm_address_above {F}(s t:state 64 F) ev r hp addr ret:
frame_record ev ->mapped s ->active_child s ev ->gas_cell s ev 168=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr Run.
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
intros a Hi.
rewrite(f_equal (@memory 64 _)EndFrame:memory t=memory mid),(f_equal (@memory 64 _)Inner:memory mid=memory fin).
exact(reusable_set_high en fin hp r addr(n2w 1)rv (proj1(truncate_row_data s en hp r eq_refl eq_refl eq_refl Row))
Hp Lim Men eq_refl eq_refl eq_refl SetCall a Hi).
Qed.

Lemma warm_after_above {F}(s t:state 64 F) ev r hp addr c ret:
frame_record ev ->mapped s ->active_child s ev ->gas_cell s ev 168=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")addr ->has_word s(strlit "c")c ->
evaluate(function_body guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr C Run a Hi.
change(evaluate(Seq(If access_charge_guard call_warm_address panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence(If access_charge_guard call_warm_address panLang.Skip)_ s t ret eq_refl Run)as(u & Guard & End).
assert(EndFrame:state_frame t=state_frame u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
rewrite(f_equal (@memory 64 _)EndFrame:memory t=memory u).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[access_charge_guard eval]in Guard;unfold has_word in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(returning_local_call s u None _ _ Guard)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & WCall & Inner & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in * end.
rewrite(f_equal (@memory 64 _)Inner:memory u=memory fin).
exact(warm_address_above en fin ev r hp addr rv Fr M Ev S168 (truncate_row_data s en hp r eq_refl eq_refl eq_refl Row)
Hp Lim eq_refl WCall a Hi).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-;reflexivity.
Qed.

Lemma bal_warm_above {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c:
mapped s ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
has_word s(strlit "addr")(ev+n2w 240)%w ->has_word s(strlit "c")c ->evaluate(bal_warm,s)=(None,t) ->
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros M(N & Ix & LF & LH)Addr C E.
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell s ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell s msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(returning_local_call s t None _ _ E)as(bd & ls & sh & rv & z & (vals & Read & L & _) & Body & Ft & Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr,C;rewrite Addr,C in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(function_body guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
intros cell HiCell;rewrite(f_equal (@memory 64 _)Ft:memory t=memory z).
exact(warm_after_above en z ev a hp(ev+n2w 240)%w c rv Fr M Act S168
(truncate_row_data s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body cell HiCell).
Qed.
End QOh.

Module Q6C.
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
Import QkH Qy0 Qpu Qas QT QU Qm6 QaY3 QaEo Qap Qak Qi5 QqL Qsl QQ QcP Qa6 QcQ QbO Qab Qai QJ QhL Qg2 Qaa QaPM QaH QN QpO QG Qaz Qao Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.

Import alignment.



Theorem ext_high_meter input ctxt s0 k ex ef v lower o root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
(Qaa.reached_trans _ _ _ _ _ _ At In) RMen _ Kp Kaddr Spen ltac:(lia) ltac:(lia) U P Body ltac:(lia))as Kz.
destruct(getter_keeps_cache input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz & Cz & _).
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
End Q6C.

Module QWq.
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
Import QkH QdZ Qpu Q4O QJb QN3 QOh Qas Qel QY QT QU Qm6 Qpy Qap Qkp QZ Qcj Qak Qmg Qi5 Qa4 QbC QqL QgM QQ QcP QcQ QbO Qea Qab Qai QJ QhL Qg2 Qag Qaa QN QpO QG Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.

Import alignment.


Import Q0k Q6C QWp Qsl Qy0 Qaz Qa6.

Example size_meter_checks:checked_effects(effect_function metered_call 3)size_tail=true /\
checked_effects(effect_function metered_call 2)size_charge=true.
Proof. vm_compute;split;reflexivity. Qed.

Example account_tail_meter_checks:checked_effects(effect_function metered_call 3)bal_tail=true /\
checked_effects(effect_function metered_call 3)Qpu.hash_tail=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem lookup_tail_metered (ext:bool) input ctxt s0 k fb chg T h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(if ext then panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]T else panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function metered_call 3)T=true ->
checked_effects(effect_function stack_effect 2)chg=true ->keeps_local(strlit "addr")chg=true ->keeps_local(strlit "c")chg=true ->
checked_effects(effect_function metered_call 2)chg=true ->(ext=true ->storage_key_order bs tx) ->
reached QG.entry_call start fb h ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
(Qaa.reached_trans _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
(linked_cache_state_frame u5 en _ _ eq_refl Cache5)(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
assert(Z:metered_stack h z ev rec).
{ apply(metered_fields h en z ev rec (metered_data h u5 en ev rec eq_refl G5) (proj1(proj1 Iz))).
intros i I;unfold gas_cell.
exact(ext_high_meter input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D
(Qaa.reached_trans _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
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
(Qaa.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
assert(Z:metered_stack h z ev rec).
{ apply(metered_fields h en z ev rec (metered_data h u5 en ev rec eq_refl G5) (proj1(proj1 Iz))).
intros i I;unfold gas_cell.
exact(get_account_high_k input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.reached_trans _ _ _ _ _ _ Root In)(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
_ Kp Kaddr Spen ltac:(rewrite Slot by exact I;lia) ltac:(rewrite Slot by exact I;lia) U P Body ltac:(lia)). }
pose proof(metered_data h z u6 ev rec eq_refl Z)as G6.
exact(metered_chain h u6 last ev rec G6 (metered_phrase T u6 last ev rec 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(proj1 G6)Tail Lf)).
Qed.
End QWq.

Module QWz.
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
Import QsE Qpu QWq QN3 QXy QRN Qas QT QhS QiD Qap Qkp QaT Qa4 Qqn QQ QcP QcQ QbO Qab Qai QJ Qaa QN QG QhV Qug.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.



Import QWp Qtm.

Import Q1J BBCopy Qcq QgD QaR.
Inductive account_operation:=ReadHash|ReadBalance|ReadSize|ReadCopy.
Definition account_opcode (op:account_operation):word 64:=
n2w(match op with ReadHash=>63|ReadBalance=>49|ReadSize=>59|ReadCopy=>60 end).
Definition account_handler (op:account_operation):=
match op with ReadHash=>guestFn_op_extcodehash|ReadBalance=>guestFn_op_balance|ReadSize=>guestFn_op_extcodesize|ReadCopy=>guestFn_op_extcodecopy end.
Definition account_name (op:account_operation):=
strlit(match op with ReadHash=>"op_extcodehash"|ReadBalance=>"op_balance"|ReadSize=>"op_extcodesize"|ReadCopy=>"op_extcodecopy" end).

Theorem account_dispatch_metered (op:account_operation) input ctxt s0 k sys s t lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->copy_ready s ->placed_frame_buffer s ev ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
exact(lookup_tail_metered false input ctxt s0 k _ bal_charge Qpu.hash_tail h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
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
End QWz.

Module QSZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qr8 Qmi QWz QBn QEO QqJ QGe Qgu Qas Qm6 Qap Qkp QaT Qfm Qbf QbF QcY Qaj QaK Qmg Qeq Qb1 QbA QQ QaR QdF QbO Qai QaN QJ Qac Qaa QN QG QaF Qay.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.



Import Qag QT QgD.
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
forall x y,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut<clock y ->banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
forall j,source_work statement_steps frame_iteration (dec_clock x)=Some j ->
account_pending(dec_clock x)y j bs tx ->aligned_at y base /\uncovered_debit x y credit.



Theorem account_meter_sound input ctxt s0 k sys head lower cut bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
End QSZ.

Module QS0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qr8 Qmi QWz QBn QEO QqJ QGe Qgu Qas Qm6 Qap Qkp QaT Qfm Qbf QbF QcY Qaj QaK Qmg Qeq Qb1 QbA QQ QaR QdF QbO Qai QaN QJ Qac Qaa QN QG QaF Qay.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.



Import Qab Qag QT.
Import QaqY QSZ QdR BBCopy Qiy QgD Qay QC8 Qcq Qer QrS.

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
forall x y,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut<clock y ->banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
forall j,source_work statement_steps frame_iteration (dec_clock x)=Some j ->
log_pending(dec_clock x)y j bs tx ->aligned_at y base /\uncovered_debit x y credit.



Theorem log_meter_sound start head cut bs pl rows n bo arr tx log buf address msg fence first lo:
mapped start ->reached QG.entry_call start driver head ->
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
End QS0.

Module QbeU.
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
Import QsE Qr8 QN3 QXy Qbc7 Qas QFZ QT Qm6 QhS QiD Qap Qkp QaT Qmg QaXJ Qi5 Qa4 Qqn QqL QQ QcP QcQ QbO Qab Qai QaN QFu QJ QmC Qaa QN QpO QG QaF QhV Qug Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.



Import QaEp QBz Qvv QAu Qsj QQg Qaq QaH Qbv Qaz QaE Qa6.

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
End QbeU.

Module Qczz.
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
Import QQg QbeU QT Qah QMy QiD QMB Qazy Qaya Qkp QaT Qaq Qasv Qtm QaE Q8l QQ QbO Qab Qai Qaf QcB QJ Qaa Q09 QaH QN QG QhV.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.





Theorem initialized_tstore_dispatch input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
assert(Fresh:reached QG.entry_call start QcB.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys QcB.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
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
End Qczz.

Module QSR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QBn QEO QS0 Qr8 QqJ QQg QGe Qczz Qgu Qas QT QaT Qfm Qbf QbF QcY Qaj Qmg Qeq QaE Qb1 QbA QQ QaR QcQ QdF QbO Qai QaN Qer QJ Qac Qaa QN QrS QG QaF Qay.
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
forall x y,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut<clock y ->banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
forall j,source_work statement_steps frame_iteration (dec_clock x)=Some j ->
tstore_pending(dec_clock x)y j bs tx ->aligned_at y base /\uncovered_debit x y credit.



Theorem tstore_meter_sound input ctxt s0 k sys head lower cut bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
End QSR.

Module QQB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qmi QBn QEO Qr8 QqJ QQg QGe QaIM QMv QSR Qgu Qas QT QaT Qfm Qbf QbF QcY Qaj QaK Qeq Qb1 QbA QQ QaR QdF QbO Qai QaN Qer QJ Qac Qaa QN QrS QG QaF Qay.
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
forall x y,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut<clock y ->banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
forall j,source_work statement_steps frame_iteration (dec_clock x)=Some j ->
sload_pending(dec_clock x)y j bs tx ->aligned_at y base /\uncovered_debit x y credit.

 
Definition sload_cache_steps (start head:state 64 HostMemory.HostMemory) cut bs pl rows n bo arr tx log buf msg fence first:=
forall x y en u,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut<clock y ->reached frame_iteration(dec_clock x)frame_dispatch_call en ->
eval en frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,en)=(None,u) ->clock y<=clock u ->
sload_head_cache start (state_frame x) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first.

Theorem sload_meter_sound input ctxt s0 k sys head lower cut bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
End QQB.

Module QmB.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.

Import panLang.
Import QTa QbiL QY QZ QaG QjS Qam Qar Qdo.
Open Scope N_scope.

 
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
End QmB.

Module Qa5H.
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
Import QaA Qa64 QT QU QaL Qat QSt QJ Qac Qan0 Qbx QN Qao.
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
pose proof(ProofBatch0063.Qan0.replay_readers_sound (strlit "htab_has") eq_refl vs p ls rt L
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
assert(Enter:QJ.entry_call step (strlit "record_pre_state_read") [Var Local(strlit "addr")] pc l sh)by(exists vs';auto).
cbn[extra.OPT_MMAP eval]in Args;rewrite K2 in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(function_body guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Ca,Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?en)=_=>right;exists en,fin,before,final,rv end.
split;[eapply reached_child;[eapply reached_child;[exact SeqVisit|apply seq_left_run]|eapply called_run;exact Enter]|].
split;[exact Frame2|split;[reflexivity|split;[exact Body|split;[exact Exit|split;[unfold has_word;rewrite Loc;exact K2|auto]]]]].
Qed.
End Qa5H.

Module QczA.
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
Import Q5i Qp5 QaFw Qas QbHK QaH0 QHw Qap QpJ QZ QaE QN Qam Qfe Qad.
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
End QczA.

Module QczB.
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
Import QkM Q1e QaFw Qv6 QnR Qdh Qam Qar Qaz Qad Qae Qdo.
Open Scope N_scope.

 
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
End QczB.

Module QbIf.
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
Import QT QkN QJ Qac Q9l QN Qa7 Qanf Qa3Z Qa4i.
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
End QbIf.

Module QdkM.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qtg QEQ QaB Qc2 QaJ1 Qau Qes Qa1 QbT Qap Qae Qad QJ Qaf Qat QaA QaZ QaI QQ QN QT Qah QkW Qclh QaL Qid Qao Qba QcA QU.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition fresh_account_hash:=DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)](Seq account_hash Skip).
Definition account_leaf_prefix:=DecCall(strlit "mark")One(strlit "heap_mark")[]fresh_account_hash.
Local Definition account_hash_callees:=Eval vm_compute in grow_preparation 12[strlit "keccak256"].
Local Definition account_hash_member f:=existsb(fun k=>bool_decide(f=k))account_hash_callees.
Local Example hash_keeps_heap_checked:
forallb(Qah.entry_ok(strlit "heap_ptr")account_hash_member)(functions guestAst)=true /\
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
assert(Entry:QJ.entry_call hash_entry(strlit "keccak256")(reader_hash_args(strlit "addr")20)hash_body formals result_shape).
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
forallb(Qah.entry_ok k account_prefix_member)(functions guestAst)=true /\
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
End QdkM.

Module QcRX.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.

Import panLang.
Import panSem panProps.
Import QaGm Qtq Qlx Ql1 QpX QkY QU QaG.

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
eval s trie_walk_branch_address=Some(ValWord(QpX.slot_address node(w2n digit))).
Proof.
intros N Byte.
unfold trie_walk_branch_address;remember trie_walk_digit as digit_expr in *;cbn[eval extra.OPT_MMAP];rewrite N,Byte.
change(Some(ValWord(node+(n2w 32+(digit*n2w 8+n2w 0)))%w)=
Some(ValWord(QpX.slot_address node(w2n digit)))).
unfold QpX.slot_address.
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

Import QR0 Qv0.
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
End QcRX.

Module QdkN.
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
Import QaGm QcRX Qtq Qlx QaG Qv0 Qba QU QT QN QaZ QaB Qnk QVh QaMp Qci QbQ Qac QkN QaM QZ.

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
End QdkN.

Module QdkO.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaGm Qa88 Qb95 Qtq QaG Qbo Qax Qaf QJ QU QT QN.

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
End QdkO.

Module QdkP.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QaGm QdkN QcRX Qtq Qlx QaG QT QN QU QaU Qat Qac Qba Qa88 QkN QaMp Qb95 Qnk QoD Qci.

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
Import QdkO Qv0 QR0 Qib QJ Qaf Qhi QXj.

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
End QdkP.

Module QcRY.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaGm QdkP Qtq Qlx QaG QT QN QU QaA Qau Q4o QbLl Qa9 Qv0 Qa88.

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
End QcRY.

Module QbRH.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qsw QpL Qah QJ QT QN.

Local Opaque evaluate.
Local Transparent guest_table.
Local Example decoder_digest_closure:
forallb (fun k=>forallb (Qah.entry_ok k decode_child) (functions guestAst))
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
End QbRH.

Module QdkQ.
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
Import Qazb QanZ Qbid QbCU QqH Q2l QgQ QpG Qzq Qnk Qsw QaFg Qay Qae QQ QN QT QaU Qat QU QaB Qau QMd QaM QbRH.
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
assert(Was:QpG.framed s parsed_entry hp fp sp).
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
End QdkQ.

Module QdkR.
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
Import QdkQ QbCU QqH QpG Qau QMd QU QQ QaM QZ Qat QN QT Qay Qsw QbRH.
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
assert(Pre:QpG.framed s en hp fp sp).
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
End QdkR.

Module QdkS.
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
Import Qsw QacN QVh Qnk QaC QaI QY QaZ QU QN QT.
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
End QdkS.

Module QdkT.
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
Import QdkR QdkS QpL Qsw Qah Qjr QaL Qac QaA QY QZ QQ QJ Qaf QU QEQ QT QN Qa8 QbRH Qay.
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
forallb(fun k=>forallb(Qah.entry_ok k digest_tail_calls)(functions guestAst) &&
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
End QdkT.

Module QcmC.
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
Import Qa3Z Qa88 QdkT QpL QEQ Qah Qid Qac QQ Qay Qae QY QT QN.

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
forallb(fun k=>forallb(Qah.entry_ok k leaf_lookup_member)(functions guestAst) &&
keeps_key k leaf_lookup_member leaf_heap_body)witness_leaf_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example optional_keeps_roots:
forallb(fun k=>forallb(Qah.entry_ok k optional_lookup_member)(functions guestAst) &&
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
End QcmC.

Module QdkU.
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
Import QcRY QaGm QaG Qtq Qlx QJ Qaf QaL Qac QEQ Qa88 QcmC QN QT QU QaA Qau Ql1 Qci Qbp Qcy.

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
End QdkU.

Module QcmD.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QdkM QdkU QEQ QaOV QcRY Qtq Qlx QaGm QaG QawS Qasr QeF QpX Qbu Qb6 Qac QcmC Qa3Z Qay QbT Qap QaP QQ QN QT Qad QZ Qae.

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
End QcmD.

Module QcmE.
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
Import Qbl QaA QjZ QY QT QU Qc8 Qgf Qsj QH6 QQ QcT QyU Qbeo QclZ Qan QJ Qag Q9l QN Qam Qar Qa7 Qad QaX Qay QaLb QaGW Qae Qdo.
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

 

Local Lemma seq_child_cases {F} a b(u:state 64 F) q x:lchild(Seq a b)u q x ->(q=a /\x=u) \/(q=b /\evaluate(a,u)=(None,x)).
Proof. intros St;inversion St;subst;[left|right];split;auto. Qed.



Lemma dec_child {F} k sh ex q(s:state 64 F) r t:lchild(Dec k sh ex q)s r t ->
r=q /\exists val,eval s ex=Some val /\t=set_var k val s.
Proof. intros St;inversion St;subst;split;[reflexivity|];eexists;split;[eassumption|reflexivity]. Qed.

Ltac bad_name H:=exfalso;first[discriminate H|(vm_compute in H;discriminate H)].




 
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
destruct(Qsj.reader_entry e1 mid(strlit "htab_get")_ _ _ _ _(proj1 M)Rget En1 G1)as(Mm1 & Gm1 & Dm1 & Bm1 & Cm1).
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

 
End QcmE.

Module Qb3Z.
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

Import Qbj QU Qap QbT QQ Qab QcmD QaOV QJ QN Qar Qanf QcmC Qa4i Qad Qay Qae Qdo QcmE.
Import QbI QcT QaGW Qam.
Open Scope N_scope.
Local Opaque evaluate guest_table.

 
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
End Qb3Z.

Module QbDL.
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
Import Qbj QaIM QbIf Qb3Z QT Qav Qap Qak QbT QQ Qab Qai Qdv QaOV QfH QJ Qc9 Qac Qaa QN Qar QG Qanf QatQ QadI Qa4i Qad Qay Qae Qdo.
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
reached QG.entry_call start main sys ->reached main sys cache_reader_body s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
End QbDL.

Module QdkV.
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
Import QT QN QJ Qaf Qan Qax QbY Qtg Qqm Qae Qqf Qxj Qv2 Qa1 QsU QdG QeJ QbT Qap Qad QG QZ QgN Qaa QQ Qbi QU QaG Qf3 QaV Qbm.
Import QaJ1 QbIf Qdz.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qwj QapX QiT Qij Qah Qda QcK Qck Qcd.
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Import QbQY QyS.
Import QcPK QcxB Qclh QSt QaIC Qtg Qax Qbc Qij QbT Qav Qje QmT Qis.
Import Qavt QrU Qot Qat QbJ Qbr QbB Qch.
Lemma trie_fresh_destination {F} (start:state 64 F) root (wrapper caller:state 64 F)(floor:N) call tail name n mark seqmark allocmark:
let seq:=Seq call tail in let bind:=packet_alloc_bind name n seq in
sole_parent mark seq ->sole_parent seqmark bind ->
excludes_site(disallowed_parent mark(immediate_mark mark))(fun _=>true)root=true ->
excludes_site(disallowed_parent seqmark(immediate_mark seqmark))(fun _=>true)root=true ->
mark root=false ->seqmark root=false ->mark call=true ->seqmark seq=true ->
allocmark bind=true ->(forallb(excluded_entry allocmark Qcd.writer_family)(functions guestAst)=true) ->
code start=guest_table ->reached QG.entry_call start root wrapper ->output_tail_floor_check root=true ->
tail<>call ->function_body guestFn_alloc<>seq ->n<dimword 64 ->
code wrapper=guest_table ->pointer_property(above_floor floor)wrapper ->
reached root wrapper call caller ->
exists dst,has_word caller name dst /\floor<=w2n dst /\w2n dst+n<=w2n heap_limit.
Proof.
intros seq bind Parent Grand Ex Gex Off Goff Hit Ghit Mark Table S1 S2 FloorCheck Neq Diff Fit C Floor At.
destruct(Qavt.scoped_sole_parent root mark seq start wrapper caller call Parent S1 S2 Ex Off At Hit)as(mid & Visit & Edge).
change(child_run(Seq call tail)mid call caller)in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|congruence].
destruct(Qavt.scoped_sole_parent root seqmark bind start wrapper mid seq Grand S1 S2 Gex Goff Visit Ghit)as(en & Alloc & Step).
destruct(observed_output_floor allocmark root wrapper en bind floor Table C FloorCheck Floor Alloc Mark)as(hp & Pointer & Low & Hi).
pose proof(path_code _ _ C _ _ Alloc)as Ce.
unfold bind,packet_alloc_bind in Step;inversion Step;subst;
match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & A & L & _);injection A as <- end.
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
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start trie_suffix suffix ->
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
End QdkV.

Module QcmF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QagC QdkV QbIf QT Qah Qap QaG QQ Qcc Qai Qaf QfH QJ Qaa QhX QN QG QaIC Qad Qae Qhc.
Import Qdj.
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
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start body s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
End QcmF.

Module QbDM.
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
Import Qbj QbDL QbIf QcmF QT Qah Qav Qap Qak QjK QbT QQ Qab Qai QaOV QJ Qc9 Qcf Qaa QN Qam Qar QG Qanf QatQ Qa4i Qad Qay Qae Qdo.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Definition reader_member f:=existsb(fun k=>bool_decide(f=k))storage_reader_names.
Local Example ws_frame:
forallb(Qah.entry_ok (strlit "ws") reader_member)(functions guestAst)=true /\
keeps_key (strlit "ws") reader_member trie_suffix=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem trie_tail input ctxt s0 k sys s t lower hp ws item ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys trie_suffix s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
reached QG.entry_call start main sys ->reached main sys cache_reader_body s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
End QbDM.

Module Qa9L.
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
Import QbDL QbDM QT Qap Qak QjK QbT QQ Qab Qai QaOV QSt QJ Qc9 Qac Q9l Qaa QN Qar QG QatQ Qa4i Qad Qay Qdo.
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
reached QG.entry_call start main sys ->reached main sys after_storage_mark s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
End Qa9L.

Module QcmG.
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
Import Qbj QmB QhU Q9s Qa9L QY QT QjK Qai QjS QSt QJ Qc9 QN Qam Qar QG QaOg QaLc Qad Qae Qdo.
Open Scope N_scope.
Local Opaque evaluate guest_table.


Import SourceSemantics.

Theorem after_mark_cache_placement input ctxt s0 k sys s t lower hp ws item (owns:word 64->N->Prop) ret pl bs msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_storage_mark s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
End QcmG.

Module QcRZ.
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
Import QczA QczB QkM Qp5 Q1e QaFw Qas QT QnR Qap QpJ Qak QaE QQ Qcc Qab Qai QSt QJ Qcf Qaa QN Qar QG QaLc Qafd Qad Qdo.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem storage_cache_post input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
let X:=storage_read_regions s bs pl rows n bo arr tx log builder msg fence first L in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
End QcRZ.

Module QdkW.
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
Import QT QN Qad Qae QbT QaA QQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaCW QaW Qa1.
Import QaN2 QhX ProtectedGlobal Qah Qax Qcd Qju Qdz QaP QcK Qck.
Import Qcc.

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
End QdkW.

Module QczC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU Qk5 QaU QgW QbP QdT QbW QQ.
Import QT.
Import Qho QaB QjL Qiw Qip.
Import Qkx Qhm QJ Qk4 QgS Qla QjP Qjc Qjk Qg6 QaF QcE.
Local Opaque evaluate.
Import Qg8 Qau QeC.
Import Ast.
Import Qdf Qgg Qkh.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ Qi3 QlK Qky QaI Qe2 QdQ.
Import asm.
Import Qk6 Qaj QaC Qaq Qa9.
Import Qma Qmx.
Import Qf8 QaZ Qa1 Qip QdV Qci QjI Qag Qji.
Import Qa8 QZ.
Import Qeu Ql6 QlZ Qll.
Import Parameters.
Import Qlb Qmm Qml Qm3 Qmp.
Import Qmu.
Local Opaque guest_table.
Import QlU Qmr QhM.
Import QmR.
Local Opaque guest_table.
Import Qme Qj5 Qek QaW.
Import Qmt QlP QhD.
Import Qk8 QlC QmJ Ql3 QaL QjY Qmj Qay.
Import QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY.
Import Qax Qbc Qap Qij QbT Qis Qkt QG QcG Qak Qav.
Import QbR Qjh Qjs.
Import QhN Qan QaO QcC Qcv.
Import Qe6 QgY Qot Qbi.
Import QN QJ QbK Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcC QpY.
Import Parameters.
Import Qcv Qm8 QaO Ql0 QnN.
Import Qan QbR Qjh Qjs Qax.
Import Qaa Qad Qae QrF QGH QhO Qf2 QuY Qn8.
Import alignment.
Import QmT Qap Qij QcG.
Import QAK Qao QbT Qju.
Import QgR QdH.
Import Qww QbG QfZ Qbr QaV Qch Qdz Qcd QaP Qdv Qai QiO Qio Qamr Qay Qae QQ Qah QcK Qck Qa5 Qax Qan QaY Qab Qbq QaO Qbc.
Local Opaque guestAst guest_table message_wrapper.
 
Import SourceSemantics.
Import QacP Qob QKD Qc9 Qdo QbT QcJ QaX Qar Qam.
Import QdkW QhX QZU Qcc Qay Qah.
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
forallb(fun k=>forallb(Qah.entry_ok k after_mpt_calls)(functions guestAst) &&
keeps_key k after_mpt_calls after_mpt_startup) [strlit "empty_trie_root";strlit "empty_code_hash";nibble_key]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem output_descendant_root_constants {F}(s u:state 64 F) p q t:
mapped s ->base_addr s=n2w sourceBase ->alloc_output_mark p=true ->
reached QG.entry_call s p u ->reached p u q t ->
exists root hash nib,FLOOKUP(globals t)(strlit "empty_trie_root")=Some(ValWord root) /\
FLOOKUP(globals t)(strlit "empty_code_hash")=Some(ValWord hash) /\FLOOKUP(globals t)nibble_key=Some(ValWord nib) /\
sourceBase<=w2n root /\w2n root+32<=w2n nib.
Proof.
intros M Base Mark Path Desc;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q0 & t0 & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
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
End QczC.

Module Qaak.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbc Qmo QJ Qaf QT QN Qaa QaXe Qnl Qbj6 Qax QG Qav QQ Qao Qbx Qac QaR QkZ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QeA QaoG Qm1 QaXv Qbb QdW Qap Qcc Qah ProtectedGlobal Qm0 QbGM Qnv QU Qbpz.
Local Abbreviation sys:=(function_body guestFn_process_checked_system_transaction).
Import QfZ QbG Qbr QaV.
Definition before_request_system f:=negb(existsb(fun k=>bool_decide(k=f))
[strlit "process_checked_system_transaction";strlit "process_unchecked_system_transaction";strlit "process_general_purpose_requests"]).
Example output_before_system_check:
forallb(cut_entry alloc_output_mark system_body_marker before_request_system)(functions guestAst)=true /\
before_cut alloc_output_mark system_body_marker before_request_system QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem system_output_ancestor {F}(start s:state 64 F)p:
code start=guest_table ->system_body_marker p=true ->alloc_output_mark p=false ->
reached QG.entry_call start p s ->
exists out,reached QG.entry_call start output_init out /\reached output_init out p s.
Proof.
intros C Target NotCut At;destruct output_before_system_check as(Closed & Allowed).
assert(Fails:before_cut alloc_output_mark system_body_marker before_request_system p=false).
{ destruct p;cbn[before_cut] in *;try rewrite NotCut;try rewrite Target;reflexivity. }
destruct(reached_cut _ _ _ Closed _ _ _ _ C Allowed Fails At)as(q & out & Mark & Root & Tail).
pose proof(reached_selected alloc_output_mark _ _ _ _ C Root Mark)as Member.
destruct block_output_dominates_messages as(_ & _ & _ & Unique & _).
rewrite Unique in Member;destruct Member as[<-|[]];exists out;auto.
Qed.
End Qaak.

Module QbMA.
Import Qav.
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
Import QbDL QbDM QT Qap Qak QjK QbT QQ Qab Qai QaOV QSt QJ Qc9 Qac Q9l Qaa QN Qar QG QatQ Qa4i Qad Qay Qdo.
Import Qa9L QczC QawV Qaak QbG Qdv Qax QiE QgY Qanc QkO.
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
reached QG.entry_call start main sys ->reached main sys after_storage_mark s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
End QbMA.

Module QaTN.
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
Import QczA QczB QcmG QcRZ QkM QbiL QhU Qp5 Q9s Q1e QaFw QbMA Qh4 Qanc Qas QT Q6R Qap QpJ QaE Qcc Qai QSt QJ Qc9 QN QG Qaz QaOg Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qar Qa9L.
 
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
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
assert(Block:Qanc.block_witness_forest s ws bs beg last).
{ refine(forest_graph_frame s s ws bs beg last bound kinds live child Graph Bs _ (proj1 Ready) (fun _ _=>eq_refl)).
exists hp;split;[exact H|lia]. }
pose proof(system_reader_ready input ctxt s0 k sys s lower ws bs beg last D Sys At U P Work
(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Run)) Min Block)as Reader.
set(owns:=storage_resume_regions s bs pl rows n bo arr tx log builder msg fence first L kb).
assert(Fit:forall base len,owns base len ->88<=w2n base /\24<=len /\w2n base+len<=w2n hp).
{ intros base len [I|[(-> & ->)|(-> & ->)]].
- destruct(storage_read_bounds head s bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L hp
Gs Rs H Sponge PL BL After O BA base len I)as(Lb & Sz & Hi & _);auto.
- pose proof(Qh4.block_key_above_record bs ltac:(pose proof(w2n_lt hp);lia));lia.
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
End QaTN.

Module Qvb.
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
Import QRH QkM QmB QhU Qa5H Qp5 QaTN QmL Q9s QFl QbnB Q1e QaQL Qas QY QT QU Qap QpJ QaE QjK QQ Qa6 Qtl QTk Qab Qai QSt QfH QJ Qc9 Qac Qaa QN QG Qaz QdJ.
Import Qad.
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
unfold QY.gas_cell in Slot.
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
mapped start ->reached QG.entry_call start main sys ->reached main sys original c ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
End Qvb.

Module Qs3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo Qb3W QzI QmQ Qp9 Qgu Qas QbF QbA QaR Qeq QaO Qb1 QdF.
Open Scope N_scope.

Import Qvd QoS QbD Qasq QLf Qbf Qab QaK QdR Qkp QY QbE BBCopy QtI Qac.
Local Opaque evaluate guestAst.


Import QqJ.
Definition past_meter {F}(head:state 64 F) cut:Prop:=
forall x,Qb1.driver_prefix head x ->enters_loop frame_guard x=true ->
cut<clock x ->metered_head x.

 
End Qs3.

Module QbwA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QEO Qs3 QqJ QmQ Qas QT QaT Qbf Qeq Qp9 QQ QaR QdF QbO QJ QaY Qac Qaa QN QG QaqA.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.




Import Qb1 QbA QbF.
Lemma funded_dispatch_origin {F}(start sys head x:state 64 F) lower:
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call x ->
lower<=clock(snd(evaluate(main,sys))) ->
exists pre,Qb1.driver_prefix head pre /\enters_loop frame_guard pre=true /\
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




Import Qr8.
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
End QbwA.

Module Qaxr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QEO QbwA Qs3 QqJ QT Qm6 Qiy QaT QbF Qdl Qcq Qeq QQ QaR QcQ QbO Qai Qdv QJ Qac Qhf Qaa QN QG Qay.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.


Import Qb1 QbA.
 
Definition layout_funding (start head a:state 64 HostMemory.HostMemory) lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=
exists cut pre,lower<=cut /\Qb1.driver_prefix head pre /\enters_loop frame_guard pre=true /\
cut<clock pre /\state_frame a=state_frame(dec_clock pre) /\
earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo cut /\
past_meter head cut.

Theorem layout_funded_frame start sys head a lower bs pl rows n bo arr tx log buf address msg fence first lo:
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call a ->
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
End Qaxr.

Module QcmH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qik Qcx QRH QarV QP1 QbnC QMv QY Qah QMy Qiy QdR QaT Qatx Qih QaK Qcq Qdh QQ QcQ QbO Qab QJ Qac Q09 QN Qam QG Qad Qay.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.



Import ListNotations.

 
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
mapped start ->reached QG.entry_call start frame_dispatch_call s ->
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
End QcmH.

Module QbDN.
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
Import QcmH Qcx QkM QRU QbXs QbnC Qaxq QbzO Q1e Qas Qiy Qre QpJ Qatx QoW QaE Qdh Qbh QN Qam Qar Qad.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import QbeS QHq.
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
End QbDN.

Module QcbZ.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.




Import BBCopy Qik Qcx QaeF QEO Qaxr QarV QbDN QaHu Qaxq Qs3 Qvb QrK Qas QT Qah QdR QaT QaE Qdh QQ QaR QbO Qab Qai QJ Qaa QN QG Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Theorem log_storage_layout_step start sys head s t lower op bs pl rows n bo arr tx log buf address msg fence first lo kb:
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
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
End QcbZ.

Module Qbbw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QEO QbwA Qs3 QqJ QT Qm6 Qiy QaT QbF Qdl Qcq Qeq QQ QaR QcQ QbO Qai Qdv QJ Qac Qhf Qaa QN QG Qay.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.


Theorem funded_frame start sys head a lower bs pl rows n bo arr tx log buf address msg fence first lo:
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call a ->
lower<=clock(snd(evaluate(main,sys))) ->
earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo lower ->
past_meter head lower ->
guest_arenas a /\copy_ready a /\
exists root stack ev rec tail l,nested_frames root stack ((ev,rec)::tail) /\xinv ev rec tail l a /\
reserved_chain a bs tx msg fence first ((ev,rec)::tail) /\placed_frame_buffer a ev.
Proof.
intros main M Base U P Sys Path At Time Before Past.
destruct(funded_dispatch_origin start sys head a lower M Sys Path At Time)as(pre & Prefix & On & Strict & Frame).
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
End Qbbw.

Module QcR0.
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
Import Qdu Qaw Qfy QaDR QRH QkM QaFy QhU Qa0n QaOe QaY5 QatU Qvb Qp5 Qbbq QmL QFl QbH8 QaQL QaDQ Qa8f QakA QaKD Qas QY QT QvB QU Qba QcS Qsj Qn4 QsY QpJ QkO QaE QQ Qa6 Qtl QTk Qbd Qac QN Qam Qar Qa7 Qaz Qbv QzP QEx QaJ Qbe QaS Qau.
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
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En skc_lookup)as ->.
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
End QcR0.

Module QcR1.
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
Import QRH QkM QhU Qvb Qp5 QaTN QcR0 QmL Q9s QFl QbnB Q1e QaQL QakA Qa64 Qas QT QU Qap QpJ QaE QjK QQ Qa6 Qtl QTk Qab Qai QSt QfH QJ Qc9 Qac Qaa QN Qa7 QG Qaz Qbv QdJ.
Import Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem get_storage_placed input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys read_storage_body c ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
account_block_key c bs addr ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items item ->
88<=w2n kb ->w2n kb+32<=w2n pl ->w2n pl+64<=w2n ws ->
cache_placed c ws bs ->cache_locations pl bs msg item ->
G c ->R c ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->lower<=clock t ->
cache_placed t ws bs /\exists next,
cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\
forall base:word 64,(forall x,reached read_storage_body c after_storage_mark x ->
exists h,heap_ptr_at x h /\w2n base<=w2n h) ->cache_carry base item next.
Proof.
intros D start main builder G R Map Sys At U P Sponge NibOrder Work Addr Sk Order PL Gap After O BA Low Key Cache Sep K88 Kpl PW Placed Loc Gc Rc Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,state_frame y=state_frame x ->G x /\R x ->G y /\R y).
{ intros x y Eq (Gx & Rx);split.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(storage_placed_prefix head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb
PW ltac:(lia) Placed M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run)as(mid & last & Lmid & EndRun & Close & Pm & A & Km & Cm & Gm & Rm).
pose proof(lreach_reached _ _ _ _ Lmid)as Mid.
destruct(storage_read_split read_storage_body c mid last addr v Mid (proj1(path_mapped _ _ _ _ M Mid)) A EndRun)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- pose proof(eq_trans Close Frame)as E.
split;[exact(cache_placed_eq mid t ws bs E Pm)|].
exists item;exact(conj(cache_frame_eq mid t ws item kb bs pl rows n bo arr tx log builder msg fence first E Cm)(conj Sep(conj Loc (fun _ _ _ A _=>A)))).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk & Rk).
pose proof(storage_block_preserves head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark) After (account_block_key_frame_k mid mark bs addr Entry Km) Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
pose proof(block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
(cache_frame_eq mid mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(account_block_key_frame_k mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark) K Write)as Ck.
pose proof(cache_frame_eq marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Bound:clock(snd(evaluate(read_storage_body,c)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(child_exit_clock _ _ _ _ H)]. }
rewrite Run,Read in Bound;change(clock t<=clock done_)in Bound.
assert(End:lower<=clock done_)by lia.
assert(Keep:forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory before ptr=memory mid ptr).
{ intros ptr L H;rewrite (f_equal (@memory 64 _) Next:memory before=memory marked), (Slab ptr L H).
rewrite (f_equal (@memory 64 _) Entry:memory mark=memory mid);reflexivity. }
pose proof(reached_trans _ _ _ _ _ _ At AtWitness)as Visit.
pose proof Work as(_ & _ & _ & nib & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Visit)as Eq.
pose proof(cache_placed_slab mid before ws bs item kb pl rows n bo arr tx log builder msg fence first Cm Pm
(fun a L H=>Keep a ltac:(lia) H))as Pb.
destruct(storage_cache_placed_post input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v ws item kb D Sys Visit U P Gb Rb PL Before After O BA Low Sponge
(eq_trans Eq Nib) (NibOrder nib Nib) Gap K88 Kpl Work PW Pb Loc Cb Sep Read End)as(Pd & next & Cn & Sn & Locations & Carry).
pose proof(eq_trans Close Exit)as E.
split;[exact(cache_placed_eq done_ t ws bs E Pd)|].
exists next;refine(conj(cache_frame_eq done_ t ws next kb bs pl rows n bo arr tx log builder msg fence first E Cn)(conj Sn(conj Locations _))).
intros base BoundAt X Apart Bounds.
destruct(BoundAt before AtWitness)as(h & Ptr & LowH).
apply(Carry h Ptr X Apart).
intros b len I;specialize(Bounds b len I);lia.
Qed.
End QcR1.

Module Qbqa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qju QT Qax Qcd Qf2 QgR QSt Qan QJ QN Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Definition witness_read_mark(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_storage")
|_=>false end.

Lemma witness_read_excluded:forallb(excluded_entry witness_read_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem sload_witness_floor {F}(s en:state 64 F)hp:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
reached (function_body guestFn_op_sload) s after_storage_mark en ->
exists top,heap_ptr_at en top /\w2n hp<=w2n top<=w2n heap_limit.
Proof.
intros C H Lim At.
assert(Check:excludes_site mem_init_mark after_memory_init (function_body guestFn_op_sload)=true)by(vm_compute;reflexivity).
refine(runtime_heap_floor (function_body guestFn_op_sload) s (w2n hp) C _ witness_read_mark witness_read_excluded
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) _ _ At eq_refl).
intros p u args R Here.
pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) _ _ _ _ C Check R)as Absent.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Absent.
Qed.
End Qbqa.

Module QdkX.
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
Import QRH QkM Qp5 QmL QbzV Qbp7 QFl Q1e Qb3Q QjU Qas QY QT Qap QpJ Qaq QaE Qef QQ Qa6 Qtl QTk Qab Qai Qan QJ Qc9 Qaa QN Qa7 QG Qaz Qbv QdJ Qae.
Import Qvb QcR1 QhU Q9s.
Import QaTN Qad Qbqa.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Theorem sload_placed_read input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_sload) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
G h ->R h ->
lreach (function_body guestFn_op_sload) h site x ->calls_here site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
cache_placed t ws bs /\exists next,
cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\
(forall base,heap_ptr_at h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep PW Placed Loc Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sload_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Gx & Rx & Cx & Keys & Shape & Slab).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sload_target h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At)as T.
destruct(sload_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(cache_placed_slab h c ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed
(fun a L H=>Slab a ltac:(lia) H))as Pc.
destruct(get_storage_placed input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr (All _ _ At) Order PL Gap After O BA Low
(account_block_key_frame_k x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep K88 ltac:(lia) PW Pc Loc
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time)as(PlacedOut & nextOut & CacheOut & GapOut & LocOut & Carry).
split;[exact PlacedOut|exists nextOut;split;[exact CacheOut|split;[exact GapOut|split;[exact LocOut|]]]].
intros base Hbase;apply(Carry base).
intros u Path.
pose proof(proj1 Cache)as(cursor & Pcursor & _ & Bound & _).
unfold heap_ptr_at in Hbase,Pcursor;rewrite Hbase in Pcursor;injection Pcursor as <-.
destruct(sload_witness_floor h u base (proj1 M) Hbase Bound (reached_trans _ _ _ _ _ _ Body Path))as(top & Pt & Growth & _).
exists top;auto.
Qed.
End QdkX.

Module QdkY.
Import QaKC Qcc QcJ.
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
Import Qht QdZ Qbl QkM QaFy QJb QN3 QQg QVW QaO3 Qp5 Qa0s Qa8e Qcml QaFS QbzV QFl Q1e Qan3 Qa24 QjU Qas QY QT QaW QiD Qap QpJ Qaq QaE Qa4 Qef QQ QcP Qa6 QPs QeT Qtl Qab Qai QeM QJ Qc9 Qag QaMA Qaa QN Qa7 QG Qxl Qaz Qbv QdJ Qae.
Import Qvb QhU Q9s Q1I QdkX.
Import QaTN Qad Qbqa.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Example stack_ws:forallb(preserves_key(strlit "ws")7)effect_helpers=true.
Proof. vm_compute;reflexivity. Qed.

Theorem sload_placed_exit input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_sload) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,reached(function_body guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
G h ->R h ->
w2n rec+104<=w2n ev ->aligned_stack h ev rec ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
cache_placed t ws bs /\exists next,
cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\
(forall base,heap_ptr_at h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib PW Ph Loc Gh Rh Room Live Frames Run Good Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sload_metered_sites h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
M Links Ev Fr Room Kb K88 ltac:(lia) All Order Frames Live Run Good)as(Bank & Meter & Sites).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(C:=fun (y:state 64 HostMemory) row=>cache_prefix y ws row kb bs pl rows n bo arr tx log builder msg fence first).
set(LiveCache:=fun y=>cache_placed y ws bs /\exists row,C y row /\
storage_cache_gap bs pl bo tx log msg fence items row /\cache_locations pl bs msg row /\
(forall base,heap_ptr_at h base ->cache_carry base cache row)).
set(Q:=fun y=>LiveCache y /\G y /\R y).
assert(Limit:w2n bs+80<=scratchStart).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim;lia. }
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte ((Px & row & Cx & Sx) & Gx & Rx).
split.
{ split.
- apply(cache_placed_slab x y ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;now rewrite(f_equal fst Eq:memory y=memory x).
- exists row;split;[|exact Sx].
apply(cache_prefix_data ws row kb bs pl rows n bo arr tx log builder msg fence first x y);try assumption.
+ intros;now rewrite(f_equal snd Eq:globals y=globals x).
+ now rewrite(f_equal snd Eq:globals y=globals x).
+ intros;now rewrite(f_equal fst Eq:memory y=memory x). }
assert(Op:operand_heap x y).
{ refine(conj(f_equal snd Eq)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Eq:memory y=memory x). }
exact(conj(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)
(operand_rows x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)). }
assert(Post:Q t).
2:{ exact(proj1 Post). }
refine(checked_mapped_lexical_exit (function_body guestFn_op_sload) h Q Move sload_allowed _ M sload_checked r t
(conj (conj Ph(ex_intro _ cache(conj Cache(conj Sep(conj Loc(fun _ _ _ A _=>A)))))) (conj Gh Rh)) Run _).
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
{ destruct LiveX as(Px & row & Cx & Sx).
split.
- apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply LowW;lia.
- exists row;split;[|exact Sx].
refine(cache_prefix_data ws row kb bs pl rows n bo arr tx log builder msg fence first x z _ _ Dom Byte LowW Cx).
+ intros k' I;apply Keys;apply in_or_app;right;apply in_or_app;now left.
+ destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
exact(preserves_key_sound _ 7 f ((proj1(forallb_forall _ _))stack_ws f(effect_member f Stack)) vs body ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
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
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte
(or_intror(or_introl Words)))as(Gz & Rz & _ & Cp).
split;[|exact(conj Gz Rz)].
destruct LiveX as(Px & row & Cx & Sx).
split;[|exists row;exact(conj(Cp ws row Cx)Sx)].
apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply Words;right;lia.
- apply bool_decide_spec in Ch.
assert(Quiet:evm_quiet_fn f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet En Body Flow)as(v & ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+ pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
split.
exact(sload_placed_read input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links
Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low (fun q u L=>All q u(lreach_reached _ _ _ _ L))
Top Away Ptr Cell Key Cache Sep PW Ph Loc Gh Rh Visit Here En Body ltac:(lia)).
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
exact(beacon_sload_get input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links
Ev Fr Kb K88 Kpl Order PL Gap After O BA Low (fun q u L=>All q u(lreach_reached _ _ _ _ L))
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(lia) Loc) Gh Rh Visit Here En Body ltac:(lia)).
+ assert(Allowed:before_storage_calls f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(sload_prelude_call head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (reached_root _ _))
Order PL Gap After O BA Low Visit Here Allowed En Body (proj1 Current) (All _ _ At) Gx Rx)as(_ & Gz & Rz & W & _ & Cp).
split;[|exact(conj Gz Rz)].
destruct LiveX as(Px & row & Cx & Sx).
split;[|exists row;exact(conj(Cp ws row Cx)Sx)].
apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply W;lia || assumption.
Qed.
End QdkY.

Module QbRI.
Import QjK QaKC.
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
Import QaRD QRH QkM QQg Qp5 Qzm QmL QaAh QaIM Qcmm QbzV QFl Q1e QaTM QaTK QaSA QaTJ Qas QY QT Qah QMy Qh3 QMB Qazy Qaya Qap QpJ QaT Qaq Qtm QaE Q8l Qef QQ Qtl QTk Qab Qai Qct Qaf QcB QJ QaY Qc9 Qag Qaa Q09 QN Qa7 QG Qaz Qbv QdJ.
Import QdkY Qvb QhU Q9s Q1I Qik QeH.
Import QaTN Qad Qbqa.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem sload_placed_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->(exists p,reached main sys p head) ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->installed_key_before start pl ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->account_block_key s bs target ->
witness_cache_after_workspaces start ws ->w2n pl+64<=w2n ws ->cache_placed s ws bs ->cache_locations pl bs msg cache ->
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->G s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items /\
cache_placed t ws bs /\exists next,cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\
(forall base,heap_ptr_at s base ->cache_carry base cache next).
Proof.
intros D start main builder G M Base Sys Path (phead & AtHead) Time U P Sponge Nib Early PL KeyGap After O BA LowFloor Fr Gap Live R Key0 Room Away Ptr Cell Account Work PW Placed Loc Prefix Sep Rows Gs Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached QG.entry_call start QcB.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys QcB.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite Key0 in Key;injection Key as <-.
assert(KeyHead:FLOOKUP(globals head)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep AtHead));exact Ksys. }
pose proof(initialized_system_nibble_origin input ctxt s0 k sys phead head D Sys AtHead)as HeadNib.
pose proof(Early kb Init)as Kpl.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof(cache_input_gap pl bs msg cache ltac:(lia) ltac:(lia) Loc)as InputGap.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
 
set(Post:=cache_placed t ws bs /\exists next,cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\
(forall base,heap_ptr_at s base ->cache_carry base cache next)).
set(Q:=fun x:state 64 HostMemory.HostMemory=>memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name table_global_keys ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post).
assert(KeepQ:forall x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_ & D' & B' & K' & _)];try assumption.
- exact(f_equal (@memaddrs 64 _) Eq).
- exact(f_equal (@be 64 _) Eq).
- now rewrite (f_equal (@globals 64 _) Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items /\Q t /\startup_stack t ev rec).
2:{ destruct Result as(Rt & Qt & St);exact(conj Rt(Qt eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl))). }
refine(placed_rows_dispatch Q KeepQ main sys s t ev rec 84 bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items
ltac:(cbn;auto 9) Path Fetch Ms Fr Gap (executing_stack_floor s ev rec(proj1 Live)) Before After _ Run).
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
destruct(beacon_sload_joint input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target rec r D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Room Away Ptr Cell
(account_block_key_frame_k s h bs target Eq Account) Ch Sep HeadNib InputGap Gh Rh Gap Stack Frames Eval Good End)
as(Gy & Ry & Bank & _).
split;[exact Ry|split;[|exact(proj1(proj1 Bank))]].
destruct(sload_placed_exit input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target rec r D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Room Away Ptr Cell
(account_block_key_frame_k s h bs target Eq Account) Ch Sep HeadNib PW (cache_placed_eq s h ws bs Eq Placed) Loc Gh Rh Gap Stack Frames Eval Good End)
as(Py & next & Cy & Sn & Locations & Carry).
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
Qed.
End QbRI.

Module Qb30.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import Qaw Qa3 QY QaD Qtl Qp3 Qbd QhL QbL Qoy Q81 QaH Qam Qar QaJ Qad Qgo Qbe Qb2.
Open Scope N_scope.

Local Lemma block_read_table_after_record {F}(s:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp row:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->leaf_table_slot s bs 72(table_address row) ->truncate_row s hp row ->
w2n bs+80<=w2n(table_address row).
Proof.
intros(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & _ & _ & Group & _ & Bounds)
Heap Slot Linked.
unfold heap_ptr_at in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as <-.
assert(Member:List.In account_index_table(block_rows++[account_index_table]))
by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block Member)
as(pre & chosen & post & Old & ((_ & Cell) & _)).
assert(InRow:List.In chosen((old++fresh)++warm))
by(apply in_or_app;left;apply in_or_app;left;rewrite Old;apply in_elt).
destruct(proj1 Group chosen InRow)as(Ready & Apart).
assert(Same:chosen=row).
{ apply(reusable_address_unique s hp hp chosen row Ready(proj1 Linked));change(gas_cell s bs 72=Word(table_address chosen))in Cell;
pose proof(proj2 Slot)as Field;congruence. }
subst chosen.
assert(Gap:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88) (w2n bs+80-88)).
{ left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
assert(Head:instance_segments row(table_address row)88)by(left;split;reflexivity).
pose proof(Apart _ _ _ _ Gap Head)as BoundsHead.
pose proof(proj1(Bounds bs 80 ltac:(left;left;left;split;reflexivity)))as Low.
pose proof(proj1 Ready)as Source.
unfold segment_apart in BoundsHead;change(w2n(n2w 88:word 64))with 88 in BoundsHead;unfold sourceBase in Source;lia.
Qed.

Theorem low_storage_keys {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
transaction_fields_after_record s tx ->read_indexes s bs tx ->w2n addr+20<=w2n bs ->
account_key_phase true s tx addr /\account_block_key s bs addr.
Proof.
intros R Floor ((hp & r & H & Slot & Row & Size) & (top & q & P & Cell & Tr & Width)) Early.
pose proof R as(_ & _ & _ & _ & _ & _ & _ & Order & _).
split;right.
- exists hp,r;refine(conj H(conj Slot(conj Row(conj Size _)))).
pose proof(Floor (Build_record_table 8 20 24 32)(table_address r)(or_introl eq_refl)(proj2 Slot))as Sep.
unfold heap_read_key,first_read_key,relative_table_key;left;rewrite Size;lia.
- exists top,q;refine(conj P(conj Cell(conj Tr(conj Width _)))).
pose proof(block_read_table_after_record s bs pl rows n bo arr tx log builder msg fence first top q R P Cell Tr).
unfold first_read_key,relative_table_key;left;rewrite Width;lia.
Qed.
End Qb30.

Module QczD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QbW Qbc3 QaLe QajL QT Qah QaW QaY2 Qaq QKU QdT QQ QgK Qct QSt Q7S QaH QN.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import list.
Import ListNotations.

Local Abbreviation mark:=(function_body guestFn_record_pre_state_read).

Local Example mark_keys:
List.forallb(fun k=>call_global_check k(enabled(checked_keys k))mark)frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem mark_startup_stack {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec v:
mapped x ->frame_record ev ->startup_stack x ev rec ->
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
evaluate(mark,x)=(Some(panSem.Return v),z) ->startup_stack z ev rec.
Proof.
intros M Fr Live R Body.
refine(startup_stack_above x z ev rec scratchStart Fr (proj1 Fr) _ _ Live).
- intros k In;exact(full_globals_sound k _ (@checked_keys_sound F k) _ (proj1(forallb_forall _ _)mark_keys k In)
x z _ (proj1 M) Body).
- exact(block_read_mark_high x z bs pl rows n bo arr tx log builder msg fence first v R M Body).
Qed.

Local Example suffix_keys:
List.forallb(fun k=>bool_decide(k=strlit "scratch_ptr") ||
(List.forallb(Qah.entry_ok k gs_allow)(functions guestAst) &&
Qah.keeps_key k gs_allow after_storage_mark))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Local Example suffix_scratch:arena_check storage_calls after_storage_mark=true.
Proof. vm_compute;reflexivity. Qed.

Lemma storage_suffix_keys {F}(x z:state 64 F)sp v:
mapped x ->scratch_value sp(globals x) ->evaluate(after_storage_mark,x)=(Some(panSem.Return v),z) ->
forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros M Sp Run k In.
pose proof(proj1(List.forallb_forall _ _)suffix_keys k In)as G.
apply orb_true_iff in G as[G|G].
- apply bool_decide_spec in G;subst k.
pose proof(fold_property add_arena_routine (@credit_env(scratch_value sp) F) (@extend_credit_env(scratch_value sp)(scratch_unrelated sp) F) storage_helpers storage_seed (storage_seed_env sp))as Env.
change(FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp))in Sp;rewrite Sp.
exact(credit_check_sound _ (scratch_unrelated sp) _ Env _ suffix_scratch x z _ M Sp Run Logic.I).
- apply andb_true_iff in G as[A B].
exact(Qah.run_keeps_key k gs_allow A(after_storage_mark,x)(proj1 M) B _ z Run).
Qed.
End QczD.

Module QcR2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QaIM Qcl7 QaTM QaTK Qa1M QaSA QaTJ QT QkO QQ Qab Qai Qdv Qhk QSt Qan QJ QaY Qc9 Q7S Qaa QN Qa7 QG QbsX Qanf Qa4i Qad QG4 Qay Qae Qdo.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters SourceSemantics.
Import panProps.


Theorem storage_world_above input ctxt s0 k sys s h lower ws item x z v sp floor bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys after_storage_mark s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
witness_cache_after_workspaces start ws ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->witness_storage_cache s h ws item ->
lower<=clock(snd(evaluate(after_storage_mark,s))) ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n heap_limit ->
reached after_storage_mark s world_body x ->scratch_value sp(globals x) ->scratchStart<=floor ->w2n sp<=floor ->
evaluate(world_body,x)=(Some(panSem.Return v),z) ->unchanged_above x z floor.
Proof.
intros D start main M Base Sys Pre U P Work Heap0 Lim WC Time Bs Limit At Ptr High Low Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Pre)as H.
pose proof(reached_trans _ _ _ _ _ _ H At)as RootX.
pose proof(reached_trans _ _ _ _ _ _ Pre At)as Visit.
pose proof(reached_return_time _ _ _ _ At)as T0;rewrite Run in T0;cbn[snd]in T0.
assert(EndX:lower<=clock z)by lia.
refine(world_high x z floor sp v (path_mapped _ _ _ _ M RootX) Ptr Low _ _ Run).
- intros site y args L Here.
pose proof(lreach_reached _ _ _ _ L)as LocalSite.
pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ H At)LocalSite)as Root.
pose proof(reached_return_time _ _ _ _ LocalSite)as End;rewrite Run in End;cbn[snd]in End.
destruct(evaluate(site,y))as[o u]eqn:E;cbn[snd]in End.
pose proof(evaluate_clock _ _ _ _ E)as Tick.
assert(Check:rlp_site site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
refine(paired_source_arena rlp_site start y site lower(proj1 rlp_excluded)(proj2 rlp_excluded)
eq_refl eq_refl _ _ _ M Base U P Check Root ltac:(lia)).
+ vm_compute;reflexivity.
+ destruct tag;reflexivity.
+ intros tag tail;destruct tag;reflexivity.
- assert(Trie:storage_trie_frames x sp lower floor).
{ intros site y args b ls rt zz val L Here En K T Body.
pose proof(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ L))as Site.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ H Site))as My.
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ (proj1 My) En cache_decl)as ->.
pose proof(reached_child _ _ _ _ _ _ Site(Qhk.call_child _ _ _ _ _ _ _ Here En))as Call.
set(e:=set_locals ls(dec_clock y))in *.
pose proof(reached_trans _ _ _ _ _ _ H Call)as Path.
destruct(storage_cache_entries input ctxt s0 k sys s e h lower ws item D Sys Pre U P Work Heap0 Lim WC Time Call)as(hp & Heap & Ready).
assert(WS:sourceBase<=w2n ws)by(pose proof(proj1 Work)as Floor;refine(N.le_trans _ _ _ _ Floor);vm_compute;discriminate).
assert(A:guest_arenas e).
{ refine(paired_source_arena cache_entry_mark start e cache_body lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)
eq_refl eq_refl _ _ _ M Base U P _ Path _).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ T(evaluate_clock _ _ _ _ Body)). }
destruct A as(h0 & fp & sp0 & Pt & O).
assert(E:heap_ptr_at e h0)by exact(proj1 Pt).
unfold heap_ptr_at in E,Heap;rewrite Heap in E;injection E as <-.
change(FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp))in K.
rewrite(proj2(proj2 Pt))in K;injection K as ->.
intros a Big;exact(storage_trie_high e zz hp fp sp ws item val (path_mapped _ _ _ _ M Path)
Pt O WS Ready Body a (N.le_trans _ _ _ Low Big)). }
pose proof(world_read_writers input ctxt s0 k x floor D RootX High
(world_state_reads_from_trie input ctxt s0 k sys x z sp lower v bs floor
D M Base Sys Visit U P Bs Limit Ptr EndX Run High Low Trie))as Writers.
intros q y f inputs body local sh u rv L Call Leaf Entry Body.
destruct Leaf as[Root|[Read|[Hash| ->]]].
+ exact(Writers q y f inputs body local sh u rv L Call (or_introl Root) Entry Body).
+ exact(Writers q y f inputs body local sh u rv L Call (or_intror(or_introl Read)) Entry Body).
+ exact(Writers q y f inputs body local sh u rv L Call (or_intror(or_intror Hash)) Entry Body).
+ intros a A;exact(world_trie_frame input ctxt s0 k sys x u bs inputs body local sh rv D M Sys
Visit Bs Limit q y L Entry Body a (N.le_trans _ _ _ High A)).
Qed.
End QcR2.

Module Qb31.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qbl QcR2 Qa1M QaLZ QT Qsj QkO QQ Qab Qai QeM Qhk QSt QJ Qc9 Qag QeR QlY Q7S Qaa QN Qa7 QG Qad QG4 Qae Qdo.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters SourceSemantics.
Import panProps.


Import HostMemory.
Import ListNotations.
Definition suffix_read_allow f:=arithmetic_reader 8 f || bool_decide(f=strlit "ws_get_storage").
Lemma suffix_read_check:invariant_check neutral_statement suffix_read_allow after_storage_mark=true /\
invariant_check neutral_statement storage_quiet after_storage_mark=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem storage_suffix_above input ctxt s0 k sys s h lower ws item t ret sp floor bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys after_storage_mark s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
witness_cache_after_workspaces start ws ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->witness_storage_cache s h ws item ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n heap_limit ->
scratch_value sp(globals s) ->scratchStart<=floor ->w2n sp<=floor ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->unchanged_above s t floor.
Proof.
intros D start main M Base Sys Pre U Pair Work Heap Lim WC Bs Limit Ptr Low Bound Run Time.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Pre))as Ms.
set(P:=fun x:state 64 HostMemory.HostMemory=>unchanged_above s x floor).
assert(Same:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _ H a A;rewrite(f_equal fst Eq:memory y=memory x);exact(H a A). }
refine(checked_lexical_exit after_storage_mark s P Same suffix_read_allow _ Ms (proj1 suffix_read_check)
_ t (fun _ _=>eq_refl) Run Logic.I).
intros site f args Allowed Here x b ls rt r z L H En Body Flow a High.
pose proof(lreach_code _ _ _ _ (proj1 Ms)L)as C.
rewrite <-(H a High).
unfold suffix_read_allow in Allowed;apply orb_true_iff in Allowed as[Reader|Writer].
- now rewrite(proj1(reader_entry x z f args b ls rt r C Reader En Body)).
- apply bool_decide_spec in Writer;subst f.
destruct(quiet_call_finishes_as_return x z (strlit "ws_get_storage") args b ls rt r C ltac:(vm_compute;reflexivity) En Body Flow)as(v & ->).
assert(Fn:FLOOKUP guest_table(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(world_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
pose proof(storage_cursor_at s x after_storage_mark sp site Ms Ptr (proj2 suffix_read_check)L)as K.
exact(storage_world_above input ctxt s0 k sys s h lower ws item (set_locals ls(dec_clock x)) z v sp floor bs
D M Base Sys Pre U Pair Work Heap Lim WC ltac:(rewrite Run;exact Time) Bs Limit
(reached_child _ _ _ _ _ _ (lreach_reached _ _ _ _ L)(Qhk.call_child _ _ _ _ _ _ _ Here En)) K Low Bound Body a High).
Qed.
End Qb31.

Module QaL2.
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
Import QRH QkM Qa5H QaLe QaQL QczD Qb31 QT QU Qsj Qaq QQ Qtl QTk Qab Qai Qct QSt QJ QaY Qc9 Qac Qag Qaa QaH QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation original:=(function_body guestFn_get_storage_original).


Lemma startup_stack_frame_eq {F}(x z:state 64 F)ev rec:
state_frame z=state_frame x ->startup_stack x ev rec ->startup_stack z ev rec.
Proof. intros Eq;exact(startup_stack_data x z ev rec(f_equal (@memory_globals _)Eq)). Qed.

Theorem marked_storage_stack input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first
addr value v ws item kb ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->
reached main sys after_storage_mark before ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
witness_cache_after_workspaces start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n heap_limit ->
frame_record ev ->startup_stack mark ev rec ->mapped mark ->
runtime_message_tables mark bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix mark ws item kb bs pl rows n bo arr tx log builder msg fence first ->
account_block_key mark bs addr ->has_word mark(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,mark)=(Some(panSem.Return value),marked) ->
state_frame before=state_frame marked ->
evaluate(after_storage_mark,before)=(Some(panSem.Return v),done_) ->lower<=clock done_ ->
startup_stack done_ ev rec.
Proof.
intros D start main Map Base Sys Visit U P Work Bs Limit Fr Stack Mk Tk Cache Key K Write Next Read End.
pose proof(mark_startup_stack mark marked bs pl rows n bo arr tx log builder msg fence first ev rec value Mk Fr Stack Tk Write)as Live.
pose proof(startup_stack_frame_eq marked before ev rec Next Live)as Sb.
pose proof Sb as(_ & _ & _ & base & sp & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Ptr & _ & _ & _ & Bound).
pose proof(block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
Cache Key Mk K Write)as Ck.
pose proof(cache_frame_eq marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
pose proof(proj1 Cb)as(hp & Heap & _ & Lim & _ & WC).
refine(startup_stack_above before done_ ev rec (w2n ev) Fr (N.le_refl _) _ _ Sb).
- exact(storage_suffix_keys before done_ top v (path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Visit)) Ptr Read).
- exact(storage_suffix_above input ctxt s0 k sys before hp lower ws item done_ v top (w2n ev) bs
D Map Base Sys Visit U P Work Heap Lim WC Bs Limit Ptr (proj1 Fr) Bound Read End).
Qed.

Theorem original_storage_stack input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->
reached main sys original c ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
witness_cache_after_workspaces start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n heap_limit ->
frame_record ev ->startup_stack c ev rec ->
runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
account_block_key c bs addr ->has_word c(strlit "addr")addr ->
evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->startup_stack t ev rec.
Proof.
intros D start main Map Base Sys At U P Work Bs Limit Fr Live R Cache Key Addr Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
destruct(original_read_split original c c t addr v (reached_root _ _) (proj1 M) Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(startup_stack_frame_eq c t ev rec Frame Live).
- apply(startup_stack_frame_eq done_ t ev rec Exit).
pose proof(reached_return_time _ _ _ _ AtWitness)as Bound;rewrite Run,Read in Bound;cbn[snd]in Bound.
refine(marked_storage_stack input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first
addr value v ws item kb ev rec D Map Base Sys (reached_trans _ _ _ _ _ _ At AtWitness) U P Work Bs Limit Fr
(startup_stack_frame_eq c mark ev rec Entry Live)(path_mapped _ _ _ _ M AtMark) _
(cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(account_block_key_frame_k c mark bs addr Entry Key) K Write Next Read ltac:(lia)).
exact(rt_same c mark _ _ _ _ _ _ _ _ _ _ _ _ R (f_equal (@memory 64 _) Entry)(f_equal (@globals 64 _) Entry)
(f_equal (@memaddrs 64 _) Entry)(f_equal (@be 64 _) Entry)).
Qed.
End QaL2.

Module QaMF.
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
Import QY QT QU Qcl2 QaD QlW QQ QJ Qac QfB QN QaU QayY QaOc.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Definition four_word_value {F}(s:state 64 F):=
forall v,FLOOKUP(locals s)(strlit "value")=Some v ->length(flatten v)=4%nat.

Lemma storage_value_entry {F}(x:state 64 F) args ls rt:
code x=guest_table ->
QJ.entry_call x(strlit "set_storage")args (function_body guestFn_set_storage) ls rt ->
four_word_value (set_locals ls(dec_clock x)).
Proof.
intros C (vs & A & Look & _) value Read.
assert(Fn:FLOOKUP guest_table(strlit "set_storage")=Some([(strlit "addr",One);(strlit "key",One);(strlit "value",Comb[One;One;One;One])],(function_body guestFn_set_storage,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool eqn:G in Look;[injection Look as <- <-|discriminate Look].
apply andb_true_iff in G as(_ & Shapes);apply bool_decide_spec in Shapes.
apply comb4_len.
cbn[set_locals dec_clock locals]in Read.
rewrite FLOOKUP_FUPDATE_LIST,FLOOKUP_EMPTY in Read.
destruct(ALOOKUP _ _)as[w|]eqn:R;[injection Read as ->|discriminate Read].
apply ALOOKUP_In in R;apply List.in_rev in R.
pose proof(QlW.zip_shapes _ vs (strlit "value") value Shapes R)as I.
destruct I as[E|[E|[E|[]]]];try discriminate E;now injection E as <-.
Qed.

Lemma storage_write_value_origin {F}(s t:state 64 F)addr key ret:
mapped s ->has_word s(strlit "addr")addr ->has_word s(strlit "key")key ->
evaluate(function_body guestFn_set_storage,s)=(Some(panSem.Return ret),t) ->
exists account after v en fin,
reached(function_body guestFn_set_storage)s(function_body guestFn_get_account_optional)account /\
has_word account(strlit "addr")addr /\evaluate(function_body guestFn_get_account_optional,account)=(Some(panSem.Return v),after) /\
state_frame account=state_frame s /\state_frame en=state_frame after /\state_frame t=state_frame fin /\
(four_word_value s ->four_word_value en) /\
has_word en(strlit "addr")addr /\has_word en(strlit "key")key /\
(forall ts tab,FLOOKUP(globals after)(strlit "ts")=Some(ValWord ts) ->leaf_table_slot after ts 32 tab ->has_word en(strlit "outer")tab) /\
evaluate(initial_inner_lookup,en)=(Some(panSem.Return ret),fin).
Proof.
intros M A K Run.
change(function_body guestFn_set_storage)with(DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")]checked_storage_lookup)in Run.
destruct(binding_returns_to_frame _ s s t _ _ _ _ _ ret(reached_root _ s)Run)
as(vs & b & ls & rt & val & after & last & Args & Look & At & Get & _ & Rest & Exit).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(account:=x)in * end.
lazymatch type of Rest with evaluate(_,?x)=_=>set(c:=x)in * end.
unfold checked_storage_lookup in Rest;rewrite evaluate_eqn in Rest;cbn[evaluate_body]in Rest;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Rest;cbn[evaluate_body]in Rest.
destruct(eval c storage_account_check)as[[[w]|fs|tag fs]|]eqn:G;try discriminate Rest.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in Rest.
2:{ rewrite(evaluate_eqn(Raise _ _))in Rest;cbn[evaluate_body eval]in Rest;destruct(FLOOKUP _ _)in Rest;try destruct(_ && _)%bool in Rest;discriminate Rest. }
rewrite(evaluate_eqn panLang.Skip)in Rest;cbn[evaluate_body]in Rest.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(out & fin & Loaded & Tail & ->).
set(en:=set_var(strlit "outer")out c)in *.
exists account,after,val,en,fin;refine(conj At(conj eq_refl(conj Get(conj eq_refl(conj eq_refl(conj Exit(conj _(conj _(conj _(conj _ Tail)))))))))).
- intros Shape value Read;apply Shape;unfold en,c in Read;cbn[set_var set_locals locals]in Read;now rewrite !FLOOKUP_UPDATE in Read.
- unfold en,c,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact A.
- unfold en,c,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- intros ts tab Ts (Slot & Stored);cbn[storage_outer_load eval extra.OPT_MMAP]in Loaded.
change(FLOOKUP(globals c)(strlit "ts")=Some(ValWord ts))in Ts;rewrite Ts in Loaded.
change(mem_load One(ts+(n2w 32+n2w 0))%w(memaddrs c)(memory c)(structs c)=Some out)in Loaded.
rewrite(proj1 WORD_ADD_0)in Loaded;cbn[mem_load mem_load_f]in Loaded;destruct(classical_dec _)in Loaded;[|discriminate Loaded].
unfold gas_cell in Stored;change(memory c(ts+n2w 32)%w=Word tab)in Stored;rewrite Stored in Loaded;injection Loaded as <-.
unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QaMF.

Module QcR3.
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
Import QaA QaMF QT QU QakY QaI QQ QajH Qat QJ Qac Qaa QN QcD Qar Qa6U QA8 Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Permutation.
Import lemmas.
Lemma bounded_value_prefix {F}(s t:state 64 F)hp ret:
four_word_value s ->mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->
exists en fin,reached value_publication_tail s value_publication en /\mapped en /\locals en=locals s |+(strlit "v",ValWord hp) /\globals en=globals s |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
w2n hp+32<=w2n(heap_next hp(n2w 32))<=w2n heap_limit /\memaddrs en=memaddrs s /\be en=be s /\
(forall x,w2n x<w2n hp \/ w2n hp+32<=w2n x ->memory en x=memory s x) /\evaluate(value_publication,en)=(None,fin) /\state_frame t=state_frame fin.
Proof.
intros Width M H Fit Run;unfold value_publication_tail in Run.
destruct(returning_binding_state _ _ _ _ _ _ _ _ _ _ (reached_root _ s)Run)as(vs & body & ls & rt & val & z & last & [= <-] & Look & _ & Call & Continuation & Body & ->).
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?a)=_=>set(entry:=a)in Call end.
destruct(heap_alloc_return entry z (n2w 32) val(proj1 M)eq_refl Call)as(p & P & Room & Limit & -> & Mem & G).
change(heap_ptr_at s p)in P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
lazymatch type of Body with evaluate(_,?a)=_=>set(b:=a)in Body end.
destruct(returning_sequence value_store _ _ _ _ eq_refl Body)as(en & Store & Rest).
destruct(returning_sequence value_publication _ _ _ _ eq_refl Rest)as(fin & Write & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Call M)).
assert(V:has_word b(strlit "v")hp)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(store_keeps_bindings _ _ _ _ Store)as(L & Gl).
destruct(evaluate_invariants _ _ _ _ Store)as(D & _ & Byte & _);destruct(evaluate_invariants _ _ _ _ Call)as(D' & _ & Byte' & _).
exists en,fin;split;[eapply reached_child;[eapply reached_child;[exact Continuation|apply seq_right_run;exact Store]|apply seq_left_run]|].
split;[exact(mapped_preserved _ _ _ _ Store Mb)|split;[exact L|split;[exact(eq_trans Gl G)|]]].
split;[exact(conj(Room Fit)Limit)|split;[exact(eq_trans D D')|split;[exact(eq_trans Byte Byte')|]]].
split;[|auto].
intros x [Low|High].
- rewrite(store_above b en (Var Local(strlit "v")) (Var Local(strlit "value")) hp (w2n hp)Mb V (N.le_refl _) Store x Low).
change(memory z x=memory s x);rewrite Mem;reflexivity.
- destruct(QakY.store_value _ _ _ _ Store)as(value & Read).
pose proof(proj2(QakY.store_region b en (Var Local(strlit "v")) (Var Local(strlit "value")) hp value Mb V Read Store))as Preserve.
change(FLOOKUP(locals b)(strlit "value")=Some value)in Read.
unfold b in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read.
pose proof(Width value Read)as Size.
assert(Sz:Galette.HOL.src.list.src.list.LENGTH(flatten value)=4)by(rewrite Galette.HOL.src.list.src.list.LENGTH_length,Size;reflexivity).
rewrite Preserve by(rewrite Sz;exact High);change(memory z x=memory s x);rewrite Mem;reflexivity.
Qed.
Theorem bounded_value_jset_frame {F}(s t:state 64 F)hp row key ret:
four_word_value s ->mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "inner")(table_address row) ->has_word s(strlit "key")key ->
evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->
exists en fin rv,reached value_publication_tail s(function_body guestFn_jset)en /\evaluate(function_body guestFn_jset,en)=(Some(panSem.Return rv),fin) /\
state_frame t=state_frame fin /\mapped en /\has_word en(strlit "t")(table_address row) /\has_word en(strlit "key")key /\has_word en(strlit "value")hp /\
globals en=globals s |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\w2n hp+32<=w2n(heap_next hp(n2w 32))<=w2n heap_limit /\
memaddrs en=memaddrs s /\be en=be s /\forall x,w2n x<w2n hp \/ w2n hp+32<=w2n x ->memory en x=memory s x.
Proof.
intros Width M H Fit T K Run;destruct(bounded_value_prefix s t hp ret Width M H Fit Run)as(u & last & Site & Mu & Loc & G & Span & Dom & Byte & Old & Write & End).
destruct(reached_named_jset_run u last row hp key(strlit "inner")(strlit "key")(strlit "v") Mu
ltac:(unfold has_word;rewrite Loc,FLOOKUP_UPDATE;exact T)ltac:(unfold has_word;rewrite Loc,FLOOKUP_UPDATE;exact K)
ltac:(unfold has_word;rewrite Loc,FLOOKUP_UPDATE;reflexivity)Write)as(en & fin & rv & Deep & Entry & Exit & Te & Ke & Ve & Body).
exists en,fin,rv;refine(conj(Qaa.reached_trans _ _ _ _ _ _ Site Deep)(conj Body(conj(eq_trans End Exit)(conj _(conj Te(conj Ke(conj Ve(conj _(conj Span(conj _ (conj _ _))))))))))).
- change(mapped(state_frame en));rewrite Entry;exact Mu.
- exact(eq_trans(f_equal (@globals 64 F)Entry)G).
- exact(eq_trans(f_equal (@memaddrs 64 F)Entry)Dom).
- exact(eq_trans(f_equal (@be 64 F)Entry)Byte).
- intros x B;change(memory(state_frame en)x=memory s x);rewrite Entry;exact(Old x B).
Qed.
End QcR3.

Module QcmI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL2 QaLe QcR3 QaMF QT QU Qaq QaE QwW QQ Qab Qct QJ Quz Qhw QIk QAU QauP QN Qam Qar QtD QA8 Qad Qd4 Qb2 QbDk Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import ListNotations.

Theorem journal_stack {F}(s t:state 64 F)hp log inner key value ret ev rec:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->truncate_row s hp inner ->
w2n log+journal_bytes<=w2n(table_address inner) ->w2n log+journal_bytes<=w2n hp ->
frame_record ev ->startup_stack s ev rec ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")(table_address inner) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->startup_stack t ev rec.
Proof.
intros M H Lim Row Far Room Fr0 Live J Cap T K V Run.
pose proof(w2n_lt hp)as Dim.
destruct(typed_jset_writer_frame _ s s t hp log inner key value ret Row M H Lim ltac:(lia) J Cap T K V (reached_root _ _) Run)
as(en & fin & rv & count & At & Ev & Fr & _ & Te & Ke & Ve & Al & Span & _ & Ge & De & Be & Jf).
set(top:=heap_next hp(n2w(table_bytes inner)))in *.
assert(Hen:heap_ptr_at en top).
{ unfold heap_ptr_at;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(R:truncate_row en top inner).
{ apply(truncate_row_raise_bound en hp top inner);[|exact(proj1 Span)].
apply(truncate_row_segments s en hp inner Row De Be).
intros b len a Seg C.
pose proof(row_segments_below s hp inner b len Row Seg).
pose proof(journal_before_linked_row s hp log inner Row Far log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold contained_word,segment_apart in *;lia. }
apply(startup_stack_frame_eq fin t ev rec Fr).
refine(startup_stack_above s fin ev rec scratchStart Fr0 (proj1 Fr0) _ _ Live).
- intros name I;rewrite(htab_set_frame_keys en fin _ (proj1(path_mapped _ _ _ _ M At)) Ev name I).
rewrite Ge;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros a High;change scratchStart with (w2n heap_limit)in High.
rewrite(reusable_set_high en fin top inner key value rv (proj1 R) Hen (proj2 Span)
(path_mapped _ _ _ _ M At) Te Ke Ve Ev a High).
apply Jf;lia.
Qed.

Theorem value_stack {F}(s t:state 64 F)hp log target key ret ev rec:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->truncate_row s hp target ->
w2n log+journal_bytes<=w2n(table_address target) ->w2n log+journal_bytes<=w2n hp ->
frame_record ev ->startup_stack s ev rec ->four_word_value s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "inner")(table_address target) ->has_word s(strlit "key")key ->
evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->startup_stack t ev rec.
Proof.
intros M H Fit Tr Far Room Fr Live Width J Cap T K Run.
destruct(bounded_value_jset_frame s t hp target key ret Width M H Fit T K Run)as(en & fin & rv & Site & Ev & Exit & Me & Tab & Key & Val & Gl & Span & Dom & Byte & Old).
set(h:=heap_next hp(n2w 32))in *.
assert(He:heap_ptr_at en h)by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,FLOOKUP_UPDATE;exact J).
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite Gl,FLOOKUP_UPDATE;exact Cap).
assert(Re:truncate_row en h target).
{ apply(raise_row_bound en hp h target);[apply(truncate_row_segments s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;left;pose proof(row_segment_bounds s hp target b len Tr Seg);unfold contained_word in W;lia. }
apply(startup_stack_frame_eq fin t ev rec Exit).
refine(journal_stack en fin h log target key hp rv ev rec Me He (proj2 Span) Re Far ltac:(lia) Fr _ Je C Tab Key Val Ev).
refine(startup_stack_above s en ev rec scratchStart Fr (proj1 Fr) _ _ Live).
- intros name I;rewrite Gl;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
- intros a High;apply Old;right;change scratchStart with (w2n heap_limit)in High;lia.
Qed.
End QcmI.

Module QdkZ.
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
Import QaLe QT Qah Qaq QKU Qbo QGu QiM QlU QQ QCz Qat Qct QJ Qac Qbx QN Qad QbK Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.


Local Lemma ctor_keys:forallb(fun key=>forallb(entry_ok key field_constructors)(functions guestAst) &&
keeps_key key field_constructors(function_body guestFn_htab_new))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem constructor_stack {F}(s t:state 64 F)name hp ev rec:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->frame_record ev ->startup_stack s ev rec ->
evaluate(named_inner_constructor name,s)=(None,t) ->startup_stack t ev rec.
Proof.
intros M H Fit Fr Live Run.
destruct(returning_local_call s t (Some name) _ _ Run)as(body & ls & rt & rv & mid & (vs & Args & Lookup & Tick) & Body & Frame & Loc).
pose proof(table_input_shapes (dec_clock s) vs ls rt body (proj1 M) Lookup)as Lex.
pose proof(table_decl)as D.
unfold lookup_code in Lookup;rewrite(proj1 M),D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
refine(startup_stack_above s t ev rec scratchStart Fr (proj1 Fr) _ _ Live).
- intros k I;change(FLOOKUP(globals(state_frame t))k=FLOOKUP(globals s)k);rewrite Frame.
pose proof(proj1(forallb_forall _ _)ctor_keys k I)as Check;apply andb_true_iff in Check as[Closed Checked].
exact(run_keeps_key _ _ Closed (_,en)(proj1 M) Checked _ _ Body).
- intros a High;change(memory(state_frame t)a=memory s a);rewrite Frame.
change(function_body guestFn_htab_new)with(DecCall(strlit "t")One(strlit "alloc")[panLang.Const(n2w 88)]table_fields)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as(av & pc & ll & sh & val & u & last & A & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;injection A as <-.
assert(C:code en=guest_table)by exact(proj1 M).
unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 88) val C eq_refl Call)as(p & Ptr & Room & Lim & -> & Mem & G)end.
change(heap_ptr_at s p)in Ptr;unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
specialize(Room Fit);change(w2n hp+88<=w2n(heap_next hp(n2w 88)))in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(bound:=st) in * end.
pose proof(proj1(mapped_preserved _ _ _ _ Call M))as Cu.
assert(W:table_writes_separate table_fields bound a).
{ apply(table_field_writes bound hp a);[exact Cu|reflexivity| |change scratchStart with (w2n heap_limit)in High;lia].
intros key shape Known;assert(Ne:key<>strlit "t")by(intro Eq;subst key;discriminate Known).
unfold slot_shape;unfold bound;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE.
repeat match goal with |-context[if ?d then _ else _]=>destruct d end;try congruence;exact(Lex key shape Known). }
change(memory last a=memory s a).
rewrite(run_memory_cell table_fields bound a Cu W (table_fields,bound)(reached_root _ _)ltac:(vm_compute;reflexivity) _ _ Tail).
change(memory u a=memory s a);rewrite Mem;reflexivity.
Qed.
End QdkZ.

Module QczE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Parameters.
Import QdkZ QcmI QaL2 QU Qaq QaE Qrt QQ QCz QyX Qct Qac QIk QAU QN Qam Qar QwR Qad Qd4 Qb2.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.
Lemma storage_miss_stack {F}(s t:state 64 F)tx hp log kb target registry addr ev rec:
mapped s ->transaction_storage_directory s tx hp log kb target registry ->w2n log+journal_bytes<=w2n hp ->
frame_record ev ->startup_stack s ev rec ->has_word s(strlit "outer")(table_address target) ->
has_word s(strlit "addr")addr ->evaluate(storage_write_miss,s)=(None,t) ->startup_stack t ev rec.
Proof.
intros M (_ & _ & Base & Al & H & Fit & J & Cap & (Tr & Far & _) & _) Bound Fr Live T K Run.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s mid(strlit "inner")hp (fun _ _=>False) [] M H Base Fit Al ltac:(split;intros;contradiction) ltac:(intros b size Falsity;contradiction) Alloc)
as(Loc & G & Keep0 & h & src & Ptr & A & Span & Name & Addr & Width & _ & Ready & Others & Peers).
destruct(named_jset_run mid t target hp addr(strlit "outer")(strlit "addr")(strlit "inner")
(mapped_preserved _ _ _ _ Alloc M)ltac:(unfold has_word;rewrite Loc by discriminate;exact T)
ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Name Run)
as(en & fin & rv & Entry & Exit & Tab & Key & Val & Ev).
assert(Old:forall a,w2n a+8<=w2n hp ->memory en a=memory s a).
{ intros a L;change(memory(state_frame en)a=memory s a);rewrite Entry;exact(Keep0 a L). }
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact(mapped_preserved _ _ _ _ Alloc M)).
assert(He:heap_ptr_at en h)by(change(heap_ptr_at(state_frame en)h);rewrite Entry;exact Ptr).
assert(Gl:globals en=globals mid)by exact(f_equal (@globals 64 F)Entry).
destruct(evaluate_invariants _ _ _ _ Alloc)as(D & _ & B & _).
assert(Dom:memaddrs en=memaddrs s)by exact(eq_trans(f_equal (@memaddrs 64 F)Entry)D).
assert(Byte:be en=be s)by exact(eq_trans(f_equal (@be 64 F)Entry)B).
assert(Re:truncate_row en h target).
{ apply(raise_row_bound en hp h target);[apply(truncate_row_segments s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(row_segment_bounds s hp target b len Tr Seg);unfold contained_word in W;lia. }
apply(startup_stack_frame_eq fin t ev rec Exit).
refine(journal_stack en fin h log target addr hp rv ev rec Me He (proj2 Span) Re Far ltac:(lia) Fr _ _ _ Tab Key Val Ev).
- apply(startup_stack_frame_eq mid en ev rec Entry). exact(constructor_stack s mid (strlit "inner") hp ev rec M H Fit Fr Live Alloc).
- rewrite Gl,G by(cbn;tauto);exact J.
- rewrite Gl,G by(cbn;tauto);exact Cap.
Qed.
End QczE.

Module Qcb0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import QT QU QGQ QDu QaE QbHt QQ Qau8 Qbh QaH QN Qam Qar Qad Qb2 Qae.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.
Local Abbreviation js:=(function_body guestFn_jset).

Theorem jset_group {F}(s t:state 64 F)hp log target key val ret owns peers:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
truncate_row s hp target ->storage_query_at s hp target key ->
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
destruct(journal_linked_table_frame s t hp log target key val ret Tr H Fit ltac:(pose proof(w2n_lt hp);lia) J Cap Away Q M T K V Run)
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
End Qcb0.

Module QbMB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Parameters.
Import Qcb0 QY QT QU QaGt Qcg QDh QZ Quj QaE QaD QQ QCz QyX Qac Qau8 QIk QAU Qbh QaH QN Qam Qar QFC QwR Qad Qd4 Qb2 Qae.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.
Local Abbreviation js:=(function_body guestFn_jset).


Theorem outer_group {F}(s t:state 64 F)hp log target key owns peers:
mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
truncate_row s hp target ->storage_query_at s hp target key ->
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
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s mid(strlit "inner")hp owns _ M H Base Fit Al Group
(fun b len O=>proj2(proj2(Bounds _ _ O)))Alloc)
as(Loc & G & Keep0 & h & src & Ptr & A & Span & Name & Addr & Width & _ & Ready & Others & Peers).
destruct(named_jset_run mid t target hp key(strlit "outer")(strlit "addr")(strlit "inner")
(mapped_preserved _ _ _ _ Alloc M)ltac:(unfold has_word;rewrite Loc by discriminate;exact T)
ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Name Run)
as(en & fin & rv & Entry & Exit & Tab & Key & Val & Ev).
assert(Old:forall a,w2n a+8<=w2n hp ->memory en a=memory s a).
{ intros a L;change(memory(state_frame en)a=memory s a);rewrite Entry;exact(Keep0 a L). }
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact(mapped_preserved _ _ _ _ Alloc M)).
assert(He:heap_ptr_at en h)by(change(heap_ptr_at(state_frame en)h);rewrite Entry;exact Ptr).
assert(Gl:globals en=globals mid)by exact(f_equal (@globals 64 F)Entry).
destruct(evaluate_invariants _ _ _ _ Alloc)as(D & _ & B & _).
assert(Dom:memaddrs en=memaddrs s)by exact(eq_trans(f_equal (@memaddrs 64 F)Entry)D).
assert(Byte:be en=be s)by exact(eq_trans(f_equal (@be 64 F)Entry)B).
assert(Ge:reusable_instance_group en h owns(target::src::peers)).
{ eapply(runtime_group_data_frame mid en h h owns _ (group_same mid h owns(src::target::peers) (target::src::peers) ltac:(intros;cbn;tauto) Peers) (N.le_refl _)(f_equal (@memaddrs 64 F)Entry)(f_equal (@be 64 F)Entry)).
- intros r b len a I Seg W;exact(f_equal (fun z:state 64 F=>memory z a)Entry). }
assert(Re:truncate_row en h target).
{ apply(raise_row_bound en hp h target);[apply(truncate_row_segments s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(row_segment_bounds s hp target b len Tr Seg);unfold contained_word in W;lia. }
assert(Qe:storage_query_at en h target key).
{ destruct Q as[Z|(Allocated & Pre & Apart)].
- left;unfold root_known_empty,gas_cell;rewrite Old;[exact Z|].
pose proof(row_segment_bounds s hp target _ _ Tr(or_introl(conj eq_refl eq_refl)));rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;split;[intros b Ib;destruct(Allocated b Ib);split;[lia|assumption]|split;[lia|exact Apart]]. }
assert(Ne':forall q,List.In q(src::peers) ->table_address target<>table_address q).
{ intros q [<-|I];[rewrite Addr;exact(Others target(or_introl eq_refl))|exact(Ne q I)]. }
destruct(jset_group en fin h log target key hp rv owns (src::peers) Me He(proj2 Span)
ltac:(rewrite Gl,G by(cbn;tauto);exact J)ltac:(rewrite Gl,G by(cbn;tauto);exact Cap) Re Qe Tab Key Val Ge Ne'
ltac:(intros b len O;specialize(Bounds _ _ O);lia) Log Ev)
as(top & row & P & At & Grow & Id & Size & Done & Gf & Keep & Rest).
assert(Same:forall b len a,instance_segments src b len ->contained_word b len a ->memory t a=memory mid a).
{ intros b len a S W;change(memory(state_frame t)a=memory(state_frame mid)a);rewrite Exit,<-Entry;exact(Rest src b len a(or_introl eq_refl)S W). }
assert(Z:leaf_table_slot mid(table_address src)24(n2w 0))by(rewrite Addr;exact(named_inner_constructor_count s mid(strlit "inner")hp M H Base Fit Al Alloc)).
destruct(empty_storage_registry mid h src Ready Z)as(Src & Empty & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dt & _ & Bt & _).
exists top,row,src;split;[change(heap_ptr_at(state_frame t)top);rewrite Exit;exact P|].
split;[exact At|split;[lia|split;[exact Id|split;[exact Size|split;[exact Addr|split;[exact Width|]]]]]].
split;[exact(raise_row_bound t h top src(truncate_row_segments mid t h src Src Dt Bt Same)(proj1 Grow))|].
split.
- unfold root_known_empty,gas_cell;rewrite(Same(table_address src)88);[exact Empty|left;auto|].
unfold contained_word;rewrite Addr,frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
- split;[unfold has_word;rewrite(kl _ _ (strlit "inner") _ Run eq_refl),Addr;exact Name|].
split;[intros k Diff;rewrite(kl _ _ k _ Run eq_refl);exact(Loc k Diff)|].
split.
+ eapply(runtime_group_data_frame fin t top top owns _ (group_same fin top owns(row::src::peers) (src::row::peers) ltac:(intros;cbn;tauto) Gf) (N.le_refl _)(f_equal (@memaddrs 64 F)Exit)(f_equal (@be 64 F)Exit)).
* intros r b len a I Seg W;exact(f_equal (fun z:state 64 F=>memory z a)Exit).
+ split.
* intros q [<-|I];rewrite Addr;[rewrite Id;exact(not_eq_sym(Others target(or_introl eq_refl)))|exact(not_eq_sym(Others q(or_intror I)))].
* split.
-- intros b len a O Gap W;change(memory(state_frame t)a=memory s a);rewrite Exit.
exact(eq_trans(Keep _ _ _ O Gap W)(Old a ltac:(specialize(Bounds _ _ O);unfold contained_word in W;lia))).
-- intros q b len a I Seg W;change(memory(state_frame t)a=memory s a);rewrite Exit.
destruct(proj1(proj1 Group q(or_intror I)))as(Bq & Wq & Wide & Rep).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Bq Wide b len Seg).
exact(eq_trans(Rest q b len a(or_intror I)Seg W)(Old a ltac:(unfold contained_word in W;lia))).
Qed.
End QbMB.

Module Qcb1.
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
Import Qaw QY Qv6 QB2 QDu QZ QaE Qdh Qg0 QbL QNE QaH QN Qam Qar QaJ Qad.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.



Theorem extended_after_write {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top next updated:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
let items:=(old++fresh)++warm in
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->heap_ptr_at t top ->
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a) ->
reusable_instance_group t top owns(next++updated) ->
(forall m,List.In m items ->exists q,List.In q updated /\table_address q=table_address m) ->
(forall r m,List.In r next ->List.In m items ->table_address r<>table_address m) ->
inner_extended t bs pl rows n bo arr tx log builder msg fence first next.
Proof.
intros owns items Lay Before After Pt Keep Group Cover Ne h os fs ws Post.
pose proof Lay as(_ & _ & _ & _ & Tx & Fm & Mf & Fh & _ & _ & Bl & Tl & Wl & _).
pose proof Post as(Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr & _).
unfold heap_ptr_at in Pt,Ph;rewrite Pt in Ph;injection Ph as <-.
assert(Cells:forall o spec,List.In spec(owner_rows o) ->
gas_cell t(owner_record o bs tx msg)(record_offset spec)=gas_cell s(owner_record o bs tx msg)(record_offset spec)).
{ intros o spec I;pose proof(owner_offset_fits o spec I)as B.
pose proof(w2n_lt hp);unfold gas_cell;destruct o;cbn[owner_record]in *.
- apply(Keep bs 80);[left;left;left;split;reflexivity|left;exact Before|].
unfold contained_word;rewrite frame_slot_offset by lia;lia.
- apply(Keep tx 72);[left;right;split;reflexivity|right;exact After|].
unfold contained_word;rewrite frame_slot_offset by lia;lia.
- apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|right;lia|].
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
assert(From:forall q,List.In q((os++fs)++ws) ->exists m,List.In m items /\table_address q=table_address m).
{ intros q I;apply List.in_app_or in I as[I|I].
- apply List.in_app_or in I as[I|I].
+ destruct(bound_row_address_origin s t bs _ _ _ Bl Bo (Cells block_fields) q I)as(m & Im & E).
exists m;split;[apply List.in_or_app;left;apply List.in_or_app;left;exact Im|exact E].
+ destruct(bound_row_address_origin s t tx _ _ _ Tl To (Cells transaction_fields) q I)as(m & Im & E).
exists m;split;[apply List.in_or_app;left;apply List.in_or_app;right;exact Im|exact E].
- destruct(bound_row_address_origin s t msg _ _ _ Wl Wo (Cells warm_fields) q I)as(m & Im & E).
exists m;split;[apply List.in_or_app;right;exact Im|exact E]. }
split.
- apply(group_sub t top owns(next++updated));[|exact Group].
intros q I;apply List.in_app_or in I as[I|I];[apply List.in_or_app;left;exact I|].
destruct(From q I)as(m & Im & E);destruct(Cover m Im)as(r & Ir & Eq).
assert(Ir':List.In r(next++updated))by(apply List.in_or_app;right;exact Ir).
rewrite(reusable_address_unique t top top q r(proj1(proj1 Gr q I))(proj1(proj1 Group r Ir'))(eq_trans E(eq_sym Eq)));exact Ir'.
- intros r q Ir Iq;destruct(From q Iq)as(m & Im & E);rewrite E;exact(Ne r m Ir Im).
Qed.
End Qcb1.

Module QcmJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Qcb0 QY QT QU Qcg QZ QaE QQ Qac Qau8 QIk QAU Qbh QaH QN Qam Qar Qcbf QA8 Qad Qd4 Qb2 Qae.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.
Local Abbreviation js:=(function_body guestFn_jset).

Theorem value_group {F}(s t:state 64 F)hp log target key ret owns peers:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
truncate_row s hp target ->storage_query_at s hp target key ->
has_word s(strlit "inner")(table_address target) ->has_word s(strlit "key")key ->
reusable_instance_group s hp owns(target::peers) ->
(forall q,List.In q peers ->table_address target<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log journal_bytes ->evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
table_address row=table_address target /\table_bytes row=table_bytes target /\
truncate_row t top row /\reusable_instance_group t top owns(row::peers) /\
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->instance_segments q b len ->contained_word b len a ->
memory t a=memory s a).
Proof.
intros M H Fit J Cap Tr Q T K Group Ne Bounds Log Run.
destruct(value_write_jset_frame s t hp target key ret M H Fit T K Run)as(en & fin & rv & Site & Ev & Exit & Me & Tab & Key & Val & Gl & Span & Dom & Byte & Old).
set(h:=heap_next hp(n2w 32))in *.
assert(He:heap_ptr_at en h)by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,FLOOKUP_UPDATE;exact J).
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite Gl,FLOOKUP_UPDATE;exact Cap).
assert(Below:forall r b len,List.In r(target::peers) ->instance_segments r b len ->w2n b+len<=w2n hp).
{ intros r b len I Seg;destruct(proj1(proj1 Group r I))as(B & W & Wide & Rep).
exact(proj2(proj2(reusable_table_contents_segments s hp _ _ _ _ Rep B Wide b len Seg))). }
assert(Ge:reusable_instance_group en h owns(target::peers)).
{ apply(runtime_group_data_frame s en hp h owns _ Group ltac:(lia) Dom Byte).
intros r b len a I Seg W;apply Old;specialize(Below _ _ _ I Seg);unfold contained_word in W;lia. }
assert(Re:truncate_row en h target).
{ apply(raise_row_bound en hp h target);[apply(truncate_row_segments s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(row_segment_bounds s hp target b len Tr Seg);unfold contained_word in W;lia. }
assert(Qe:storage_query_at en h target key).
{ destruct Q as[Z|(Alloc & Pre & Apart)].
- left;unfold root_known_empty,gas_cell;rewrite Old;[exact Z|].
pose proof(row_segment_bounds s hp target _ _ Tr(or_introl(conj eq_refl eq_refl)));rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;split;[intros b Ib;destruct(Alloc b Ib);split;[lia|assumption]|split;[lia|exact Apart]]. }
destruct(jset_group en fin h log target key hp rv owns peers Me He(proj2 Span)Je C Re Qe Tab Key Val Ge Ne
ltac:(intros b len O;specialize(Bounds _ _ O);lia) Log Ev)
as(top & row & P & A & Grow & Id & Width & Done & Gf & Keep & Rest).
exists top,row;split;[change(heap_ptr_at(state_frame t)top);rewrite Exit;exact P|].
split;[exact A|split;[lia|split;[exact Id|split;[exact Width|split;[exact(truncate_row_frame fin t top row Exit Done)|]]]]].
split.
- apply(runtime_group_data_frame fin t top top owns _ Gf(N.le_refl _)(f_equal (@memaddrs 64 F)Exit)(f_equal (@be 64 F)Exit)).
intros r b len a I Seg W;exact(f_equal (fun z:state 64 F=>memory z a)Exit).
- split.
+ intros b len a O Gap W;change(memory(state_frame t)a=memory s a);rewrite Exit.
exact(eq_trans(Keep _ _ _ O Gap W)(Old a ltac:(specialize(Bounds _ _ O);unfold contained_word in W;lia))).
+ intros q b len a I Seg W;change(memory(state_frame t)a=memory s a);rewrite Exit.
exact(eq_trans(Rest _ _ _ _ I Seg W)(Old a ltac:(specialize(Below _ _ _ (or_intror I) Seg);unfold contained_word in W;lia))).
Qed.
End QcmJ.

Module QbgE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import QcmJ QxA QbQ QaA QT QU QaE QQ QN Qam Qar Qad Qb2 Qae QaH Qbh Qau8.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.
Local Abbreviation js:=(function_body guestFn_jset).

Theorem hit_group {F}(s t:state 64 F)hp log target key ret owns peers:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
truncate_row s hp target ->storage_query_at s hp target key ->
FLOOKUP(locals s)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord(table_address target)]) ->has_word s(strlit "key")key ->
reusable_instance_group s hp owns(target::peers) ->
(forall q,List.In q peers ->table_address target<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log journal_bytes ->evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
table_address row=table_address target /\table_bytes row=table_bytes target /\
truncate_row t top row /\reusable_instance_group t top owns(row::peers) /\
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->instance_segments q b len ->contained_word b len a ->
memory t a=memory s a).
Proof.
intros M H Fit J Cap Tr Q Pair K Group Ne Bounds Log Run.
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[storage_selection_guard evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(assignment_state _ _ _ _ Sel)as(value & E & ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(table_address target))=Some value)in E;injection E as <-.
set(u:=set_var(strlit "inner")(ValWord(table_address target))s)in *.
assert(T:has_word u(strlit "inner")(table_address target))by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:has_word u(strlit "key")key)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Gu:reusable_instance_group u hp owns(target::peers)).
{ exact(runtime_group_data_frame s u hp hp owns _ Group(N.le_refl _)eq_refl eq_refl(fun _ _ _ _ _ _ _=>eq_refl)). }
exact(value_group u t hp log target key ret owns peers M H Fit J Cap (truncate_row_frame s u hp target eq_refl Tr)
(storage_query_at_frame s u hp target key eq_refl Q) T Ku Gu Ne Bounds Log Tail).
Qed.
End QbgE.

Module Qpm.
Import Base.
Import words.
Import panSem.
Import QaH QaD Qad Qeh Qjm Qar Qam Qh1 QY Qhw Qrt Qac QN QT QJ.
Open Scope N_scope.

Definition storage_iterator_rows {F}(s:state 64 F) hp sources (X:word 64->N->Prop) :=
forall row,List.In row sources ->table_bytes row=32 ->
reusable_instance_ready s hp row /\ forall b len,instance_segments row b len ->X b len.

Lemma storage_iterator_rows_seed {F}(s:state 64 F)tx hp log kbuf outer sources (X:word 64->N->Prop):
transaction_storage_directory s tx hp log kbuf outer sources ->
(forall row,List.In row sources ->table_bytes row=32 ->forall b len,instance_segments row b len ->X b len) ->
storage_iterator_rows s hp sources X.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & Rows & _) & _) Cover row I Width.
exact(conj(proj1(proj1(Rows row I)))(Cover row I Width)).
Qed.

Lemma storage_iterator_rows_step {F}(s t:state 64 F)hp sources X (Y:word 64->N->Prop):
storage_iterator_rows s hp sources X ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len,X b len ->Y b len) ->
(forall row,List.In row sources ->table_bytes row=32 ->owns_kept(instance_segments row)s t) ->
storage_iterator_rows t hp sources Y.
Proof.
intros Rows D B More K row I Size;destruct(Rows row I Size)as((Base & Width & Wide & Contents) & Cover).
split;[|intros b len Part;exact(More b len(Cover b len Part))].
refine(conj Base(conj Width(conj Wide _))).
exact(reusable_contents_frame s t hp hp (table_address row)(table_bytes row)(table_stride row)(table_lanes row)(table_arrays_at row) Contents (N.le_refl _) Width eq_refl D B(K row I Size)).
Qed.

Lemma storage_iterator_rows_kept {F}(s t:state 64 F)hp sources X:
storage_iterator_rows s hp sources X ->memaddrs t=memaddrs s ->be t=be s ->owns_kept X s t ->
storage_iterator_rows t hp sources X.
Proof.
intros R D B Kept;apply(storage_iterator_rows_step s t hp sources X X R D B (fun _ _ W=>W)).
intros row I Size b len a Part W;exact(Kept b len a (proj2(R row I Size)b len Part) W).
Qed.

Lemma storage_iterator_rows_frame {F}(s t:state 64 F)hp sources X:
state_frame t=state_frame s ->storage_iterator_rows s hp sources X ->storage_iterator_rows t hp sources X.
Proof.
intros E R;apply(storage_iterator_rows_kept s t hp sources X R (f_equal (@memaddrs 64 F) E) (f_equal (@be 64 F) E)).
intros b len a Part W;exact(f_equal(fun z=>memory z a)E).
Qed.


Definition storage_iterator_segments sources b len :=
exists row,List.In row sources /\table_bytes row=32 /\instance_segments row b len.

Lemma storage_iterator_rows_extend {F}(s t:state 64 F)hp sources X (Y:word 64->N->Prop):
storage_iterator_rows s hp sources X ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len,X b len ->Y b len) ->owns_kept(storage_iterator_segments sources)s t ->
storage_iterator_rows t hp sources Y.
Proof.
intros Rows D B More Keep;apply(storage_iterator_rows_step s t hp sources X Y Rows D B More).
intros row I Size b len a Part W;apply(Keep b len a);[exists row;auto|exact W].
Qed.
End Qpm.

Module QczF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QuJ QeS Qar Qbj QaX Qam QaD Qad QZ QbU Qbd QaS Qa2 Qb8 Qbe QaJ Qa3 Qrj QbN QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcO Qnm.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import QfF Qcr.
Import Parameters.
Import QarG QG9 QakS Qdj QabK QaYW QaG QbR Qf2 Qah Qc2 Qe6 Qan QcC Qcf Qcv Qay QG QaO Qap QgR QbZ Qou Qql Qax Qbb Qdz Qaj5 QZX Qag.
Import Qba9 Qrx Qby QFI QaWn QPB QsM QaH QaxG Qatt.
Local Abbreviation alloc_body:=(index_record_alloc false).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import QiI QSu QjF Qch.
Import Qa9l QaBW Qbh Qjm Qbg Qbs Qam Qah.
Import QaFq QaC1 QaC2 QaC3 QdE QhN QGH Qg9.
Example index_set_heap_observer:
forallb(excluded_entry setter_header QhN.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem builder_index_setter_heap_range {F}storage(initial s en:state 64 F):
let allocation:=index_record_alloc storage in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
heap_in_range s ->reached allocation s setter en ->heap_in_range en.
Proof.
intros allocation M Base Root Range At.
assert(Rel:releases_in_range_from allocation s 0).
{ intros p u args body ls sh w R;exact(source_release_marks initial M Base p u args body ls sh w (reached_trans _ _ _ _ _ _ Root R)). }
refine(generic_heap_observer allocation s 0 (path_code _ _ (proj1 M) _ _ Root)
(eq_trans(path_base_address _ _ _ _ Root) Base) Rel setter_header index_set_heap_observer Range ltac:(destruct storage;reflexivity) setter en At eq_refl (N.le_0_l _)).
Qed.



Example index_allocation_keeps_destination storage :
forallb(Qah.entry_ok (builder_index_name storage) builder_fill_member)(functions guestAst)=true /\
keeps_key (builder_index_name storage) builder_fill_member(index_record_alloc storage)=true.
Proof. destruct storage;vm_compute;split;reflexivity. Qed.

Theorem builder_index_allocation_updates_row {F}storage(initial s t:state 64 F)hp r buf rv owns:
let allocation:=index_record_alloc storage in
let protected:=with_builder_buffer owns buf in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
heap_ptr_at s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n heap_limit ->
table_bytes r<=60 ->instance_ready s hp r ->apart_from protected r ->
(forall b len,protected b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
aligned 3 buf ->w2n buf+64<=dimword 64 ->has_word s(strlit "kb")buf ->
FLOOKUP(globals s)(builder_index_name storage)=Some(ValWord(table_address r)) ->
evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
exists top arrays,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
instance_ready t top(replace_arrays r arrays) /\apart_from protected(replace_arrays r arrays) /\
(replace_arrays r arrays=r \/w2n hp<=w2n(array_keys arrays)) /\
forall b len x,owns b len ->contained_word b len x ->(w2n x+8<=w2n buf \/w2n buf+64<=w2n x) ->memory t x=memory s x.
Proof.
intros allocation protected M Base Root H A Low Max Width Ready Apart Bounds Align Fit KB Name Run.
pose proof(path_mapped _ _ _ _ M Root)as Ms;pose proof(proj1 Ms)as C.
destruct(builder_index_allocation_returned_setter storage s t rv C Run)as(en & z & ret & Site & SetRun & End).
destruct(builder_fill_setter_source storage s en C Site)as(tab & key & val & Table & T & K & V).
rewrite(proj2(reached_keeps_key _ _ (proj1 (index_allocation_keeps_destination storage)) _ _ _ _ C (proj2 (index_allocation_keeps_destination storage)) Site)),Name in Table;injection Table as <-.
pose proof(builder_allocation_setter_key storage s en buf C KB Site)as Arg.
destruct(observed_output_floor table_set_entry_observer allocation s en setter (w2n hp)
setter_floor_checked C ltac:(destruct storage;vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Max))) Site eq_refl)as(h & Ptr & Grow & Limit).
destruct(builder_index_setter_heap_range storage initial s en M Base Root (ex_intro _ hp(conj H(conj Low(conj Max A)))) Site)
as(h' & P & _ & _ & Al).
rewrite Ptr in P;injection P as <-.
assert(Live:instance_ready en h r).
{ destruct Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame s en hp h _ _ _ (table_lanes r) _ Content Grow W eq_refl (reached_domain _ _ _ _ Site)(reached_byte_order _ _ _ _ Site) _).
intros b len a Seg Cell;destruct(table_contents_segments s hp _ _ _ _ Content L Wide b len Seg)as(_ & _ & B).
pose proof(Apart buf 64 b len (or_intror(conj eq_refl eq_refl)) Seg)as Away.
apply(builder_allocation_setter_older_words storage s en hp buf Ms H Max KB Fit Site a);unfold contained_word in Cell;unfold segment_apart in Away;lia. }
destruct(returning_builder_index_set_bounded_width en z h r buf val ret owns (path_mapped _ _ _ _ Ms Site) Ptr Al Limit Width Live Apart
ltac:(intros b len O;specialize(Bounds b len O);lia) Align Fit T Arg V SetRun)
as(top & arrays & Hp & Ag & Span & New & Away & Origin & Words).
exists top,arrays;split;[change(heap_ptr_at(state_frame t)top);rewrite End;exact Hp|split;[exact Ag|split;[lia|split;[|split;[exact Away|split]]]]].
- change(instance_ready(state_frame t)top(replace_arrays r arrays));rewrite End;exact New.
- destruct Origin as[Same|NewArrays];[left;exact Same|right;lia].
- intros b len x O Cell Outside;change(memory(state_frame t)x=memory s x);rewrite End.
change(memory z x=memory s x);rewrite(Words b len x (or_introl O) Cell).
apply(builder_allocation_setter_older_words storage s en hp buf Ms H Max KB Fit Site x);[specialize(Bounds b len (or_introl O));unfold contained_word in Cell;lia|exact Outside].
Qed.

Import Qan2 Qpm Qh1.

 
End QczF.

Module Qdk0.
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
Import extra.
Import alignment.
Import Qbl Qdy QT QU QcS QuM Qlu QaE Qfx QoG QdG QQ Qat QlH QdS Qbp Qan QkA QN Qa7 Qhl Qad Qae.
Import Quj.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
 
Theorem jset_row_prefix {F}(s y:state 64 F) log tab hp p args:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")tab ->lreach(function_body guestFn_jset)s p y ->calls_here p(strlit "htab_set")args ->
has_word y(strlit "t")tab /\journal_older_frame s y hp log /\mapped y.
Proof.
intros M Hp Hi0 LogFit J Cap T L Hc.
unfold heap_ptr_at in Hp.
pose proof(proj1 M)as C;unfold has_word in T.
cbn[function_body guestFn_jset body]in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b1 & ls1 & rt1 & v1 & z1 & En1 & Run1 & S1 & _ & L)];[ncall E0 Hc|].
destruct(shaped_pair v1 S1)as(ox & oy & ->).
pose proof En1 as(vs1 & _ & Lk1 & _);unfold lookup_code in Lk1;rewrite C in Lk1.
pose proof(arithmetic_reader_sound 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs1 b1 ls1 rt1 Lk1(set_locals ls1(dec_clock s))z1 _ C Run1)as Data.
injection Data as Mem1 Gl1.
set(x1:=set_var(strlit "old")(panSem.RStruct[ValWord ox;ValWord oy])(set_locals(locals s)z1))in L.
assert(C1:code x1=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
assert(Gx1:globals x1=globals s)by exact Gl1.
assert(Mx1:memory x1=memory s)by exact Mem1.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x2 & E2 & L)]];[ncall E0 Hc|exfalso;refine(ncall_reach _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity|].
assert(E2':evaluate(journal_guard,x1)=(None,x2))by(rewrite<-E2;f_equal;f_equal;vm_compute;reflexivity).
destruct(guard_has_room x1 x2 _ C1 ltac:(rewrite Gx1;exact Cap)E2')as(-> & n0 & N0 & Room).
change(w2n n0<journal_capacity)in Room.
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v3 & Ev3 & _ & L)];[ncall E0 Hc|].
destruct(ld1 x1 _ v3 Ev3)as(ad & _ & ->).
assert(V3:exists bytes,Val(memory x1 ad)=ValWord bytes)by(destruct(memory x1 ad)as[w];exists w;reflexivity).
destruct V3 as(bytes & V3);rewrite V3 in L.
set(x3:=set_var(strlit "klen")(ValWord bytes)x1)in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b4 & ls4 & rt4 & v4 & z4 & En4 & Run4 & _ & _ & L)];[ncall E0 Hc|].
pose proof En4 as(vs4 & A4 & Lk4 & _).
cbn[extra.OPT_MMAP eval]in A4;unfold x3 in A4;rewrite setv_here in A4;cbn in A4;injection A4 as <-.
unfold lookup_code in Lk4;change(code x3)with(code x1)in Lk4;rewrite C1,alloc_lookup_fields in Lk4.
destruct(_ && _)%bool in Lk4;[injection Lk4 as <- <- <-|discriminate Lk4].
set(c4:=set_locals(FEMPTY |++ list.ZIP(List.map fst[(strlit "n",One)],[ValWord bytes]))(dec_clock x3))in Run4.
assert(Hn:has_word c4(strlit "n")bytes)by(unfold has_word,c4;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return c4 z4 bytes v4 C1 Hn Run4)as(p0 & Pp & Room4 & Lim4 & -> & Mem4 & G4).
change(FLOOKUP(globals x1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite Gx1,Hp in Pp;injection Pp as <-.
set(stop:=heap_next hp bytes)in *.
specialize(Room4 Hi0).
set(x4:=set_var(strlit "kc")(ValWord hp)(set_locals(locals x3)z4))in L.
assert(C4:code x4=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run4)C1).
assert(Gx4:globals x4=globals s |+(strlit "heap_ptr",ValWord stop))by(change(globals z4=globals s |+(strlit "heap_ptr",ValWord stop));rewrite G4;change(globals x1 |+(strlit "heap_ptr",ValWord stop)=globals s |+(strlit "heap_ptr",ValWord stop));rewrite Gx1;reflexivity).
assert(Mx4:memory x4=memory s)by(change(memory z4=memory s);rewrite Mem4;exact Mx1).
destruct(evaluate_invariants _ _ _ _ Run4)as(D4 & _ & B4 & _).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x5 & E5 & L)]];[ncall E0 Hc| |].
{ destruct(call_leaf _ _ _ _ _ L)as(E0 & _);ncall E0 Hc. }
assert(Lkc:eval x4(Var Local(strlit "kc"))=Some(ValWord hp))by(cbn[eval];unfold x4;lk;reflexivity).
assert(Lkl:eval x4(Var Local(strlit "klen"))=Some(ValWord(n2w(w2n bytes))))by(rewrite n2w_w2n;cbn[eval];unfold x4,x3;lk;reflexivity).
rewrite limit_val in Lim4,Hi0.
pose proof(copy_call_range x4 x5 _ _ _ hp(w2n bytes)C4 Lkc Lkl ltac:(change(dimword 64)with 18446744073709551616;lia)
ltac:(change(dimword 64)with 18446744073709551616;lia)E5)as W5.
assert(G5:globals x5=globals x4).
{ exact(Qhl.globals_check_sound _ copy_globals_env
(panLang.Call(Some(None,None))(strlit "memcpy")[Var Local(strlit "kc");Var Local(strlit "key");Var Local(strlit "klen")])eq_refl x4 x5 None C4 E5). }
destruct(evaluate_invariants _ _ _ _ E5)as(D5 & _ & B5 & _).
assert(C5:code x5=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ E5)C4).
assert(Lt5:FLOOKUP(locals x5)(strlit "t")=Some(ValWord tab))
by(rewrite(kl _ _(strlit "t")_ E5 ltac:(vm_compute;reflexivity));unfold x4,x3,x1;lk;exact T).
assert(Lo5:FLOOKUP(locals x5)(strlit "old")=Some(panSem.RStruct[ValWord ox;ValWord oy]))
by(rewrite(kl _ _(strlit "old")_ E5 ltac:(vm_compute;reflexivity));unfold x4,x3,x1;lk;reflexivity).
assert(Lk5:FLOOKUP(locals x5)(strlit "kc")=Some(ValWord hp))
by(rewrite(kl _ _(strlit "kc")_ E5 ltac:(vm_compute;reflexivity));unfold x4;lk;reflexivity).
assert(Go:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals s)k).
{ intros k Nk;rewrite G5,Gx4,FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity]. }
assert(J5:FLOOKUP(globals x5)(strlit "journal")=Some(ValWord log))by(rewrite Go by(intro Q;vm_compute in Q;discriminate Q);exact J).
assert(N5:FLOOKUP(globals x5)(strlit "journal_n")=Some(ValWord n0))by(rewrite Go by(intro Q;vm_compute in Q;discriminate Q);rewrite<-Gx1;exact N0).
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v6 & Ev6 & _ & L)];[ncall E0 Hc|].
pose proof(journal_slot_eval x5 log n0 J5 N5)as Es;change(eval x5 journal_slot_exp=Some v6)in Ev6;rewrite Es in Ev6;injection Ev6 as <-.
set(slot:=journal_slot log n0)in *.
set(x6:=set_var(strlit "r")(ValWord slot)x5)in L.
destruct(slot_bounds log n0 LogFit Room)as(SE & SH);fold slot in SE,SH.
assert(SL:w2n log<=w2n slot)by lia.
assert(I6:jinv x6 s tab ox hp slot log oy(globals x5)).
{ unfold jinv,x6;lk;split;[exact Lt5|split;[exact Lo5|split;[exact Lk5|split;[reflexivity|]]]].
split;[reflexivity|split;[exact C5|split;[exact(eq_trans D5(eq_trans D4 D1))|split;[exact(eq_trans B5(eq_trans B4 B1))|]]]].
intros a Low _;change(memory x5 a=memory s a);rewrite(W5 a(or_introl Low));rewrite Mx4;reflexivity. }
jst I6 L Hc x7 E7 0 SL SH LogFit.
jst I6 L Hc x8 E8 8 SL SH LogFit.
jst I6 L Hc x9 E9 16 SL SH LogFit.
jst I6 L Hc x10 E10 24 SL SH LogFit.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(xi & Ei & L)]];[ncall E0 Hc|apply lreach_leaf in L;[ncall L Hc|intros ? ? Hq;inversion Hq]|].
pose proof I6 as(Lt & _ & _ & _ & G & Cx & Dx & Bx & Mo).
assert(N10:FLOOKUP(globals x10)(strlit "journal_n")=Some(ValWord n0))by(rewrite G;exact N5).
pose proof(inc_eval x10 xi n0 N10 Ei)as ->.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(xr & _ & L)]];[ncall E0 Hc| |apply lreach_leaf in L;[ncall L Hc|intros ? ? Hq;inversion Hq]].
destruct(call_leaf _ _ _ _ _ L)as(_ & ->).
split;[exact Lt|split;[exact Mo|split;[exact Cx|exact(eq_trans Dx(proj2 M))]]].
Qed.
End Qdk0.

Module QcmK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QczF Qdk0 Qju QT QU Qax QB2 Qp2 QaE QHT QbsZ QQ Qg9 Qf2 QgR Qan QJ QaAG Qjm QIk QaH QN Qam Qar Qa7 QtD Qad Qbs Qd4 Qb2 Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation js:=(function_body guestFn_jset).
Local Abbreviation hs:=(function_body guestFn_htab_set).

Lemma jset_heap_at_set {F}(s en:state 64 F)hp:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->reached js s hs en ->
exists top,heap_ptr_at en top /\w2n hp<=w2n top<=w2n heap_limit.
Proof.
intros C H Lim At.
assert(Check:excludes_site mem_init_mark after_memory_init js=true)by(vm_compute;reflexivity).
refine(runtime_heap_floor js s (w2n hp) C _ setter_header index_set_heap_observer
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) _ _ At eq_refl).
intros p u args R Here.
pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) _ _ _ _ C Check R)as Absent.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Absent.
Qed.

Theorem row_ordered_jset {F}(s:state 64 F)log hp r:
mapped s ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
truncate_row s hp r ->has_word s(strlit "t")(table_address r) ->
w2n log+journal_bytes<=w2n(table_address r) ->ordered_journal_updates js s log.
Proof.
intros M H Lim J Cap Tr T Floor.
split.
2:{ intros en At;destruct(journal_update_origin false true s en (proj1 M) At)as(Bad & _);discriminate. }
intros en At.
destruct(jset_heap_at_set s en hp (proj1 M) H Lim At)as(top & Pt & Grow & Max).
destruct(journal_update_origin false false s en(proj1 M)At)as(_ & site & y & args & ls & rt & L & Call & Enter & ->).
pose proof(row_segment_bounds s hp r (table_address r) 88 Tr (or_introl(conj eq_refl eq_refl)))as(_ & _ & End0).
destruct(jset_row_prefix s y log (table_address r) hp site args
M H Lim ltac:(pose proof(w2n_lt hp);lia) J Cap T L Call)as(Ty & Frame & My).
destruct(targ js s site y (update_name false) args (proj1 journal_targs) L Call)as(rest & ->).
pose proof(hfam_t_value y (update_name false)(strlit "t")rest _ ls rt ltac:(cbn;tauto)(proj1 My)Enter)as Tc.
assert(Te:has_word(set_locals ls(dec_clock y))(strlit "t")(table_address r)).
{ unfold has_word in *;rewrite Tc;exact Ty. }
pose proof(journal_before_linked_row s hp log r Tr Floor)as Apart.
assert(TrY:truncate_row y hp r).
{ eapply(truncate_row_segments s y hp r Tr (reached_domain _ _ _ _ (lreach_reached _ _ _ _ L))
(QHT.reached_byte_order _ _ _ _ (lreach_reached _ _ _ _ L))).
intros b len a Seg W;pose proof(row_segment_bounds s hp r b len Tr Seg)as(_ & _ & End).
pose proof(Apart log journal_bytes b len(conj eq_refl eq_refl)Seg)as Gap.
unfold segment_apart in Gap;unfold contained_word in W;apply Frame;lia. }
destruct TrY as((Base & Width & Wide & Live) & Link).
assert(Ready:reusable_instance_ready y top r).
{ refine(conj Base(conj Width(conj Wide _))).
exact(reusable_contents_frame y y hp top _ _ _ (table_lanes r) _ Live Grow Width eq_refl eq_refl eq_refl (fun _ _ _ _ _=>eq_refl)). }
assert(TrE:truncate_row(set_locals ls(dec_clock y))top r)by(exact(truncate_row_data y (set_locals ls(dec_clock y)) top r eq_refl eq_refl eq_refl (conj Ready Link))).
destruct Enter as(vs & _ & Lookup & _);rewrite(proj1 My)in Lookup.
destruct(setter_lookup_words vs ls rt Lookup)as(_ & key & value & _ & _ & K & V).
exists top,r,key,value;refine(conj TrE(conj Pt(conj Max(conj Te(conj K(conj V(conj Floor _))))))).
lia.
Qed.
End QcmK.

Module Qdk1.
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
Import QaA QT QU Qax QaI QhN Qbc QbsZ QQ QajH Qat QJ Qac QN QcD QA8 Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Permutation.
Import lemmas.

Local Lemma alloc_no_update {F} writer(s en:state 64 F):
code s=guest_table ->reached(function_body guestFn_alloc)s(update_body writer)en ->False.
Proof.
intros C At.
assert(Check:forallb(excluded_entry(update_head writer)writer_family)(functions guestAst)=true)
by(destruct writer;vm_compute;reflexivity).
pose proof(excluded_reach _ _ Check (function_body guestFn_alloc) s _ _ C ltac:(destruct writer;vm_compute;reflexivity) At)as Bad.
destruct writer;discriminate Bad.
Qed.
Local Lemma alloc_continuation {F} writer(s en:state 64 F)k sh args q vs body ls rt val z:
code s=guest_table ->extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)(strlit "alloc")vs=Some(body,(ls,rt)) ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
reached(DecCall k sh(strlit "alloc")args q)s(update_body writer)en ->
reached q(set_var k val(set_locals(locals s)z))(update_body writer)en.
Proof.
intros C A L E R.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(a & u & Step & Rest)];[destruct writer;discriminate Bad|].
inversion Step;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>destruct H as(ws & W & B & _) end;rewrite A in W;injection W as <-;rewrite L in B;injection B as <- <- _.
- unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exfalso;eapply alloc_no_update;[|exact Rest];exact C.
- match goal with H:evaluate _=_|-_=>first[rewrite E in H;injection H as <- <-;exact Rest|rewrite H in E;injection E as -> ->;exact Rest]end.
Qed.
Lemma value_writer_prefix {F}(s t:state 64 F)hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->
exists en fin,mapped en /\locals en=locals s |+(strlit "v",ValWord hp) /\globals en=globals s |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
w2n hp+32<=w2n(heap_next hp(n2w 32))<=w2n heap_limit /\memaddrs en=memaddrs s /\be en=be s /\
(forall x,w2n x<w2n hp ->memory en x=memory s x) /\evaluate(value_publication,en)=(None,fin) /\state_frame t=state_frame fin /\
(forall writer u,reached value_publication_tail s(update_body writer)u ->reached value_publication en(update_body writer)u).
Proof.
intros M H Fit Run;unfold value_publication_tail in Run.
destruct(returning_binding_state _ _ _ _ _ _ _ _ _ _ (reached_root _ s)Run)as(vs & body & ls & rt & val & z & last & Args & Look & _ & Call & _ & Body & ->).
assert(Route:forall writer u,reached value_publication_tail s(update_body writer)u -> reached (Seq value_store(Seq value_publication(panLang.Return(panLang.Const(n2w 0))))) (set_var(strlit "v")val(set_locals(locals s)z))(update_body writer)u).
{ intros writer u At;exact(alloc_continuation writer s u _ _ _ _ _ _ _ _ _ _ (proj1 M)Args Look Call At). }
injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?a)=_=>set(entry:=a)in Call end.
destruct(heap_alloc_return entry z (n2w 32) val(proj1 M)eq_refl Call)as(p & P & Room & Limit & -> & Mem & G).
change(heap_ptr_at s p)in P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
lazymatch type of Body with evaluate(_,?a)=_=>set(b:=a)in Body end.
destruct(returning_sequence value_store _ _ _ _ eq_refl Body)as(en & Store & Rest).
destruct(returning_sequence value_publication _ _ _ _ eq_refl Rest)as(fin & Write & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Call M)).
assert(V:has_word b(strlit "v")hp)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(store_keeps_bindings _ _ _ _ Store)as(L & Gl).
destruct(evaluate_invariants _ _ _ _ Store)as(D & _ & Byte & _);destruct(evaluate_invariants _ _ _ _ Call)as(D' & _ & Byte' & _).
exists en,fin;split;[exact(mapped_preserved _ _ _ _ Store Mb)|split;[exact L|split;[exact(eq_trans Gl G)|]]].
split;[exact(conj(Room Fit)Limit)|split;[exact(eq_trans D D')|split;[exact(eq_trans Byte Byte')|]]].
split;[intros x Low;rewrite(store_above b en (Var Local(strlit "v")) (Var Local(strlit "value")) hp (w2n hp)Mb V (N.le_refl _) Store x Low);change(memory z x=memory s x);rewrite Mem;reflexivity|].
split;[exact Write|split;[reflexivity|]].
intros writer u At.
destruct(reach_first _ _ _ _ (Route writer u At))as[(Bad & _)|(p & a & Step & Deep)];[destruct writer;discriminate Bad|].
inversion Step;subst.
- destruct(reach_first _ _ _ _ Deep)as[(Bad & _)|(q & c & S & _)];[destruct writer;discriminate Bad|inversion S].
- unfold b in Store;assert(en=a)by congruence;subst a.
destruct(reach_first _ _ _ _ Deep)as[(Bad & _)|(q & c & S & Dp)];[destruct writer;discriminate Bad|].
inversion S;subst;[exact Dp|].
destruct(reach_first _ _ _ _ Dp)as[(Bad & _)|(w & d & Z & _)];[destruct writer;discriminate Bad|inversion Z].
Qed.
End Qdk1.

Module QcmL.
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
Import QcmK Qdk1 QT QU QaE Qbc QbsZ QQ QyX QJ QaAG Qjm QIk QaH QN Qam Qar QA8 Qad Qd4 Qb2 Qae.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.
Local Abbreviation js:=(function_body guestFn_jset).

Lemma named_update_origin {F} writer(s u:state 64 F)r value key target query val:
mapped s ->has_word s target(table_address r) ->has_word s query key ->has_word s val value ->
reached(named_jset target query val)s(update_body writer)u ->
exists ls,has_word(set_locals ls(dec_clock s))(strlit "t")(table_address r) /\
reached js(set_locals ls(dec_clock s))(update_body writer)u.
Proof.
intros M T K V Run.
destruct(reach_first _ _ _ _ Run)as[(Bad & _)|(a & b & Step & Rest)];[destruct writer;discriminate Bad|].
inversion Step;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>destruct H as(vs & Args & Lookup & _)end.
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in T,K,V;rewrite T,K,V in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP guest_table(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(js,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- _|discriminate Lookup].
eexists;split;[|exact Rest];reflexivity.
Qed.

Theorem value_ordered {F}(s t:state 64 F)log hp r addr ret:
mapped s ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
truncate_row s hp r ->has_word s(strlit "inner")(table_address r) ->has_word s(strlit "key")addr ->
w2n log+journal_bytes<=w2n(table_address r) ->
evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->
ordered_journal_updates value_publication_tail s log.
Proof.
intros M H Fit J Cap Tr T K Floor Run.
destruct(value_writer_prefix s t hp ret M H Fit Run)as(y & fin & My & Loc & G & Span & Dom & Byte & Old & _ & _ & Route).
set(top:=heap_next hp(n2w 32))in *.
assert(Hy:heap_ptr_at y top)by(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(TrY:truncate_row y hp r).
{ refine(truncate_row_segments s y hp r Tr Dom Byte _).
intros b len x Seg W;pose proof(row_segment_bounds s hp r b len Tr Seg)as(_ & _ & End).
unfold contained_word in W;apply Old;lia. }
destruct TrY as((Base & Width & Wide & Live) & Link).
assert(Ready:reusable_instance_ready y top r).
{ refine(conj Base(conj Width(conj Wide _))).
exact(reusable_contents_frame y y hp top _ _ _ (table_lanes r) _ Live ltac:(lia) Width eq_refl eq_refl eq_refl (fun _ _ _ _ _=>eq_refl)). }
assert(P:forall ls,has_word(set_locals ls(dec_clock y))(strlit "t")(table_address r) ->
ordered_journal_updates js(set_locals ls(dec_clock y))log).
{ intros ls Te;refine(row_ordered_jset (set_locals ls(dec_clock y)) log top r My Hy (proj2 Span) _ _
(truncate_row_data y (set_locals ls(dec_clock y)) top r eq_refl eq_refl eq_refl(conj Ready Link))Te Floor).
- change(FLOOKUP(globals y)(strlit "journal")=Some(ValWord log));rewrite G,FLOOKUP_UPDATE;exact J.
- change(FLOOKUP(globals y)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)));rewrite G,FLOOKUP_UPDATE;exact Cap. }
assert(Origin:forall writer u,reached value_publication_tail s(update_body writer)u ->
exists ls,has_word(set_locals ls(dec_clock y))(strlit "t")(table_address r) /\
reached js(set_locals ls(dec_clock y))(update_body writer)u).
{ intros writer u At;refine(named_update_origin writer y u r hp addr (strlit "inner")(strlit "key")(strlit "v") My _ _ _ (Route writer u At));
unfold has_word;rewrite Loc,FLOOKUP_UPDATE;[exact T|exact K|reflexivity]. }
split;intros u At.
- destruct(Origin false u At)as(ls & Te & Deep);exact(proj1(P ls Te)u Deep).
- destruct(Origin true u At)as(ls & Te & Deep);exact(proj2(P ls Te)u Deep).
Qed.
End QcmL.

Module QbXt.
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
Import QaA QcmL QU QaE Qbc QbsZ QQ QbQ QJ QaAG QN Qar QxA QA8 Qad Qb2 Qae.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.


Theorem hit_ordered {F}(s t:state 64 F)log hp r addr ret:
mapped s ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
truncate_row s hp r ->FLOOKUP(locals s)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord(table_address r)]) ->has_word s(strlit "key")addr ->
w2n log+journal_bytes<=w2n(table_address r) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
ordered_journal_updates storage_selection_and_write s log.
Proof.
intros M H Fit J Cap Tr Pair K Floor Run.
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
assert(Route:forall writer x,reached storage_selection_and_write s(update_body writer)x ->
reached value_publication_tail u(update_body writer)x).
{ intros writer x At.
destruct(reach_first _ _ _ _ At)as[(Bad & _)|(a & b & Step & Rest)];[destruct writer;discriminate Bad|].
inversion Step;subst.
- destruct(reach_first _ _ _ _ Rest)as[(Bad & _)|(p & c & S & D)];[destruct writer;discriminate Bad|].
inversion S;subst.
match goal with W:eval _ _=Some(ValWord ?v)|-_=>cbn[storage_selection_guard eval]in W;rewrite Pair in W;
change(Some(ValWord(n2w 0))=Some(ValWord v))in W;injection W as <- end.
change(reached(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))))c(update_body writer)x)in D.
destruct(reach_first _ _ _ _ D)as[(Bad & _)|(q & d & Z & _)];[destruct writer;discriminate Bad|inversion Z].
- assert(b=u)by congruence;subst b;exact Rest. }
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[storage_selection_guard evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(assignment_state _ _ _ _ Sel)as(value & E & ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(table_address r))=Some value)in E;injection E as <-.
set(u:=set_var(strlit "inner")(ValWord(table_address r))s)in *.
assert(T:has_word u(strlit "inner")(table_address r))by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:has_word u(strlit "key")addr)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
destruct(value_ordered u t log hp r addr ret M H Fit J Cap
(truncate_row_data s u hp r eq_refl eq_refl eq_refl Tr) T Ku Floor Tail)as(Sets & Deletes).
split;intros x At;[exact(Sets x(Route false x At))|exact(Deletes x(Route true x At))].
Qed.
End QbXt.

Module QbDO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Parameters.
Import QaA QbMB QcmJ QfE QT Qah QU Qbb QaE QQ Qau8 QaH QN Qam Qar QxA QwR Qad Qb2 Qae.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.
Local Abbreviation js:=(function_body guestFn_jset).


Theorem miss_group {F}(s t:state 64 F)hp log target key valuekey ret owns peers:
mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
truncate_row s hp target ->storage_query_at s hp target key ->
has_word s(strlit "outer")(table_address target) ->has_word s(strlit "addr")key ->
reusable_instance_group s hp owns(target::peers) ->
(forall q,List.In q peers ->table_address target<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log journal_bytes ->has_word s(strlit "key")valuekey ->
eval s storage_selection_guard=Some(ValWord(n2w 1)) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
exists top row src,heap_ptr_at t top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n heap_limit /\
table_address row=table_address target /\table_bytes row=table_bytes target /\
table_address src=hp /\table_bytes src=32 /\truncate_row t top src /\
reusable_instance_group t top owns(src::row::peers) /\
(forall q,List.In q(row::peers) ->table_address src<>table_address q) /\
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->instance_segments q b len ->contained_word b len a ->
memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log KV Guard Run.
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(storage_write_miss,s)=(None,u))in Sel.
destruct(outer_group s u hp log target key owns peers M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log Sel)
as(h & row & src & Ptr & A & Grow & Id & Width & Addr & Size & Ready & Empty & Name & Loc & Gu & Nu & Keep & Rest).
assert(Stable:forall k,fixed_journal_global k ->keeps_key k after_init_name storage_write_miss=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k (_ & Table) Checked;exact(run_keeps_key _ _ Table (_,s)(proj1 M) Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf & Cf).
destruct(value_group u t h log src valuekey ret owns (row::peers) (mapped_preserved _ _ _ _ Sel M) Ptr (proj2 Grow)
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)
Ready (or_introl Empty) Name ltac:(unfold has_word;rewrite Loc by discriminate;exact KV) Gu Nu
ltac:(intros b len O;specialize(Bounds _ _ O);lia) Log Tail)
as(top & updated & Pt & At & Span & Eq & W & Rt & Gt & Keep' & Rest').
exists top,row,updated;split;[exact Pt|split;[exact At|split;[lia|split;[exact Id|split;[exact Width|]]]]].
split;[exact(eq_trans Eq Addr)|split;[exact(eq_trans W Size)|split;[exact Rt|split;[exact Gt|]]]].
split;[rewrite Eq;exact Nu|split].
- intros b len a O Gap Cell;exact(eq_trans(Keep' b len a O Gap Cell)(Keep b len a O Gap Cell)).
- intros q b len a I Seg Cell;exact(eq_trans(Rest' q b len a(or_intror I)Seg Cell)(Rest q b len a I Seg Cell)).
Qed.
End QbDO.

Module QaH1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qp5 QmL QFl Qas QU QpJ QoW QaE Qrt QiL Qxp QwI QQ Qahd Qac QaGs Qy5 QanA Qwe Qar QaFs QayY QxA.
Import QaMF.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.

 
Definition selected_storage {F}(en:state 64 F) tx (floor:word 64) log kb address lo items hp outer registry count:=
FLOOKUP(globals en)journal_key=Some(ValWord count) /\
w2n floor<=w2n hp /\table_address outer=address /\
transaction_storage_directory en tx hp log kb outer registry /\
journal_targets en log(w2n count)(known_journal_table en tx address registry) /\
retained_journal_pointers en log(w2n count)outer registry /\
retained_journal_keys en log(w2n count)hp outer /\inner_key_history en tx log(w2n count)hp registry /\
pointer_floor lo registry /\
(forall ptr,registered_storage_table registry ptr ->exists q,List.In q items /\table_address q=ptr) /\
(eval en storage_selection_guard=Some(ValWord(n2w 1)) \/exists src,List.In src registry /\table_bytes src=32 /\
FLOOKUP(locals en)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord(table_address src)])).

Theorem sstore_selection {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items in
mapped s ->G s ->R s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
evaluate(initial_inner_lookup,s)=(Some(panSem.Return ret),t) ->
exists en fin hp outer registry count,(four_word_value s ->four_word_value en) /\state_frame en=state_frame s /\mapped en /\G en /\R en /\has_word en(strlit "addr")target /\
has_word en(strlit "key")kb /\has_word en(strlit "outer")address /\
selected_storage en tx prior log kb address lo items hp outer registry count /\
evaluate(storage_selection_and_write,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros G R M Gs Rs Before After Addr Key Table Run.
pose proof Rs as(reg & (count & Count & Cap & (hp & outer & registry & Eq & Grow & Id & Live & Ptr & Keys & Inner)
& Targets & _ & _ & _ & Cover) & Low).
subst address.
pose proof Live as(_ & _ & _ & _ & _ & _ & _ & _ & (Row & _) & Owned).
destruct(registered_storage_lookup s t hp outer registry target ret M Row Owned Table Addr Run)
as(en & fin & Frame & Exit & Loc & Body & Choice).
exists en,fin,hp,outer,registry,count;split.
{ intros Width value Read;apply Width;rewrite Loc in Read by discriminate;exact Read. }
split;[exact Frame|].
split;[change(mapped(state_frame en));now rewrite Frame|].
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs)|].
split;[exact(rows_frame_step s en bs pl rows n bo arr tx prior log kb (table_address outer) (BuilderKeyBuffer buf) msg fence first lo items Before After Frame Rs)|].
split;[unfold has_word;rewrite Loc by discriminate;exact Addr|].
split;[unfold has_word;rewrite Loc by discriminate;exact Key|].
split;[unfold has_word;rewrite Loc by discriminate;exact Table|].
split;[|exact(conj Body Exit)].
unfold selected_storage.
assert(J:journal_targets s log(w2n count)(known_journal_table s tx (table_address outer) registry)).
{ intros i I;destruct(Targets i I)as(tab & key & old & A & B & C & T).
exists tab,key,old;refine(conj A(conj B(conj C _))).
destruct T as[T|[T|T]];[now left|right;now left|right;right;exact(proj2(Eq tab)T)]. }
refine(conj _ (conj Grow(conj eq_refl(conj _(conj _(conj _(conj _(conj _(conj _(conj _ Choice)))))))))).
- rewrite(f_equal (@globals 64 _) Frame:globals en=globals s);exact Count.
- exact(transaction_directory_same_frame s en tx hp log kb outer registry Frame Live).
- change(journal_targets(state_frame en)log(w2n count)(known_journal_table(state_frame en)tx(table_address outer)registry));rewrite Frame;exact J.
- change(retained_journal_pointers(state_frame en)log(w2n count)outer registry);rewrite Frame;exact Ptr.
- change(retained_journal_keys(state_frame en)log(w2n count)hp outer);rewrite Frame;exact Keys.
- change(inner_key_history(state_frame en)tx log(w2n count)hp registry);rewrite Frame;exact Inner.
- intros p H;exact(Low p(proj1(Eq p)H)).
- intros p H;exact(Cover p(proj1(Eq p)H)).
Qed.
End QaH1.

Module QcmM.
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
Import QcmK QcmL QT QU Qax Quj QaE Qrt QiM Qbc QbsZ QQ QCz QJ QaAG Qjm QIk QaH QN Qam Qar QwR Qd4 Qb2.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.
Local Abbreviation js:=(function_body guestFn_jset).


Lemma constructor_no_writer {F} writer(s u:state 64 F):
code s=guest_table ->reached storage_constructor_stmt s(update_body writer)u ->False.
Proof.
intros C At.
assert(Check:forallb(excluded_entry(update_head writer)field_constructors)(functions guestAst)=true)
by(destruct writer;vm_compute;reflexivity).
pose proof(excluded_reach _ _ Check storage_constructor_stmt s _ _ C ltac:(destruct writer;vm_compute;reflexivity) At)as Bad.
destruct writer;discriminate Bad.
Qed.

Theorem outer_ordered {F}(s t:state 64 F)tx hp log buf r prior addr:
mapped s ->transaction_storage_directory s tx hp log buf r prior ->
has_word s(strlit "outer")(table_address r) ->has_word s(strlit "addr")addr ->
evaluate(storage_write_miss,s)=(None,t) ->
ordered_journal_updates storage_write_miss s log /\
(forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k).
Proof.
intros M (_ & _ & Base0 & Al & H & Fit & J & Cap & (Tr & Floor & _) & _) T K Run.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]y]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s y(strlit "inner")hp (fun _ _=>False) [] M H Base0 Fit Al ltac:(split;intros;contradiction) ltac:(intros b size Falsity;contradiction) Alloc)
as(Loc & G & Old & top & src & Hy & Align & Span & Name & _).
pose proof(mapped_preserved _ _ _ _ Alloc M)as My.
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom & _ & Byte & _).
assert(Route:forall writer u,reached storage_write_miss s(update_body writer)u ->
reached storage_outer_publication y(update_body writer)u).
{ intros writer u At.
destruct(reach_first _ _ _ _ At)as[(Bad & _)|(a & b & Step & Rest)];[destruct writer;discriminate Bad|].
inversion Step;subst.
- exfalso;exact(constructor_no_writer writer _ _ (proj1 M) Rest).
- assert(b=y)by congruence;subst b;exact Rest. }
split.
2:{ intros k Ne;rewrite(kl _ _ k _ Run ltac:(vm_compute;reflexivity));exact(Loc k Ne). }
assert(TrY:truncate_row y hp r).
{ refine(truncate_row_segments s y hp r Tr Dom Byte _).
intros b len x Seg W;pose proof(row_segment_bounds s hp r b len Tr Seg)as(_ & _ & End).
unfold contained_word in W;apply Old;lia. }
destruct TrY as((Base & Width & Wide & Live) & Link).
assert(Ready:reusable_instance_ready y top r).
{ refine(conj Base(conj Width(conj Wide _))).
exact(reusable_contents_frame y y hp top _ _ _ (table_lanes r) _ Live ltac:(lia) Width eq_refl eq_refl eq_refl (fun _ _ _ _ _=>eq_refl)). }
assert(P:forall ls,has_word(set_locals ls(dec_clock y))(strlit "t")(table_address r) ->
ordered_journal_updates js(set_locals ls(dec_clock y))log).
{ intros ls Te;refine(row_ordered_jset (set_locals ls(dec_clock y)) log top r My Hy (proj2 Span) _ _
(truncate_row_data y (set_locals ls(dec_clock y)) top r eq_refl eq_refl eq_refl(conj Ready Link))Te Floor).
- change(FLOOKUP(globals y)(strlit "journal")=Some(ValWord log));rewrite G by(cbn;tauto);exact J.
- change(FLOOKUP(globals y)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)));rewrite G by(cbn;tauto);exact Cap. }
assert(Origin:forall writer u,reached storage_write_miss s(update_body writer)u ->
exists ls,has_word(set_locals ls(dec_clock y))(strlit "t")(table_address r) /\
reached js(set_locals ls(dec_clock y))(update_body writer)u).
{ intros writer u At;refine(named_update_origin writer y u r hp addr (strlit "outer")(strlit "addr")(strlit "inner") My _ _ Name (Route writer u At));
unfold has_word;rewrite Loc by discriminate;[exact T|exact K]. }
split;intros u At.
- destruct(Origin false u At)as(ls & Te & Deep);exact(proj1(P ls Te)u Deep).
- destruct(Origin true u At)as(ls & Te & Deep);exact(proj2(P ls Te)u Deep).
Qed.
End QcmM.

Module Qdk2.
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
Import Qajr QagT Qbw Qa2 Qbj QaX Qar QaH Qbh Qeh Qbx QaD Qae QT QU QQ QN Qga Q7l Qac QaJ Qan QaS QJ Qam QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qanh QVt Qvq Qdj Qg9.
Import Qat6 Qaj6 QaeD.
Import QUH QOl QuV.
Import QqW Qq5 Qa7 QgO QarH.
Import Permutation.
Import QarI QakT Qdt QdA.
Import Qac8 Qal0 Qeh QcF.
Import lemmas.
Import Qeb QZt Qpd Qdt Qcg.
Import Qhr Qfx QaE Qagz Qb4 QY QaG.

Import QwR.
Import QAY Qb2 QYP Qj4 QkQ.
Import QoW Qoy QlT Q0p QRF Qjz QwG Q14.
Import QakU Qhw Qd4 QAU Qg4 QaP Qab.
Import QbQ4 QyX.
Import QCz.
Import QaGt QFC QbWH QfE Qah Qbb.
Theorem register_storage_miss_layout {F}(s t:state 64 F)hp log outer prior key owns peers:
let a:=table_arrays_at outer in let bits:=(n2w(table_bytes outer)*n2w 8)%w in
sourceBase<=w2n hp ->aligned 3 hp ->reusable_instance_group s hp owns(outer::peers) ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
owns log journal_bytes ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)) ->
mapped s ->has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")key ->
owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
evaluate(storage_write_miss,s)=(None,t) ->
exists top row src,table_address src=hp /\table_bytes src=32 /\heap_ptr_at t top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
truncate_row t top row /\owned_terminal_table t(table_address row)bits(registered_storage_table(src::prior)) /\indexed_inner_values t row(src::prior) /\table_bytes row=table_bytes outer /\truncate_row t top src /\root_known_empty t(table_address src) /\
apart_from(fun b n=>b=log /\n=journal_bytes)row /\apart_from(fun b n=>b=log /\n=journal_bytes)src /\apart_from(instance_segments row)src /\
has_word t(strlit "inner")(table_address src) /\(forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k).
Proof.
intros a bits Base Al Group Bounds Row H Fit Bound J Cap Log Query M T K Owned Run.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s mid(strlit "inner")hp owns _ M H Base Fit Al Group Bounds Alloc)
as(Loc & G & Keep & next & src & Ptr & A & Grow & Name & Addr & Width & _ & Ready & Others & Peers).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom & _ & Byte & _).
assert(Old:forall b n x,instance_segments outer b n ->contained_word b n x ->memory mid x=memory s x).
{ intros b n x Seg Cell;apply Keep;pose proof(row_segments_below s hp outer b n Row Seg);unfold contained_word in Cell;lia. }
assert(Q:root_known_empty mid(table_address outer) \/resident_table_query(table_address outer)next(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)).
{ destruct Query as[Z|Q].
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
destruct(registered_publication_frames_peer mid t next log outer src prior key
(raise_row_bound mid hp next outer(truncate_row_segments s mid hp outer Row Dom Byte Old)ltac:(lia))
Ptr(proj2 Grow)Bound ltac:(rewrite G by(cbn;tauto);exact J)ltac:(rewrite G by(cbn;tauto);exact Cap)
Outside Q(mapped_preserved _ _ _ _ Alloc M)ltac:(unfold has_word;rewrite Loc by discriminate;exact T)
ltac:(unfold has_word;rewrite Loc by discriminate;exact K)ltac:(rewrite Addr;exact Name)Src Empty Apart Inside ltac:(pose proof(Bounds _ _ Log);lia)Width
(owned_terminal_segments s mid hp outer _ _ Row Dom Old Owned)Run)as(top & row & P & Align & Size & Id & R & O & I & W & Linked & E & Out & Pair).
destruct(returning_local_call mid t None _ _ Run)as(fn & ls & rt & rv & fin & _ & _ & _ & Locals).
exists top,row,src;refine(conj Addr(conj Width(conj P(conj Align(conj _(conj Id(conj R(conj O(conj I(conj W(conj Linked(conj E(conj Out(conj Inside(conj Pair _)))))))))))))));[lia|].
split;[unfold has_word;rewrite Locals,Addr;exact Name|intros k Ne;rewrite Locals;apply Loc;exact Ne].
Qed.
End Qdk2.

Module Qdk3.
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
Import QaA QcmM QcmL QfE QT Qah QU Qbb QaE Qrt Qbc QbsZ QQ QJ QaAG Qau8 QIk QaH QN Qar QtD QxA Qdk2 QwR QA8.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.
Local Abbreviation js:=(function_body guestFn_jset).



Theorem miss_ordered {F}(s t:state 64 F)tx hp log buf r prior addr key ret:
mapped s ->transaction_storage_directory s tx hp log buf r prior ->
has_word s(strlit "outer")(table_address r) ->has_word s(strlit "addr")addr ->
storage_query_at s hp r addr ->has_word s(strlit "key")key ->
eval s storage_selection_guard=Some(ValWord(n2w 1)) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
ordered_journal_updates storage_selection_and_write s log.
Proof.
intros M Dir T K Query KV Guard Run.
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
destruct(register_storage_miss_layout s u hp log r prior addr P [] Base Al G ltac:(intros c len [-> ->];lia)
R H Fit ltac:(pose proof(w2n_lt hp);lia) J Cap (conj eq_refl eq_refl) Query M T K O Sel)
as(top & row & src & Created & _ & Ptr & _ & Grow & _ & _ & _ & _ & _ & Ready & _ & _ & _ & _ & Name & _).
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
End Qdk3.

Module Qa4k.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qp5 QmL QFl Qas QU QpJ QoW QaE Qrt QiL Qxp QwI QQ Qahd Qac QaGs Qy5 QanA Qwe Qar QayY QxA QaH1 QZ QaQH QaAG Qau8 QaQ Qbiy QbzC Qam Qad Qoy QcU.
Import Qdk3 QbXt.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.

Lemma storage_early_query {F}(s:state 64 F) tx hp log kb outer registry target:
transaction_storage_directory s tx hp log kb outer registry ->w2n target<=w2n log ->
storage_query_at s hp outer target.
Proof.
intros (_ & _ & _ & Al & _ & _ & _ & _ & ((Ready & _) & Bound & _) & _) Early.
destruct Ready as(_ & Width & _ & _ & _ & _ & _ & End & pos & z & ls & free & Lay & _).
assert(Small:table_bytes outer<=60)by(unfold table_key_width in Width;intuition lia).
change journal_bytes with 16777216 in Bound.
right;eapply relative_key_query;[exact Lay|exact End|exact Al|left;lia].
Qed.

Theorem sstore_history {F}(s t:state 64 F)bs tx floor log kb address lo items hp outer registry count msg fence first owns target ret:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
selected_storage s tx floor log kb address lo items hp outer registry count ->
88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
w2n kb+128<=w2n log ->lo<=w2n hp ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/storage_query_at s hp outer target) ->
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
assert(Q:storage_query_at s hp outer target).
{ destruct(Query Miss)as[Early|Q];[exact(storage_early_query s tx hp log kb outer registry target Live Early)|exact Q]. }
pose proof(miss_ordered s t tx hp log kb outer registry target kb ret M Live Table Addr Q K Miss Run)as Updates.
destruct(storage_selection_miss_history s t bs tx hp log kb outer registry msg fence first owns count target kb ret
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
End Qa4k.

Module Qa26.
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
Import Qaw Qcb1 QbgE QbXt QbDO Qa4k QaH1 QU Qv6 QDu QFq QpJ QZ QaE QaQH QiL QQ QbL Qau8 Qbh QaH QN Qar QxA Qbiy Qad.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.




Local Lemma decided_refl (a:word 64):bool_decide(a=a)=true. Proof. apply bool_decide_spec;reflexivity. Qed.
Definition remove_address (target:table_instance) (xs:list table_instance):=
List.filter(fun q=>negb(bool_decide(table_address q=table_address target)))xs.
Lemma remove_spec target xs q:List.In q(remove_address target xs) <->
List.In q xs /\table_address q<>table_address target.
Proof.
unfold remove_address;rewrite List.filter_In,negb_true_iff;split;intros(I & E);split;try assumption.
- intro Eq;rewrite Eq,decided_refl in E;discriminate.
- destruct(bool_decide _)eqn:D;[apply bool_decide_spec in D;contradiction|reflexivity].
Qed.
End Qa26.

Module QczG.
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
Import Qaw QaA QcmI QczE QaL2 QbMB Qa26 Qa4k QaH1 QaMF QfE Qas Qah QU QDu QFq QpJ Qaq Qbb QaE QQ Qct QbQ QaH QN Qar QxA QwR Qad Qb2.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.




Import panProps.
Import Parameters.
Theorem selected_stack {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first prior kb address lo items hp outer registry count target ret ev rec:
let builder:=BuilderKeyBuffer buf in
mapped s ->floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
selected_storage s tx prior log kb address lo items hp outer registry count ->
w2n log+journal_bytes<=w2n tx ->w2n target<=w2n log ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
four_word_value s ->frame_record ev ->startup_stack s ev rec ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->startup_stack t ev rec.
Proof.
intros builder M (prev & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _)
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & PF & Cover & Choice) After Low Addr K Table Four Fr Stack Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in *.
assert(Log:owns log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof Lay as(_ & _ & _ & _ & TxEnd & FM & MF & FH & _).
assert(Room:w2n log+journal_bytes<=w2n hp)by lia.
destruct Choice as[Miss|(r & I & W & Pair)].
- destruct(outer_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
pose proof(storage_early_query s tx hp log kb outer registry target Live Low)as Q.
set(rest:=remove_address outer active).
assert(Group:reusable_instance_group s hp owns(outer::(items++rest))).
{ apply(group_sub s hp owns(items++active));[|exact Gr].
intros q [<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(remove_spec _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->table_address outer<>table_address q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I0)))]. }
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Miss in Sel;change(evaluate(storage_write_miss,s)=(None,u))in Sel.
destruct(outer_group s u hp log outer target owns (items++rest) M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log Sel)
as(h & row & src & PtrU & A & Grow & Id & Width & New & Size & Ready & Empty & Name & Loc & Gu & Nu & Keep & Rest).
assert(Stable:forall k,fixed_journal_global k ->keeps_key k after_init_name storage_write_miss=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k (_ & Closed) Checked;exact(run_keeps_key _ _ Closed (_,s)(proj1 M) Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf & Cf).
refine(value_stack u t h log src kb ret ev rec (mapped_preserved _ _ _ _ Sel M) PtrU (proj2 Grow) Ready ltac:(rewrite New;lia) ltac:(lia) Fr
(storage_miss_stack s u tx hp log kb outer registry target ev rec M Live Room Fr Stack Table Addr Sel) _
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap) Name ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Tail).
intros value Read;eapply Four;rewrite Loc in Read by discriminate;exact Read.
- destruct(Each r I)as(Tr & Earlier & Far & _).
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[storage_selection_guard evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(assignment_state _ _ _ _ Sel)as(value & E & ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(table_address r))=Some value)in E;injection E as <-.
set(u:=set_var(strlit "inner")(ValWord(table_address r))s)in *.
assert(T:has_word u(strlit "inner")(table_address r))by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:has_word u(strlit "key")kb)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
refine(value_stack u t hp log r kb ret ev rec M H Fit (truncate_row_frame s u hp r eq_refl Tr) Far Room Fr (startup_stack_frame_eq s u ev rec eq_refl Stack) _ J Cap T Ku Tail).
intros val Read;eapply Four;unfold u in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read;exact Read.
Qed.
End QczG.

Module Qb32.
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
Import QPg QaAh QFl QT QU QpJ QaT Qaq QaE Qa4 QQ QbO QaN Qct QJ Qac Qag QmC QN QEg QaF.
Import Qar.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Lemma sstore_route:exists n,dispatch_route(n2w 85)dispatcher=Some(n,Some(handler_leaf(strlit "op_sstore"))).
Proof. eexists;reflexivity. Qed.
Local Lemma sstore_fn:FLOOKUP guest_table(strlit "op_sstore")=Some([], (function_body guestFn_op_sstore,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma sstore_coupled_dispatch {F} (Q:list table_instance->state 64 F->Prop)
(Keep:forall items x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q items x ->Q items y) main(start a out:state 64 F)ev rec bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 85)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
let P:=fun z:state 64 F=>exists items,floored_rows z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\Q items z in
(forall h y r,reached main start (function_body guestFn_op_sstore)h ->
state_frame h=state_frame a ->evaluate(function_body guestFn_op_sstore,h)=(r,y) ->finish_or_error r ->
P y /\startup_stack y ev rec) ->
evaluate(frame_dispatch_call,a)=(None,out) ->P out /\startup_stack out ev rec.
Proof.
intros Site Fetch M Fe Gap Low Before After P Body Call.
set(en_d:=dispatch_entry a(n2w 85)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,state_frame y=state_frame x ->P x /\startup_stack x ev rec ->P y /\startup_stack y ev rec).
{ intros x y SF ((items & I & Qx) & St);split;[exists items;split;[exact(rows_frame_step x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After SF I)|refine(Keep items x y (or_introl SF) _ Qx);intros;rewrite (f_equal (@memory 64 _) SF:memory y=memory x);reflexivity]|].
exact(startup_stack_data x y ev rec (f_equal (@memory_globals _) SF) St). }
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->finish_or_error r ->P z /\startup_stack z ev rec).
2:{ destruct(source_work_total statement_steps frame_dispatch_call a)as(k & W).
destruct(frame_call_execution a out _ k (proj1 M) Fetch Call W)as(z & j & J & Result).
assert(Good:exists r,evaluate(dispatcher,en_d)=(r,z) /\finish_or_error r).
{ destruct Result as[(rv & Run & _)|(exn & h & Run & _)];[eexists;exact(conj Run Logic.I)|eexists;exact(conj Run eq_refl)]. }
destruct Good as(r & Run & Ok).
destruct(Transfer z r Run Ok)as((items & Live & Qz) & Stack).
assert(Post:floored_rows out bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\Q items out /\startup_stack out ev rec).
{ refine(rows_dispatch_call bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After (Q items) (Keep items) a out _ ev rec Fetch M Fe Low Gap _ Call).
intros z' r' Eval _;change(evaluate(dispatcher,en_d)=(r',z'))in Eval;rewrite Run in Eval;injection Eval as <- <-;auto. }
exact(conj(ex_intro _ items(conj (proj1 Post)(proj1(proj2 Post))))(proj2(proj2 Post))). }
intros z r Run Good.
assert(Hop:has_word en_d(strlit "op")(n2w 85)).
{ unfold has_word,en_d,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main start en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main start en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
Qed.
End Qb32.

Module Qcb2.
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
Import Qdu QaA QbsY Qb7 Qas QT QU QLv Qgn QQ Qtl Qp3 QGz QTk Qab Qhy QJ Qac QaH QN.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Q:=(@query_effect F bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Move:=(@query_frame F bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Join:=(@query_trans F bs pl rows n bo arr tx log builder msg fence first).

Variables (root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Q en t.

Lemma query_block (s t:state 64 F)key ret:
reached root start block_lookup_tail s ->RM s ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(block_lookup_frame_reached_read _ _ s t key ret Visit (proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(Move s t Tables Frame).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Ms).
pose proof(Move s mark Tables Entry)as Start.
pose proof(proj1 Start)as Tm.
assert(Tz:RM marked).
{ destruct(account_block_key_frame_k s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- exact(proj1(high_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(heap_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(query_block_mark bs pl rows n bo arr tx log builder msg fence first mark marked value Tm Tz Mm Write)as W.
pose proof(Move marked before Tz Next)as B.
pose proof(Witness before done_ ret AtWitness (proj1 B) Read)as End.
exact(Join s mark t Start (Join mark marked t W (Join marked before t B (Join before done_ t End (Move done_ t (proj1 End) Exit))))).
Qed.

Lemma query_optional (s t:state 64 F)key ret:
reached root start(function_body guestFn_get_account_optional)s ->RM s ->
account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Block Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=after_account_mark(function_body guestFn_get_account_optional)).
destruct(returning_sequence (mark_read_call 8 "addr")tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(query_mark bs pl rows n bo arr tx log builder msg fence first true s u key Tables Phase Ms Addr Mark)as(A & PhaseU).
apply(Join s u t A).
pose proof(proj1 A)as Ru.
pose proof(mark_keeps_block_key_k s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u key Addr Mark)as Au.
destruct(optional_mark_branches _ _ u t key ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(Move u t Ru Same).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Mu).
pose proof(Move u mark Ru Entry)as B.
pose proof(proj1 B)as Rm.
destruct(query_mark bs pl rows n bo arr tx log builder msg fence first false mark marked key
Rm (account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) Mm AddrM MarkM)as(C & _).
pose proof(mark_keeps_block_key_k mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_block_key_frame_k u mark bs key Entry BlockU) Mm AddrM MarkM)as BlockZ.
pose proof(query_block marked last key value AtBlock (proj1 C) BlockZ
(account_mark_keeps_bindings mark marked key AddrM MarkM) Read)as D.
exact(Join u mark t B (Join mark marked t C (Join marked last t D (Move last t (proj1 D) Exit)))).
Qed.
End Account.
End Qcb2.

Module Q3O.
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
Import Qaw Qa0n QT QU QaH0 Qv6 Qn4 Qap Qak QGZ QQ QcP Qtl Qp3 QNF Qab Qai Qaf QJ QaP Qcf Qaa QFH QaH QaQ QFw QN Qam QG QsN.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Lemma optional_growth {F}(s t:state 64 F) low ret:
code s=guest_table ->allocated_through low(globals s) ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->
allocated_through low(globals t).
Proof.
intros C Init Run;refine(returning_marked_heap_floor _ s t low ret C _ _ _ Init Run);vm_compute;reflexivity.
Qed.

Theorem optional_inner input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first L:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
inner_extended s bs pl rows n bo arr tx log builder msg fence first L ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
inner_extended t bs pl rows n bo arr tx log builder msg fence first L /\
frozen (layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L) bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Ext.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst initial D) _ _ Visit)as Code.
pose proof(own_inner_rows s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qak.declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W: returning_witness_tables(function_body guestFn_get_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\frozen O bs s u)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
split;[exact(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(owning_block_heap_frame en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
destruct(tri_optional_account_tables (function_body guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
Ms (reached_root _ _) RM Tables (fun a _=>eq_refl) BsR TxR MsgR Kp Kb Ka W Run)
as(Post & Own & Keep).
split;[exact Post|split;[|exact Keep]].
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & _ & Lim & _).
destruct(optional_growth s t (w2n hp) ret Code (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) Run)
as(stop & Ptr & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(restore_inner_rows s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B _ Own).
intros r b len a I Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(extended_row_above_block s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext
(in_or_app _ _ _(or_introl I))Seg).
unfold contained_word in Cell;lia.
Qed.
End Q3O.

Module Qa9M.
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
Import Qcb2 Q3O QbsY QaPS QT QaW QU QaH0 QnR Qap QpJ Qak QaE QGZ QiL QQ QcP Qtl Qp3 Qab Qai QgK Qaf QJ Qaa QaH QFw QN Qam QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem optional_query_effect input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
query_effect bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(query_optional bs pl rows n bo arr tx log builder msg fence first (function_body guestFn_get_account_optional) s Ms _
s t key ret (reached_root _ _) RM Kp Kb Ka Run).
intros x y rv AtW Rm Read.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
exact(query_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(returning_witness_keeps_runtime_tables input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia) Rm Sponge Nib Before Read) H Dom Be Keep).
Qed.

Lemma optional_journal_globals {F}(s t:state 64 F)r:
panSem.code s=guest_table ->evaluate(function_body guestFn_get_account_optional,s)=(r,t) ->
forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(full_globals_sound _ _ (@checked_keys_sound F key) (function_body guestFn_get_account_optional)
ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity) s t r C Run).
Qed.

Theorem optional_query_rows input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
heap_ptr_at s hp ->mutable_cells s t tx hp ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros D start Visit U P Run Time Sponge Before After key Kp Kb Ka Rows H Mutable.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst initial D) _ _ Visit)as Code.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
destruct(optional_inner input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first L
D Visit U P Run Time Sponge key Kp Kb Ka RM Ext)as((stop & old' & fresh' & warm' & New) & Et & Keep).
destruct RM as(h & old & fresh & warm & Lay).
pose proof(heap_fold s hp h H(proj1 Lay))as Eq;subst h.
pose proof Lay as(_ & _ & Lim & BT & _ & _ & _ & _ & Bs & Ts & _).
pose proof New as(Pt & _ & _ & _ & _ & _ & _ & _ & Bs' & Ts' & _).
destruct(optional_growth s t (w2n hp) ret Code (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) Run)
as(next & Ptr & Grow & _).
pose proof(heap_fold t stop next Pt Ptr)as Eq;subst next.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(query_rows_preserved s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay New Grow After Dom B _ _ _ Et Mutable _).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(optional_journal_globals s t _ Code Run);cbn;auto.
- intros a Cell;apply Keep;split;[unfold contained_word in Cell;lia|].
exists tx,72;split;[left;left;right;split;reflexivity|exact Cell].
- intros a Cell;apply Keep;split;[unfold contained_word in Cell;lia|].
exists log,journal_bytes;split;[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros r I b len a Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(extended_row_above_block s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext
(in_or_app _ _ _(or_introl I))Seg).
unfold contained_word in Cell;lia.
Qed.
Theorem optional_rows input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros D start Visit U P Run Time Sponge Before After key Kp Kb Ka Rows.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
destruct(optional_query_effect input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Ka RM)as(_ & _ & _ & _ & Keep).
destruct RM as(hp & _ & _ & _ & H & _).
exact(optional_query_rows input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp
D Visit U P Run Time Sponge Before After key Kp Kb Ka Rows H (Keep hp H)).
Qed.
End Qa9M.

Module QbDP.
Import QaGx.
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
Import Q5i QbiE QatU Qp5 Qb7 Qtw Qby Qd0 Qas QY Qah Qap QZ QuW Qdh QQ QqE QkC Qcc Qab Qai QJ QFw QN Qw5 QG QxV Qad Qgo Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Example witness_builder_keys:
keeps_key(builder_index_name true)after_builder_name after_block_read=true /\
keeps_key(builder_index_name false)after_builder_name after_block_read=true /\
keeps_key(strlit "bal_accounts")after_builder_name after_block_read=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem beacon_read_heap {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall flag,FLOOKUP(globals t)(builder_index_name flag)=FLOOKUP(globals s)(builder_index_name flag)) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,(w2n pl<=w2n a \/driver_input_word head bs pl bo a) ->w2n a+8<=w2n hp ->memory t a=memory s a) ->G t.
Proof.
intros G M Before PL B L O BA Low Ptr Pt Al Span BG TG Ac Names Dom By Preserve.
assert(Keep:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)
by(intros a Start;exact(Preserve a(or_introl Start))).
pose proof Before as(Pair & (Warm & Fields) & Early).
destruct(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head s Before)
as(h & old & fresh & warm & Lay).
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & _).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
split.
- refine(beacon_key_transfer s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm
M Pair Lay Pt Al Span BG TG Ac Names Dom By Low ltac:(lia) L _ _).
+ intros;apply Keep;lia.
+ intros a Cell;apply Keep.
* pose proof(lookup_layout_above_block s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm Lay a Cell);lia.
* exact(lookup_layout_below s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm Lay a Cell).
- pose proof(w2n_lt hp);pose proof(w2n_lt arr);split.
+ split.
* apply(message_warm_order_frame s t msg ltac:(lia));[intros a [Start Limit];apply Keep;lia|exact Warm].
* apply(transaction_field_floor_frame s t tx Fields);intros spec I;pose proof(tx_record_offsets spec I).
unfold gas_cell;apply Keep;rewrite frame_slot_offset by lia;lia.
+ intros a E;rewrite <-(Early a E);apply Preserve;[right;exact E|].
exact(driver_input_heap head s bs pl rows n bo arr tx log buf msg fence first packet stop hp(proj1 Pair) Ptr a E).
Qed.

Theorem beacon_read_witness input ctxt s0 k lower head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->reached QG.entry_call start after_block_read s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
G s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n pl ->FLOOKUP(globals head)nibble_key=Some(ValWord nib) ->
evaluate(after_block_read,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G M Site U P State PL B L O BA Low Sponge Nib Bound HeadNib Run Time.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1(proj1 State))as(hp & os & fs & ws & H & A & Hi & BT & TF & FM & MF & FH & _).
destruct(returning_witness_block_heap_effect input ctxt s0 k s t lower pl hp nib ret D Site U P Time H A ltac:(lia) Sponge Nib Bound Run)
as(top & Pt & Al & Span & BG & TG & Dom & By & Keep).
destruct witness_builder_keys as(KT & KF & KA).
refine(beacon_read_heap head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top
Ms State PL B L O BA Low H Pt Al Span BG TG _ _ Dom By _).
- exact(run_keeps_key _ _ (proj1 accounts_key_preserved)(after_block_read,s)(proj1 Ms)KA _ _ Run).
- intros [].
+ exact(run_keeps_key _ _ (proj1 system_keeps_builder_globals)(after_block_read,s)(proj1 Ms)KT _ _ Run).
+ exact(run_keeps_key _ _ (proj1 system_account_index_name)(after_block_read,s)(proj1 Ms)KF _ _ Run).
- intros a [Lo|[E|(_ & Below & Frontier & _ & Gap)]] End.
+ exact(Keep a Lo End).
+ apply Keep;[|exact End];pose proof(w2n_lt arr);destruct E as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by lia;lia.
+ destruct(returning_witness_block_heap_effect input ctxt s0 k s t lower a hp nib ret D Site U P Time H A ltac:(lia)
Frontier Nib (Gap nib HeadNib) Run)as(_ & _ & _ & _ & _ & _ & _ & _ & Same).
exact(Same a (N.le_refl _) End).
Qed.
End QbDP.

Module QbMC.
Import Qcc QcJ.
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
Import QatU Qa9M Qp5 QbDP Qb7 Qas QT QU Qap QpJ QaE QjK QGZ QQ QcP Qtl Qp3 Qab Qai QJ Qaa QN QG QdJ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Theorem beacon_optional_joint input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kbuf address lo items key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address (BuilderKeyBuffer buf) msg fence first lo items in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys(function_body guestFn_get_account_optional)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t /\R t.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Addr Run Time.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
split.
2:{ exact(optional_rows input ctxt s0 k s t ret lower bs pl rows n bo arr tx prior log kbuf address (BuilderKeyBuffer buf) msg fence first lo items
D Root U P Run Time ltac:(lia) B L key Phase Block Addr Rows). }
refine(catalog_optional bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head
(function_body guestFn_get_account_optional)s Ms _ s t key ret (reached_root _ _) Tables Phase Block Addr Run).
intros x y rv AtW Gx Read.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Root AtW)as Hit.
destruct(indexed_witness_nibble_order input ctxt s0 k x D Hit)as(bs' & nib & BG & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_block_read x D Sys
(Qaa.reached_trans _ _ _ _ _ _ Path AtW))as Eq.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Cut.
exact(beacon_read_witness input ctxt s0 k lower head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib rv
D Map Hit U P Gx PL B ltac:(lia) O BA Low Sponge Nib (Order nib(eq_trans(eq_sym Eq)Nib)) (eq_trans OriginHead(eq_trans(eq_sym Eq)Nib)) Read ltac:(lia)).
Qed.
End QbMC.

Module QbRJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QbW QaLe QT QaW QU QagS Qaq Qajv QKU QdT QQ Qp3 Qab Qai QgK Qct QJ Q7S QaH QN QG.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import list.
Import ListNotations.

Import SourceSemantics.
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Local Example query_keys:
List.forallb(fun k=>bool_decide(k=strlit "scratch_ptr") ||
call_global_check k(enabled(checked_keys k))query)frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Local Example query_scratch:arena_check ext_scratch_calls query=true.
Proof. vm_compute;reflexivity. Qed.

Theorem optional_startup_stack input ctxt s0 k en result target rv lower bs pl rows n bo arr tx log builder msg fence first ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start query en ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->account_key_phase true en tx target ->
has_word en(strlit "addr")target ->frame_record ev ->startup_stack en ev rec ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(query,en)=(Some(panSem.Return rv),result) ->lower<=clock result ->
startup_stack result ev rec.
Proof.
intros D start Map At R Phase Key Fr Live U P Run Time.
pose proof(path_mapped _ _ _ _ Map At)as M.
pose proof Live as(_ & _ & _ & base & h & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Ptr & _ & _ & _ & Bound).
refine(startup_stack_above en result ev rec (w2n ev) Fr (N.le_refl _) _ _ Live).
- intros k0 In;pose proof(proj1(List.forallb_forall _ _)query_keys k0 In)as G.
apply orb_true_iff in G as[G|G].
+ apply bool_decide_spec in G;subst k0;rewrite Ptr.
pose proof(fold_property add_arena_routine (@credit_env(scratch_value sp) _) (@extend_credit_env(scratch_value sp)(scratch_unrelated sp) _) ext_scratch_helpers ext_scratch_seed (@ext_scratch_seed_env HostMemory.HostMemory sp))as Env.
exact(credit_check_sound _ (scratch_unrelated sp) _ Env _ query_scratch en result _ M Ptr Run Logic.I).
+ exact(full_globals_sound k0 _ (@checked_keys_sound _ k0) _ G en result _ (proj1 M) Run).
- intros a A;exact(optional_high_ga input ctxt s0 k en result target rv a sp lower bs pl rows n bo arr tx log builder msg fence first
D At R Phase Key Ptr ltac:(lia) (N.le_trans _ _ _ (proj1 Fr) A) U P Run Time).
Qed.
End QbRJ.

Module QcR4.
Import Qcc QcJ.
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
Import QbMC Qp5 QmL QFl Qas QT QU Qap QpJ QaE QQ QcP Qtl Qp3 QTk Qab Qai QJ Qac Qaa QN QG QayY QaOc QdJ.
Import QaL2 QbRJ QatU Qct Qaq.
Import QaMF.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation body:=(function_body guestFn_set_storage).

Theorem sstore_lookup input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
account_key_phase true s tx target ->account_block_key s bs target ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists en fin,(four_word_value s ->four_word_value en) /\(forall ev rec,frame_record ev ->startup_stack s ev rec ->startup_stack en ev rec) /\
mapped en /\G en /\R en /\has_word en(strlit "addr")target /\
has_word en(strlit "key")kb /\has_word en(strlit "outer")address /\
evaluate(initial_inner_lookup,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map (Qaa.reached_trans _ _ _ _ _ _ Sys Path))as M.
destruct(storage_write_value_origin s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose (MoveG:=beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,state_frame y=state_frame x ->R x ->R y).
{ intros x y;exact(rows_frame_step x y bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items B L). }
destruct(beacon_optional_joint input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys (Qaa.reached_trans _ _ _ _ _ _ Path At) U P (MoveG s account Entry Tables)
(MoveR s account Entry Rows) PL B L O BA Low Sponge Order OriginHead
(account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block) Arg Read ltac:(lia))as(Ga & Ra).
exists en,fin;split;[exact Width|split].
{ intros ev rec Fr Live.
apply(startup_stack_frame_eq after en ev rec Frame).
exact(optional_startup_stack input ctxt s0 k account after target v lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev rec
D Map (Qaa.reached_trans _ _ _ _ _ _ (Qaa.reached_trans _ _ _ _ _ _ Sys Path) At)
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account (MoveG s account Entry Tables))
(account_key_phase_frame true s account tx target Entry Phase) Arg Fr
(startup_stack_frame_eq s account ev rec Entry Live) U P Read ltac:(lia)). }
refine(conj _(conj (MoveG after en Frame Ga)(conj (MoveR after en Frame Ra)
(conj Ad(conj K(conj _(conj Tail Exit))))))).
- pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal (@code 64 _) Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal (@memaddrs 64 _) Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))].
- destruct Ra as(reg & (rn & _ & _ & (hp & outer & members & _ & _ & Id & (Ts & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts Slot).
Qed.
End QcR4.

Module Qcb3.
Import SourceSemantics.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw Qp5 QaFw QbsM Qa3 Qas QY QT QU Qav QbHK QaH0 QHw Qap QpJ QZ Qak QWH Qgn QaE QaD QQ Qcc Qtl Qa2 Qab Qai Qbd QSt QJ QbL Qcf Qjm Qaa Q81 QaH QN Qam Qar QG QaLc Qafd QaJ Qad Qbe Qd4 Qb2 Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Lemma original_index_key {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
linked_block_index s bs ->
(w2n key+20<=w2n bs \/ (w2n heap_limit<=w2n key /\ w2n key+20<=dimword 64)) ->
account_block_key s bs key.
Proof.
intros RM Index [Low|High];[right|left;exact(conj Index High)].
destruct RM as(hp & old & fresh & warm & H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
destruct Index as(hb & b & Hb & Sb & Rb & Wb).
unfold heap_ptr_at in Hb;rewrite H in Hb;injection Hb as <-.
assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_ & Len & _).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(represents_block_row s base)specs items ->List.In spec specs ->
leaf_table_slot s base(record_offset spec)(table_address q) ->truncate_row s hp q ->table_bytes q=20 ->first_read_key hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(row_binding_member s base specs items spec Re In)as(pr & actual & po & Eq & Sa0 & _).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready & Away).
assert(Same:q=actual)by(apply(reusable_address_unique s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O (or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
exists hp,b;split;[exact H|split;[exact Sb|split;[exact Rb|split;[exact Wb|]]]].
apply(Carry bs (block_rows++[account_index_table]) old account_index_table b);[intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact Sb|exact Rb|exact Wb].
Qed.
Lemma original_mark_index {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
account_block_key s bs key ->mapped s ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
linked_block_index t bs.
Proof.
intros RM [(Index & High & Fit)|Low] M Addr Run.
- exact(proj2(high_block_read_mark s t bs pl rows n bo arr tx log builder msg fence first key ret RM Index High Fit M Addr Run)).
- exact(proj2(heap_block_read_returns_index s t bs pl rows n bo arr tx log builder msg fence first key ret RM Low M Addr Run)).
Qed.
Theorem storage_witness_index input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
let X:=storage_read_regions s bs pl rows n bo arr tx log builder msg fence first L in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n pl ->
storage_cache_sites s X ->evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
linked_block_index s bs ->linked_block_index t bs.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time Index.
pose proof Rs as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
destruct RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Limit & BT & TF & FM & MF & FH & _ & _ & Block & _ & _ & Group & _).
assert(LowPl:sourceBase<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia).
assert(Low:sourceBase<=w2n hp)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(declaration_domain guestAst _ s0 Decl)).
pose proof(declaration_base _ _ _ Decl)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(returning_marked_heap_floor after_storage_mark s t(w2n hp)ret (proj1 Ms) eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top & P & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
destruct Index as(hb & b & Hb & Sb & Rb & Wb).
unfold heap_ptr_at in Hb;rewrite H in Hb;injection Hb as <-.
destruct(row_binding_member s bs (block_rows++[account_index_table]) old account_index_table Block
ltac:(apply in_or_app;right;left;reflexivity))as(pr & actual & po & Eq & Sa & _).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
assert(Same:b=actual)by(apply(reusable_address_unique s hp hp b actual(proj1 Rb)(proj1(proj1 Group actual I)));clear -Sb Sa;change (leaf_table_slot s bs 72 (table_address actual)) in Sa;pose proof(proj2 Sb);pose proof(proj2 Sa);congruence).
subst actual.
assert(Live:storage_live_row s bs pl rows n bo arr tx log builder msg fence first L b).
{ exists hp,old,fresh,warm;split;[exact Lay|split;[exact Ext|apply in_or_app;now right]]. }
assert(Pl88:88<=w2n pl)by(unfold sourceBase in LowPl;lia).
assert(Keep:forall base len a,X base len ->contained_word base len a ->
88<=w2n base ->24<=len ->w2n base+len<=w2n hp ->w2n pl<=w2n a ->memory t a=memory s a).
{ intros base len a Part C B Sz Max Lw.
apply(storage_suffix_input_word input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia) ltac:(lia));[exists base,len;auto|exact Cache|exact Run|exact Time]. }
assert(Row:forall base len a,instance_segments b base len ->contained_word base len a ->memory t a=memory s a).
{ intros base len a Sg C.
assert(Fp:wit_footprint s bs pl rows n bo arr tx log builder msg fence first kbuf a).
{ right;right;right;right;exists b,base,len;split;[left;exists hp,old,fresh,warm,L;split;[exact Lay|split;[exact Ext|apply in_or_app;now right]]|auto]. }
pose proof(rollback_footprint_above_block s bs pl rows n bo arr tx log builder msg fence first kbuf a
(ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay)))) ltac:(lia) Fp)as B.
destruct(live_row_bounds s bs pl rows n bo arr tx log builder msg fence first kbuf hp b base len H
ltac:(destruct Live as(h & os & fs & ws & Data);left;exists h,os,fs,ws,L;exact Data) Sg)as(Lb & Sz & Hi).
apply(Keep base len a);[left;right;right;right;right;exists b;auto|exact C|exact Lb|exact Sz|exact Hi|lia]. }
exists top,b;split;[exact P|split].
- unfold leaf_table_slot,gas_cell;rewrite D.
pose proof(w2n_lt hp);rewrite (Keep bs 80 (bs+n2w 72)%w);[exact Sb|left;left;auto|unfold contained_word;rewrite frame_slot_offset by lia;lia|lia|lia|lia|rewrite frame_slot_offset by lia;lia].
- split;[|exact Wb];split;[|exact(proj2(truncate_row_segments s t hp b Rb D Byte Row))].
destruct(proj1 Rb)as(B & Width & Wide & Rep).
split;[exact B|split;[exact Width|split;[exact Wide|]]].
exact(reusable_contents_frame s t hp top _ _ _ (table_lanes b)_ Rep (proj1 Span)Width eq_refl D Byte Row).
Qed.
End Qcb3.

Module QayE.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qbl QJY QaKy QkD QT QtU QuM QgO QlH Qan Qac QkA QN Qa7.
Open Scope N_scope.
Import string.
Import Ast.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Definition prefix_call f:=List.existsb(fun n=>bool_decide(f=n))
(List.map strlit ["stack_pop";"u256_to_be32";"is_warm_storage_key";"charge_gas"]) || arithmetic_reader 8 f.
Definition warm_branch(p:prog 64):=match p with
|Seq (If _ (Call _ f _) Skip) _=>bool_decide(f=strlit "warm_storage_key")
|_=>false end.
Definition warm_phrase:=Eval vm_compute in match first_mark_before_call warm_branch (strlit "warm_storage_key")
opcode with Some p=>p|None=>Skip end.
Local Example warm_checked:contextual_prefix_check (fun _=>false) warm_branch prefix_call opcode=true.
Proof. vm_compute;reflexivity. Qed.

Theorem sstore_before_warm {F}(h x:state 64 F)(P:state 64 F->Prop)site args:
code h=guest_table ->P(state_frame h) ->
lexical_frame_calls opcode h P prefix_call ->
lreach opcode h site x ->calls_here site(strlit "warm_storage_key")args ->
P(state_frame x).
Proof.
intros C Init Calls At Here.
destruct(first_mark_run warm_branch (strlit "warm_storage_key") opcode
warm_phrase h x site args eq_refl At Here)as(mid & Prefix & Rest).
pose proof(lexical_prefix_state_frame _ h P (fun _=>false) warm_branch prefix_call _ _ _ _ C
ltac:(intros p Bad;discriminate) Calls Prefix warm_checked (lr0 _ _) Init)as Ready.
unfold warm_phrase in Rest.
apply lreach_seq_inv in Rest;destruct Rest as[[-> _]|[Branch|(z & _ & Later)]].
- contradiction.
- apply lreach_if_inv in Branch;destruct Branch as[[-> _]|(w & _ & B)];[contradiction|].
destruct(negb _)in B.
+ destruct(call_leaf _ _ _ _ _ B)as(_ & ->);exact Ready.
+ exfalso;refine(ncall_reach _ _ _ _ _ _ _ B Here);vm_compute;reflexivity.
- exfalso;refine(ncall_reach _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity.
Qed.

Definition original_calls f:=prefix_call f || bool_decide(f=strlit "warm_storage_key").
Definition original_binding:=bind_key(strlit "original").
Definition original_phrase:=Eval vm_compute in match first_mark_before_call original_binding (strlit "get_storage_original")
opcode with Some p=>p|None=>Skip end.
Local Example original_checked:contextual_prefix_check (fun _=>false) original_binding original_calls opcode=true.
Proof. vm_compute;reflexivity. Qed.
Theorem sstore_before_original {F}(h x:state 64 F)(P:state 64 F->Prop)site args:
code h=guest_table ->P(state_frame h) ->
lexical_frame_calls (function_body guestFn_op_sstore) h P original_calls ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage_original")args ->
P(state_frame x) /\site=original_phrase.
Proof.
intros C Init Calls At Here.
destruct(first_mark_run original_binding (strlit "get_storage_original") (function_body guestFn_op_sstore)
original_phrase h x site args eq_refl At Here)as(mid & Prefix & Rest).
pose proof(lexical_prefix_state_frame _ h P (fun _=>false) original_binding original_calls _ _ _ _ C
ltac:(intros p Bad;discriminate) Calls Prefix original_checked (lr0 _ _) Init)as Ready.
unfold original_phrase in Rest.
apply lreach_deccall_inv in Rest;destruct Rest as[[-> ->]|(b & ls & rt & v & u & _ & _ & _ & _ & Later)].
- split;[exact Ready|reflexivity].
- exfalso;refine(ncall_reach _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity.
Qed.
End QayE.

Module QaNr.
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
Import QayE QT QU QtU QuM QlH Qan QJ QN Qa7.
Import Quj.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Definition current_phrase:=match original_phrase with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition read_args:list(exp 64):=[Var Local(strlit "target");Var Local(strlit "key")].

Lemma sstore_current_site {F}(h x:state 64 F)site args:
lreach opcode h site x ->calls_here site(strlit "get_storage")args ->
site=current_phrase /\
exists prior p ls rt v z,lreach opcode h original_phrase prior /\
calls_here original_phrase(strlit "get_storage_original")read_args /\
QJ.entry_call prior(strlit "get_storage_original")read_args p ls rt /\
evaluate(p,set_locals ls(dec_clock prior))=(Some(panSem.Return v),z) /\
x=set_var(strlit "original")v(set_locals(locals prior)z).
Proof.
intros At Here.
destruct(first_mark_run original_binding (strlit "get_storage") opcode
original_phrase h x site args eq_refl At Here)as(mid & Prefix & Rest).
unfold original_phrase in Rest.
apply lreach_deccall_inv in Rest;destruct Rest as[[-> _]|(b & ls & rt & v & u & En & Call & _ & _ & Later)].
{ destruct Here as[Bad _];discriminate. }
apply lreach_deccall_inv in Later;destruct Later as[[-> ->]|(p & l & r & w & z & _ & _ & _ & _ & Next)].
- split;[reflexivity|exists mid,b,ls,rt,v,u].
split;[exact(caller_path_lexical _ _ _ _ _ Prefix)|].
split;[split;reflexivity|exact(conj En(conj Call eq_refl))].
- exfalso;refine(ncall_reach _ _ _ _ _ _ _ Next Here);vm_compute;reflexivity.
Qed.

Lemma current_address_entry {F}(x:state 64 F)target args p ls rt:
code x=guest_table ->has_word x(strlit "target")target ->
calls_here current_phrase(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
p=(function_body guestFn_get_storage) /\has_word(set_locals ls(dec_clock x))(strlit "addr")target.
Proof.
intros C T [_ <-] (vs & A & L & _).
change(OPT_MMAP(eval x)[Var Local(strlit "target");Var Local(strlit "key")]=Some vs)in A.
unfold has_word in T;cbn[OPT_MMAP eval]in A;rewrite T in A.
destruct(FLOOKUP(locals x)(strlit "key"))as[key|]eqn:K;rewrite ?K in A;try discriminate A.
injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_storage")=
Some([(strlit "addr",One);(strlit "key",One)],((function_body guestFn_get_storage),Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
split;[reflexivity|unfold has_word;cbn[set_locals locals ZIP map fst];lk;reflexivity].
Qed.
End QaNr.

Module QcmN.
Import Qar Qcc QcJ.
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
Import QRH QkM Qa5H Qp5 QmL QFl QbnB Q1e QaQL QaFw Qas QT QU Qap QpJ QaE QjK QQ Qa6 Qtl QTk Qab Qai QSt QfH QJ Qc9 Qac Qaa QN QG Qaz QaOg Qbv QdJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem original_read_joint {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
account_block_key c bs addr ->
(forall before last,reached original c after_storage_mark before ->has_word before(strlit "addr")addr ->
cache_prefix before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(after_storage_mark,before)=(Some(panSem.Return v),last) ->
clock t<=clock last ->G last /\R last) ->
G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->G t /\R t.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,state_frame y=state_frame x ->G x /\R x ->G y /\R y).
{ intros x y Eq (Gx & Rx);split.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(original_read_split original c c t addr v (reached_root _ _) (proj1 M) Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(Move c t Frame(conj Gc Rc)).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk & Rk).
pose proof(storage_block_preserves head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark) After (account_block_key_frame_k c mark bs addr Entry Key) Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
apply(Move done_ t Exit).
pose proof(block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value
(cache_frame_eq c mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(account_block_key_frame_k c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark) K Write)as Ck.
apply(Witness before done_ AtWitness Ab (cache_frame_eq marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck) Gb Rb Read).
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(child_exit_clock _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.
Theorem beacon_get_storage_original input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys original c ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
account_block_key c bs addr ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items item ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
apart_from (storage_input_prefix pl) item ->
G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->G t /\R t.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep HeadNib InputGap Gc Rc Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(original_read_joint head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb
(path_mapped _ _ _ _ Map Root) Addr Sk KeyOrd PL Gap After O BA Low Cache Key _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as Proj.
destruct Proj as(_ & _ & _ & nib & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
refine(storage_witness_joint input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge (eq_trans Eq Nib) (Order nib Nib) (eq_trans HeadNib Nib) _ _ Read End).
- destruct KeyOrd;lia.
- apply(cache_sites_from_owned_storage input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready InputGap).
rewrite Read;exact End.
- apply(cache_sites_from_owned_storage input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(storage_cache_gap_at before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End QcmN.

Module QaOk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qbl QayE Qan3 QT QsY Qvv Qaj Quj QkO QQ Qa9 QhH Qan QJ QN QaU Qa7 QeK Qaz Qbv.
Open Scope N_scope.
Import extra.
Local Opaque evaluate guest_table guestAst.


Import ListNotations.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Local Lemma any_pop_call {F}(s:state 64 F) b ls rt v z ev args:code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
QJ.entry_call s(strlit "stack_pop")args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
globals z=globals s /\memaddrs z=memaddrs s /\be z=be s /\code z=code s /\forall a,a<>(ev+n2w 16)%w ->memory z a=memory s a.
Proof.
intros C Ev En Run.
pose proof(QkO.lookup_body s _ _ _ _ _ _ _ _ C En pop_lookup)as ->.
pose proof Run as Run';cbn[function_body guestFn_stack_pop body]in Run'.
destruct(returned_decl _ _ _ _ _ _ _ Run')as(sv & _ & Read & _ & _).
destruct(ld1 _ _ sv Read)as(ad & _ & ->).
destruct(stack_pop_frame(set_locals ls(dec_clock s))z ev(match memory s ad with Word w=>w end)v Ev ltac:(change(eval(set_locals ls(dec_clock s))(gas_load(strlit "ev")16)=Some(Val(memory s ad)))in Read;rewrite Read;destruct(memory s ad);reflexivity)Run)as(Gz & _ & Mz).
destruct(evaluate_invariants _ _ _ _ Run)as(Dz & _ & Bz & _).
repeat split;try assumption;try exact(evaluate_code_invariant _ _ _ _ Run).
Qed.

Definition sstore_stack_cells(ev a:word 64):=
a=(ev+n2w 16)%w \/a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w.

Theorem prefix_effect {F}(h x z:state 64 F) ev kb bs site f args body ls rt v:
mapped h ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
w2n kb+32<=scratchStart ->w2n(block_key_address bs)+52<=dimword 64 ->
lreach opcode h site x ->calls_here site f args ->prefix_call f=true ->
QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) ->
globals z=globals x /\
((forall a,~sstore_stack_cells ev a -> memory z a=memory x a) \/
unchanged_around_bytes x z(w2n kb)32 \/unchanged_around_bytes x z(w2n(block_key_address bs))52).
Proof.
intros M Key Fit Room At Here Allow En Run Ex Sk.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
unfold prefix_call in Allow;apply orb_true_iff in Allow as[Names|Read].
2:{ destruct En as(vs & _ & Lk & _);rewrite C in Lk.
pose proof(arithmetic_reader_sound 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x)) z _ C Run)as Eq.
split;[exact(f_equal snd Eq)|left;intros a _;rewrite(f_equal fst Eq:memory z=memory x);reflexivity]. }
apply existsb_exists in Names as(q & I & E);apply bool_decide_spec in E;subst q.
cbn[List.map List.In]in I;destruct I as[<-|[<-|[<-|[<-|[]]]]].
- destruct(any_pop_call x body ls rt v z ev args C Ex En Run)as(G & _ & _ & _ & W).
split;[exact G|left;intros a N;apply W;intro Eq;apply N;now left].
- destruct(storage_key_around guestFn_op_sstore h x z site args body ls rt _ kb
(or_intror(or_introl eq_refl))(proj1 M)Key Fit At Here En Run Logic.I)as(G & W).
split;[exact G|right;now left].
- pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C Sk Room Run)as(G & _ & _ & _ & W & _).
split;[exact G|right;right;exact W].
- pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En Qvv.charge_lookup)as ->.
destruct(charge_gas_frame (set_locals ls(dec_clock x))z ev v Ex Run)as(G & W).
split;[exact G|left;intros a N;apply W;intro Eq;apply N;right;auto].
Qed.
End QaOk.

Module QaO6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaC7 QaDP QaOk QZ Qaq QzU Qef Qa6 Qa9 QaH QN Qaz Qae.
Open Scope N_scope.
Import extra.
Local Opaque evaluate guest_table guestAst.


Import ListNotations.

Lemma stack_cells_high ev a:
frame_record ev ->sstore_stack_cells ev a -> w2n heap_limit<=w2n a.
Proof.
intros (Start & Top & _) [->|[->| ->]];change scratchStart with (w2n heap_limit)in Start;
change scratchEnd with 2965299200 in Top;
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma sstore_links_step {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev (kb:word 64) a b:
frame_record ev ->88<=w2n kb ->w2n kb+128<=w2n bs ->storage_key_order bs tx ->
linked_driver_memory x bs pl rows n bo arr tx log builder msg fence first ev a b ->
runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first ->
memaddrs z=memaddrs x ->be z=be x ->
((forall addr,~sstore_stack_cells ev addr ->memory z addr=memory x addr) \/
unchanged_around_bytes x z(w2n kb)32 \/unchanged_around_bytes x z(w2n(block_key_address bs))52) ->
exists c d,linked_driver_memory z bs pl rows n bo arr tx log builder msg fence first ev c d.
Proof.
intros Fr Lo Hi Order Links Rz D B Effect.
pose proof Links as(Rx & (hp & Car) & L).
destruct Effect as[Stack|[Key|Sk]].
- pose proof(linked_cold x bs pl rows n bo arr tx log builder msg fence first ev kb a b Links Lo Hi)as Q.
assert(Safe:forall p,QaC7.link_cell msg ev p ->~sstore_stack_cells ev p).
{ intros p Link Bad.
pose proof(QaC7.link_bounds x bs pl rows n bo arr tx log builder msg fence first ev kb Rx Fr Lo Hi p Link)as(_ & Bound).
destruct Fr as(_ & Top & _);change scratchEnd with 2965299200 in Top.
destruct Bad as[->|[->| ->]];rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(QaC7.cold_step bs msg ev kb Lo Hi x z (sstore_stack_cells ev) Q D B Stack Safe (fun p H=>or_introl(stack_cells_high ev p Fr H)))as(fl & a' & b' & New & _).
exists a',b';split;[exact Rz|split;[now exists fl|]].
exact(QaC7.links_keep msg ev x z L(fun p Link=>Stack p(Safe p Link))).
- pose proof(linked_cold x bs pl rows n bo arr tx log builder msg fence first ev kb a b Links Lo Hi)as Q.
set(W:=fun p:word 64=>~(w2n p+8<=w2n kb \/w2n kb+32<=w2n p)).
assert(Safe:forall p,QaC7.link_cell msg ev p ->~W p).
{ intros p Link Bad;apply Bad;right.
pose proof(QaC7.link_bounds x bs pl rows n bo arr tx log builder msg fence first ev kb Rx Fr Lo Hi p Link).
destruct Order;lia. }
destruct(QaC7.cold_step bs msg ev kb Lo Hi x z W Q D B (fun p N=>Key p(NNPP _ N)) Safe (fun p H=>or_intror H))as(fl & c & d & New & _).
exists c,d;split;[exact Rz|split;[now exists fl|]].
exact(QaC7.links_keep msg ev x z L(fun p Link=>Key p(NNPP _ (Safe p Link)))).
- destruct(key_buffer_child_rows x z bs pl rows n bo arr tx log builder msg fence first ev hp a b Rx Car L Fr Order D B Sk)as(New & Lz).
exists a,b;split;[exact Rz|split;[now exists hp|exact Lz]].
Qed.
End QaO6.

Module Qbqb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw Qa3 QY QT QU QZ QaD QQ Qa2 QhL QbL QkB Qbh QaH QN Qam Qar Qke QaJ Qbe QaS.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Theorem storage_set_keeps_read_indexes {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->read_indexes s bs tx ->(gas_cell s tx 24=Word tab \/gas_cell s msg 160=Word tab) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->read_indexes t bs tx.
Proof.
intros Tables Idx Field M T K V Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
assert(Member:exists r,List.In r((old++fresh)++warm) /\table_address r=tab /\table_bytes r=52).
{ destruct Field as[Field|Field].
- set(spec:=Build_record_table 24 52 56 32).
assert(Mem:List.In spec tx_rows)by(right;right;left;reflexivity).
destruct(row_binding_member s tx tx_rows fresh spec Tx Mem)as(pre & r & post & Ef & ((_ & Cell) & Size & _)).
exists r;split;[apply in_or_app;left;apply in_or_app;right;rewrite Ef;apply in_elt|].
change(gas_cell s tx 24=Word(table_address r))in Cell;split;[congruence|exact Size].
- set(spec:=Build_record_table 160 52 56 4).
assert(Mem:List.In spec message_access_rows)by(right;left;reflexivity).
destruct(row_binding_member s msg message_access_rows warm spec Warm Mem)as(pre & r & post & Ef & ((_ & Cell) & Size & _)).
exists r;split;[apply in_or_app;right;rewrite Ef;apply in_elt|].
change(gas_cell s msg 160=Word(table_address r))in Cell;split;[congruence|exact Size]. }
destruct Member as(r & Ir & <- & Size).
destruct(proj1 Group r Ir)as(Ready & Away).
destruct(setter_layout_globals s t hp ret M H Al Lim Run)as(_ & stop & Hp & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(reusable_set_segment s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,message_table_regions bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->gas_cell t base off=gas_cell s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L & Le & End);unfold gas_cell.
apply(W base len _ L Le End (proj1(apart_as_segments _ _)Away base len Own));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
apply(read_indexes_transfer s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Idx H Hp (proj1 Span)Dom Byte).
- apply(Record tx 72);[left;right;auto|lia].
- apply(Record bs 80);[left;left;left;auto|lia].
- intros base off q Which Slot Row _ b len a Seg C.
assert(Find:forall rw rs items base, (forall i,List.In i items ->List.In i((old++fresh)++warm)) ->List.Forall2(represents_block_row s base)rs items ->List.In rw rs ->
leaf_table_slot s base(record_offset rw)(table_address q) ->List.In q((old++fresh)++warm) /\table_bytes q=record_key_size rw).
{ intros rw rs items owner Side Bind Member QS.
destruct(row_binding_member s owner rs items rw Bind Member)as(p & actual & z & Eq & ((_ & Sc) & Wi & _)).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
assert(q=actual)by(apply(reusable_address_unique s hp hp q actual(proj1 Row)(proj1(proj1 Group actual I)));pose proof(proj2 QS);congruence).
subst actual;auto. }
assert(Q:List.In q((old++fresh)++warm) /\table_bytes q=20).
{ destruct Which as[(-> & ->)|(-> & ->)].
- apply(Find account_index_table _ old bs ltac:(intros;apply in_or_app;left;apply in_or_app;auto) Block);[apply in_or_app;right;left;reflexivity|exact Slot].
- apply(Find (Build_record_table 8 20 24 32) _ fresh tx ltac:(intros;apply in_or_app;left;apply in_or_app;auto) Tx);[left;reflexivity|exact Slot]. }
destruct Q as(Iq & Width).
assert(Ne:table_address r<>table_address q)by(intro Eq;pose proof(reusable_address_unique s hp hp r q Ready(proj1 Row)Eq)as ->;change(table_bytes q=52)in Size;lia).
pose proof Row as((Base & Wi & Str & Rep) & _);destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(L & N & End).
exact(W b len a L N End (proj1(apart_as_segments _ _)(proj2 Group r q Ir Iq Ne)b len Seg)C).
Qed.
End Qbqb.

Module QbRK.
Import Quj.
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
Import Qdu Qbqb Qgh Qc5 QY QT QvB QU Qqq QcS Qsj QsY Qxc Qaq QzU QQ Qa6 Qg0 Qat QaB QaOa QhL Qg2 Qac QbE QaH QN Qar Qaz Qbv QzP QaJ Qbe QaS Qau.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

 
Lemma warm_storage_indexes {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v:
mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_access_rows c fl ev a b ->child_message_links c ev msg ->storage_key_order bs tx ->
runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first ->
read_indexes c bs tx ->evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
read_indexes t bs tx.
Proof.
intros M Fr Ev Sk Car Links Order Rx Idx Run.
pose proof(proj1 M)as C.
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
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
assert(Final:state_frame(leave_local c u1(strlit "k"))=state_frame u2).
{ change(state_frame u1=state_frame u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _ <-;reflexivity. }
apply(read_indexes_state_frame u2 _ bs tx Final).
refine(storage_set_keeps_read_indexes e u2 bs pl rows n bo arr tx log builder msg fence first tab _ _ v2 Re _ _ Me T K V Run2).
- apply(read_indexes_state_frame z1 e bs tx eq_refl).
exact(read_indexes_key_copy c1 z1 bs pl rows n bo arr tx log builder msg fence first Rc1
(read_indexes_state_frame c c1 bs tx eq_refl Idx)(proj1 Order)(proj2 Order)G1 D1 B1 U1).
- right;rewrite <-Tb;exact Field.
Qed.

Lemma transaction_storage_indexes {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
read_indexes s bs tx ->mapped s ->has_word s(strlit "k")key ->
evaluate(mark_read_call 24 "k",s)=(None,t) ->read_indexes t bs tx.
Proof.
intros G Idx M Key Run.
set(row:=Build_record_table 24 52 56 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t (record_offset row) "k" tx (table_address item)key (proj1 M) TG Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).

assert(SlotE:gas_cell en tx (record_offset row)=Word(table_address item))by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
apply(read_indexes_state_frame fin t bs tx Exit).
exact(storage_set_keeps_read_indexes en fin bs pl rows n bo arr tx log builder msg fence first _ _ _ rv
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)
(read_indexes_state_frame s en bs tx Entry Idx)(or_introl SlotE) Me T K V Body).
Qed.
End QbRK.

Module QaXK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QRH QkM Qp5 QmL Qa8e QayE QaOk QaO6 QFl QbDI Qas QT QaW Qqq QsY QpJ Qaq QkO QaE QgO Qef QQ Qa6 Qtl QTk Qab Qan Qac Qag QN Qa7 Qaz Qbv Qae.
Import Qa9 QJ.
Import QhL QbRK Qg2.
Open Scope N_scope.
Import extra.
Local Opaque evaluate guest_table guestAst.


Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev") 8)(function_body guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem sstore_prelude_sites {F}(head h:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
G h ->R h ->cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
(forall x site args,lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage_original")args ->
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory h ptr) /\
G x /\R x /\cache_prefix x ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
(forall addr,account_block_key h bs addr ->account_block_key x bs addr) /\site=original_phrase) /\
(forall x site args body ls rt v z,lreach opcode h site x ->calls_here site(strlit "warm_storage_key")args ->
QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->(G z /\R z) /\(read_indexes x bs tx ->read_indexes z bs tx) /\
(exists c d,linked_driver_memory x bs pl rows n bo arr tx log builder msg fence first ev c d)).
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low All Gh Rh Ch.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(P:=fun u:state 64 F=>(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory u ptr=memory h ptr) /\
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\G u /\R u /\
cache_prefix u ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
forall addr,account_block_key h bs addr ->account_block_key u bs addr).
assert(Move:forall u z,state_frame z=state_frame u ->P u ->P z).
{ intros u z Eq (Sl & E & Gu & Ru & Cu & K).
split;[rewrite (f_equal (@memory 64 _) Eq:memory z=memory u);exact Sl|].
split;[rewrite (f_equal (@globals 64 _) Eq:globals z=globals u);exact E|].
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u z Eq Gu)|].
split;[exact(rows_frame_step u z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Ru)|].
split;[exact(cache_frame_eq u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)|].
intros addr A;exact(account_block_key_frame_k u z bs addr Eq(K addr A)). }
assert(Initial:P h)by(split;[intros;reflexivity|exact(conj Ev(conj Gh(conj Rh(conj Ch(fun addr A=>A)))))]).
set(Q:=fun u:state 64 F=>P u /\exists c d,linked_driver_memory u bs pl rows n bo arr tx log builder msg fence first ev c d).
assert(MoveQ:forall u z,state_frame z=state_frame u ->Q u ->Q z).
{ intros u z Eq (Prior & c & d & L).
split;[exact(Move u z Eq Prior)|exists c,d].
exact(linked_driver_same_data u z bs pl rows n bo arr tx log builder msg fence first ev c d
(f_equal (@memory_globals _) Eq)(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq)L). }
assert(Qh:Q h)by(split;[exact Initial|now exists a,b]).
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
assert(PrefixSlab:forall (u z:state 64 F),
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory u ptr=memory h ptr) ->
((forall ptr,~sstore_stack_cells ev ptr ->memory z ptr=memory u ptr) \/
unchanged_around_bytes u z(w2n kb)32 \/unchanged_around_bytes u z(w2n(block_key_address bs))52) ->
forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory z ptr=memory h ptr).
{ intros u z Prior [S|[W|W]] ptr L H;rewrite <-(Prior ptr L H).
- apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- apply W;right;lia.
- apply W;left;destruct Order;lia. }
assert(Calls:lexical_frame_calls opcode h Q prefix_call).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(MoveQ (state_frame u) u eq_refl Pre)as((Sl & E & Gu & Ru & Cu & K) & c & d & Lu).
destruct(prefix_effect h u z ev kb bs q f argv bdy ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
Visit Call Allowed En Run E (All q u Visit))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Visit))as Mu.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u z
prior kbuf address lo items kb Mu Gu Ru KeyHead K88 Kpl Order PL Gap After O BA Low Gl D B)
as(Gz & Rz & Kz & Cz).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- apply(MoveQ z (state_frame z) eq_refl).
split;[split;[exact(PrefixSlab u z Sl Eff)|]|];[exact(conj(eq_trans(f_equal (fun gs=>FLOOKUP gs(strlit "ev"))Gl)E)
(conj Gz(conj Rz(conj(Cz ws cache Cu)(fun addr A=>Kz addr(K addr A))))))|].
pose proof Rz as(_ & (_ & _ & _ & _ & _ & Tables & _) & _).
exact(sstore_links_step u z bs pl rows n bo arr tx log builder msg fence first ev kb c d Fr K88 KB Order Lu Tables D B Eff). }
assert(Whole:lexical_frame_calls opcode h P original_calls).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(Move (state_frame u) u eq_refl Pre)as(Sl & E & Gu & Ru & Cu & K).
unfold original_calls in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- destruct(prefix_effect h u z ev kb bs q f argv bdy ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
Visit Call Prefix En Run E (All q u Visit))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Visit))as Mu.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u z
prior kbuf address lo items kb Mu Gu Ru KeyHead K88 Kpl Order PL Gap After O BA Low Gl D B)
as(Gz & Rz & Kz & Cz).
+ destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
+ apply(Move z (state_frame z) eq_refl).
split;[exact(PrefixSlab u z Sl Eff)|].
split;[rewrite Gl;exact E|exact(conj Gz(conj Rz(conj(Cz ws cache Cu)(fun addr A=>Kz addr(K addr A))))) ].
- apply bool_decide_spec in Warm;subst f.
pose proof(sstore_before_warm h u Q q argv (proj1 M)(MoveQ h (state_frame h) eq_refl Qh)Calls Visit Call)as Ready.
destruct(MoveQ (state_frame u) u eq_refl Ready)as(_ & c & d & _ & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Visit))as Mu.
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mu) En wsk2_lookup)as ->.
set(en:=set_locals ls(dec_clock u))in *.
destruct(storage_warm_preserves head en z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v Mu Fr E (All q u Visit) (child_access_rows_frame u en fl ev c d eq_refl Car) L
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u en eq_refl Gu)
(rows_frame_step u en bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru) Run)
as(Wz & Gz & Rz & Kz & Cz).
apply(Move z (state_frame z) eq_refl).
split;[intros ptr Lp Up;rewrite (Wz ptr ltac:(lia) Up);exact(Sl ptr Lp Up)|].
split;[exact(eq_trans(full_globals_sound (strlit "ev") _(preserves_key_sound _ 8)_ warm_ev en z _ (proj1 Mu) Run)E)|].
split;[exact Gz|split;[exact Rz|split]].
+ exact(Cz ws cache kb(cache_frame_eq u en ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)).
+ intros addr A;exact(Kz addr(account_block_key_frame_k u en bs addr eq_refl(K addr A))). }
split.
2:{ intros u q argv bdy ls rt v z Visit Call En Run.
pose proof(sstore_before_warm h u Q q argv (proj1 M)(MoveQ h (state_frame h) eq_refl Qh)Calls Visit Call)as Ready.
pose proof(Whole q u (strlit "warm_storage_key") argv bdy ls rt Visit Call eq_refl En z v Run (proj1 Ready))as Post.
destruct(Move (state_frame z) z eq_refl Post)as(_ & _ & Gz & Rz & _).
split;[exact(conj Gz Rz)|split].
2:{ exact(proj2(MoveQ (state_frame u) u eq_refl Ready)). }
intros Iu.
destruct(MoveQ (state_frame u) u eq_refl Ready)as((_ & E & _) & c & d & Tables & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Visit))as Mu.
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mu) En wsk2_lookup)as ->.
set(en:=set_locals ls(dec_clock u))in *.
exact(warm_storage_indexes en z bs pl rows n bo arr tx log builder msg fence first ev fl c d v Mu Fr E
(All q u Visit) (child_access_rows_frame u en fl ev c d eq_refl Car) L Order
(runtime_msg_state_frame u en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Tables)
(read_indexes_state_frame u en bs tx eq_refl Iu) Run). }
intros x site args At Here.
destruct(sstore_before_original h x P site args (proj1 M)(Move h (state_frame h) eq_refl Initial) Whole At Here)as(End & Shape).
destruct(Move (state_frame x) x eq_refl End)as(Sl & _ & Gx & Rx & Cx & Kx).
split;[exact Sl|].
exact(conj Gx(conj Rx(conj Cx(conj Kx Shape)))).
Qed.

Theorem sstore_prelude {F}(head h x:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
G h ->R h ->cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage_original")args ->
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory h ptr) /\
G x /\R x /\cache_prefix x ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
(forall addr,account_block_key h bs addr ->account_block_key x bs addr) /\site=original_phrase.
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low All Gh Rh Ch.
exact(proj1(sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low All Gh Rh Ch) x site args).
Qed.
End QaXK.

Module QaSD.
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
Import Qbl QanC QayE Qdy QY QT QU QuM Qvv QZ Qaq Qjq QQ QlH Qan QJ Qag QkA QN Qa7 Qau.
Import Quj.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Lemma sstore_target {F}(h x:state 64 F)ev cm target kb:
mapped h ->frame_record ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
lreach (function_body guestFn_op_sstore) h original_phrase x ->
has_word x(strlit "target")target.
Proof.
intros M Fr Ev Kb Fit Top Away Ptr Cell L.
pose proof(proj1 M)as C.
pose proof(frame_record_room ev Fr)as(End & Lo).
change scratchEnd with 2965299200 in End.
assert(Small:scratchStart<dimword 64)by(vm_compute;reflexivity).
cbn[function_body guestFn_op_sstore body]in L.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(u & Require & L)]];[discriminate E0|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);discriminate E0|].
assert(Data:memory_globals u=memory_globals h).
{ destruct(ordinary_call_exit _ _ _ _ _ Require Logic.I)as(vs & pc & ls & rt & val & mid & Args & Look & Call & _ & ->).
rewrite C in Look.
exact(arithmetic_reader_sound 8(strlit "require_not_static")ltac:(vm_compute;reflexivity)vs pc ls rt Look(set_locals ls(dec_clock h))mid _ C Call). }
pose proof(f_equal fst Data:memory u=memory h)as Mu.
pose proof(f_equal snd Data:globals u=globals h)as Gu.
pose proof(evaluate_code_invariant _ _ _ _ Require)as Cu.
pose proof(proj1(evaluate_invariants _ _ _ _ Require))as Du.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b0 & ls0 & rt0 & v0 & z0 & En0 & Run0 & _ & _ & L)];[discriminate E0|].
destruct(pop_call u b0 ls0 rt0 v0 z0 ev (eq_trans Cu C)ltac:(now rewrite Gu) En0 Run0)as(G0 & D0 & B0 & C0 & M0).
set(x0:=set_var(strlit "kv")v0(set_locals(locals u)z0))in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b1 & ls1 & rt1 & v1 & z1 & En1 & Run1 & _ & _ & L)];[discriminate E0|].
destruct(pop_call x0 b1 ls1 rt1 v1 z1 ev (eq_trans C0(eq_trans Cu C))
ltac:(change(FLOOKUP(globals z0)(strlit "ev")=Some(ValWord ev));now rewrite G0,Gu) En1 Run1)as(G1 & D1 & B1 & C1 & M1).
change(globals z1=globals z0)in G1;rewrite G0,Gu in G1.
change(memaddrs z1=memaddrs z0)in D1;rewrite D0,Du in D1.
change(code z1=code z0)in C1;rewrite C0,Cu in C1.
assert(Keep:forall a,a<>(ev+n2w 16)%w ->memory z1 a=memory h a).
{ intros a A;rewrite M1 by exact A;change(memory z0 a=memory h a);now rewrite M0,Mu. }
set(x1:=set_var(strlit "new_value")v1(set_locals(locals x0)z1))in L.
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v2 & Ev2 & _ & L)];[discriminate E0|].
cbn[eval]in Ev2;change(FLOOKUP(globals z1)(strlit "evm_key_buf")=Some v2)in Ev2;rewrite G1,Kb in Ev2;injection Ev2 as <-.
set(x2:=set_var(strlit "key")(ValWord kb)x1)in L.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x3 & E3 & L)]];[discriminate E0|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);discriminate E0|].
destruct(u256_call x2 x3 _ _ kb (eq_trans C1 C)ltac:(unfold x2;lk;reflexivity)ltac:(lia) E3)as(G3 & D3 & B3 & C3 & L3 & M3).
assert(Mx:mapped x3).
{ split;[exact(eq_trans C3(eq_trans C1 C))|rewrite D3;change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]. }
assert(Ex:FLOOKUP(globals x3)(strlit "ev")=Some(ValWord ev))by(rewrite G3;change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));now rewrite G1).
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Px:gas_cell x3 ev 112=Word cm).
{ unfold gas_cell;rewrite M3 by(right;rewrite Off by lia;lia);change(memory z1(ev+n2w 112)%w=Word cm).
rewrite Keep;[exact Ptr|intros E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia]. }
assert(Cx:gas_cell x3 cm 32=Word target).
{ assert(A:w2n(cm+n2w 32)%w=w2n cm+32)by(rewrite frame_slot_offset by lia;reflexivity).
unfold gas_cell;rewrite M3 by(rewrite A;lia);change(memory z1(cm+n2w 32)%w=Word target).
rewrite Keep;[exact Cell|intros E;apply(f_equal w2n)in E;rewrite A,Off in E by lia;lia]. }
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v4 & Val & _ & L)];[discriminate E0|].
assert(V:[v4]=[ValWord target]).
{ apply(balance_input x3 ev cm target _ Mx Fr Ex Px Cx).
change(eval x3 balance_target=Some v4)in Val;cbn[OPT_MMAP];now rewrite Val. }
injection V as ->.
unfold has_word;lazymatch type of L with lreach ?root _ _ _ =>
rewrite(lreach_lkeep (strlit "target") root _ _ _ ltac:(vm_compute;reflexivity)L) end.
lk;reflexivity.
Qed.

Lemma sstore_address_entry {F}(x:state 64 F)target args p ls rt:
code x=guest_table ->has_word x(strlit "target")target ->
calls_here original_phrase(strlit "get_storage_original")args ->
QJ.entry_call x(strlit "get_storage_original")args p ls rt ->
p=(function_body guestFn_get_storage_original) /\has_word(set_locals ls(dec_clock x))(strlit "addr")target.
Proof.
intros C T [_ <-] (vs & A & L & _).
change(OPT_MMAP(eval x)[Var Local(strlit "target");Var Local(strlit "key")]=Some vs)in A.
unfold has_word in T;cbn[OPT_MMAP eval]in A;rewrite T in A.
destruct(FLOOKUP(locals x)(strlit "key"))as[key|]eqn:K;rewrite ?K in A;try discriminate A.
injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_storage_original")=
Some([(strlit "addr",One);(strlit "key",One)],((function_body guestFn_get_storage_original),Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
split;[reflexivity|unfold has_word;cbn[set_locals locals ZIP map fst];lk;reflexivity].
Qed.
End QaSD.

Module QbXu.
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
Import Qp5 QasU QaFw QbsM Qa3 Qas QT Qav QbHK QaH0 QHw Qap QpJ Qak QaE QQ Qcc Qab Qai QSt QJ QhL Qcf Qaa QN Qam QG QaLc Qafd QaJ Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem storage_witness_indexes input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
let X:=storage_read_regions s bs pl rows n bo arr tx log builder msg fence first L in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n pl ->
storage_cache_sites s X ->evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
read_indexes s bs tx ->read_indexes t bs tx.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time Idx.
pose proof Rs as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof RM as(hp & old & fresh & warm & H & Al & Limit & BT & TF & FM & MF & FH & _).
assert(LowPl:sourceBase<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia).
assert(Low:sourceBase<=w2n hp)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(declaration_domain guestAst _ s0 Decl)).
pose proof(declaration_base _ _ _ Decl)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(returning_marked_heap_floor after_storage_mark s t(w2n hp)ret (proj1 Ms) eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top & P & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(J:24<=journal_bytes)by(vm_compute;discriminate).
assert(Pl88:88<=w2n pl)by(unfold sourceBase in LowPl;lia).
assert(W:forall b len a,X b len ->contained_word b len a ->
88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->w2n pl<=w2n a ->memory t a=memory s a).
{ intros b len a Part C B Sz Max Lw.
apply(storage_suffix_input_word input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia) ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
assert(Keep:forall a,storage_live_cell s bs pl rows n bo arr tx log builder msg fence first L a ->memory t a=memory s a).
{ intros a I.
assert(Fp:wit_footprint s bs pl rows n bo arr tx log builder msg fence first kbuf a).
{ destruct I as[C|[C|[C|[C|(r & b & len & Rw & Sg & C)]]]];[now left|right;now left|right;right;now left|right;right;right;now left|].
right;right;right;right;exists r,b,len;split;[|auto].
destruct Rw as(h & os & fs & ws & Data);left;exists h,os,fs,ws,L;exact Data. }
pose proof(rollback_footprint_above_block s bs pl rows n bo arr tx log builder msg fence first kbuf a RM ltac:(lia) Fp)as B.
destruct I as[C|[C|[C|[C|(r & b & len & Lr & Sg & C)]]]].
+ apply(W bs 80 a);[left;left;auto|exact C|lia|lia|lia|lia].
+ apply(W tx 72 a);[left;right;left;auto|exact C|lia|lia|lia|lia].
+ apply(W msg 176 a);[left;right;right;left;auto|exact C|lia|lia|lia|lia].
+ apply(W log journal_bytes a);[left;right;right;right;left;auto|exact C|lia|lia|lia|lia].
+ destruct(live_row_bounds s bs pl rows n bo arr tx log builder msg fence first kbuf hp r b len H ltac:(destruct Lr as(h & os & fs & ws & Data);left;exists h,os,fs,ws,L;exact Data) Sg)as(Lb & Sz & Hi).
apply(W b len a);[left;right;right;right;right;exists r;auto|exact C|exact Lb|exact Sz|exact Hi|lia].
}
pose proof RM as(h & os & fs & ws & Lay).
pose proof(proj1 Lay)as H';pose proof(eq_trans(eq_sym H)H')as Eq;injection Eq as <-.
assert(Frame:forall a,undo_read_cell s bs tx msg os fs ws a ->memory t a=memory s a).
{ intros a I;apply Keep;destruct I as[C|[C|[C|(r & b & len & Ir & _ & Sg & C)]]];[now left|right;now left|right;right;now left|].
do 4 right;exists r,b,len;split;[|auto];exists hp,os,fs,ws;split;[exact Lay|split;[exact Ext|apply List.in_or_app;now right]]. }
destruct Idx as((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb).
unfold heap_ptr_at in Ha,Hb;rewrite H in Ha,Hb;injection Ha as <-;injection Hb as <-.
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply List.in_or_app;right;left;reflexivity).
destruct(undo_index_field s t bs pl rows n bo arr tx log builder msg fence first hp top os fs ws false (Build_record_table 8 20 24 32) a Lay (or_introl eq_refl) ltac:(intros;cbn;tauto) ltac:(change(8+8<=72);lia) Sa Ra (proj1 Span) D Byte Frame)as(As & Ar).
destruct(undo_index_field s t bs pl rows n bo arr tx log builder msg fence first hp top os fs ws true _ b Lay Bin ltac:(discriminate) ltac:(change(72+8<=80);lia) Sb Rb (proj1 Span) D Byte Frame)as(Bs & Br).
split;[exists top,a;exact(conj P(conj As(conj Ar Wa)))|exists top,b;exact(conj P(conj Bs(conj Br Wb)))].
Qed.
End QbXu.

Module QcR5.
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
Import QRH QkM QatU Qcb3 Qa5H Qp5 QmL QFl QbnB Q1e QaQL QbXu Qali Qas QT QU Qap QpJ QaE QjK QQ Qa6 Qtl QTk Qab Qai QSt QfH QJ Qc9 QhL Qac Qaa QN QG Qaz QaOg Qbv QdJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem beacon_original_indexes input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys original c ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
account_block_key c bs addr ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items item ->
G c ->R c ->read_indexes c bs tx ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->read_indexes t bs tx.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Idx Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 KeyOrd);lia).
assert(Move:forall x y,state_frame y=state_frame x ->G x /\R x ->G y /\R y).
{ intros x y Eq (Gx & Rx);split.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(original_read_split original c c t addr v (reached_root _ _) (proj1 M) Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(read_indexes_state_frame c t bs tx Frame Idx).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk & Rk).
pose proof(storage_block_preserves head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark) After (account_block_key_frame_k c mark bs addr Entry Key) Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
apply(read_indexes_state_frame done_ t bs tx Exit).
pose proof(path_mapped _ _ _ _ M AtMark)as Mk.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mark Gk)as Tk.
assert(Ik:read_indexes marked bs tx).
{ split.
- exact(block_mark_keeps_account_index mark marked bs pl rows n bo arr tx log builder msg fence first value Tk
(proj1(read_indexes_state_frame c mark bs tx Entry Idx)) Mk Write).
- exact(original_mark_index mark marked bs pl rows n bo arr tx log builder msg fence first addr value Tk
(account_block_key_frame_k c mark bs addr Entry Key) Mk K Write). }
pose proof(block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
(cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(account_block_key_frame_k c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark) K Write)as Ck.
pose proof(cache_frame_eq marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(child_exit_clock _ _ _ _ H)]. }
rewrite Run,Read in Bound;change(clock t<=clock done_)in Bound.
pose proof(reached_trans _ _ _ _ _ _ At AtWitness)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as Proj.
destruct Proj as(_ & _ & _ & nib & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Visit)as Eq.
assert(End:lower<=clock done_)by lia.
refine(storage_witness_indexes input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL Before After O BA Low Sponge (eq_trans Eq Nib) (Order nib Nib) _ Read End (read_indexes_state_frame marked before bs tx Next Ik)).
apply(cache_sites_from_owned_storage input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(storage_cache_gap_at before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End QcR5.

Module QbMD.
Import Qcc QcJ Qar QaFw.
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
Import QRH QkM QcmN Qp5 QmL QaXK QaSD QFl Q1e QjU Qas QY QT Qap QpJ Qaq QaE Qef QQ Qa6 Qtl QTk Qab Qai Qan QJ Qc9 Qaa QN Qa7 QG Qaz Qbv QdJ Qae.
Import QhL QcR5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Theorem beacon_sstore_original input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
apart_from (storage_input_prefix pl) cache ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage_original")args ->
QJ.entry_call x(strlit "get_storage_original")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t /\R t) /\(read_indexes x bs tx ->read_indexes t bs tx).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sstore_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache At Here)as(_ & Gx & Rx & Cx & Keys & Shape).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sstore_target h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At)as T.
destruct(sstore_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.
- exact(beacon_get_storage_original input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr (All _ _ At) Order PL Gap After O BA Low
(account_block_key_frame_k x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep HeadNib InputGap
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time).
- intros Ix.
exact(beacon_original_indexes input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr (All _ _ At) Order PL Gap After O BA Low
(account_block_key_frame_k x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
(read_indexes_state_frame x c bs tx eq_refl Ix) Run Time).
Qed.
End QbMD.

Module Qdk4.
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
Import QaDR QRH QkM QaFy QatU Qp5 QmL QFl QbH8 QbnB QaQL QbRK QaDQ Qa8f QakA Qa64 QaKD Qali Qas QT QvB QU Qba QcS Qsj QsY QpJ QWH Qgn QkO QaE QQ Qa6 Qtl QTk Qab QSt QfH QJ QaOa QhL Qac QN Qa7 Qaz Qbv QzP Qau.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem storage_read_indexes {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
account_block_key c bs addr ->read_indexes c bs tx ->
(forall before last,reached read_storage_body c after_storage_mark before ->has_word before(strlit "addr")addr ->
cache_prefix before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(after_storage_mark,before)=(Some(panSem.Return v),last) ->
clock t<=clock last ->read_indexes before bs tx ->read_indexes last bs tx) ->
G c ->R c ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->read_indexes t bs tx.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Idx Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Prefix:exists mid last,lreach read_storage_body c read_storage_suffix mid /\
evaluate(read_storage_suffix,mid)=(Some(panSem.Return v),last) /\state_frame t=state_frame last /\
has_word mid(strlit "addr")addr /\account_block_key mid bs addr /\cache_prefix mid ws cache kb bs pl rows n bo arr tx log builder msg fence first /\(G mid /\R mid) /\read_indexes mid bs tx).
{ pose proof(proj1 M)as C;pose proof(proj1 Order)as BL.
cbn[read_storage_body function_body guestFn_get_storage body]in Run.
destruct(lexical_binding_return read_storage_body c c t _ _ _ _ _ v (lr0 _ _) Run)
as(b & ls & rt & val & z1 & last & En & Run1 & L & Tail & ->).
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En skc_lookup)as ->.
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
- split.
{ pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(returning_storage_key_keeps_runtime_tables c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(buffer_block_key c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(account_block_key_frame_k c c1 bs addr eq_refl Key))as Kz.
exact(transaction_storage_block_key x1 mid bs pl rows n bo arr tx log builder msg fence first addr (block_key_address bs)
(rt_same z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)
(account_block_key_frame_k z1 x1 bs addr eq_refl Kz) (mapped_preserved _ _ _ _ Run1 M) (bind_same _ _ _) Mark). }
assert(Mx:mapped x1)by exact(mapped_preserved _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(key_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia) O BA Low G1 D1 B1 U1). }
split.
+ pose proof(cache_code_key_frame c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(cache_frame_eq c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache) Order G1 D1 B1 U1)as Cz.
exact(transaction_storage_cache head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx
(cache_frame_eq z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz) Order Mx (bind_same _ _ _) Mark).
+ split.
2:{ pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
exact(transaction_storage_indexes x1 mid bs pl rows n bo arr tx log builder msg fence first (block_key_address bs)
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x1 Gx)
(read_indexes_state_frame z1 x1 bs tx eq_refl
(read_indexes_key_copy c1 z1 bs pl rows n bo arr tx log builder msg fence first Rc1
(read_indexes_state_frame c c1 bs tx eq_refl Idx) BL (proj2 Order) G1 D1 B1 U1))
Mx (bind_same _ _ _) Mark). }
refine(storage_mark_preserves head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx _ (bind_same _ _ _) Mark).
apply(rows_frame_step z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(key_buffer_rows c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(rows_frame_step c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
}
assert(Move:forall x y,state_frame y=state_frame x ->G x /\R x ->G y /\R y).
{ intros x y Eq (Gx & Rx);split.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct Prefix as(mid & last & L & End & Close & A & Km & Cm & (Gm & Rm) & Im).
apply(read_indexes_state_frame last t bs tx Close).
pose proof(lreach_reached _ _ _ _ L)as Visit.
destruct(storage_read_split read_storage_body c mid last addr v Visit (proj1(path_mapped _ _ _ _ M Visit)) A End)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(read_indexes_state_frame mid last bs tx Frame Im).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk & Rk).
pose proof(storage_block_preserves head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark) After (account_block_key_frame_k mid mark bs addr Entry Km) Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
apply(read_indexes_state_frame done_ last bs tx Exit).
pose proof(path_mapped _ _ _ _ M AtMark)as Mk.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mark Gk)as Tk.
assert(Ik:read_indexes marked bs tx).
{ split.
- exact(block_mark_keeps_account_index mark marked bs pl rows n bo arr tx log builder msg fence first value Tk
(proj1(read_indexes_state_frame mid mark bs tx Entry Im)) Mk Write).
- destruct(account_block_key_frame_k mid mark bs addr Entry Km)as[(Linked & Lo & Fit)|Heap].
+ exact(proj2(high_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first addr value Tk Linked Lo Fit Mk K Write)).
+ exact(proj2(heap_block_read_returns_index mark marked bs pl rows n bo arr tx log builder msg fence first addr value Tk Heap Mk K Write)). }
pose proof(block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value
(cache_frame_eq mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(account_block_key_frame_k mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark) K Write)as Ck.
apply(Witness before done_ AtWitness Ab (cache_frame_eq marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck) Gb Rb Read);[|exact(read_indexes_state_frame marked before bs tx Next Ik)].
assert(Bound:clock(snd(evaluate(read_storage_body,c)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(child_exit_clock _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.
End Qdk4.

Module QcR6.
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
Import QkM Qp5 Q1e QakA Qdk4 QbXu Qas QT QU Qap QpJ QaE QjK QQ Qa6 Qtl Qab Qai QSt QJ Qc9 QhL Qaa QN QG Qaz QaOg Qbv QdJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem beacon_get_storage_indexes input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys read_storage_body c ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
account_block_key c bs addr ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items item ->
G c ->R c ->read_indexes c bs tx ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->lower<=clock t ->read_indexes t bs tx.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Idx Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(storage_read_indexes head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb
(path_mapped _ _ _ _ Map Root) Addr Sk KeyOrd PL Gap After O BA Low Cache Key Idx _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut Ib.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as Proj.
destruct Proj as(_ & _ & _ & nib & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
refine(storage_witness_indexes input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge (eq_trans Eq Nib) (Order nib Nib) _ Read End Ib).
- destruct KeyOrd;lia.
- apply(cache_sites_from_owned_storage input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(storage_cache_gap_at before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End QcR6.

Module QcR7.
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
Import Qp5 QmL QFl QbnB QakA Qczd Qa64 Qas QT QU QpJ QaE QQ Qa6 Qtl Qab QSt QfH QJ Qac QN Qa7 Qaz Qbv.
Import QTk.
Import QaQL QkM QRH QaDR.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Import QaL2 QatU Qaq Qct Qaa QG Qc9 Qai Qae QaY.

Theorem current_storage_stack input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->
reached main sys read_storage_body c ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
witness_cache_after_workspaces start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n heap_limit ->
frame_record ev ->startup_stack c ev rec ->
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
account_block_key c bs addr ->
G c ->R c ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->lower<=clock t ->startup_stack t ev rec.
Proof.
intros D start main Map Base Sys At U P Work Bs Limit Fr Stack builder G R Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
destruct(storage_read_prefix head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb
M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run)as(mid & last & L & End & Close & StackMid & A & Km & Cm & Gm & Rm).
apply(startup_stack_frame_eq last t ev rec Close).
pose proof(StackMid ev rec Fr Stack)as Live.
pose proof(lreach_reached _ _ _ _ L)as Visit.
destruct(storage_read_split read_storage_body c mid last addr v Visit (proj1(path_mapped _ _ _ _ M Visit)) A End)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(startup_stack_frame_eq mid last ev rec Frame Live).
- apply(startup_stack_frame_eq done_ last ev rec Exit).
pose proof(reached_return_time _ _ _ _ AtWitness)as Bound;rewrite Run,Read in Bound;cbn[snd]in Bound.
exact(marked_storage_stack input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first
addr value v ws cache kb ev rec D Map Base Sys (reached_trans _ _ _ _ _ _ At AtWitness) U P Work Bs Limit Fr
(startup_stack_frame_eq mid mark ev rec Entry Live)(path_mapped _ _ _ _ M AtMark)
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mark
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid mark Entry Gm))
(cache_frame_eq mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(account_block_key_frame_k mid mark bs addr Entry Km) K Write Next Read ltac:(lia)).
Qed.
End QcR7.

Module Qdk5.
Import Qcc QcJ QaFw Qar.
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
Import QRH QkM Qa5H Qp5 QmL QayE QaNr QbMD QaXK QaSD QFl Q1e Qb3Q QjU Qas QY QT QU Qap QpJ Qaq QaE Qef QQ Qa6 Qtl QTk Qab Qai QSt Qan QJ Qc9 Qac Qaa QN Qa7 QG Qaz Qbv QdJ Qae.
Import QhL QcR6.
Import Qct QcR7 QaL2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem beacon_sstore_current input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
apart_from (storage_input_prefix pl) cache ->
 
(forall e z value,reached opcode h original e ->has_word e(strlit "addr")target ->
evaluate(original,e)=(Some(panSem.Return value),z) ->lower<=clock z ->
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory e ptr=memory h ptr) ->
G e ->R e ->G z ->R z ->account_block_key e bs target ->
cache_prefix e ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
(exists m fin,reached original e after_storage_mark m /\
evaluate(after_storage_mark,m)=(Some(panSem.Return value),fin) /\state_frame z=state_frame fin) ->
account_block_key z bs target /\exists next,
cache_prefix z ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\ apart_from (storage_input_prefix pl) next) ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t /\R t) /\(read_indexes x bs tx ->read_indexes t bs tx) /\
(forall rec,base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
startup_stack x ev rec ->startup_stack t ev rec).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib InputGap Miss Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sstore_current_site h x site args At Here)as(-> & u & op & ol & ort & value & z & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(beacon_sstore_original input ctxt s0 k lower sys head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Called Enter Read Tz)
as((Gz & Rz) & _).
destruct(sstore_prelude head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b original_phrase read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab & Gu & Ru & Cu & Keys & _).
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sstore_target h u ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell Visit)as Tu.
destruct(sstore_address_entry u target read_args op ol ort (lreach_code _ _ _ _ (proj1 M)Visit) Tu Called Enter)as(-> & Addr).
set(e:=set_locals ol(dec_clock u))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Visit) Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Next:account_block_key z bs target /\exists next,
cache_prefix z ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\ apart_from (storage_input_prefix pl) next).
{ destruct(original_read_split original e e z target value (reached_root _ _) (lreach_code _ _ _ _ (proj1 M)Visit) Addr Read)
as[Eq|(mark & marked & m & fin & ret & _ & _ & _ & _ & _ & _ & AtM & ReadM & Frame)].
- split;[exact(account_block_key_frame_k u z bs target Eq (Keys target Key))|].
exists cache;exact(conj(cache_frame_eq u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)(conj Sep InputGap)).
- exact(Miss e z value Original Addr Read Tz Slab
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(rows_frame_step u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Gz Rz (account_block_key_frame_k u e bs target eq_refl (Keys target Key))
(cache_frame_eq u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)
(ex_intro _ m(ex_intro _ fin(conj AtM(conj ReadM Frame))))). }
destruct Next as(Kz & next & Cz & GapZ & InputNext).
assert(Tx:has_word x(strlit "target")target)by(rewrite Resume;unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(current_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) Tx Here En)as(-> & Ax).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Body.
split.
- exact(beacon_get_storage input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax (All _ _ At) Order PL Gap After O BA Low
(account_block_key_frame_k z c bs target Close Kz)
(cache_frame_eq z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz) GapZ HeadNib InputNext
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(rows_frame_step z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time).
- split.
+ intros Ix.
exact(beacon_get_storage_indexes input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax (All _ _ At) Order PL Gap After O BA Low
(account_block_key_frame_k z c bs target Close Kz)
(cache_frame_eq z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz) GapZ
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(rows_frame_step z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
(read_indexes_state_frame x c bs tx eq_refl Ix) Run Time).
+ intros rec Base Bs Live.
exact(current_storage_stack input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb ev rec D Map Base Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Work Bs ltac:(lia) Fr (startup_stack_frame_eq x c ev rec eq_refl Live)
Ax (All _ _ At) Order PL Gap After O BA Low
(cache_frame_eq z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)
(account_block_key_frame_k z c bs target Close Kz)
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(rows_frame_step z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time).
Qed.
End Qdk5.

Module Qdk6.
Import Qcc QcJ QaFw Qar.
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
Import QRH QkM Qcb3 Qa5H Qp5 QmL QFl QbnB Q1e QaQL Qas QT QU Qap QpJ Qgn QaE QjK QQ Qa6 Qtl QTk Qab Qai QSt QfH QJ Qc9 Qac Qaa QN QG Qaz QaOg QdJ Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem original_resume_input input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys original c ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
has_word c(strlit "addr")addr ->
storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
account_block_key c bs addr ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items item ->apart_from (storage_input_prefix pl) item ->
(w2n addr+20<=w2n bs \/ (w2n heap_limit<=w2n addr /\ w2n addr+20<=dimword 64)) ->
(forall x y,reached original c after_storage_mark x ->has_word x(strlit "addr")addr ->
cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->G x ->R x ->
evaluate(after_storage_mark,x)=(Some(panSem.Return v),y) ->lower<=clock y ->
(forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory c ptr) ->
exists next,cache_prefix y ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\ apart_from (storage_input_prefix pl) next) ->
G c ->R c ->R t ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->
account_block_key t bs addr /\exists next,
cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\ apart_from (storage_input_prefix pl) next.
Proof.
intros D start main builder G R Map Sys At U P Sponge NibOrder Work Addr Order PL Gap After O BA Low Key Cache Sep InputGap Position Grow Gc Rc Rt Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,state_frame y=state_frame x ->G x /\R x ->G y /\R y).
{ intros x y Eq (Gx & Rx);split.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(original_read_split original c c t addr v (reached_root _ _) (proj1 M) Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- split;[exact(account_block_key_frame_k c t bs addr Frame Key)|].
exists item;exact(conj(cache_frame_eq c t ws item kb bs pl rows n bo arr tx log builder msg fence first Frame Cache)(conj Sep InputGap)).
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
split.
+ pose proof Rk as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof Rt as(_ & (_ & _ & _ & _ & _ & RMt & _) & _).
pose proof(original_mark_index mark marked bs pl rows n bo arr tx log builder msg fence first addr value RM
(account_block_key_frame_k c mark bs addr Entry Key)(path_mapped _ _ _ _ M AtMark) K Write)as Idx.
apply(original_index_key t bs pl rows n bo arr tx log builder msg fence first addr RMt);[|exact Position].
apply(block_index_frame done_ t bs Exit).
pose proof(reached_trans _ _ _ _ _ _ At AtWitness)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as(_ & _ & _ & nib & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Visit)as Eq.
refine(storage_witness_index input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL Before After O BA Low Sponge (eq_trans Eq Nib) (NibOrder nib Nib) _ Read End
(block_index_frame marked before bs Next Idx)).
apply(cache_sites_from_owned_storage input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(storage_cache_gap_at before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
+ assert(Keep:forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory before ptr=memory c ptr).
{ intros ptr L H;rewrite (f_equal (@memory 64 _) Next:memory before=memory marked), (Slab ptr L H).
rewrite (f_equal (@memory 64 _) Entry:memory mark=memory c);reflexivity. }
destruct(Grow before done_ AtWitness Ab Cb Gb Rb Read End Keep)as(next & Cn & Sn).
exists next;exact(conj(cache_frame_eq done_ t ws next kb bs pl rows n bo arr tx log builder msg fence first Exit Cn)Sn).
Qed.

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
Import QkM Qp5 Qdk5 Q1e Qas QY QT QU Qap QpJ Qaq QaE Qef QQ Qa6 Qtl Qai QSt Qan QJ Qc9 Qaa QN Qa7 QG Qaz Qbv QdJ Qae.
Import QhL.
Import Qct.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation opcode:=(function_body guestFn_op_sstore).


Theorem beacon_sstore_resume input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
apart_from (storage_input_prefix pl) cache ->
(w2n target+20<=w2n bs \/ (w2n heap_limit<=w2n target /\ w2n target+20<=dimword 64)) ->
(forall m y value,reached opcode h after_storage_mark m ->has_word m(strlit "addr")target ->
cache_prefix m ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G m ->R m ->
evaluate(after_storage_mark,m)=(Some(panSem.Return value),y) ->lower<=clock y ->
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory m ptr=memory h ptr) ->
exists next,cache_prefix y ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\ apart_from (storage_input_prefix pl) next) ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t /\R t) /\(read_indexes x bs tx ->read_indexes t bs tx) /\
(forall rec,base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
startup_stack x ev rec ->startup_stack t ev rec).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position Grow Gh Rh At Here En Run Time.
refine(beacon_sstore_current input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib InputGap _ Gh Rh At Here En Run Time).
intros e z value Original Addr Read Tz Slab Ge Re Gz Rz Ke Ce _.
refine(original_resume_input input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr Order PL Gap After O BA Low Ke Ce Sep InputGap Position _ Ge Re Rz Read Tz).
intros m y Visit Am Cm Gm Rm Eval Cut Post.
apply(Grow m y value (reached_trans _ _ _ _ _ _ Original Visit) Am Cm Gm Rm Eval Cut).
intros ptr L H;rewrite (Post ptr ltac:(lia) H);exact(Slab ptr L H).
Qed.
End Qdk6.

Module QczH.
Import Qcc QcJ QaFw Qar Q6R.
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
Import QczA QczB QcRZ QkM Qp5 Qdk6 Q1e Qas QY QT QU Qap QpJ Qaq QaE QjK Qef QQ Qa6 Qtl Qai QSt Qan QJ Qc9 Qaa QN Qar Qa7 QG Qaz QaOg Qbv Qad QdJ Qae Qdo.
Import QhL.
Import Qct.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem beacon_sstore_cache input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
apart_from (storage_input_prefix pl) cache ->
(w2n target+20<=w2n bs \/ (w2n heap_limit<=w2n target /\ w2n target+20<=dimword 64)) ->
(forall m y value,reached opcode h after_storage_mark m ->has_word m(strlit "addr")target ->
cache_prefix m ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G m ->R m ->
evaluate(after_storage_mark,m)=(Some(panSem.Return value),y) ->lower<=clock y ->
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory m ptr=memory h ptr) ->
forall hp,heap_ptr_at m hp ->
let X:=fun b len=>storage_input_prefix pl b len \/ storage_resume_regions m bs pl rows n bo arr tx log builder msg fence first items kb b len in
apart_from X cache ->(forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
exists top next,heap_ptr_at y top /\witness_storage_cache y top ws next /\apart_from X next) ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t /\R t) /\(read_indexes x bs tx ->read_indexes t bs tx) /\
(forall rec,base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
startup_stack x ev rec ->startup_stack t ev rec).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position Grow Gh Rh At Here En Run Time.
refine(beacon_sstore_resume input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position _ Gh Rh At Here En Run Time).
intros m y value Site Addr Cb Gb Rb Read End Keep.
pose proof(reached_trans _ _ _ _ _ _ Hit Site)as Visit.
pose proof(proj1 Cb)as(hp & HpPtr & _ & Limit & _ & Ready).
pose proof Work as(_ & _ & _ & nib & Nw & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark m D Sys Visit)as Eq.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(cache_sites_from_owned_storage input ctxt s0 k sys m hp ws cache lower _ D Sys Visit U P HpPtr Limit Work Ready
(storage_cache_gap_at m bs pl rows n bo arr tx log builder msg fence first items ws cache kb Cb Sep)
ltac:(rewrite Read;exact End))as Sites.
pose proof(resume_regions_apart m bs pl rows n bo arr tx log builder msg fence first items kb ws cache Cb Sep)as Old.
assert(BoundX:forall b len,storage_input_prefix pl b len \/ storage_resume_regions m bs pl rows n bo arr tx log builder msg fence first items kb b len ->
88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros base len [(-> & ->)|[I|[(-> & ->)|(-> & ->)]]].
+ pose proof Rb as(_ & (_ & _ & _ & _ & _ & (q & _ & _ & _ & Hq & _ & _ & BT & TF & FM & MF & FH & _) & _) & _).
unfold heap_ptr_at in Hq;rewrite HpPtr in Hq;injection Hq as <-.
change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n pl)in Sponge;lia.
+ destruct(storage_read_bounds head m bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items hp
Gb Rb HpPtr Sponge PL Before After O BA base len I)as(Lb & Sz & Hi & _);auto.
+ pose proof Rb as(_ & (_ & _ & _ & _ & _ & (q & _ & _ & _ & Hq & _ & _ & BT & TF & FM & MF & FH & _) & _) & _).
unfold heap_ptr_at in Hq;rewrite HpPtr in Hq;injection Hq as <-.
change(2701132496<=w2n pl)in Sponge;destruct Order;lia.
+ pose proof Rb as(_ & (_ & _ & _ & _ & _ & (q & _ & _ & _ & Hq & _ & _ & BT & TF & FM & MF & FH & _) & _) & _).
unfold heap_ptr_at in Hq;rewrite HpPtr in Hq;injection Hq as <-;lia. }
destruct(Grow m y value Site Addr Cb Gb Rb Read End Keep hp HpPtr
ltac:(intros b0 n0 c0 k0 [I|I];[apply(InputGap b0 n0 c0 k0 I)|apply(Old b0 n0 c0 k0 I )]) BoundX)
as(top & next & PtrNew & New & Apart).
destruct(storage_cache_post input ctxt s0 k sys head m y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower value ws cache kb D Sys Visit U P Gb Rb PL Before After O BA Low Sponge
(eq_trans Eq Nw) (Nib nib Nw) Sites Read End Cb
(ex_intro _ top(ex_intro _ next(conj PtrNew(conj New ltac:(intros b0 n0 c0 k0 I;exact(Apart b0 n0 c0 k0(or_intror I))))))))as(row & Ct & GapOut).
pose proof(proj1 Ct)as(hr & _ & _ & _ & _ & _ & (_ & A) & _ & _ & R1).
pose proof New as(_ & (_ & B) & _ & _ & R2).
rewrite A in B;injection B as Same.
assert(row=next)by(rewrite <-(read_ready_instance y hr row R1),<-(read_ready_instance y top next R2),Same;reflexivity).
subst row;exists next;split;[exact Ct|split;[exact GapOut|]].
intros b0 n0 c0 k0 I;exact(Apart b0 n0 c0 k0(or_introl I)).
Qed.
End QczH.

Module QcR8.
Import Qcc QcJ QaFw Qar Q6R.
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
Import QkM Qp5 QczH Q1e Qa9L Qas QY QT QU Qap QpJ Qaq QaE Qef QQ Qa6 Qtl Qai QSt Qan QJ Qc9 Qaa QN Qa7 QG Qaz Qbv Qad QdJ Qae.
Import QhL.
Import Qct.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem beacon_sstore_ready input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
apart_from (storage_input_prefix pl) cache ->
(w2n target+20<=w2n bs \/ (w2n heap_limit<=w2n target /\ w2n target+20<=dimword 64)) ->
(forall m y value,reached opcode h after_storage_mark m ->has_word m(strlit "addr")target ->
cache_prefix m ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G m ->R m ->
evaluate(after_storage_mark,m)=(Some(panSem.Return value),y) ->lower<=clock y ->
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory m ptr=memory h ptr) ->
reader_ready m ws) ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t /\R t) /\(read_indexes x bs tx ->read_indexes t bs tx) /\
(forall rec,base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
startup_stack x ev rec ->startup_stack t ev rec).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position Reader Gh Rh At Here En Run Time.
refine(beacon_sstore_cache input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position _ Gh Rh At Here En Run Time).
intros m y value Site Addr Cb Gb Rb Read End Keep hp HpPtr X SepX Bounds.
pose proof(proj1 Cb)as(q & Hq & _ & _ & _ & Ready).
unfold heap_ptr_at in Hq;rewrite HpPtr in Hq;injection Hq as <-.
exact(after_mark_cache input ctxt s0 k sys m y lower hp ws cache X value D Sys
(reached_trans _ _ _ _ _ _ Hit Site) U P Work HpPtr Ready
(Reader m y value Site Addr Cb Gb Rb Read End Keep) SepX Bounds Read End).
Qed.
End QcR8.

Module Qdk7.
Import Qcc QcJ Qar QaFw.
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
Import QkM Qp5 QczH Q1e Qa9L Qas QY QT QU Qap QpJ Qaq QaE Qef QQ Qa6 Qtl Qai QSt Qan QJ Qc9 Qaa QN Qa7 QG Qaz Qbv Qad QdJ Qae.
Import QcR8 QbMA Qanc.
Import QhL.
Import Qct.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem beacon_sstore_forest input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
apart_from (storage_input_prefix pl) cache ->
(w2n target+20<=w2n bs \/ (w2n heap_limit<=w2n target /\ w2n target+20<=dimword 64)) ->
(forall m y value,reached opcode h after_storage_mark m ->has_word m(strlit "addr")target ->
cache_prefix m ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G m ->R m ->
evaluate(after_storage_mark,m)=(Some(panSem.Return value),y) ->lower<=clock y ->
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory m ptr=memory h ptr) ->
exists beg last,88<=beg /\block_witness_forest m ws bs beg last) ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t /\R t) /\(read_indexes x bs tx ->read_indexes t bs tx) /\
(forall rec,base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
startup_stack x ev rec ->startup_stack t ev rec).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position Reader Gh Rh At Here En Run Time.
refine(beacon_sstore_ready input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position _ Gh Rh At Here En Run Time).
intros m y value Site Addr Cb Gb Rb Read End Keep.
destruct(Reader m y value Site Addr Cb Gb Rb Read End Keep)as(beg & last & L & Forest).
exact(system_reader_ready input ctxt s0 k sys m lower ws bs beg last D Sys
(reached_trans _ _ _ _ _ _ Hit Site) U P Work (N.le_trans _ _ _ End(evaluate_clock _ _ _ _ Read)) L Forest).
Qed.
End Qdk7.

Module QbXv.
Import Qcc QcJ Qar QaFw.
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
Import QkM Qp5 QczH Q1e Qa9L Qas QY QT QU Qap QpJ Qaq QaE Qef QQ Qa6 Qtl Qai QSt Qan QJ Qc9 Qaa QN Qa7 QG Qaz Qbv Qad QdJ Qae.
Import QcR8 QbMA Qanc.
Import Qdk7 QatO.
Import QhL.
Import Qct.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem beacon_sstore_owned input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
apart_from (storage_input_prefix pl) cache ->
(w2n target+20<=w2n bs \/ (w2n heap_limit<=w2n target /\ w2n target+20<=dimword 64)) ->
w2n pl<=w2n ws ->
(exists beg last,88<=beg /\block_witness_forest h ws bs beg last) ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t /\R t) /\(read_indexes x bs tx ->read_indexes t bs tx) /\
(forall rec,base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
startup_stack x ev rec ->startup_stack t ev rec).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position Below (beg & last & L & Forest) Gh Rh At Here En Run Time.
refine(beacon_sstore_forest input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position _ Gh Rh At Here En Run Time).
intros m y value Site Addr Cb Gb Rb Read End Keep.
exists beg,last;split;[exact L|].
destruct Forest as(_ & _ & Witness & Upper).
pose proof Rb as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & PtrM & _ & Lim & BT & TF & FM & MF & FH & Bs & _) & _) & _).
split;[exact Bs|split;[exists hp;split;[exact PtrM|lia]|split;[|exact Upper]]].
destruct(proj1 Cache)as(_ & _ & _ & _ & _ & Ws & _).
destruct(proj1 Cb)as(_ & _ & _ & _ & _ & WsM & _).
apply(protected_witness_forest_frame h m ws bs beg last Witness (eq_trans WsM(eq_sym Ws))).
intros ptr Lo Hi;apply Keep;lia.
Qed.
End QbXv.

Module QbDQ.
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
Import Qa6 Qa9 QaOa QhL QaH QN Qaz Qad Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

 
Lemma storage_buffer_indexes {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first (kb:word 64):
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
read_indexes x bs tx ->w2n kb+32<=w2n bs ->storage_key_order bs tx ->
globals z=globals x ->memaddrs z=memaddrs x ->be z=be x ->
((forall a,w2n a+8<=w2n heap_limit ->memory z a=memory x a) \/
unchanged_around_bytes x z(w2n kb)32 \/unchanged_around_bytes x z(w2n(block_key_address bs))52) ->
read_indexes z bs tx.
Proof.
intros R I Lo Order G D B W.
destruct W as[Heap|[Early|Key]].
- pose proof R as(hp & _ & _ & _ & H & _ & Fit & _).
refine(read_indexes_block_words x z bs pl rows n bo arr tx log builder msg fence first hp hp R I H _ (N.le_refl _) D B _).
+ unfold heap_ptr_at;now rewrite G.
+ intros;apply Heap;lia.
- pose proof R as(hp & _ & _ & _ & H & _ & Fit & _).
refine(read_indexes_block_words x z bs pl rows n bo arr tx log builder msg fence first hp hp R I H _ (N.le_refl _) D B _).
+ unfold heap_ptr_at;now rewrite G.
+ intros;apply Early;right;lia.
- exact(read_indexes_key_copy x z bs pl rows n bo arr tx log builder msg fence first R I (proj1 Order)(proj2 Order)G D B Key).
Qed.
End QbDQ.

Module Qa4l.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbl QVW QT QaW QZ Qaq QaI QaC Qb5 Qmv QbC QuT QQ Qab Qag QJ QeR QlY Qaa QN Qa7.

Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Definition sstore_leaf p:=neutral_statement p ||
match p with Store a e=>slot_write [96] a e|_=>false end.
Definition sstore_calls f:=arithmetic_reader 8 f ||
member_name (List.map strlit ["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"]) f ||
member_name (List.map strlit ["u256_to_be32";"is_warm_storage_key";"warm_storage_key";
"get_storage_original";"get_storage";"set_storage"]) f.
Lemma sstore_checked:invariant_check sstore_leaf sstore_calls opcode=true.
Proof. vm_compute;reflexivity. Qed.


Lemma sstore_leaf_heap {F}(h x z:state 64 F) ev q r:
code h=guest_table ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
sstore_leaf q=true ->lreach opcode h q x ->evaluate(q,x)=(r,z) ->launch_flow r ->operand_heap x z.
Proof.
intros C Ev (Lo & Hi & _) Check At Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply orb_true_iff in Check as[Check|Sq].
- assert(Read:read_only(fun _=>false)q=true).
{ destruct q;cbn[neutral_statement]in Check;try discriminate Check;
cbn[Qag.read_only Qac.read_only];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(read_only_sound _ NoCalls q Read x z r (lreach_code _ _ _ _ C At) Run)as Eq.
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory z=memory x).
- destruct q;try discriminate Sq.
lazymatch type of Sq with slot_write _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
refine(conj(proj2(store_keeps_bindings _ _ _ _ Run))(conj D(conj B _))).
intros addr End;apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run)));intro Eq;subst addr.
destruct In as[<-|[]];change scratchEnd with 2965299200 in Hi.
rewrite frame_slot_offset in End by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qa4l.

Module Qa8i.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QVW QT QaW Qvv Qaq Qb5 QkO Qa4 QTM QQ Qgc Q6K QJ QN Qxl.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Lemma sstore_frame_call {F}(x z:state 64 F) ev f args p ls rt r:
mapped x ->frame_record ev ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
member_name (List.map strlit ["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"]) f=true ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->operand_heap x z.
Proof.
intros M Fr Ev Name En Run Good.
pose proof(proj1 M)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Far:forall addr,w2n addr+8<=scratchStart ->forall i,List.In i [64;72;192] ->addr<>(ev+n2w i)%w).
{ intros a Low i [<-|[<-|[<-|[]]]];apply scratch_frame_slot_disjoint;try exact Fr;lia. }
apply member_name_in in Name;cbn[List.map List.In]in Name.
destruct Name as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En Qvv.pop_lookup)as ->.
refine(conj _(conj D(conj B(catalog_pop_older_words(set_locals ls(dec_clock x)) z ev r M Fr Ev Run Good)))).
apply fmap_eq_flookup;intro k;exact(full_globals_sound k _(preserves_key_sound k 4)(function_body guestFn_stack_pop)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x)) z r C Run).
- refine(conj _(conj D(conj B(catalog_slot_older_words x z (strlit "charge_gas") args p ls rt ev r eq_refl M Ev Fr En Run)))).
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En Qvv.charge_lookup)as ->.
apply fmap_eq_flookup;intro k;exact(full_globals_sound k _(preserves_key_sound k 4)(function_body guestFn_charge_gas)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x)) z r C Run).
- refine(conj _(conj D(conj B(catalog_slot_older_words x z (strlit "pc_add") args p ls rt ev r eq_refl M Ev Fr En Run)))).
destruct En as(vs & _ & Lk & _);rewrite C in Lk.
apply fmap_eq_flookup;intro k;exact(preserves_key_sound k 4(strlit "pc_add")ltac:(vm_compute;reflexivity)vs p ls rt Lk(set_locals ls(dec_clock x)) z r C Run).
- pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En credit_lookup)as ->.
refine(conj(credit_globals (set_locals ls(dec_clock x)) z r C Run)(conj D(conj B _))).
destruct credit_writes_checked as(A & G & W).
intros a Low;exact(slot3_body_keep (set_locals ls(dec_clock x)) z ev _ _ r C Ev A G W credit_cw Run a(Far a Low)).
- pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En QTM.charge_lookup)as ->.
refine(conj(charge_globals (set_locals ls(dec_clock x)) z r C Run)(conj D(conj B _))).
destruct state_charge_writes_checked as(A & G & W).
intros a Low;exact(slot3_body_keep (set_locals ls(dec_clock x)) z ev _ _ r C Ev A G W charge_cw Run a(Far a Low)).
Qed.
End Qa8i.

Module QaDS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbl QVW Qa4l Qa8i QjU QT Qah Qcm Qaq Qb5 Qa4 QbC QH6 QuT QQ QcP QeT Qab QeM Qag Qan QJ QlY Qaa QN Qa7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Lemma sstore_active:keeps_key(strlit "ev")leaves_active opcode=true.
Proof. vm_compute;reflexivity. Qed.

Definition sstore_writers:=List.map strlit ["u256_to_be32";"is_warm_storage_key";"warm_storage_key";
"get_storage_original";"get_storage";"set_storage"].
Lemma sstore_quiet:List.forallb evm_quiet_fn sstore_writers=true.
Proof. vm_compute;reflexivity. Qed.

Theorem sstore_flow {F}(h t:state 64 F) ev (P:state 64 F->Prop) r lower:
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
(forall x y,mapped x ->operand_heap x y ->P x ->P y) ->
(forall site f args x body ls rt v z,List.In f sstore_writers ->
lreach opcode h site x ->calls_here site f args ->P x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->P z) ->
P h ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->P t.
Proof.
intros M Ev Fr Move Write Init Run Good Time.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active L))Ev). }
refine(mapped_lexical_check opcode h P sstore_leaf sstore_calls M _ _ _ sstore_checked r t Init Run _).
- intros x y Mx Eq D B;apply(Move x y Mx).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L Px Body Flow.
exact(Move x z(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ L))
(sstore_leaf_heap h x z ev q o (proj1 M)(Active q x L)Fr Check L Body Flow)Px).
- intros site f args Check Here x body ls rt o z L Px En Body Flow.
pose proof(lreach_reached _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold sstore_calls in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Read|Gas]|W].
+ destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(arithmetic_reader_sound 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x)) z o (proj1 Mx) Body)as Eq.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
refine(Move x z Mx(conj(f_equal snd Eq)(conj D(conj B _)))Px);intros;now rewrite(f_equal fst Eq:memory z=memory x).
+ exact(Move x z Mx(sstore_frame_call x z ev f args body ls rt o Mx Fr (Active site x L) Gas En Body Flow)Px).
+ apply member_name_in in W.
pose proof((proj1(List.forallb_forall _ _))sstore_quiet f W)as Quiet.
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet En Body Flow)as(v & ->).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
exact(Write site f args x body ls rt v z W L Here Px En Body ltac:(lia)).
- destruct r;exact Good || contradiction.
Qed.
End QaDS.

Module Qbbx.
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
Import QbDQ QkM QatU Qp5 QmL Qa8e QayE QaOk QaDS QaO6 QaXK QFl Qas QT Qcm QpJ Qaq QaE QH6 Qef QQ Qa6 Qab Qan QhL Qac QN Qa7 Qaz Qbv Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem before_original_indexes {FF}(head h:state 64 FF) bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache site0 x0 args0:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
G h ->R h items ->read_indexes h bs tx ->
lreach opcode h site0 x0 ->calls_here site0(strlit "get_storage_original")args0 ->G x0 /\R x0 items /\read_indexes x0 bs tx.
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih At0 Here0.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Inv:=fun u=>G u /\R u items /\read_indexes u bs tx).

assert(Frame:forall x y,state_frame y=state_frame x ->Inv x ->Inv y).
{ intros x y Eq (Gx & Rx & Ix).
exact(conj(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx)
(conj(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx)
(read_indexes_state_frame x y bs tx Eq Ix))).
}
apply(Frame (state_frame x0) x0 eq_refl).
refine(proj1(sstore_before_original h x0 Inv site0 args0 (proj1 M)
(Frame h (state_frame h) eq_refl (conj Gh(conj Rh Ih))) _ At0 Here0)).
intros site x f args p ls rt At Here Split En z v Body Pre.
apply(Frame z (state_frame z) eq_refl).
destruct(Frame (state_frame x) x eq_refl Pre)as(Gx & Rx & Ix).
unfold original_calls in Split;apply orb_true_iff in Split.
assert(Keep:(G z /\ R z items) /\(read_indexes x bs tx ->read_indexes z bs tx) ->Inv z)
by(intros ((A & B) & F);exact(conj A(conj B(F Ix)))).
destruct Split as[Allowed|Warm].
+ {
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
destruct(prefix_effect h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex (All site x At))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz & Rz & _).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- split;[exact Gz|split;[exact Rz|]].
refine(storage_buffer_indexes x z bs pl rows n bo arr tx log builder msg fence first kb
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
Ix ltac:(lia) Order Gl Dom Byte _).
destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia. }
+ apply bool_decide_spec in Warm;subst f;apply Keep;destruct(proj2(sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache) x site args p ls rt v z At Here En Body)as(Post & Iwarm & _);exact(conj Post Iwarm).
Qed.
End Qbbx.

Module Qb33.
Import QaGx.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaw Q5i QbMx Qp5 Qas QY Qbn QnR QZ QaE Qfx QQ QkC Qbd QN Qam Qtd Qad Qgo Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Lemma journal_state {F}(head s en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp top nj:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->heap_ptr_at s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
globals en=(globals s |+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord nj) ->
memaddrs en=memaddrs s ->be en=be s ->journal_write_frame s en hp top log ->
G en.
Proof.
intros G M (P & (Warm0 & Fields) & Old) H Al Span PL Before After Bo Arr FloorLo Ge De Be Jf.
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(IdxLo:w2n log+journal_bytes<=w2n arr+128)by lia.
pose proof(proj1 P)as(h & _ & _ & _ & Ptr & _ & _ & _ & TxEnd & FM & MF & FH & _).
pose proof(heap_fold s hp h H Ptr)as Eq;subst h.
assert(Own:owns log journal_bytes)by(left;left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity).
assert(Hen:heap_ptr_at en top).
{ unfold heap_ptr_at;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- refine(beacon_journal_transfer s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top
M P H Hen Al Span Before After IdxLo FloorLo Own _ _ _ _ De Be (fun a Bound=>Jf a(or_introl Bound))).
+ apply Keys;discriminate.
+ apply Keys;discriminate.
+ apply Keys;discriminate.
+ intros [];apply Keys;discriminate.
- pose proof(w2n_lt hp);pose proof(w2n_lt arr).
split.
+ split.
* apply(message_warm_order_frame s en msg ltac:(lia));[|exact Warm0].
intros x A;apply Jf;unfold contained_word in *;lia.
* apply(transaction_field_floor_frame s en tx Fields).
intros q J;pose proof(tx_offsets q J);unfold gas_cell;apply Jf;rewrite frame_slot_offset by lia;lia.
+ intros x E.
refine(eq_trans _ (Old x E)).
apply Jf;[left;exact(driver_input_heap head s bs pl rows n bo arr tx log buf msg fence first packet stop hp (proj1 P) H x E)|].
destruct E as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite frame_slot_offset by lia;lia.
Qed.
End Qb33.

Module Qdk8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb33 Qp5 QmL QcbC QPr QY QT QU QnR QZ QaE QQ Qab QJ Qoy Qhw QauP QN Qam Qar QtD QaJ Qad QcU Qd4 Qb2 QbDk Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem beacon_outer_jset {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp outer key value ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->heap_ptr_at s hp ->truncate_row s hp outer ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n log+journal_bytes<=w2n(table_address outer) ->w2n key<=w2n log ->
gas_cell s tx 32=Word(table_address outer) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M P H Row PL Before After Bo Arr FloorLo Far Early Slot J Cap T K V Run.
pose proof(proj1(proj1 P))as(h & _ & _ & _ & Ptr & _ & Lim & _ & TxEnd & FM & MF & FH & _).
pose proof(heap_fold s hp h H Ptr)as Eq;subst h.
pose proof(w2n_lt hp)as Dim.
destruct(typed_jset_writer_frame _ s s t hp log outer key value ret Row M H Lim ltac:(lia) J Cap T K V (reached_root _ _) Run)
as(en & fin & rv & count & At & Ev & Fr & _ & Te & Ke & Ve & Al & Span & _ & Ge & De & Be & Jf).
set(top:=heap_next hp(n2w(table_bytes outer)))in *.
pose proof(journal_state head s en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp top _
M P H Al Span PL Before After Bo Arr FloorLo Ge De Be Jf)as Pen.
assert(Se:gas_cell en tx 32=Word(table_address outer)).
{ unfold gas_cell;rewrite Jf;[exact Slot|left;rewrite frame_slot_offset by lia;lia|rewrite frame_slot_offset by lia;lia]. }
assert(Hen:heap_ptr_at en top).
{ unfold heap_ptr_at;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(R:truncate_row en top outer).
{ apply(truncate_row_raise_bound en hp top outer);[|exact(proj1 Span)].
apply(truncate_row_segments s en hp outer Row De Be).
intros b len a Seg C.
pose proof(row_segments_below s hp outer b len Row Seg).
pose proof(journal_before_linked_row s hp log outer Row Far log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold contained_word,segment_apart in *;lia. }
assert(Q:resident_tx_key en(table_address outer)key).
{ exists top,outer;split;[exact Hen|split;[reflexivity|split;[exact R|]]].
destruct R as((_ & Width & _ & _ & _ & _ & _ & End & pos & z & ls & free & Lay & _) & _).
assert(Small:table_bytes outer<=60)by(unfold table_key_width in Width;intuition lia).
change journal_bytes with 16777216 in Far.
eapply relative_key_query;[exact Lay|exact End|exact Al|left;lia]. }
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Fr).
exact(beacon_resident_tx_set head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
(Build_record_table 32 20 24 8)(table_address outer)key value rv (path_mapped _ _ _ _ M At) Pen
ltac:(cbn;auto 10) ltac:(cbn;intuition discriminate) Se Q Te Ke Ve Ev).
Qed.
End Qdk8.

Module QcR9.
Import Qa5y QaGx QaY1 Qap.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Parameters.
Import Qaw Q5i QbMx Qdk8 Qp5 QmL Qas QY QT Qah QU Qbn QDh QZ QaE Qrt QiM QQ QCz QyX Qbd Qac Qbx QIk QAU QN Qam Qar QwR Qad Qd4 Qb2.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.
Local Abbreviation js:=(function_body guestFn_jset).


Import extra.
Lemma inner_constructor_catalog_keys:forallb(fun key=>forallb(entry_ok key field_constructors)(functions guestAst) && keeps_key key field_constructors(function_body guestFn_htab_new))[strlit "bal_accounts";strlit "bal_idx_stor";strlit "bal_idx_accts"]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma ctor_catalog_keys {F}(s t:state 64 F) name k:List.In k[strlit "bal_accounts";strlit "bal_idx_stor";strlit "bal_idx_accts"] ->mapped s ->
evaluate(named_inner_constructor name,s)=(None,t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I M Run.
destruct(returning_local_call s t(Some name)_ _ Run)as(body & ls & sh & ret & u & (vs & Args & Lookup & Tick) & Body & Frame & Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
change(FLOOKUP(globals(state_frame t))k=FLOOKUP(globals s)k);rewrite Frame.
pose proof(proj1(forallb_forall _ _)inner_constructor_catalog_keys k I)as Check;apply andb_true_iff in Check as[Closed Checked].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in Body end.
exact(run_keeps_key _ _ Closed(_,en)(proj1 M)Checked _ _ Body).
Qed.

Theorem beacon_storage_miss {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp target kb registry key:
let P:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->P s ->transaction_storage_directory s tx hp log kb target registry ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n key<=w2n log ->has_word s(strlit "outer")(table_address target) ->has_word s(strlit "addr")key ->
evaluate(storage_write_miss,s)=(None,t) ->P t.
Proof.
intros P M (Pair & Orders) (_ & (_ & Slot) & Base & Al & H & Fit & J & Cap & (Tr & Far & _) & _) PL Before After Bo Arr FloorLo Early T K Run.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s mid(strlit "inner")hp (fun _ _=>False) [] M H Base Fit Al ltac:(split;intros;contradiction) ltac:(intros b size Falsity;contradiction) Alloc)
as(Loc & G & Keep0 & h & src & Ptr & A & Span & Name & Addr & Width & _ & Ready & Others & Peers).
destruct(named_jset_run mid t target hp key(strlit "outer")(strlit "addr")(strlit "inner")
(mapped_preserved _ _ _ _ Alloc M)ltac:(unfold has_word;rewrite Loc by discriminate;exact T)
ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Name Run)
as(en & fin & rv & Entry & Exit & Tab & Key & Val & Ev).
assert(Old:forall a,w2n a+8<=w2n hp ->memory en a=memory s a).
{ intros a L;change(memory(state_frame en)a=memory s a);rewrite Entry;exact(Keep0 a L). }
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact(mapped_preserved _ _ _ _ Alloc M)).
assert(He:heap_ptr_at en h)by(change(heap_ptr_at(state_frame en)h);rewrite Entry;exact Ptr).
assert(Gl:globals en=globals mid)by exact(f_equal (@globals 64 F)Entry).
destruct(evaluate_invariants _ _ _ _ Alloc)as(D & _ & B & _).
assert(Dom:memaddrs en=memaddrs s)by exact(eq_trans(f_equal (@memaddrs 64 F)Entry)D).
assert(Byte:be en=be s)by exact(eq_trans(f_equal (@be 64 F)Entry)B).
assert(Re:truncate_row en h target).
{ apply(raise_row_bound en hp h target);[apply(truncate_row_segments s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(row_segment_bounds s hp target b len Tr Seg);unfold contained_word in W;lia. }
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Pen:P en).
{ split.
- refine(beacon_journal_transfer s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp h
M Pair H He A ltac:(lia) Before After ltac:(lia) FloorLo _ _ _ _ _ Dom Byte (fun a Bound _=>Old a Bound)).
+ left;left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity.
+ rewrite Gl;apply(ctor_globals s mid (strlit "inner"));[cbn;tauto|exact M|exact Alloc].
+ rewrite Gl;apply(ctor_globals s mid (strlit "inner"));[cbn;tauto|exact M|exact Alloc].
+ rewrite Gl;apply(ctor_catalog_keys s mid (strlit "inner"));[cbn;tauto|exact M|exact Alloc].
+ intros [];rewrite Gl;apply(ctor_catalog_keys s mid (strlit "inner"));[cbn;tauto|exact M|exact Alloc|cbn;tauto|exact M|exact Alloc].
- exact(driver_orders_low head s en bs pl rows n bo arr tx log buf msg fence first packet stop hp H Old (proj1 Pair) Orders). }
pose proof(proj1 Pair)as(u & _ & _ & _ & Pu & _ & _ & _ & TxEnd & FM & MF & FH & _).
pose proof(eq_trans(eq_sym H)Pu)as Eq;injection Eq as <-.
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
refine(beacon_outer_jset head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h target key hp rv
Me Pen He Re PL Before After Bo Arr FloorLo Far Early _ _ _ Tab Key Val Ev).
- unfold gas_cell;rewrite Old;[exact Slot|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- rewrite Gl,G by(cbn;tauto);exact J.
- rewrite Gl,G by(cbn;tauto);exact Cap.
Qed.
End QcR9.

Module Qdk9.
Import Qa5y QaGx QaY1 Qap.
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
Import Qaw Qkv Qbny Qp5 Qby Qas QY QT QaW QU Qbn Qn4 QZ Qbo Qdh QQ Qg9 QkC QclU QaH QN Qam QsM Qar Qke QagW Qtd Qfe Qgo.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Theorem beacon_forward_set {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp old fresh warm r key value ret:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
reusable_instance_ready s hp r ->
apart_from(layout_regions(message_table_regions bs pl rows n bo arr tx log builder fence first)((old++fresh)++warm))r ->
w2n msg+176<=w2n(table_address r) ->
has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros builder G M (Inv & (Warm0 & Fields) & Old) Layen Rs Apart Above T K V Run.
pose proof Layen as(Hen & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(setter_layout_globals s t hp ret M Hen Al Lim Run)as(Names & top & Ht & Alt & Span).
assert(Early:forall a,w2n a+8<=w2n msg+176 ->memory t a=memory s a).
{ intros a A;destruct(N.le_gt_cases 88(w2n a))as[L0|L0].
- apply(reusable_set_earlier_segment s t hp r key value ret (n2w 88)(w2n msg+176-88)a Rs Hen Lim M T K V Run);
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
- assert(Bad:~memaddrs s a)by(rewrite(proj2 M);intros Inside;pose proof(proj1(ordinary_cell a Inside))as FalseRange;change sourceBase with 2701131776 in FalseRange;lia).
exact(guest_unmapped_cell s t _ _ a (proj1 M) Bad (checked_fun_lookup _ _ _ _ setter_decl) Run). }
assert(LK:forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a La;apply(separated_row_set_word s t hp r key value ret a Rs Hen Lim M T K V Run).
destruct(layout_cell_region s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Layen La)as(b & len & Reg & Lb & Ln & Eb & Cc).
exists b,len;exact(conj Lb(conj Ln(conj Eb(conj(proj1(apart_as_segments _ r)Apart b len Reg)Cc)))). }
assert(Keys:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name true;builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(full_globals_sound k _ (preserves_key_sound k 10)(function_body guestFn_htab_set)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity) s t _ (proj1 M) Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split.
- refine(beacon_lookup_transfer s t bs pl rows n bo arr tx log buf cell dir msg fence first floor
(add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop)hp top old fresh warm
M Inv Layen Ht Alt Span _ _ _ _ D B _ LK).
+ apply Keys;now left.
+ apply Keys;right;now left.
+ apply Keys;cbn;tauto.
+ intros flag;apply Keys;destruct flag;cbn;tauto.
+ intros;apply Early;lia.
- pose proof(w2n_lt hp);split.
+ split.
* apply(message_warm_order_frame s t msg ltac:(lia));[intros a C;apply Early;unfold contained_word in C;lia|exact Warm0].
* apply(transaction_field_floor_frame s t tx Fields).
intros q J;pose proof(tx_offsets q J);unfold gas_cell;apply Early;rewrite frame_slot_offset by lia;lia.
+ intros x E.
pose proof(Bounds pl 64 ltac:(left;left;right;left;auto))as P.
pose proof(Bounds bo 72 ltac:(left;left;right;right;right;left;left;right;left;auto))as Bo.
destruct(driver_input_owned head bs pl rows n log bo arr builder tx x ltac:(lia) ltac:(lia) E)as(b & len & Rg & Within).
rewrite <-(Old x E);apply(separated_row_set_word s t hp r key value ret x Rs Hen Lim M T K V Run).
assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first b len)by(left;left;exact Rg).
destruct(Bounds b len O)as(Lb & Ln & Eb).
exists b,len;exact(conj Lb(conj Ln(conj Eb(conj(proj1(apart_as_segments _ r)Apart b len (or_introl O))Within)))).
Qed.
End Qdk9.
