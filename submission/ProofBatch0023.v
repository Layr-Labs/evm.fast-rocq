From Candidate Require Import ProofBatch0000 ProofBatch0002 ProofBatch0004 ProofBatch0003 ProofBatch0006 ProofBatch0007 ProofBatch0005 ProofBatch0001 ProofBatch0009 ProofBatch0014 ProofBatch0021 ProofBatch0012 ProofBatch0016 ProofBatch0019 ProofBatch0020 ProofBatch0013 ProofBatch0008 ProofBatch0011 ProofBatch0015 ProofBatch0022 ProofBatch0010 ProofBatch0017.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.

Module Qz2e0.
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
Import Qz63 Qz4f.
Import Parameters.
Import Qz197.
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
End Qz2e0.

Module Qz2e1.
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
Import Qz63 Qz4f.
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
End Qz2e1.

Module Qz2e2.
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
Definition executing {F} (s:state 64 F):=if classical_dec(needs_cleanup s) then false else true.
Definition frame_balance {F} (s:state 64 F) gas depth:=exists root rec stack live,
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\pending_refunds s root rec stack /\
live_gas s live /\gas=live+refundable_total stack /\depth=N.of_nat(List.length stack).
Definition driver_active {F} (s:state 64 F):=exists w,eval s frame_guard=Some(ValWord w) /\ w<>n2w 0.
Definition row_rank g d (exec:bool):=1+4*g+2*d+(if exec then 1 else 0).








Definition row_inv {F} root (start s:state 64 F) j:=
reached root start frame_loop s /\ mapped s /\
((~driver_active s /\ j=0) \/ exists g d,frame_balance s g d /\ j=row_rank g d (executing s)).




Import Qzcb Qz107 Qz147 Qzb5.
End Qz2e2.

Module Qz2e3.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import string.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz2c8 Qz2c7 Qz2c9 Qz1bd Qz1b3 Qz1b0 Qz1a9 Qz54 Qz1 Qzd4 Qz149 Qz68.
Open Scope N_scope.

Local Opaque evaluate guest_table.
Definition outside_jump (ev addr:word 64):=forall i,List.In i jump_slots ->addr<>(ev+n2w i)%w.
End Qz2e3.

Module Qz2e4.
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
Import Qz54 Qz64.
Import Qz1b0 Qz1b2 Qz1c.
Import Qz1b3 Qz73 Qzf.
Import Qz1b4 Qz1af Qz1b1.

Import Qz1b9 Qz80 Qz2b.
Definition epilogue_call:prog 64:=Call(Some(None,None))(strlit "frame_epilogue") [].
Import Qz1bc Qz2b3 Qz17a Qz2b5 Qze1 ProtectedGlobal Qz2c9 Qz81.




Lemma root_restore_memory {F} (s t:state 64 F):evaluate(root_finish,s)=(None,t) ->memory t=memory s.
Proof.
intro E;destruct(seq_done _ _ _ _ E) as (x & A & More);destruct(seq_done _ _ _ _ More) as (y & B & D).
assert(Assign:forall k n e (st u:state 64 F),evaluate(Assign k n e,st)=(None,u) ->memory u=memory st).
{ intros k n e st u;rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval st e);[destruct(is_valid_value _ _ _ _)|];try discriminate.
intros [= <-];destruct k;reflexivity. }
rewrite(Assign _ _ _ _ _ D),(Assign _ _ _ _ _ B);exact (Assign _ _ _ _ _ A).
Qed.
End Qz2e4.

Module Qz2e5.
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
Import Qz54 Qz64.
Import Qz1b0 Qz1b2 Qz1c.
Import Qz1b3 Qz73 Qzf.
Import Qz1b4 Qz1af Qz1b1.

Import Qz1b9 Qz80 Qz2b.
Import ProtectedGlobal Qz1a6 Qz14f Qzc7 Qz7f Qz18.
Import Qz1bc Qz1ba Qzc8 Qz76.
Import Qz1be Qz81 Qzcf Qz162 Qz1bd Qzb.
Local Opaque cleanup_table normal_quote guest_table.
Import Qz1d6 Qz1b4 Qz1b3 Qz1b9 Qz1bd.
Lemma frame_loop_enter {F} (s:state 64 F):
enters_loop frame_guard s=true -> exists w,eval s frame_guard=Some(ValWord w) /\ w<>n2w 0 /\ clock s<>0.
Proof.
unfold enters_loop;destruct(eval s frame_guard) as [[[w]| | ]|] eqn:Guard;try discriminate.
intros Both;apply Bool.andb_true_iff in Both as (Test & Time);exists w;split;[reflexivity|].
apply Bool.negb_true_iff in Test,Time;apply N.eqb_neq in Time;split;[intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence|exact Time].
Qed.
Definition initial_frames {F} (s:state 64 F):=set_var(strlit "go")(ValWord(n2w 1))s.
Lemma reaches_frame_loop {F} (s:state 64 F):
reached (function_body guestFn_run_frames) s frame_loop (initial_frames s).
Proof.
eapply reached_child;[|apply seq_left_run].
eapply reached_child;[apply reached_root|apply dec_run;reflexivity].
Qed.
End Qz2e5.

Module Qz2e6.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz2c Qzec Qzed Qzc Qz10 Qz11 Qz1 Qz3 Qz5 Qz8f Qzde.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qz178 Qzfb Qz176 Qz177 Qze0 Qzfc Qz18.
Import Qz2b3 Qz179 Qz1c8 Qz1bd Qz1b3 Qz1b9 Qz1a9 Qz1b0 Qz8c Qz1b4 Qz54 Qz2e5 Qz1d8 Qz1d9 Qz1c9 Qz1d5.



Definition event_reservation {F} (s:state 64 F) e fee:Prop:=match e with
| opcode_returned b j=>if access_opcode b then
exists pc z rv f paid next inner before after amount,
let at_call:=frame_call_state (before_selection s) pc in
let entry:=dispatch_entry at_call (w2w b) in
eval s (gas_load(strlit "ev")0)=Some pc /\eval at_call frame_opcode_fetch=Some(ValWord(w2w b)) /\
evaluate(dispatcher,entry)=(Some(panSem.Return rv),z) /\source_work statement_steps dispatcher entry=Some j /\
(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) /\fee=w2n amount /\
access_debit (function_body f) (set_locals FEMPTY(dec_clock entry)) paid next inner before after amount /\
(helper_write_layout (after_access(function_body f)) next ->reservation_observed f next inner before after amount)
else fee=0
| _=>fee=0 end.




Inductive reservation_trace {F}:state 64 F->state 64 F->list frame_event->list N->Prop:=
| reservation_end s:reservation_trace s s [] []
| reservation_next s u t e es fee fees:
event_reservation (dec_clock s) e fee ->evaluate(frame_iteration,dec_clock s)=(None,u) ->
reservation_trace u t es fees ->reservation_trace s t (e::es) (fee::fees).
End Qz2e6.

Module Qz2e7.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import Qz2c9 Qz2e4 Qz2b3 Qz2e6 Qzf2 Qz1b9 Qz1b3 Qz1bd Qz1b4 Qz1c9 Qz2e5 Qzf Qz81 Qze3 Qzf7 Qzd4 Qz1 Qz8c Qz3 Qz5 Qz18 Qzc Qz10 Qz1d9 Qz1d8.
Open Scope N_scope.

Definition root_credit {F} (s:state 64 F) root n:=exists r b,
gas_cell s root 64=panSem.Word r /\gas_cell s root 72=panSem.Word b /\n=w2n r+w2n b.
End Qz2e7.

Module Qz2e8.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz5 Qz3 Qz1 Qz8c Qz4d Qz67 Qzde Qz4f Qz63 Qz2c9 Qz2c4 Qzd4 Qz2b5 Qzf2 Qz2b6 Qz4a Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table.









Theorem heap_root_gas_layout {F} (s t:state 64 F) parent prev msg len reg bank ret:
mapped s ->guest_arenas s ->w2n msg+176<=scratchStart ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
has_word s (strlit "kind")(n2w 0) ->has_word s (strlit "msg") msg ->
gas_cell s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
gas_cell s msg 40=panSem.Word reg ->gas_cell s msg 48=panSem.Word bank ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
gas_cell t rec 16=panSem.Word(n2w 0) /\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
w2n rec+104<=w2n child /\w2n child+280<=dimword 64 /\
gas_cell t child 64=panSem.Word reg /\gas_cell t child 72=panSem.Word bank /\live_gas t (w2n reg+w2n bank).
Proof.
intros Map (hp & fp & sp & (Hp & Fp & Sp) & Lo & Cap & Floor & Order & _) Range Ev Cur K Msg Len Fit G B Run.
destruct(frame_open_saved_link _ _ _ _ _ _ _ (proj1 Map) Ev Cur K Msg Run) as (child & rec & Ret & Active & Current & P & V & Kind & Payload).
destruct(frame_open_disjoint_memory s t parent (n2w 0) msg fp sp len reg bank ret Map Ev (ex_intro _ prev Cur) K Msg Fp Sp Order
ltac:(left;lia) ltac:(pose proof(w2n_lt fp);lia) Len Fit G B Run)
as (p & _ & Result & _ & Gap & _ & Reg & Bank & r & Rc & Pos).
rewrite Ret in Result;injection Result as <-;rewrite Current in Rc;injection Rc as <-.
exists child,rec;split;[exact Ret|split;[exact Current|split;[exact Kind|split;[exact Active|split;[exact Pos|split;[pose proof(w2n_lt sp);lia|split;[exact Reg|split;[exact Bank|]]]]]]]].
exists child,rec,reg,bank,0;repeat first [assumption|split|lia];apply saved_root;try lia;try exact Kind;pose proof(w2n_lt sp);lia.
Qed.
End Qz2e8.

Module Qz2e9.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qze0 Qzfc Qz81 Qz55.
Open Scope N_scope.
Local Opaque evaluate.

(** Lexical scope can change the locals returned by the cut program. Its
    memory and globals are precisely those seen by the marked statement. *)
Theorem before_mark_state {F} mark target (u:state 64 F) p s:
caller_path mark target u p s ->
exists t,evaluate(before_mark mark p,s)=(None,t) /\memory_globals t=memory_globals u.
Proof.
induction 1.
- rewrite(before_target _ _ H);exists u;rewrite evaluate_eqn;auto.
- destruct IHcaller_path as (t & Tail & Mem).
cbn [before_mark];rewrite H,evaluate_eqn;cbn [evaluate_body];rewrite H0.
destruct(bool_decide _) eqn:Sh;[unfold set_var,upd_locals in Tail;rewrite Tail;eexists;split;[reflexivity|exact Mem]|].
match type of Sh with bool_decide ?P=false=>assert(Q:bool_decide P=true) by (apply bool_decide_spec;congruence);congruence end.
- cbn [before_mark];rewrite H,evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H0;exact IHcaller_path.
- destruct IHcaller_path as (t & Tail & Mem);destruct H0 as (vs & Args & Look & Cl).
cbn [before_mark];rewrite H,evaluate_eqn;cbn [evaluate_body];rewrite Args,Look.
destruct(clock s=?0) eqn:C;[apply N.eqb_eq in C;contradiction|];rewrite fix_clock_evaluate,H1.
destruct(_ && _)%bool eqn:Shapes.
+ lazymatch goal with |- context[evaluate(before_mark mark q,?st)]=>change(evaluate(before_mark mark q,st)=(None,t)) in Tail end;rewrite Tail;eexists;split;[reflexivity|exact Mem].
+ apply Bool.andb_false_iff in Shapes;destruct Shapes as [Bad|Bad];match type of Bad with bool_decide ?P=false=>assert(Q:bool_decide P=true) by (apply bool_decide_spec;congruence);congruence end.
Qed.
End Qz2e9.

Module Qz2ea.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz2e8 Qze0 Qz2e9 Qz1c7 Qzfc Qz55 Qz81 Qze3 Qzf7 Qze7 Qz173 Qz1da Qz5 Qz3 Qz1 Qz8c Qzd4 Qz2c9 Qz63 Qz18.
Open Scope N_scope.

Definition open_mark:=binding_name "child".
Definition root_open:=DecCall(strlit "child") One (strlit "frame_open") [loc "msg";Const(n2w 0)]
(Seq Skip (Seq preparation prepared)).
Example open_site:prefix_target open_mark [strlit "msg"] process_body=Some root_open.
Proof. reflexivity. Qed.


Local Opaque process_body preparation prepared guest_table evaluate.
Local Lemma root_lookup tab (msg:word 64) pc ls sh:
FLOOKUP tab (strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(function_body guestFn_frame_open,One)) ->
lookup_code tab (strlit "frame_open") [ValWord msg;ValWord(n2w 0)]=Some(pc,(ls,sh)) ->
pc=function_body guestFn_frame_open /\FLOOKUP ls (strlit "msg")=Some(ValWord msg) /\FLOOKUP ls (strlit "kind")=Some(ValWord(n2w 0)).
Proof. intros Fn;unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros [= <- <- <-];repeat split;reflexivity|discriminate]. Qed.
End Qz2ea.

Module Qz2eb.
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

Import Qz2e2 Qz2e3 Qz2c8 Qz2ca Qzec Qz2c Qz17b Qz1b9 Qz1a9 Qz1b0 Qz1 Qz68 Qz1bd Qz54 Qz2e4 Qz2e7 Qz2ea.
Local Opaque guest_table evaluate dispatcher.
Definition stop_slots:list N:=[0;104].
Definition stop_helpers:=List.map strlit ["pc_add"].
Definition outside_stop (ev addr:word 64):=forall i,List.In i stop_slots ->addr<>(ev+n2w i)%w.
Lemma stop_event_cells {F} (s t:state 64 F) j ev:
panSem.code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
event_step (dec_clock s) t (opcode_returned(n2w 0) j) ->
globals t=globals s /\forall addr,outside_stop ev addr ->memory t addr=memory s addr.
Proof.
intros C Ev (pc & z & rv & _ & _ & Work & Run & End).
set(en:=dispatch_entry(frame_call_state(before_selection(dec_clock s))pc)(w2w(n2w 0:word 8))) in Work,Run.
assert(Op:has_word en (strlit "op")(n2w 0)) by reflexivity.
pose proof(dispatched_stop_halts en z ev rv j C Op Ev Run Work) as (Globals & _).
pose proof(f_equal (@globals 64 F) End) as G;change(globals t=globals z) in G.
pose proof(f_equal (@memory 64 F) End) as M;change(memory t=memory z) in M.
split;[exact(eq_trans G Globals)|].
destruct(dispatch_route_sound _ _ _ stop_route en Op) as (_ & Path & _).
rewrite Path in Run;destruct(nullary_leaf_returns _ _ en z rv C stop_lookup Run) as (v & u & Body & Mem & _).
intros addr Sep;rewrite M,Mem.
set(entry:=set_locals FEMPTY(dec_clock en)) in Body.
assert(Calls:List.forallb(slot_routine(member_name stop_helpers)stop_slots)stop_helpers=true) by reflexivity.
assert(Check:frame_writes(member_name stop_helpers)stop_slots(function_body guestFn_op_stop)=true) by reflexivity.
assert(Glob:List.forallb (Qz2b5.preserves_key(strlit "ev") 2) stop_helpers=true) by(vm_compute;reflexivity).
pose proof(@slot_globals_checked F stop_helpers 2 Glob) as Env.
pose proof(frame_slots_separate (function_body guestFn_op_stop) entry ev _ _ addr C Ev Env (slot_calls_checked _ _ Calls) Check Sep) as Safe.
exact(run_memory_cell (function_body guestFn_op_stop) entry addr C Safe (_,_) (reached_root _ _) eq_refl _ _ Body).
Qed.
End Qz2eb.

Module Qz2ec.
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
Definition outside_live_frame (ev addr:word 64):=w2n addr<w2n ev \/ w2n ev+280<=w2n addr.
Lemma frame_address (p:word 64) i:w2n p+i<dimword 64 ->w2n(p+n2w i)%w=w2n p+i.
Proof. intro H;unfold word_add;rewrite !w2n_n2w;rewrite (N.mod_small i) by lia;apply N.mod_small;exact H. Qed.
Lemma separated_live_slot ev addr i:outside_live_frame ev addr ->w2n ev+280<=dimword 64 ->i<280 ->
addr<>(ev+n2w i)%w.
Proof. intros Sep End I ->;unfold outside_live_frame in Sep;rewrite frame_address in Sep by lia;lia. Qed.
End Qz2ec.

Module Qz2ed.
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
Definition raises_directly (op:word 8):=match dispatch_route (w2w op) dispatcher with
|Some(_,Some(Raise _ _))=>true|_=>false end.


Lemma direct_dispatch_no_return {F} (s t:state 64 F) op rv:
has_word s(strlit "op")(w2w op) ->raises_directly op=true ->
evaluate(dispatcher,s)<>(Some(panSem.Return rv),t).
Proof.
intros Op;unfold raises_directly;destruct(dispatch_route (w2w op) dispatcher) as [[n [leaf|]]|] eqn:R;try discriminate.
destruct leaf;try discriminate;intros _ Run;destruct(dispatch_route_sound _ _ _ R s Op) as (_ & Route & _);rewrite Route in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(FLOOKUP _ _),(eval s e);try discriminate;destruct(_ && _)%bool;discriminate.
Qed.
Theorem returned_byte_valid {F} (s t:state 64 F) op j:
event_step s t (opcode_returned op j) ->raises_directly op=false.
Proof.
intros (pc & z & rv & _ & _ & _ & Run & _);destruct(raises_directly op) eqn:B;[|reflexivity].
exfalso;refine(direct_dispatch_no_return (dispatch_entry(frame_call_state(before_selection s)pc)(w2w op)) z op rv _ B Run).
unfold has_word,dispatch_entry;cbn [set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz2ed.

Module Qz2ee.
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
Import Qz67 Qz51 Qzb.
Local Opaque guest_table function_body evaluate.
Lemma single_arg_word (nm:mlstring)(v:panSem.v 64):
list.LIST_REL (fun p e=>snd p=shape_of e) [(nm,One)] [v] ->exists w,v=ValWord w.
Proof.
intros Sh;inversion Sh as [|x y xs ys Eq Tail];subst x y xs ys.
destruct v as [[w]|fs|name fs];[exists w;reflexivity|discriminate Eq|discriminate Eq].
Qed.
Lemma caught_handler_body {F} (s t:state 64 F) exn:
code s=guest_table ->FLOOKUP(locals s)(strlit "err")=Some exn ->
evaluate(frame_error_call,s)=(None,t) ->
exists err ls u rv,exn=ValWord err /\FLOOKUP ls(strlit "err")=Some(ValWord err) /\
evaluate(function_body guestFn_frame_exception,set_locals ls(dec_clock s))=(Some(panSem.Return rv),u) /\state_frame t=state_frame u.
Proof.
intros C Err Call;destruct(Qz10.source_work_total statement_steps frame_error_call s) as (h & H).
destruct(discard_returned_grade _ _ _ _ h Call H) as (vs & b & ls & sh & rv & z & j & Args & L & Body & _ & -> & _).
cbn [frame_error_call extra.OPT_MMAP eval] in Args;rewrite Err in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "frame_exception")=Some([(strlit "err",One)],(function_body guestFn_frame_exception,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool eqn:A;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in A as [_ Shape];apply bool_decide_spec in Shape.
destruct(single_arg_word _ _ Shape) as [err ->].
lazymatch type of Body with evaluate(_,set_locals ?ls _) =_=>exists err,ls,z,rv end;repeat split;exact Body || reflexivity.
Qed.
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
Import Qz63 Qz4f.
Import Parameters.
Import Qz197.
Import Qz2df Qz2e0 Qz2e1.
Definition release_mark_ok {F} f (s:state 64 F) :=
forall hp fp sp m,arena_pointers s hp fp sp ->has_word s(strlit "m")m ->
(f=strlit "heap_release" ->valid_heap_mark m) /\
(f=strlit "frame_mem_release" ->safe_frame_mark sp m) /\
(f=strlit "scratch_release" ->safe_scratch_mark fp m).
Import Qz2ee.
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
End Qz2ef.

Module Qz2f0.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Open Scope N_scope.
Import Qz2da.
Import Qz42.
Import Qz2db Qz197 Qz1e.
Section Marks.
Context {F:Type} (root:prog 64) (start:state 64 F).
Definition captured_before c (v:panSem.v 64):=exists st key sh tail,
reached root start (DecCall key sh (strlit "heap_mark") [] tail) st /\
c<clock st /\ FLOOKUP(globals st)(strlit "heap_ptr")=Some v.
Lemma capture_earlier c d v:d<=c ->captured_before c v ->captured_before d v.
Proof. intros H (st & key & sh & tail & Site & T & Ptr);exists st,key,sh,tail;repeat split;auto;lia. Qed.
Definition mark_values names (s:state 64 F):=forall k,List.In k names ->
exists v,FLOOKUP(locals s)k=Some v /\ captured_before (clock s) v.
Lemma no_marks s:mark_values [] s.
Proof. intros k []. Qed.
Lemma marked_local_result names (s t:state 64 F) p r:
mark_values names s ->evaluate(p,s)=(r,t) ->resumes r ->mark_values(surviving_marks p names)t.
Proof.
intros Marks Run Ok k Inside;apply filter_In in Inside as [In Check];destruct(Marks k In) as [v [V B]].
exists v;split;[rewrite(mark_preserved_sound k p Check s t r Run Ok);exact V|].
apply(capture_earlier _ _ _ (evaluate_clock _ _ _ _ Run) B).
Qed.
Lemma retained_binding names k (s t:state 64 F) v:mark_values names s ->clock t<=clock s ->
mark_values(erase_mark k names)(set_var k v(set_locals(locals s)t)).
Proof.
intros Marks C x Inside;apply filter_In in Inside as [In Dif];apply Bool.negb_true_iff in Dif.
destruct(Marks x In) as [w [W B]];exists w;split;[|exact(capture_earlier _ _ _ C B)].
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _) as [E|N];[subst;rewrite (proj2(bool_decide_spec _) eq_refl) in Dif;discriminate|exact W].
Qed.
Local Opaque guest_table evaluate.
Lemma captured_binding names k sh f args q (s t:state 64 F) b ls rt v:
code s=guest_table ->reached root start(DecCall k sh f args q)s ->mark_values names s ->
Qz81.entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
mark_values(capture_mark k f args names)(set_var k v(set_locals(locals s)t)).
Proof.
intros Code Site Marks (vs & Args & L & Clock) Run.
pose proof(evaluate_clock _ _ _ _ Run) as Spent;change(clock t<=clock s-1) in Spent.
assert(Le:clock t<=clock s) by lia;unfold capture_mark.
destruct(bool_decide(f=strlit "heap_mark")) eqn:Name;[|exact(retained_binding _ _ _ _ _ Marks Le)].
apply bool_decide_spec in Name;subst f;destruct args as [|a args];[|exact(retained_binding _ _ _ _ _ Marks Le)].
change(Some []=Some vs) in Args;injection Args as <-.
unfold lookup_code in L;rewrite Code,heap_mark_entry in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as <- <- <-.
rewrite evaluate_eqn in Run;cbn [function_body guestFn_heap_mark body evaluate_body eval lookup_kvar globals set_locals dec_clock set_clock] in Run.
destruct(FLOOKUP(globals s)(strlit "heap_ptr")) as [w|] eqn:W;[|discriminate Run].
destruct(_<=?_) in Run;[injection Run as <- _|discriminate Run].
intros x In;destruct(decide(x=k)) as [->|Ne].
- exists w;split;[cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
exists s,k,sh,q;split;[exact Site|split;[change(clock t<clock s);lia|exact W]].
- apply(retained_binding names k s t w Marks Le x);apply filter_In;split;[destruct In as [Eq|In];congruence || assumption|].
apply Bool.negb_true_iff;destruct(bool_decide(x=k)) eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity].
Qed.
End Marks.
End Qz2f0.

Module Qz2f1.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Open Scope N_scope.
Import Qz2da.
Import Qz42.
Import Qz197 Qz2db Qz2f0 Qz1e.
Lemma reflected_mark_callee f ps p sh:
FLOOKUP guest_table f=Some(ps,(p,sh)) ->check_marks [] p=true.
Proof.
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst)) f=Some(ps,(p,sh)) ->check_marks [] p=true).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _) as [v|] eqn:L;[|discriminate].
intros [= ->];apply ALOOKUP_In in L;apply List.in_rev in L;pose proof all_heap_releases_checked as A.
rewrite forallb_forall in A;exact(A _ L).
Qed.
Local Opaque guest_table evaluate.
Lemma mark_entry_checked {F} (s:state 64 F) f args b ls sh:
code s=guest_table ->Qz81.entry_call s f args b ls sh ->check_marks [] b=true.
Proof.
intros C (vs & _ & Look & _);unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP guest_table f) as [[ps [p rt]]|] eqn:D;[|discriminate Look].
destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look];exact(reflected_mark_callee _ _ _ _ D).
Qed.
Lemma marks_idempotent p names:surviving_marks p(surviving_marks p names)=surviving_marks p names.
Proof. unfold surviving_marks;induction names as [|x xs IH];[reflexivity|];cbn;destruct(mark_preserved x p) eqn:E;cbn;rewrite ?E,IH;reflexivity. Qed.
Section Paths.
Context {F:Type} (start:state 64 F).
Variable root:prog 64.
Hypothesis root_checked:check_marks [] root=true.
Lemma decremented_marks names s:mark_values root start names s ->mark_values root start names (dec_clock s).
Proof.
intros H k In;destruct(H k In) as [v [V Before]];exists v;split;[exact V|].
apply(capture_earlier root start (clock s));[cbn [clock dec_clock set_clock];lia|exact Before].
Qed.
Theorem reached_heap_marks (p:prog 64) s:code start=guest_table ->reached root start p s ->
exists names,check_marks names p=true /\mark_values root start names s.
Proof.
intros C Site;induction Site.
- exists [];split;[exact root_checked|apply no_marks].
- destruct IHSite as (names & Syn & Marks);pose proof(path_code _ _ C _ _ Site) as Code.
destruct H;cbn [check_marks] in Syn.
+ exists(erase_mark x names);split;[exact Syn|];apply(retained_binding root start names x s s val Marks (N.le_refl _)).
+ exists names;apply andb_true_iff in Syn;tauto.
+ exists(surviving_marks p names);apply andb_true_iff in Syn;split;[tauto|exact(marked_local_result root start names s u p None Marks H I)].
+ exists names;apply andb_true_iff in Syn;destruct(negb _);tauto.
+ exists [];split;[exact(mark_entry_checked s _ _ _ _ _ Code H)|apply no_marks].
+ exists [];split;[exact(mark_entry_checked s _ _ _ _ _ Code H)|apply no_marks].
+ exists(surviving_marks p names);split;[exact Syn|];apply decremented_marks.
intros x In;apply filter_In in In as [In _];exact(Marks x In).
+ exists(surviving_marks p names);split;[cbn [check_marks];rewrite marks_idempotent;exact Syn|].
apply(marked_local_result root start names (dec_clock s) u p r (decremented_marks names s Marks) H2);destruct H3 as [->| ->];exact I.
+ exists(erase_mark key names);apply andb_true_iff in Syn as [_ Syn];split;[exact Syn|].
pose proof(evaluate_clock _ _ _ _ H0) as Cl;change(clock u<=clock s-1) in Cl.
exact(retained_binding root start names key s u exn Marks ltac:(lia)).
+ exists(capture_mark key f args names);apply andb_true_iff in Syn;split;[tauto|].
eapply(captured_binding root start);eassumption.
Qed.
Lemma heap_release_argument s args b ls sh names:
check_release(strlit "heap_release")args names=true ->mark_values root start names s ->
Qz81.entry_call s (strlit "heap_release") args b ls sh ->code s=guest_table ->
forall w,has_word(set_locals ls(dec_clock s))(strlit "m")w ->captured_before root start (clock s)(ValWord w).
Proof.
intros Check Values (vs & A & Lookup & _) Code w Arg.
unfold check_release in Check;destruct(decide(strlit "heap_release"=strlit "heap_release"));[|contradiction].
destruct args as [|a [|aa tail]];try discriminate Check;destruct a;try discriminate Check;destruct v;try discriminate Check.
apply existsb_exists in Check as (x & In & Eq);apply bool_decide_spec in Eq;subst x.
destruct(Values _ In) as [v [V Before]];cbn [OPT_MMAP eval] in A;rewrite V in A;injection A as <-.
unfold lookup_code in Lookup;rewrite Code,heap_release_entry in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
unfold has_word in Arg;cbn [locals set_locals list.ZIP list.MAP List.map] in Arg;rewrite FLOOKUP_FUPDATE_LIST in Arg.
change(Some v=Some(ValWord w)) in Arg;injection Arg as ->;exact Before.
Qed.
Theorem reached_release_argument kind args s b ls sh w:
code start=guest_table ->reached root start(Call kind(strlit "heap_release")args)s ->
Qz81.entry_call s (strlit "heap_release") args b ls sh ->
has_word(set_locals ls(dec_clock s))(strlit "m")w ->captured_before root start(clock s)(ValWord w).
Proof.
intros C Site Entry Arg;destruct(reached_heap_marks _ _ C Site) as (names & Syn & Values).
refine(heap_release_argument s args b ls sh names _ Values Entry (path_code _ _ C _ _ Site) w Arg).
destruct kind as [[dst [[tag [key handler]]|]]|];try exact Syn;apply andb_true_iff in Syn;tauto.
Qed.
Theorem reached_bound_release_argument k shape args q s b ls sh w:
code start=guest_table ->reached root start(DecCall k shape(strlit "heap_release")args q)s ->
Qz81.entry_call s (strlit "heap_release") args b ls sh ->
has_word(set_locals ls(dec_clock s))(strlit "m")w ->captured_before root start(clock s)(ValWord w).
Proof.
intros C Site Entry Arg;destruct(reached_heap_marks _ _ C Site) as (names & Syn & Values).
apply andb_true_iff in Syn as [Checked _].
exact(heap_release_argument s args b ls sh names Checked Values Entry (path_code _ _ C _ _ Site) w Arg).
Qed.
End Paths.
End Qz2f1.

Module Qz2f2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz5 Qz3 Qz1 Qz63.
Open Scope N_scope.

Import Qz197 Qz4f Qz2df Qz2ef Qz2f1 Qz2f0 Qz2db Qz81.
Local Opaque evaluate guest_table.
Definition heap_in_range {F} (s:state 64 F):=exists hp,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\valid_heap_mark hp.
Lemma heap_capture_valid {F} root (start s:state 64 F) w:
(forall st k sh tail,reached root start(DecCall k sh(strlit "heap_mark")[] tail)st ->
clock s<clock st ->heap_in_range st) ->captured_before root start(clock s)(ValWord w) ->valid_heap_mark w.
Proof.
intros H (st & k & sh & tail & Visit & Earlier & Value).
destruct(H _ _ _ _ Visit Earlier) as (hp & V & Range);rewrite V in Value;injection Value as ->;exact Range.
Qed.
Definition heap_writers:=map strlit ["mem_init";"alloc";"heap_release"].
Lemma heap_allocation_range {F} (s t:state 64 F) bytes value:code s=guest_table ->
has_word s(strlit "n")bytes ->heap_in_range s ->evaluate(function_body guestFn_alloc,s)=(Some(panSem.Return value),t) ->
heap_in_range t.
Proof.
intros C Narg (hp & H & Lo & Cap & Align) E.
destruct(heap_alloc_return _ _ _ _ C Narg E) as (p & P & Room & Upper & _ & _ & G).
rewrite H in P;injection P as <-;specialize(Room Cap);exists(heap_next hp bytes);split.
- rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold valid_heap_mark;split;[lia|split;[exact Upper|apply aligned_align]].
Qed.
Lemma heap_release_range {F} (s t:state 64 F) w v:has_word s(strlit "m")w ->
valid_heap_mark w ->evaluate(function_body guestFn_heap_release,s)=(Some(panSem.Return v),t) ->heap_in_range t.
Proof.
intros W B R;unfold function_body in R;cbn [guestFn_heap_release body] in R.
rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite fix_clock_evaluate in R.
rewrite (evaluate_eqn (Assign _ _ _)) in R;cbn [evaluate_body eval lookup_kvar] in R;unfold has_word in W;rewrite W in R.
destruct(is_valid_value _ _ _ _) in R;[|discriminate R];rewrite evaluate_eqn in R;cbn [evaluate_body eval] in R.
destruct(_<=?_) in R;[injection R as _ <-|discriminate R].
exists w;split;[cbn [globals empty_locals set_locals set_kvar set_global set_globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact B].
Qed.
Lemma heap_exception_range {F} (s t:state 64 F) f ps p rt tag v:
List.In f heap_writers ->FLOOKUP guest_table f=Some(ps,(p,rt)) ->code s=guest_table ->heap_in_range s ->
evaluate(p,s)=(Some(Exception tag v),t) ->heap_in_range t.
Proof.
intros In Decl C (hp & Ptr & Range) E;pose proof writer_exceptions_checked as T.
assert(Member:List.In f arena_functions) by(cbv [heap_writers arena_functions List.map List.In] in *;tauto).
apply forallb_forall with(x:=f) in T;[|exact Member];unfold exception_fields in T;rewrite Decl in T.
apply forallb_forall with(x:=strlit "heap_ptr") in T;[|left;reflexivity].
exists hp;split;[rewrite(before_exception_sound _ _ _ T s t tag v C E);exact Ptr|exact Range].
Qed.
Local Opaque guest_table evaluate.
Lemma heap_writer_return {F} (s t:state 64 F) f args b ls sh v:
List.In f heap_writers ->lookup_code guest_table f args=Some(b,(ls,sh)) ->code s=guest_table ->
base_addr s=n2w sourceBase ->heap_in_range s ->
(f=strlit "heap_release" ->forall w,FLOOKUP ls(strlit "m")=Some(ValWord w) ->valid_heap_mark w) ->
evaluate(b,set_locals ls s)=(Some(panSem.Return v),t) ->heap_in_range t.
Proof.
intros Listed Entry Code Base R Saved Run;cbn [heap_writers List.map List.In] in Listed.
destruct Listed as [<-|[<-|[<-|[]]]].
- assert(D:FLOOKUP guest_table(strlit "mem_init")=Some([],(function_body guestFn_mem_init,One))) by(vm_compute;reflexivity).
unfold lookup_code in Entry;rewrite D in Entry;destruct(_ && _)%bool in Entry;[injection Entry as <- _ _|discriminate Entry].
destruct(init_arenas (set_locals ls s) t v Base Run) as (hp & fp & sp & (P & _) & Lo & Hi & _ & _ & _ & A & _).
exists hp;exact(conj P(conj Lo(conj Hi A))).
- assert(D:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One))) by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ D Entry) as (n & _ & NArg & ->).
exact(heap_allocation_range (set_locals ls s)t n v Code NArg R Run).
- destruct(unary_entry_value _ _ _ _ _ _ _ _ heap_release_entry Entry) as (m & _ & M & ->).
exact(heap_release_range (set_locals ls s)t m v M (Saved eq_refl m M) Run).
Qed.
End Qz2f2.

Module Qz2f3.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Open Scope N_scope.
Import Qz2da.
Import Qz42.
Import Qz2db.
Import asm.
Import Qz2dc Qz2dd Qz197.
Import Qz2de Qz2f2.
Definition uses_mark_expr (p:prog 64) e:=match p with
|Dec _ _ rhs _=>rhs=e |panLang.Call _ _ args|DecCall _ _ _ args _=>List.In e args|_=>False end.
Inductive arena_origin {F} a root (start:state 64 F) v:Prop:=
|origin_capture k sh q s:reached root start(DecCall k sh(take_name a)[] q)s ->
FLOOKUP(globals s)(arena_global a)=Some v ->arena_origin a root start v
|origin_record p s e:reached root start p s ->uses_mark_expr p e ->record_mark a e=true ->
eval s e=Some v ->arena_origin a root start v.








Lemma select_fourth_mark {F} (s:state 64 F) x y z e b ls sh:
entry_call s(strlit "_decode_witness_node_mpt")[x;y;z;e] b ls sh ->code s=guest_table ->
exists val,eval s e=Some val /\FLOOKUP ls(strlit "mark")=Some val.
Proof.
intros (vs & A & L & _) C;cbn [OPT_MMAP] in A.
destruct(eval s x),(eval s y),(eval s z),(eval s e) eqn:E;try discriminate A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "_decode_witness_node_mpt")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(function_body guestFn__decode_witness_node_mpt,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
eexists;split;[reflexivity|cbn [list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.
Local Opaque guest_table evaluate.
End Qz2f3.

Module Qz2f4.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Open Scope N_scope.
Import Qz2da.
Import Qz42.
Import Qz2db.
Import asm.
Import Qz2dc Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Local Opaque guestAst.




Local Opaque evaluate guest_table.
Section Sources.
Context {F:Type} (a:arena_kind) (root:prog 64) (start:state 64 F).
Variable Checked:arena_sources a [] root=true.
Variable Code:code start=guest_table.
Let Origin:=arena_origin a root start.


Definition release_in (p:prog 64) f args:=match p with
|panLang.Call _ g xs|DecCall _ _ g xs _=>g=f /\xs=args|_=>False end.
Lemma release_checked p f args names:release_in p f args ->arena_sources a names p=true ->arena_release_args a f args names=true.
Proof.
destruct p;cbn [release_in];try contradiction;intros [-> ->] H;cbn [arena_sources] in H.
- destruct o as [[dst [[tag [k h]]|]]|];try apply andb_true_iff in H as [H _];unfold accepts_mark in *;tauto || (apply andb_true_iff in H;tauto).
- apply andb_true_iff in H as [A _];unfold accepts_mark in A;apply andb_true_iff in A;tauto.
Qed.


End Sources.
End Qz2f4.

Module Qz2f5.
Import Base Classical.
Import words alignment.
Import lemmas.
Import panSem.

Import Parameters SourceSemantics.
Import Qz4f Qz63 Qz18 Qz4a Qz135 Qz12d.
Open Scope N_scope.

Definition polynomial_region (p:word 64) :=
sourceBase<=w2n p /\ w2n p+416<=scratchStart /\ aligned 3 p=true.
Lemma heap_word_access (p:word 64) :
sourceBase<=w2n p -> w2n p<scratchStart -> aligned 3 p=true -> ordinaryDomain p.
Proof.
intros Low High Align;apply aligned_iff in Align;change (w2n p mod 8=0) in Align.
unfold ordinaryDomain;apply pan_globalsProof.in_addresses;exists ((w2n p-sourceBase)/8);split.
- change (p=(n2w sourceBase+n2w ((w2n p-sourceBase)/8)*n2w 8)%w).
rewrite word_mul_n2w,word_add_n2w;rewrite <-(n2w_w2n p) at 1;f_equal.
unfold sourceBase in *;lia.
- change ((w2n p-2701131776)/8<3888119741);change (w2n p<2952790016) in High;lia.
Qed.
Lemma polynomial_region_access {F} (s:state 64 F) p : mapped s -> polynomial_region p -> accessible_coefficients s p.
Proof.
intros [_ Dom] (Low & Room & A) j k J K;cbn zeta.
assert (Val:w2n(p+n2w(32*j+8*k))%w=w2n p+(32*j+8*k)).
{ apply frame_slot_offset;change (dimword 64) with 18446744073709551616;change (w2n p+416<=2952790016) in Room;lia. }
assert (Al:aligned 3 (p+n2w(32*j+8*k))%w=true).
{ apply aligned_iff in A;apply aligned_iff;rewrite Val;change ((w2n p+(32*j+8*k)) mod 8=0);change (w2n p mod 8=0) in A;lia. }
split;[exact Al|rewrite Dom;apply heap_word_access;try rewrite Val;lia || assumption].
Qed.
Definition array_base (hp:word 64) i :=(hp+n2w(416*i))%w.
Lemma next_polynomial_heap hp : aligned 3 hp=true -> w2n hp<=scratchStart ->
w2n(heap_next hp (n2w 416))=w2n hp+416.
Proof.
intros A B;apply aligned_iff in A;change (w2n hp mod 8=0) in A;change (w2n hp<=2952790016) in B.
unfold heap_next;rewrite w2n_align;change (w2n(hp+n2w 423)%w/8*8=w2n hp+416).
rewrite frame_slot_offset by (change (dimword 64) with 18446744073709551616;lia);lia.
Qed.
Lemma array_base_value hp i : w2n hp+416*i<dimword 64 -> w2n(array_base hp i)=w2n hp+416*i.
Proof. apply frame_slot_offset. Qed.
Definition inverse_space (hp:word 64) := sourceBase<=w2n hp /\ w2n hp+2496<=scratchStart /\ aligned 3 hp=true.
Lemma inverse_region hp i:inverse_space hp -> i<6 -> polynomial_region (array_base hp i).
Proof.
intros (Low & Cap & A) I;assert (Addr:w2n(array_base hp i)=w2n hp+416*i) by (apply array_base_value;change (w2n hp+2496<=2952790016) in Cap;change (dimword 64) with 18446744073709551616;lia).
split;[rewrite Addr;lia|split;[rewrite Addr;lia|]];apply aligned_iff;apply aligned_iff in A;rewrite Addr;change ((w2n hp+416*i) mod 8=0);change (w2n hp mod 8=0) in A;lia.
Qed.
End Qz2f5.

Module Qz2f6.
Import Base Classical.
Import words alignment.
Import lemmas.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz3 Qz5 Qz2f5 Qz9f Qz63 Qz4f Qz197 Qzdd Qz18 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition array_names:=List.map strlit ["r0";"r1";"s0";"s1";"q";"tmp"].
Fixpoint alloc_prefix names (tail:prog 64) :=
match names with []=>tail | key::rest=>DecCall key One (strlit "alloc") [panLang.Const(n2w 416)] (alloc_prefix rest tail) end.
Definition initialized_body:=match function_body guestFn_fq12_inv with
|DecCall _ _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ tail))))))=>tail
|_=>panLang.Skip end.
Example checked_allocation_prefix:function_body guestFn_fq12_inv=
DecCall(strlit "mark") One (strlit "heap_mark") [] (alloc_prefix array_names initialized_body).
Proof. reflexivity. Qed.
Fixpoint bind_arrays (hp:word 64) offset names (ls:fmap decname (v 64)) :=
match names with []=>ls|key::rest=>bind_arrays hp (offset+1) rest (ls |+ (key,ValWord(array_base hp offset))) end.
Definition named_array_layout {F} (s:state 64 F) hp :=
forall name idx,List.nth_error array_names idx=Some name -> has_word s name (array_base hp (N.of_nat idx)).







Lemma six_bindings {F} (s:state 64 F) hp ls :
locals s=bind_arrays hp 0 array_names ls -> named_array_layout s hp.
Proof.
intros L name idx H;unfold has_word;rewrite L;do 6 (destruct idx as [|idx];[injection H as <-;cbn [array_names List.map bind_arrays];rewrite !FLOOKUP_UPDATE;reflexivity|]).
destruct idx;discriminate H.
Qed.
End Qz2f6.

Module Qz2f7.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz40 Qz64 Qz137 Qz122 Qz135 Qz136 Qz138 Qz139.
Open Scope N_scope.
Import Ast.
Import Qz219 Qz81 Qz146 Qz21f Qz145 Qzc7 Qzb7.
Import Qz221 Qz21a Qz7f Qz10 Qzc Qz18.
Import Qze0 Qz40 Qz2a7.
Import extra.
Import Qz2a8 Qz42 Qzb3 Qzb6.
Import Qz2a9 Qz21e Qz146 Qz21a Qz21f Qz134 Qz129 Qzfe Qz11c Qz12d.
Import Qz2ae Qz82 Qz56 Qz41 Qz125 Qz12a Qzdb Qz128 Qzdd Qz109 Qz68 Qz12c.
Import lemmas.
Import Qz134 Qz2f6 Qz68 Qz122 Qz115 Qzd6 Qzfe Qz50.
Local Opaque evaluate.


Definition modulus_address i:exp 64:=if i=?0 then Var Local(strlit "r0") else Op asm.Add [Var Local(strlit "r0");Const(n2w(32*i))].
Definition modulus_rhs a b c d:exp 64:=panLang.RStruct [Const(n2w a);Const(n2w b);Const(n2w c);Const(n2w d)].
Definition modulus_store i a b c d:prog 64:=Store (modulus_address i)(modulus_rhs a b c d).
Definition modulus_constants: list (N*N*N*N*N):=[
(0,5544790254283102953,13698472384431417117,4628036095437277618,2762764518496934255);
(6,10102850021236865696,15026249742141879542,2169086236411634456,2710440286313254821);
(12,15230403791020821917,754611498739239741,7381016538464732716,1011752739694698287)].






Fixpoint write_modulus cs (tail:prog 64):=match cs with []=>tail |(i,a,b,c,d)::rest=>Seq(modulus_store i a b c d)(write_modulus rest tail) end.
Definition after_constants:=match initialized_body with Seq _ (Seq _ (Seq _ (Seq _ tail)))=>tail|_=>panLang.Skip end.
Definition first_clear:=panLang.Call (Some(None,None))(strlit "memzero")[Var Local(strlit "r0");Const(n2w 416)]:prog 64.
Example actual_modulus_setup:initialized_body=Seq first_clear (write_modulus modulus_constants after_constants).
Proof. reflexivity. Qed.
End Qz2f7.

Module Qz2f8.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz40 Qz64 Qz137 Qz122 Qz135 Qz136 Qz138 Qz139.
Open Scope N_scope.
Import Ast.
Import Qz219 Qz81 Qz146 Qz21f Qz145 Qzc7 Qzb7.
Import Qz221 Qz21a Qz7f Qz10 Qzc Qz18.
Import Qze0 Qz40 Qz2a7.
Import extra.
Import Qz2a8 Qz42 Qzb3 Qzb6.
Import Qz2a9 Qz21e Qz146 Qz21a Qz21f Qz134 Qz129 Qzfe Qz11c Qz12d.
Import Qz2ae Qz82 Qz56 Qz41 Qz125 Qz12a Qzdb Qz128 Qzdd Qz109 Qz68 Qz12c.
Import lemmas.
Definition lead_expr:=panLang.Load quad_shape (indexed_address (strlit "r1")(strlit "d1") 32).
Definition inverse_bind:=DecCall (strlit "linv") quad_shape (strlit "fq_inv") [Var Local(strlit "lead")] reduce_then_rotate.
Definition read_lead:=Dec(strlit "lead") quad_shape lead_expr inverse_bind.
Example inverse_data:arithmetic_body(arithmetic_function 9)(function_body guestFn_fq_inv)=true.
Proof. vm_compute;reflexivity. Qed.
Definition before_lead {F} (s:state 64 F) n:=exists a b qb x y tmp lead v,
mapped s /\has_word s (strlit "r0") a /\has_word s (strlit "r1") b /\has_word s (strlit "q") qb /\
has_word s (strlit "d1")(n2w n) /\FLOOKUP(locals s)(strlit "d0")=Some v /\degree_certificate s a 13 v /\
n<13 /\0<lead<bn_prime /\slot_number s b n lead /\reduced_array s a /\reduced_array s b /\
accessible_coefficients s a /\array_disjoint a b /\array_disjoint qb a /\array_disjoint qb b /\
has_word s (strlit "s0") x /\has_word s (strlit "s1") y /\has_word s (strlit "tmp") tmp /\
w2n tmp+416<dimword 64 /\w2n a+416<dimword 64 /\separated_ranges tmp a.
Lemma marked_entry {F} mark target (u:state 64 F) p s:caller_path mark target u p s ->mark p=true ->s=u.
Proof. destruct 1;congruence. Qed.
Lemma actual_inverse_bind {F} (s u:state 64 F) n:
before_lead s n ->caller_path reduction_site_mark reduce_then_rotate u read_lead s ->rotation_inputs u n.
Proof.
intros (a & b & qb & x & y & tmp & lead & v & M & A & B & Q & D1 & D0 & Degree & N & Pos & Slot & Ra & Rb & Acc & AB & QA & QB & X & Y & Tmp & Tr & Ar & Sep) Path.
unfold read_lead in Path;inversion Path;subst.
unfold inverse_bind in H7;inversion H7;subst.
pose proof(marked_entry _ _ _ _ _ H14 eq_refl) as Same;subst u.
assert(Num:number v0 lead).
{ apply(loaded_slot s (indexed_address (strlit "r1")(strlit "d1") 32) b n lead v0);[rewrite(indexed_eval _ _ _ _ _ 32 B D1);unfold indexed_word;rewrite word_mul_n2w,N.mul_comm;reflexivity|exact Slot|exact H5]. }
destruct H9 as (vs & Args & Look & _);cbn [extra.OPT_MMAP eval set_var set_locals locals] in Args;rewrite FLOOKUP_UPDATE in Args;injection Args as <-.
pose proof(proj1 M) as Code.
assert(Decl:FLOOKUP guest_table(strlit "fq_inv")=Some([(strlit "a",quad_shape)],(function_body guestFn_fq_inv,quad_shape))) by (vm_compute;reflexivity).
unfold lookup_code in Look;change(code(set_var _ _ s)) with (code s) in Look;rewrite Code,Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
lazymatch type of H11 with evaluate(_,?st)=_=>set (entry:=st) in H11 end.
assert(Answer:fq_inv_result lead v1) by (apply(fq_inv_answer entry mid lead v1 Code);[exists v0;split;[reflexivity|exact Num]|lia|exact H11]).
assert(Mem:memory mid=memory s) by (exact(f_equal fst (@arithmetic_body_sound F _ (arithmetic_functions_sound 9) _ inverse_data entry mid _ Code H11))).
set (u:=set_var(strlit "linv") v1 (set_locals(locals(set_var(strlit "lead") v0 s))mid)).
assert(Dom:memaddrs u=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ H11)).
assert(UM:mapped u) by exact(mapped_preserved _ _ _ _ H11 (M:mapped entry)).
assert(Cells:forall base,same_coefficients s u base).
{ intros base j k J K;unfold coefficient_cell;change(memory u) with (memory mid);rewrite Mem;reflexivity. }
assert(Degree':degree_certificate u a 13 v).
{ unfold degree_certificate,zero_suffix,empty_slot,coefficient_cell in Degree|-*;change(memory u) with (memory mid);rewrite Mem;exact Degree. }
exists a,b,qb,x,y,tmp,lead,v1,v;split;[exact N|split;[lia|split;[exact Answer|split;[exact AB|split;[exact QA|split;[exact QB|]]]]]].
assert(Slots:forall key,key<>strlit "linv" ->key<>strlit "lead" ->FLOOKUP(locals u)key=FLOOKUP(locals s)key).
{ intros key I L;unfold u;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- unfold division_context;split;[exact UM|];unfold has_word;repeat first [solve[unfold accessible_coefficients;rewrite Dom;exact Acc]|split|rewrite Slots by discriminate;assumption|exact eq_refl|exact (slot_memory s u b n lead Mem Slot)|apply(reduced_transfer s u _ (Cells _));assumption|unfold accessible_coefficients in *;rewrite Dom;exact Acc].
- split;[rewrite Slots by discriminate;exact D0|split;[exact Degree'|]].
unfold has_word;repeat first [split|rewrite Slots by discriminate;assumption|assumption].
Qed.
End Qz2f8.

Module Qz2f9.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz40 Qz64 Qz137 Qz122 Qz135 Qz136 Qz138 Qz139.
Open Scope N_scope.
Import Ast.
Import Qz219 Qz81 Qz146 Qz21f Qz145 Qzc7 Qzb7.
Import Qz221 Qz21a Qz7f Qz10 Qzc Qz18.
Import Qze0 Qz40 Qz2a7.
Import extra.
Import Qz2a8 Qz42 Qzb3 Qzb6.
Import Qz2a9 Qz21e Qz146 Qz21a Qz21f Qz134 Qz129 Qzfe Qz11c Qz12d.
Import Qz2ae Qz82 Qz56 Qz41 Qz125 Qz12a Qzdb Qz128 Qzdd Qz109 Qz68 Qz12c.
Import lemmas.
Import Qz2f8 Qz1bf Qz67 Qz4a Qz8f Qz1c Qz12b Qz4d.
Import alignment.
Definition clear_quotient:=panLang.Call (Some(None,None))(strlit "memzero")
[Var Local(strlit "q");panLang.Const(n2w 416)]:prog 64.
Definition clearing_lead:=Seq clear_quotient read_lead.
Definition clear_mark (p:prog 64):=match p with Seq (panLang.Call _ f _) (Dec key _ _ _)=>
bool_decide(f=strlit "memzero") && bool_decide(key=strlit "lead")|_=>false end.


Lemma quotient_clear_cells {F} (s t:state 64 F) qb :
code s=guest_table ->has_word s (strlit "q") qb ->aligned 3 qb -> w2n qb+416<=dimword 64 ->
evaluate(clear_quotient,s)=(None,t) ->locals t=locals s /\
forall base,w2n base+416<dimword 64 ->separated_ranges qb base ->same_coefficients s t base.
Proof.
intros C Q Align Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)
as (vs & p & ls & sh & ret & mid & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Q in Args;injection Args as <-.
destruct(clear_word_call s mid 416 qb p ls sh ret ltac:(vm_compute;reflexivity) eq_refl C Look Align Room Body) as (_ & Out).
split;[reflexivity|intros base Fit Sep j k J K;unfold coefficient_cell;apply Out].
unfold outside_allocation,separated_ranges in *;rewrite frame_slot_offset by lia;lia.
Qed.
Lemma degree_stable {F} (s t:state 64 F) base n v:n<=13 ->same_coefficients s t base ->
degree_certificate s base n v ->degree_certificate t base n v.
Proof.
intros Bound Cells [Neg|(d & Small & V & NZ & High)];[left;split;[exact(proj1 Neg)|exact(zero_transfer _ _ _ _ Cells (proj2 Neg))]|].
right;exists d;repeat split;try assumption;[|exact(zero_transfer _ _ _ _ Cells High)].
intros Empty;apply NZ;intros k K;rewrite <-(Cells d k ltac:(lia) K);exact(Empty k K).
Qed.
Lemma clearing_preserves_lead {F} (s t:state 64 F) n:
before_lead s n ->
(forall a b qb,has_word s (strlit "r0") a ->has_word s (strlit "r1") b ->has_word s (strlit "q") qb ->
aligned 3 qb /\w2n qb+416<=dimword 64 /\w2n b+416<dimword 64 /\separated_ranges qb a /\separated_ranges qb b) ->
evaluate(clear_quotient,s)=(None,t) ->before_lead t n.
Proof.
intros (a & b & qb & x & y & tmp & lead & v & M & A & B & Q & D1 & D0 & Degree & N & Pos & Slot & Ra & Rb & Acc & AB & QA & QB & X & Y & Tmp & Tr & Ar & Sep) Layout E.
destruct(Layout a b qb A B Q) as (Align & Room & Br & Sa & Sb).
destruct(quotient_clear_cells _ _ qb (proj1 M) Q Align Room E) as (Loc & Cells).
pose proof(Cells a Ar Sa) as Ca;pose proof(Cells b Br Sb) as Cb.
exists a,b,qb,x,y,tmp,lead,v;split;[exact(mapped_preserved _ _ _ _ E M)|].
unfold has_word in *;rewrite Loc.
repeat first [assumption|exact(degree_stable s t a 13 v ltac:(lia) Ca Degree)|exact(slot_cells_transfer s t b n lead (fun k K=>Cb n k N K) Slot)|exact(reduced_transfer s t a Ca Ra)|exact(reduced_transfer s t b Cb Rb)|
solve[unfold accessible_coefficients;rewrite(proj1(evaluate_invariants _ _ _ _ E));exact Acc]|split].
Qed.
Lemma clear_and_bind {F} (s u:state 64 F) n:before_lead s n ->
(forall a b qb,has_word s (strlit "r0") a ->has_word s (strlit "r1") b ->has_word s (strlit "q") qb ->
aligned 3 qb /\w2n qb+416<=dimword 64 /\w2n b+416<dimword 64 /\separated_ranges qb a /\separated_ranges qb b) ->
caller_path reduction_site_mark reduce_then_rotate u clearing_lead s ->rotation_inputs u n.
Proof.
intros Data Layout Path;unfold clearing_lead in Path;inversion Path;subst.
eapply actual_inverse_bind;[eapply clearing_preserves_lead;[exact Data|exact Layout|eassumption]|eassumption].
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
Import Qz3 Qz5 Qz1 Qz40 Qz64 Qz137 Qz122 Qz135 Qz136 Qz138 Qz139.
Open Scope N_scope.
Import Ast.
Import Qz219 Qz81 Qz146 Qz21f Qz145 Qzc7 Qzb7.
Import Qz221 Qz21a Qz7f Qz10 Qzc Qz18.
Import Qze0 Qz40 Qz2a7.
Import extra.
Import Qz2a8 Qz42 Qzb3 Qzb6.
Import Qz2a9 Qz21e Qz146 Qz21a Qz21f Qz134 Qz129 Qzfe Qz11c Qz12d.
Import Qz2ae Qz82 Qz56 Qz41 Qz125 Qz12a Qzdb Qz128 Qzdd Qz109 Qz68 Qz12c.
Import lemmas.
Import Qz2f8 Qz2f9.
Definition degree_bind key src q:=DecCall key One (strlit "fq_poly_deg")
[Var Local src;panLang.Const(n2w 13)] q:prog 64.
Local Opaque reduce_then_rotate guest_table function_body evaluate.
Lemma observed_degree_bind {F} key src q (s u:state 64 F) ptr:
mapped s ->has_word s src ptr ->accessible_coefficients s ptr ->
caller_path reduction_site_mark reduce_then_rotate u (degree_bind key src q) s ->
exists v st,caller_path reduction_site_mark reduce_then_rotate u q st /\
known_degree s ptr v /\memory st=memory s /\memaddrs st=memaddrs s /\
locals st=locals s |+ (key,v) /\ mapped st.
Proof.
intros M Ptr Acc Path;unfold degree_bind in Path;inversion Path;subst.
match goal with H:entry_call _ _ _ _ _ _|-_=>destruct H as (vs & Args & Look & _) end.
cbn [extra.OPT_MMAP eval] in Args;rewrite Ptr in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(function_body guestFn_fq_poly_deg,One))) by (vm_compute;reflexivity).
pose proof(proj1 M) as C;unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?t)|-_=>set(entry:=st) in H;rename H into Body end.
match goal with H:caller_path _ _ _ q ?st|-_=>exists v,st;split;[exact H|] end.
split;[exact(fq_degree_exact entry mid ptr v C eq_refl eq_refl Acc Body)|].
split;[exact(f_equal fst (@arithmetic_body_sound F _ (arithmetic_functions_sound 2) (function_body guestFn_fq_poly_deg) ltac:(vm_compute;reflexivity) entry mid _ C Body))|].
split;[exact(proj1(evaluate_invariants _ _ _ _ Body))|split;[reflexivity|exact(mapped_preserved _ _ _ _ Body (M:mapped entry))]].
Qed.
Definition degree_guard:prog 64:=If (Cmp asm.NotLess (Const(n2w 0))(Var Local(strlit "d1"))) panLang.Break panLang.Skip.
Definition dividend_scan:=degree_bind (strlit "d0")(strlit "r0") clearing_lead.
Example pass_scan_shape:euclid_pass=degree_bind (strlit "d1")(strlit "r1")(Seq degree_guard dividend_scan).
Proof. reflexivity. Qed.
Lemma guard_rejects_empty {F} (s t:state 64 F):
has_word s (strlit "d1")(n2w 0-n2w 1)%w ->evaluate(degree_guard,s)<>(None,t).
Proof.
intros D Run;rewrite evaluate_eqn in Run;cbn [degree_guard evaluate_body eval] in Run;rewrite D in Run.
change(evaluate(panLang.Break,s)=(None,t)) in Run;rewrite evaluate_eqn in Run;discriminate Run.
Qed.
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
Import Qz3 Qz5 Qz1 Qz40 Qz64 Qz137 Qz122 Qz135 Qz136 Qz138 Qz139.
Open Scope N_scope.
Import Ast.
Import Qz219 Qz81 Qz146 Qz21f Qz145 Qzc7 Qzb7.
Import Qz221 Qz21a Qz7f Qz10 Qzc Qz18.
Import Qze0 Qz40 Qz2a7.
Import extra.
Import Qz2a8 Qz42 Qzb3 Qzb6.
Import Qz2a9 Qz21e Qz146 Qz21a Qz21f Qz134 Qz129 Qzfe Qz11c Qz12d.
Import Qz2ae Qz82 Qz56 Qz41 Qz125 Qz12a Qzdb Qz128 Qzdd Qz109 Qz68 Qz12c.
Import lemmas.
Import Qz2f8 Qz2f9.
Import Qz2fa.
Import alignment.
Definition pass_arrays {F} (s:state 64 F):=exists a b qb x y tmp,
has_word s (strlit "r0") a /\has_word s (strlit "r1") b /\has_word s (strlit "q") qb /\
has_word s (strlit "s0") x /\has_word s (strlit "s1") y /\has_word s (strlit "tmp") tmp /\
reduced_array s a /\reduced_array s b /\accessible_coefficients s a /\accessible_coefficients s b /\
aligned 3 qb /\w2n qb+416<=dimword 64 /\w2n a+416<dimword 64 /\w2n b+416<dimword 64 /\
w2n tmp+416<dimword 64 /\separated_ranges qb a /\separated_ranges qb b /\separated_ranges a b /\separated_ranges tmp a.
Local Opaque euclid_pass reduce_then_rotate clearing_lead dividend_scan guest_table evaluate.
Lemma guard_path {F} (s u:state 64 F):
caller_path reduction_site_mark reduce_then_rotate u (Seq degree_guard dividend_scan) s ->
evaluate(degree_guard,s)=(None,s) /\caller_path reduction_site_mark reduce_then_rotate u dividend_scan s.
Proof. intros P;inversion P;subst;pose proof(guarded_fallthrough degree_guard s mid eq_refl H2) as Eq;subst mid;auto. Qed.
Theorem pass_supplies_rotation {F} (s u:state 64 F):
mapped s ->pass_arrays s ->caller_path reduction_site_mark reduce_then_rotate u euclid_pass s ->
exists n,rotation_inputs u n.
Proof.
intros M (a & b & qb & x & y & tmp & A & B & Q & X & Y & T & Ra & Rb & Aa & Ab & Align & Rq & Ar & Br & Tr & Qa & Qb & Apart & Sep) Path.
rewrite pass_scan_shape in Path.
destruct(observed_degree_bind _ _ _ _ _ b M B Ab Path) as (d1 & s1 & Guard & Deg1 & Mem1 & Dom1 & Loc1 & M1).
destruct(guard_path _ _ Guard) as (G & Tail).
assert(Have1:FLOOKUP(locals s1)(strlit "d1")=Some d1) by (rewrite Loc1,FLOOKUP_UPDATE;reflexivity).
destruct Deg1 as [[Zero _]|(n & Small & -> & NZ & _)].
{ rewrite Zero in Have1;contradiction(guard_rejects_empty _ _ Have1 G). }
assert(A1:has_word s1 (strlit "r0") a) by (unfold has_word;rewrite Loc1,FLOOKUP_UPDATE;exact A).
assert(Ac1:accessible_coefficients s1 a) by (unfold accessible_coefficients;rewrite Dom1;exact Aa).
destruct(observed_degree_bind _ _ _ _ _ a M1 A1 Ac1 Tail) as (v & st & Rest & Degree & Mem & Dom & Loc & Map).
assert(Data:memory st=memory s) by congruence.
assert(Keys:forall k,k<>strlit "d1" ->k<>strlit "d0" ->FLOOKUP(locals st)k=FLOOKUP(locals s)k).
{ intros k K1 K0;rewrite Loc,Loc1,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Qst:has_word st (strlit "q") qb) by (unfold has_word;rewrite Keys by discriminate;exact Q).
assert(Ast:has_word st (strlit "r0") a) by (unfold has_word;rewrite Keys by discriminate;exact A).
assert(Bst:has_word st (strlit "r1") b) by (unfold has_word;rewrite Keys by discriminate;exact B).
exists n;eapply clear_and_bind;[| |exact Rest].
- destruct(Rb n Small) as (lead & Slot & L).
assert(Pos:0<lead) by (destruct(N.eq_dec lead 0);[exfalso;exact(NZ (proj2(numbered_slot_empty _ _ _ _ Slot) e))|lia]).
assert(Cells:forall base,same_coefficients s st base) by (intros base j k J K;unfold coefficient_cell;rewrite Data;reflexivity).
exists a,b,qb,x,y,tmp,lead,v;split;[exact Map|split;[exact Ast|split;[exact Bst|split;[exact Qst|]]]].
split;[unfold has_word;rewrite Loc,FLOOKUP_UPDATE;exact Have1|split;[rewrite Loc,FLOOKUP_UPDATE;reflexivity|]].
split;[exact(degree_stable s1 st a 13 v ltac:(lia) (fun j k J K=>ltac:(unfold coefficient_cell;rewrite Mem;reflexivity)) Degree)|].
assert(Access:accessible_coefficients st a) by (unfold accessible_coefficients;rewrite Dom,Dom1;exact Aa).
repeat first [assumption|exact(conj Pos L)|exact(slot_memory s st b n lead Data Slot)|exact(reduced_transfer s st a (Cells a) Ra)|exact(reduced_transfer s st b (Cells b) Rb)|
solve[apply array_disjoint_ranges;unfold separated_ranges in *;lia]|solve[unfold has_word;rewrite Keys by discriminate;assumption]|split].
- intros a' b' qb' A' B' Q';unfold has_word in Ast,Bst,Qst,A',B',Q';rewrite Ast in A';rewrite Bst in B';rewrite Qst in Q';injection A' as <-;injection B' as <-;injection Q' as <-;auto.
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
Import Qz3 Qz5 Qz1 Qz40 Qz64 Qz137 Qz122 Qz135 Qz136 Qz138 Qz139.
Open Scope N_scope.
Import Ast.
Import Qz219 Qz81 Qz146 Qz21f Qz145 Qzc7 Qzb7.
Import Qz221 Qz21a Qz7f Qz10 Qzc Qz18.
Import Qze0 Qz40 Qz2a7.
Import extra.
Import Qz2a8 Qzfc Qz11.
Local Opaque evaluate source_work.
Lemma path_result {F} mark target (u:state 64 F) p s:caller_path mark target u p s ->
forall r t,evaluate(p,s)=(r,t) ->exists last,evaluate(target,u)=(r,last).
Proof.
intro Path;induction Path;intros r t E;[eauto|..].
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite H0 in E.
assert(B:bool_decide(sh=shape_of v)=true) by (apply bool_decide_spec;exact H1);rewrite B in E.
destruct(evaluate(b,_)) as [res z] eqn:Run;injection E as -> _;exact(IHPath _ z eq_refl).
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,H0 in E;exact(IHPath _ _ E).
- destruct H0 as (vs & Args & Look & Clock);apply N.eqb_neq in Clock.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Args,Look,Clock,fix_clock_evaluate,H1 in E.
assert(B:bool_decide(shape_of v=sh) && bool_decide(shape_of v=rt)=true) by (apply Bool.andb_true_iff;split;apply bool_decide_spec;assumption).
rewrite B in E;destruct(evaluate(q,_)) as [res z] eqn:Run;injection E as -> _;exact(IHPath _ z eq_refl).
Qed.
Definition bypassed {F} mark p (s:state 64 F):=
evaluate(before_mark mark p,s)=evaluate(p,s) /\
source_work statement_steps (before_mark mark p) s=source_work statement_steps p s.
Local Ltac open_tail_evaluation :=
match goal with |- evaluate(?l,?st)=evaluate(?r,?st)=>
rewrite (evaluate_eqn l st),(evaluate_eqn r st);cbn [evaluate_body] end.
Local Ltac open_tail_work :=
match goal with |- source_work _ ?l ?st=source_work _ ?r ?st=>
rewrite (source_work_unfold _ l st),(source_work_unfold _ r st);cbn [work_layer] end.
Lemma cut_or_visit {F} mark key p target:normal_tail mark key p=Some target ->
forall (s:state 64 F),bypassed mark p s \/ exists u,caller_path mark target u p s.
Proof.
induction p;intros Q st;cbn [normal_tail] in Q;
match type of Q with context [if ?m then _ else _]=>destruct m eqn:Mark end;
try solve [injection Q as <-;right;exists st;apply at_mark;exact Mark];try discriminate Q.
- destruct(bool_decide _) eqn:K in Q;[discriminate Q|].
unfold bypassed;cbn [before_mark];rewrite Mark.
destruct(eval st e) as [v|] eqn:V.
2:{ left;split;[open_tail_evaluation;rewrite V|open_tail_work;rewrite V];reflexivity. }
destruct(bool_decide(s=shape_of v)) eqn:Sh.
2:{ left;split;[open_tail_evaluation;rewrite V,Sh|open_tail_work;rewrite V,Sh];reflexivity. }
destruct(IHp Q (set_var m v st)) as [[E W]|(u & Path)].
+ left;split;[open_tail_evaluation;rewrite V,Sh;unfold set_var in E;rewrite E|open_tail_work;rewrite V,Sh;unfold set_var in W;rewrite <-!source_work_unfold,W];reflexivity.
+ right;exists u;eapply after_dec;[exact Mark|exact V|exact(proj1(bool_decide_spec _) Sh)|exact Path].
- unfold bypassed;cbn [before_mark];rewrite Mark.
destruct(evaluate(p1,st)) as [[r|] z] eqn:A.
+ left;split;[open_tail_evaluation;rewrite !fix_clock_evaluate,A|open_tail_work;rewrite A];reflexivity.
+ destruct(IHp2 Q z) as [[E W]|(u & Path)].
* left;split;[open_tail_evaluation;rewrite !fix_clock_evaluate,A;exact E|open_tail_work;rewrite A,<-!source_work_unfold,W;reflexivity].
* right;exists u;eapply after_seq;eassumption.
- destruct(bool_decide _) eqn:K in Q;[discriminate Q|].
unfold bypassed;cbn [before_mark];rewrite Mark.
Local Ltac bind_bypass := left;split;[open_tail_evaluation|open_tail_work;unfold call_work];repeat first[rewrite fix_clock_evaluate|match goal with H:?x=_ |- context[?x]=>rewrite H end];reflexivity.
destruct(extra.OPT_MMAP (eval st) l) as [vs|] eqn:Args;[|bind_bypass].
destruct(lookup_code(code st)m0 vs) as [[b [ls rt]]|] eqn:Look;[|bind_bypass].
destruct(clock st=?0) eqn:Clock;[bind_bypass|].
destruct(evaluate(b,set_locals ls(dec_clock st))) as [[exit|] mid] eqn:Run;[destruct exit|];try solve[bind_bypass].
destruct(bool_decide(shape_of v=s) && bool_decide(shape_of v=rt)) eqn:Shapes;[|bind_bypass].
destruct(IHp Q (set_var m v (set_locals(locals st)mid))) as [[E W]|(u & Path)].
+ left;split;[open_tail_evaluation;rewrite Args,Look,Clock,!fix_clock_evaluate,Run,Shapes,E|open_tail_work;unfold call_work;rewrite Args,Look,Clock,Run,Shapes,W];reflexivity.
+ right;exists u;eapply after_bind;[exact Mark|exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq;exact Clock]]|exact Run|exact(proj1(bool_decide_spec _)(proj1(proj1(Bool.andb_true_iff _ _) Shapes)))|exact(proj1(bool_decide_spec _)(proj2(proj1(Bool.andb_true_iff _ _) Shapes)))|exact Path].
Qed.
End Qz2fc.

Module Qz2fd.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz40 Qz64 Qz137 Qz122 Qz135 Qz136 Qz138 Qz139.
Open Scope N_scope.
Import Ast.
Import Qz219 Qz81 Qz146 Qz21f Qz145 Qzc7 Qzb7.
Import Qz221 Qz21a Qz7f Qz10 Qzc Qz18.
Import Qze0 Qz40 Qz2a7.
Import extra.
Import Qz2a8 Qz42 Qzb3 Qzb6.
Import Qz2a9 Qz21e Qz146 Qz21a Qz21f Qz134 Qz129 Qzfe Qz11c Qz12d.
Import Qz2ae Qz82 Qz56 Qz41 Qz125 Qz12a Qzdb Qz128 Qzdd Qz109 Qz68 Qz12c.
Import lemmas.
Import Qz2f8 Qz2f9.
Import Qz2fa.
Import alignment.
Import Qz2fb Qzfc Qz80.


Abbreviation before_pass_quote:=(normal_quote(normal_lookup scalar_table)(before_mark reduction_site_mark euclid_pass)).
Definition prefix_cost:=12250165209153784684497018429397116824927.
Example reflected_prefix:before_pass_quote=Some prefix_cost.
Proof. vm_compute;reflexivity. Qed.
Import Qz2fc Qz220.
Local Opaque euclid_pass reduce_then_rotate normal_lookup scalar_table source_work evaluate.


Import Qz2ad.
End Qz2fd.

Module Qz2fe.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz40 Qz64 Qz137 Qz122 Qz135 Qz136 Qz138 Qz139.
Open Scope N_scope.
Import Ast.
Import Qz219 Qz81 Qz146 Qz21f Qz145 Qzc7 Qzb7.
Import Qz221 Qz21a Qz7f Qz10 Qzc Qz18.
Import Qze0 Qz40 Qz2a7.
Import extra.
Import Qz2a8 Qz42 Qzb3 Qzb6.
Import Qz2a9 Qz21e Qz146 Qz21a Qz21f Qz134 Qz129 Qzfe Qz11c Qz12d.
Import Qz2ae Qz82 Qz56 Qz41 Qz125 Qz12a Qzdb Qz128 Qzdd Qz109 Qz68 Qz12c.
Import lemmas.
Import Qz2f8 Qz2f9.
Import Qz2fa.
Import alignment.
Import Qz2fb Qz2fd Qz2fa.
Lemma path_endpoint_unique {F} mark target (u v:state 64 F) p s:
caller_path mark target u p s ->caller_path mark target v p s ->u=v.
Proof.
intro P;revert v;induction P;intros last Other;inversion Other;subst;try congruence;try reflexivity.
all: repeat match goal with H:entry_call _ _ _ _ _ _|-_=>destruct H as (? & ? & ? & ?) end.
all: repeat match goal with H:?x=Some ?a,G:?x=Some ?b|-_=>rewrite H in G;injection G;clear G;intros;subst end.
all: repeat match goal with H:?x=(?a,?b),G:?x=(?c,?d)|-_=>rewrite H in G;injection G;clear G;intros;subst end.
all:eapply IHP;eassumption.
Qed.
Definition workspace_keys:=List.map strlit ["r0";"r1";"q";"s0";"s1";"tmp"].
Lemma workspace_select key:In key workspace_keys ->
normal_tail reduction_site_mark key euclid_pass=Some reduce_then_rotate /\incoming_slot reduction_site_mark key euclid_pass=true.
Proof. cbn [workspace_keys List.map In];intros [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];split;reflexivity. Qed.
Theorem pass_registers {F} (s t u last:state 64 F) key:
In key workspace_keys ->caller_path reduction_site_mark reduce_then_rotate u euclid_pass s ->
evaluate(euclid_pass,s)=(None,t) ->evaluate(reduce_then_rotate,u)=(None,last) ->
FLOOKUP(locals u)key=FLOOKUP(locals s)key /\FLOOKUP(locals t)key=FLOOKUP(locals last)key /\memory t=memory last.
Proof.
intros In Path E Run;destruct(workspace_select _ In) as (Shape & Good);split;[exact(incoming_slot_sound _ key _ _ _ _ Path Good)|].
destruct(normal_tail_run _ _ _ _ Shape _ _ _ _ (reached_root euclid_pass s) E) as (u' & last' & P & _ & R & Mem & Slots).
pose proof(path_endpoint_unique _ _ _ _ _ _ Path P) as Eq;subst u';rewrite Run in R;injection R as <-;auto.
Qed.
End Qz2fe.

Module Qz2ff.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz40 Qz64 Qz137 Qz122 Qz135 Qz136 Qz138 Qz139.
Open Scope N_scope.
Import Ast.
Import Qz219 Qz81 Qz146 Qz21f Qz145 Qzc7 Qzb7.
Import Qz221 Qz21a Qz7f Qz10 Qzc Qz18.
Import Qze0 Qz40 Qz2a7.
Import extra.
Import Qz2a8 Qz42 Qzb3 Qzb6.
Import Qz2a9 Qz21e Qz146 Qz21a Qz21f Qz134 Qz129 Qzfe Qz11c Qz12d.
Import Qz2ae Qz82 Qz56 Qz41 Qz125 Qz12a Qzdb Qz128 Qzdd Qz109 Qz68 Qz12c.
Import lemmas.
Import Qz2f8 Qz2f9.
Import Qz2fa.
Import alignment.
Import Qz2fb Qz2fd Qz2fa.
Import Qz2fe.
Import alignment.
Definition inverse_scratch (a b x:word 64):=w2n x+416<dimword 64 /\separated_ranges x a /\separated_ranges x b.
Lemma scratch_swapped a b x:inverse_scratch a b x ->inverse_scratch b a x.
Proof. unfold inverse_scratch;tauto. Qed.
Record inverse_workspace {F} (s:state 64 F) (a b qb x y tmp:word 64):Prop:={
workspace_r0:has_word s (strlit "r0") a;workspace_r1:has_word s (strlit "r1") b;
workspace_q:has_word s (strlit "q") qb;workspace_s0:has_word s (strlit "s0") x;
workspace_s1:has_word s (strlit "s1") y;workspace_tmp:has_word s (strlit "tmp") tmp;
workspace_a_reduced:reduced_array s a;workspace_b_reduced:reduced_array s b;
workspace_a_read:accessible_coefficients s a;workspace_b_read:accessible_coefficients s b;
workspace_q_aligned:aligned 3 qb;workspace_q_limit:w2n qb+416<=dimword 64;
workspace_a_limit:w2n a+416<dimword 64;workspace_b_limit:w2n b+416<dimword 64;
workspace_q_a:separated_ranges qb a;workspace_q_b:separated_ranges qb b;workspace_a_b:separated_ranges a b;
workspace_s0_layout:inverse_scratch a b x;workspace_s1_layout:inverse_scratch a b y;workspace_tmp_layout:inverse_scratch a b tmp}.
Definition installed_workspace {F} (s:state 64 F):=exists a b qb x y tmp,inverse_workspace s a b qb x y tmp.
Lemma workspace_arrays {F} (s:state 64 F):installed_workspace s -> pass_arrays s.
Proof.
intros (a & b & qb & x & y & tmp & [A B Q X Y T Ra Rb Aa Ab Al Rq Ar Br Qa Qb AB Sx Sy [Tr [Sa Sb]]]).
exists a,b,qb,x,y,tmp;repeat first[assumption|split].
Qed.
Local Opaque euclid_pass reduce_then_rotate evaluate guest_table.
Lemma rotated_operands {F} (s t:state 64 F) a b qb x y tmp n:
rotation_inputs s n ->has_word s (strlit "r0") a ->has_word s (strlit "r1") b ->
has_word s (strlit "q") qb ->has_word s (strlit "s0") x ->has_word s (strlit "s1") y ->has_word s (strlit "tmp") tmp ->
w2n b+416<dimword 64 ->separated_ranges tmp b ->
evaluate(reduce_then_rotate,s)=(None,t) ->
has_word t (strlit "r0") b /\has_word t (strlit "r1") a /\has_word t (strlit "q") qb /\
has_word t (strlit "s0") y /\has_word t (strlit "s1") tmp /\has_word t (strlit "tmp") x /\
reduced_array t b /\reduced_array t a.
Proof.
intros (a' & b' & qb' & x' & y' & tmp' & lead & inv & v & N & L & Inv & AB & QA & QB & Ctx & D & Degree & X' & Y' & T' & Tr & Ar & Sa)
A B Q X Y T Br Sb Run.
destruct Ctx as (Map & A' & B' & Q' & Rest).
unfold has_word in A',B',Q',X',Y',T';rewrite A in A';rewrite B in B';rewrite Q in Q';rewrite X in X';rewrite Y in Y';rewrite T in T'.
injection A' as <-;injection B' as <-;injection Q' as <-;injection X' as <-;injection Y' as <-;injection T' as <-.
assert(Ctx:division_context s a b qb n lead inv) by exact(conj Map(conj A(conj B(conj Q Rest)))).
destruct(Qz1c.seq_done _ _ _ _ Run) as (mid & Div & Rot).
destruct(division_exit _ _ _ _ _ _ _ _ _ N L Inv AB QA QB Ctx D Degree Div)
as ((M & A1 & B1 & _ & _ & _ & _ & Ra & Rb & _) & _).
assert(P:has_word mid (strlit "s0") x /\has_word mid (strlit "s1") y /\has_word mid (strlit "tmp") tmp).
{ unfold has_word;repeat split;match goal with |-FLOOKUP _ ?key=_ =>rewrite(framed_sound key (While division_guard division_iteration) eq_refl _ _ _ Div Logic.I);assumption end. }
destruct P as (Xm & Ym & Tm).
destruct(euclid_rotation_result mid t a b x y tmp (proj1 M) A1 B1 Xm Ym Tm Tr Rot) as (At & Bt & Xt & Yt & Tt & Cells).
assert(Qt:has_word t (strlit "q") qb) by (unfold has_word;rewrite(framed_sound (strlit "q") reduce_then_rotate eq_refl _ _ _ Run Logic.I);exact Q).
repeat first [assumption|exact(stable_reduced_array mid t b (Cells b Br Sb) Rb)|exact(stable_reduced_array mid t a (Cells a Ar Sa) Ra)|split].
Qed.
Theorem workspace_after_pass {F} (s t:state 64 F) a b qb x y tmp:
mapped s ->inverse_workspace s a b qb x y tmp ->evaluate(euclid_pass,s)=(None,t) ->
inverse_workspace t b a qb y tmp x.
Proof.
intros M Workspace Run;assert(Arrays:pass_arrays s) by (apply workspace_arrays;exists a,b,qb,x,y,tmp;exact Workspace).
destruct Workspace as [A B Q X Y T Ra Rb Aa Ab Al Rq Ar Br Qa Qb AB Sx Sy St].
destruct(pass_rotation_run _ _ _ _ (reached_root euclid_pass s) Run) as (u & last & Path & _ & Rot & _).
destruct(pass_supplies_rotation _ _ M Arrays Path) as (n & Inputs).
assert(Registers:forall key,In key workspace_keys ->
FLOOKUP(locals u)key=FLOOKUP(locals s)key /\FLOOKUP(locals t)key=FLOOKUP(locals last)key /\memory t=memory last)
by (intros key In;exact(pass_registers s t u last key In Path Run Rot)).
assert(Enter:forall key w,In key workspace_keys ->has_word s key w ->has_word u key w)
by (intros key w In;unfold has_word;rewrite(proj1(Registers key In));trivial).
assert(Exit:forall key w,In key workspace_keys ->has_word last key w ->has_word t key w)
by (intros key w In;unfold has_word;rewrite(proj1(proj2(Registers key In)));trivial).
Ltac workspace_key := cbn [workspace_keys List.map In];auto 7.
destruct(rotated_operands u last a b qb x y tmp n Inputs
(Enter (strlit "r0") _ ltac:(workspace_key) A) (Enter (strlit "r1") _ ltac:(workspace_key) B) (Enter (strlit "q") _ ltac:(workspace_key) Q)
(Enter (strlit "s0") _ ltac:(workspace_key) X) (Enter (strlit "s1") _ ltac:(workspace_key) Y) (Enter (strlit "tmp") _ ltac:(workspace_key) T) Br (proj2(proj2 St)) Rot)
as (At & Bt & Qt & Xt & Yt & Tt & Rb' & Ra').
pose proof(proj2(proj2(Registers (strlit "r0") ltac:(workspace_key)))) as Mem.
assert(Cells:forall base,stable_coefficients last t base) by (intros base j k J K;unfold coefficient_cell;rewrite Mem;reflexivity).
pose proof(proj1(evaluate_invariants _ _ _ _ Run)) as Dom.
constructor;try assumption;try solve[eapply Exit;[workspace_key|assumption]].
- exact(stable_reduced_array last t b (Cells b) Rb').
- exact(stable_reduced_array last t a (Cells a) Ra').
- unfold accessible_coefficients;rewrite Dom;exact Ab.
- unfold accessible_coefficients;rewrite Dom;exact Aa.
- unfold separated_ranges in *;tauto.
- apply scratch_swapped;exact Sy.
- apply scratch_swapped;exact St.
- apply scratch_swapped;exact Sx.
Qed.
End Qz2ff.
