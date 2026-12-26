From Candidate Require Import ProofBatch0007 ProofBatch0000 ProofBatch0002 ProofBatch0003 ProofBatch0017 ProofBatch0018 ProofBatch0014 ProofBatch0019 ProofBatch0020 ProofBatch0040 ProofBatch0013 ProofBatch0022 ProofBatch0006 ProofBatch0024 ProofBatch0027 ProofBatch0033 ProofBatch0023 ProofBatch0004 ProofBatch0012 ProofBatch0005 ProofBatch0009 ProofBatch0001 ProofBatch0010 ProofBatch0011 ProofBatch0021 ProofBatch0036 ProofBatch0035 ProofBatch0037 ProofBatch0029 ProofBatch0028 ProofBatch0008 ProofBatch0039 ProofBatch0030 ProofBatch0025 ProofBatch0026 ProofBatch0032 ProofBatch0031 ProofBatch0038 ProofBatch0034.
From Galette Require Base Classical.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.InitE Require Challenge SourceSemantics NatE SubmissionModel Observations Parameters.
From InitE.Guest Require Ast GasLimit HostMemory.
From Galette.HOL.src.n_bit Require words alignment.
From InitE.Baseline Require Submission.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Stdlib Require List FunctionalExtensionality.
From Galette.cakeml.semantics Require ast.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module Qz700.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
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
Import Qz6df.
Import Qz6e0 Qz6e3.
Import Qz6e4 Qz27c Qz1a2.
Import Qz6e5 Qz2c1 Qzce.
Import Qz303 Qz313.
Import Qz236 Qz1ce Qz1df Qz22f.
Import HostMemory.
Import Qz1c5.
Import Qz6e6 Qz6e7 Qz6e8 Qz37c Qze8 Qz6ed.
Import Qz6ee Qz43a.
Import Qz6f4 Qz1 Qz6f5 Qz6f6 Qz289 Qz6e1.
Import Qz6fc Qz6fe Qz1ab Qz2d3 Qz2e1.
Import Qz6ff.
Definition capped_word_price:N:=13466609398749234128129069342038318287457158846968368070622204846900532091749893852604045863598566883857167.
End Qz700.

Module Qz701.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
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
Import Qz6df.
Import Qz6e0 Qz6e3.
Import Qz6e4 Qz27c Qz1a2.
Import Qz6e5 Qz2c1 Qzce.
Import Qz303 Qz313.
Import Qz236 Qz1ce Qz1df Qz22f.
Import HostMemory.
Import Qz1c5.
Import Qz6e6 Qz6e7 Qz6e8 Qz37c Qze8 Qz6ed.
Import Qz6ee Qz43a.
Import Qz6f4 Qz1 Qz6f5 Qz6f6 Qz289 Qz6e1.
Import Qz6fc Qz6fe Qz1ab Qz2d3 Qz2e1.
Import Qz2f3 Qz6ff Qz700.
Definition counted_access_price:=opt_price(bal_quote whole_sort_price).
Example counted_access_checked:bal_quote whole_sort_price=Some counted_access_price.
Proof. vm_compute;reflexivity. Qed.














Local Opaque sorted_bal_price capped_word_price full_root_price counted_access_price full_root_calc transaction_cost incorporation_work capped_message_price.
End Qz701.

Module Qz702.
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
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5.
Import Qz4e9 Qz1a8 Qz46d Qz4e1 Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4ec Qz2dc Qz251 Qz1c5 Qz1c2 Qz1bf Qz2c1 Qz1c6 Qz2e1 Qz125 Qz2ce Qz2f3 Qz7e.
Definition paid_leaf (tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape))) (leaf:prog 64):=
match nullary_name leaf with Some(exist _ f _)=>match FLOOKUP tab f with Some([],(p,One))=>paid_body p|_=>None end|_=>None end.
Definition paid_opcode (b:word 8):=match dispatch_route (w2w b) dispatcher with Some(_,Some leaf)=>paid_leaf guest_table leaf|_=>None end.
Lemma paid_leaf_lookup tab leaf w:paid_leaf tab leaf=Some w ->
exists f p,leaf=nullary_leaf f /\lookup_code tab f (@nil(panSem.v 64))=Some(p,(FEMPTY,One)) /\paid_body p=Some w.
Proof.
unfold paid_leaf;destruct(nullary_name leaf) as [[f Eq]|];[|discriminate].
destruct(FLOOKUP tab f) as [[args [p sh]]|] eqn:L;[|discriminate];destruct args,sh;try discriminate;intro Q.
exists f,p;split;[exact Eq|split;[|exact Q]];unfold lookup_code;rewrite L.
match goal with |-context[bool_decide ?T]=>assert(B:bool_decide T=true) by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem paid_returned_event {F} (s t:state 64 F) b w j n:
mapped s ->frame_chain_layout s ->paid_opcode b=Some w ->gas_potential s n ->
event_step(dec_clock s)t(opcode_returned b j) ->exists m,gas_potential t m /\m+w2n w<=n.
Proof.
intros M Layout Q Pot (pc & z & rv & Fetch & Byte & Grade & Run & End).
destruct(potential_head s n Pot) as (ev & rec & tail & Ev & Cur & Chain & ->).
assert(Ch:current_chain s ev rec tail) by(repeat split;assumption).
unfold paid_opcode in Q;destruct(dispatch_route(w2w b)dispatcher) as [[steps [leaf|]]|] eqn:R in Q;try discriminate Q.
destruct(paid_leaf_lookup _ _ _ Q) as (f & p & Leaf & L & Paid).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Op:has_word entry(strlit "op")(w2w b)) by reflexivity.
destruct(dispatch_route_sound _ _ _ R entry Op) as [_ [route _]];rewrite route,Leaf in Run.
destruct(nullary_leaf_returns _ _ entry z rv (proj1 M) L Run) as (v & u & Body & Mem & G).
lazymatch type of Body with evaluate(_,?st)=_=>destruct(same_memory_chain s st _ _ _ eq_refl Ch) as (Cs & Before);
destruct(paid_body_sound p w Paid st u ev rec tail v M Cs (Layout _ _ _ Ch) Body) as (Cu & Debit) end.
assert(Eq:memory_globals z=memory_globals u) by(unfold memory_globals;rewrite Mem,G;reflexivity).
destruct(same_memory_chain u t _ _ _ (eq_trans (f_equal (@memory_globals F) End) Eq) Cu) as ((Et & Ct & Next) & After).
exists(chain_weight t ((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.
End Qz702.

Module Qz703.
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
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5.
Import Qz4e9 Qz1a8 Qz46d Qz4e1 Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4ec Qz2dc Qz251 Qz1c5 Qz1c2 Qz1bf Qz2c1 Qz1c6 Qz2e1 Qz125 Qz2ce Qz2f3 Qz7e.
Import Qz4fb Qz702 Qz2e5 Qz2f0 Qz2df Qz2dd.
Lemma nullary_leaf_throws {F} f b (s t:state 64 F) tag val:
lookup_code(code s)f (@nil(panSem.v 64))=Some(b,(FEMPTY,One)) ->
evaluate(nullary_leaf f,s)=(Some(Exception tag val),t) ->
exists u,evaluate(b,set_locals FEMPTY(dec_clock s))=(Some(Exception tag val),u) /\memory_globals t=memory_globals u.
Proof.
intros L E;rewrite evaluate_eqn in E;cbn [nullary_leaf evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(Call _ _ _)) in E;cbn [evaluate_body extra.OPT_MMAP] in E.
rewrite L in E;destruct(clock s=?0) in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as [[res|] u] eqn:Run;[destruct res|];try discriminate E.
- destruct(negb _) in E;[discriminate E|];rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;destruct(_<=?_) in E;discriminate E.
- injection E as -> -> <-;exists u;auto.
Qed.
Lemma paid_dispatch_failure {F} (s t:state 64 F) ev rec tail b w tag err:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->has_word s(strlit "op")(w2w b) ->
paid_opcode b=Some w ->0<w2n w ->evaluate(dispatcher,s)=(Some(Exception tag err),t) ->
failure_bound s t ev rec tail.
Proof.
intros M Ch Place Op Q Pos Run;unfold paid_opcode in Q.
destruct(dispatch_route(w2w b)dispatcher) as [[steps [leaf|]]|] eqn:R in Q;try discriminate Q.
destruct(paid_leaf_lookup _ _ _ Q) as (f & p & Leaf & L & Paid).
destruct(dispatch_route_sound _ _ _ R s Op) as (_ & Route & _);rewrite Route,Leaf in Run.
rewrite <-(proj1 M) in L;destruct(nullary_leaf_throws _ _ _ _ _ _ L Run) as (u & Body & Same).
set(en:=set_locals FEMPTY(dec_clock s)) in Body.
destruct(same_memory_chain s en _ _ _ eq_refl Ch) as (Ce & W).
destruct(paid_throw_sound p w Paid Pos en u ev rec tail tag err M Ce Place Body) as (Cu & Debit).
destruct(failure_same u t ev rec tail Same Cu) as (Ct & End).
change(runnable_bit en ev rec) with (runnable_bit s ev rec) in Debit;split;[exact Ct|lia].
Qed.
Theorem caught_paid_debit {F} (s t:state 64 F) b w n:
mapped s ->empty_word s ->frame_chain_layout s ->
(forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->runnable_bit s ev rec=1) ->
paid_opcode b=Some w ->0<w2n w ->gas_potential s n ->failed_frame_call (dec_clock s)t b ->
exists m,gas_potential t m /\m<n.
Proof.
intros M Em Layout Ready Q Pos Pot (pc & u & z & exn & Run & Handler & End).
destruct(potential_head s n Pot) as (ev & rec & tail & Ev & Cur & Chain & ->).
assert(Ch:current_chain s ev rec tail) by(repeat split;assumption).
specialize(Ready _ _ Ev Cur);specialize(Layout _ _ _ Ch).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in Run end.
destruct(same_memory_chain s en _ _ _ eq_refl Ch) as (Ce & Initial).
destruct(paid_dispatch_failure en z ev rec tail b w _ exn M Ce Layout eq_refl Q Pos Run) as (Cz & Debit).
change(runnable_bit en ev rec) with (runnable_bit s ev rec) in Debit;rewrite Ready in Debit.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st) in Handler end.
assert(Mz:mapped z) by exact(mapped_preserved _ _ _ _ Run (M:mapped en)).
assert(Emz:empty_word z) by exact(global_word_after _ _ _ _ (strlit "evm_empty") (Em:empty_word en) Run).
assert(Err:FLOOKUP(locals caught)(strlit "err")=Some exn) by(unfold caught;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(caught_handler_body caught u exn (proj1 Mz) Err Handler) as (err & ls & fin & rv & _ & Slot & Body & Out).
set(inner:=set_locals ls(dec_clock caught)) in Body.
destruct(same_memory_chain z inner _ _ _ eq_refl Cz) as (Ci & Eq).
destruct(handler_preserves_placed_chain inner fin ev rec tail err rv Mz Emz Ci Layout Slot Body) as (Cf & Pay).
change(runnable_bit inner ev rec) with (runnable_bit z ev rec) in Pay.
destruct(same_memory_chain fin t _ _ _ (f_equal (@memory_globals F)(eq_trans End Out)) Cf) as ((Et & Ct & Next) & Final).
exists(chain_weight t ((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.
End Qz703.

Module Qz704.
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
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5.
Import Qz4e9 Qz1a8 Qz46d Qz4e1 Qz46e Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4ec Qz2dc Qz251 Qz1c5 Qz1c2 Qz1bf Qz2c1 Qz1c6 Qz2e1 Qz125 Qz2ce Qz2f3 Qz7e.
Import Qz4fb Qz702 Qz2e5 Qz2f0 Qz2df Qz2dd.
Import Qzc Qz250 Qz703 Qz2e2 Qz2d1 Qz2e4 Qz2e0 Qz2d3.
Import SourceSemantics.
Definition positive_quote b:=match paid_opcode b with Some w=>0 <? w2n w|None=>false end.
Definition needs_transition_proof e:=match e with frame_cleanup _=>True|opcode_failed b _ _|opcode_returned b _=>positive_quote b=false end /\unpriced_spill_case e.
End Qz704.

Module Qz705.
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
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz15f Qz17e Qz93 Qz4ea Qz1b Qza4 Qz4c Qz4e1.
Import Qz4ee Qz4a Qz3c.
Import Qz4ef Qz4f0.
Import Qz4f1 Qz131.
Import Qz4f5 Qz4f8 Qz4fb.
Import Qz507 Qz2b0 Qz1a6.
Import Qz506 Qz508 Qze5.
Definition push_call_post {F} (s t:state 64 F) ev rec tail (r:option(result 64)):Prop:=
match r with
|None=>current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail)
|Some(Exception tag err)=>tag=strlit "EvmErr" ->memory_globals t=memory_globals s
|_=>True end.
Theorem push_word_call_effect {F} (s t:state 64 F) ev rec tail es r:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
evaluate(Call(Some(None,None))(strlit "stack_push_word")es,s)=(r,t) ->push_call_post s t ev rec tail r.
Proof.
intros M Ch Place Layout Outer.
assert(Fn:FLOOKUP guest_table(strlit "stack_push_word")=Some([(strlit "w",One)],(function_body guestFn_stack_push_word,One))) by(vm_compute;reflexivity).
rewrite evaluate_eqn in Outer;cbn [evaluate_body] in Outer;destruct(extra.OPT_MMAP _ _) as [vs|];[|injection Outer as <- <-;exact I].
unfold lookup_code in Outer;rewrite(proj1 M),Fn in Outer;destruct(_ && _)%bool in Outer;[|injection Outer as <- <-;exact I].
destruct(clock s=?0) in Outer;[injection Outer as <- <-;exact I|];rewrite fix_clock_evaluate in Outer.
lazymatch type of Outer with context[evaluate(_,?st)]=>set(x:=st) in Outer end.
rewrite(evaluate_eqn(function_body guestFn_stack_push_word)) in Outer;cbn [function_body guestFn_stack_push_word body evaluate_body] in Outer;rewrite fix_clock_evaluate in Outer.
destruct(same_memory_chain s x ev rec tail eq_refl Ch) as (Cx & W).
lazymatch type of Outer with context[evaluate(Call _ _ ?args,x)]=>destruct(evaluate(Call(Some(None,None))(strlit "stack_push")args,x)) as [[out|] u] eqn:Push;
pose proof(placed_push_effect x u ev rec tail args _ M Cx Place (same_memory_operands s x _ _ _ eq_refl Layout) Push) as Eff end.
- destruct out;try solve[injection Outer as <- <-;exact I].
+ exfalso;lazymatch type of Push with evaluate(?p,_)=_=>exact(frame_statement_exit p eq_refl _ _ _ Push) end.
+ injection Outer as <- <-;intros Eq;exact(Eff Eq).
- rewrite(evaluate_eqn(panLang.Return _)) in Outer;cbn [evaluate_body eval] in Outer;destruct(_<=?_) in Outer;[|injection Outer as <- <-;exact I].
destruct(negb _) in Outer;[injection Outer as <- <-;exact I|];injection Outer as <- <-;destruct Eff as (Cu & Bound).
split;[exact(proj1(same_memory_chain u (set_locals(locals s)(empty_locals u)) ev rec tail eq_refl Cu))|change(chain_weight u ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail));lia].
Qed.
End Qz705.

Module Qz706.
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
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz15f Qz17e Qz93 Qz4ea Qz1b Qza4 Qz4c Qz4e1.
Import Qz4ee Qz4a Qz3c.
Import Qz4ef Qz4f0.
Import Qz4f1 Qz131.
Import Qz4f5 Qz4f8 Qz4fb.
Import Qz507 Qz2b0 Qz1a6.
Import Qz506 Qz508 Qze5.
Import Qz705.
Definition choose_push cond lhs rhs:prog 64:=If cond (Call(Some(None,None))(strlit "stack_push")lhs) (Call(Some(None,None))(strlit "stack_push")rhs).
Lemma choose_push_effect {F} (s t:state 64 F) ev rec tail cond lhs rhs r:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
evaluate(choose_push cond lhs rhs,s)=(r,t) ->push_call_post s t ev rec tail r.
Proof.
intros M Ch P Lay R;rewrite evaluate_eqn in R;cbn [choose_push evaluate_body] in R.
destruct(eval s cond) as [[[w]| | ]|];try solve[injection R as <- <-;exact I].
destruct(negb _) in R;[exact(placed_push_effect s t ev rec tail lhs r M Ch P Lay R)|exact(placed_push_effect s t ev rec tail rhs r M Ch P Lay R)].
Qed.
Theorem push_bool_call_effect {F} (s t:state 64 F) ev rec tail es r:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
evaluate(Call(Some(None,None))(strlit "stack_push_bool")es,s)=(r,t) ->push_call_post s t ev rec tail r.
Proof.
intros M Ch Place Layout Outer.
assert(Fn:FLOOKUP guest_table(strlit "stack_push_bool")=Some([(strlit "b",One)],(function_body guestFn_stack_push_bool,One))) by(vm_compute;reflexivity).
rewrite evaluate_eqn in Outer;cbn [evaluate_body] in Outer;destruct(extra.OPT_MMAP _ _) as [vs|];[|injection Outer as <- <-;exact I].
unfold lookup_code in Outer;rewrite(proj1 M),Fn in Outer;destruct(_ && _)%bool in Outer;[|injection Outer as <- <-;exact I].
destruct(clock s=?0) in Outer;[injection Outer as <- <-;exact I|];rewrite fix_clock_evaluate in Outer.
lazymatch type of Outer with context[evaluate(_,?st)]=>set(x:=st) in Outer end.
rewrite(evaluate_eqn(function_body guestFn_stack_push_bool)) in Outer;cbn [function_body guestFn_stack_push_bool body evaluate_body] in Outer;rewrite fix_clock_evaluate in Outer.
destruct(same_memory_chain s x ev rec tail eq_refl Ch) as (Cx & W).
lazymatch type of Outer with context[evaluate(If ?g (Call _ _ ?lhs) (Call _ _ ?rhs),x)]=>destruct(evaluate(choose_push g lhs rhs,x)) as [[out|] u] eqn:Push;
change(evaluate(choose_push g lhs rhs,x)) with (evaluate(If g (Call(Some(None,None))(strlit "stack_push")lhs) (Call(Some(None,None))(strlit "stack_push")rhs),x)) in Push;
rewrite Push in Outer;pose proof(choose_push_effect x u ev rec tail g lhs rhs _ M Cx Place (same_memory_operands s x _ _ _ eq_refl Layout) Push) as Eff end.
- destruct out;try solve[injection Outer as <- <-;exact I].
+ exfalso;lazymatch type of Push with evaluate(?p,_)=_=>exact(falls_through_sound p eq_refl _ _ _ Push) end.
+ injection Outer as <- <-;intros Eq;exact(Eff Eq).
- rewrite(evaluate_eqn(panLang.Return _)) in Outer;cbn [evaluate_body eval] in Outer;destruct(_<=?_) in Outer;[|injection Outer as <- <-;exact I].
destruct(negb _) in Outer;[injection Outer as <- <-;exact I|];injection Outer as <- <-;destruct Eff as (Cu & Bound).
split;[exact(proj1(same_memory_chain u (set_locals(locals s)(empty_locals u)) ev rec tail eq_refl Cu))|change(chain_weight u ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail));lia].
Qed.
End Qz706.

Module Qz707.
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
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz15f Qz17e Qz93 Qz4ea Qz1b Qza4 Qz4c Qz4e1.
Import Qz4ee Qz4a Qz3c.
Import Qz4ef Qz4f0.
Import Qz4f1 Qz131.
Import Qz4f5 Qz4f8 Qz4fb.
Import Qz2b0 Qz1a6.
Import Qz706 Qz507 Qz506 Qz705 Qz508.
Definition push_and_finish f args q:=Seq (Call(Some(None,None)) f args) q:prog 64.
Definition single_push (p:prog 64):option {v:mlstring*(list(exp 64)*prog 64) | p=push_and_finish(fst v)(fst(snd v))(snd(snd v))}:=
match p as z return option {v | z=push_and_finish(fst v)(fst(snd v))(snd(snd v))} with
|Seq(Call(Some(None,None)) f args)q=>Some(exist _ (f,(args,q)) eq_refl)
|_=>None end.
Definition is_push f:=(bool_decide(f=strlit "stack_push") ||(bool_decide(f=strlit "stack_push_word") ||bool_decide(f=strlit "stack_push_bool")))%bool.
Definition checked_push_suffix p:=match single_push p with
|Some(exist _ (f,(_,q)) _)=>is_push f && cap_check pc_calls [] common_slots q|None=>false end.
Definition observed_push_exit (r:option(result 64)):=match r with
|Some(panSem.Return _)=>True|Some(Exception tag _)=>tag=strlit "EvmErr"|_=>False end.
Lemma checked_push_suffix_sound {F} p (s t:state 64 F) ev rec tail r:
checked_push_suffix p=true ->mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->
operand_layout s ev rec tail ->evaluate(p,s)=(r,t) ->observed_push_exit r ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail).
Proof.
unfold checked_push_suffix;destruct(single_push p) as [[[f [args q]] Eq]|];[|discriminate].
intros OK M Ch Place Layout Run Seen;apply Bool.andb_true_iff in OK as [PushOK Finish].
rewrite Eq in Run;rewrite evaluate_eqn in Run;cbn [push_and_finish evaluate_body fst snd] in Run;rewrite fix_clock_evaluate in Run.
set(c:=Call(Some(None,None)) f args:prog 64) in *;destruct(evaluate(c,s)) as [[out|] u] eqn:P.
- injection Run as <- <-;destruct out;cbn [observed_push_exit] in Seen;try contradiction.
+ exfalso;exact(frame_statement_exit c eq_refl _ _ _ P).
+ assert(Same:memory_globals u=memory_globals s).
{ unfold is_push in PushOK;apply Bool.orb_true_iff in PushOK as [A|A];[|apply Bool.orb_true_iff in A as [A|A]];apply bool_decide_spec in A;subst f.
- exact(placed_push_effect s u ev rec tail args _ M Ch Place Layout P Seen).
- exact(push_word_call_effect s u ev rec tail args _ M Ch Place Layout P Seen).
- exact(push_bool_call_effect s u ev rec tail args _ M Ch Place Layout P Seen). }
destruct(same_memory_chain _ _ _ _ _ Same Ch);split;[assumption|lia].
- assert(Bound:current_chain u ev rec tail /\chain_weight u ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail)).
{ unfold is_push in PushOK;apply Bool.orb_true_iff in PushOK as [A|A];[|apply Bool.orb_true_iff in A as [A|A]];apply bool_decide_spec in A;subst f.
- exact(placed_push_effect s u ev rec tail args _ M Ch Place Layout P).
- exact(push_word_call_effect s u ev rec tail args _ M Ch Place Layout P).
- exact(push_bool_call_effect s u ev rec tail args _ M Ch Place Layout P). }
exact(cap_check_sound ev rec tail _ pc_calls common_slots Place common_unmetered (pc_calls_sound _ _ _ _ Place)
q [] Finish u t r (mapped_preserved _ _ _ _ P M) (fun k In=>False_rect _ In) Bound Run).
Qed.
End Qz707.

Module Qz708.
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
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz15f Qz17e Qz93 Qz4ea Qz1b Qza4 Qz4c Qz4e1.
Import Qz4ee Qz4a Qz3c.
Import Qz4ef Qz4f0.
Import Qz4f1 Qz131.
Import Qz4f5 Qz4f8 Qz4fb.
Import Qz2b0 Qz1a6.
Import Qz507 Qz506 Qz705 Qz508.
Import Qz707 Qz464.
Fixpoint computed_push_suffix (p:prog 64):bool:=match p with
|Dec _ _ _ q=>computed_push_suffix q
|DecCall _ _ f _ q=>arithmetic_reader 5 f && computed_push_suffix q
|_=>checked_push_suffix p end.
Lemma computed_push_sound {F} p:computed_push_suffix p=true ->forall (s t:state 64 F) ev rec tail r,
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
evaluate(p,s)=(r,t) ->observed_push_exit r ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail).
Proof.
induction p;cbn [computed_push_suffix];try solve[intros; eapply checked_push_suffix_sound;eassumption].
- intros Q st t ev rec tail r M Ch Place Layout E Seen;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as <- <-;contradiction].
destruct(evaluate(p,_)) as [o u] eqn:B;injection E as <- <-.
lazymatch type of B with evaluate(_,?x)=_=>destruct(same_memory_chain st x _ _ _ eq_refl Ch) as (Cx & Before);
destruct(IHp Q x u ev rec tail _ M Cx Place (same_memory_operands st x _ _ _ eq_refl Layout) B Seen) as (Cu & Bound) end.
lazymatch goal with |-current_chain ?last _ _ _ /\ _=>destruct(same_memory_chain u last _ _ _ eq_refl Cu) as [Ct Eq];split;[exact Ct|lia] end.
- intros Q st t ev rec tail r M Ch Place Layout E Seen;apply Bool.andb_true_iff in Q as [Read Next].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as [vs|];[|injection E as <- <-;contradiction].
rewrite(proj1 M) in E;destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;contradiction].
destruct(clock st=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as [o u] eqn:B.
assert(Mem:memory_globals u=memory_globals st) by(exact(arithmetic_reader_sound 5 _ Read _ _ _ _ L _ _ o (proj1 M:code(set_locals ls(dec_clock st))=guest_table) B)).
destruct(same_memory_chain st u _ _ _ Mem Ch) as (Cu & Before).
destruct o as [res|];[destruct res|];try solve[injection E as <- <-;contradiction].
+ destruct(_ && _)%bool;[|injection E as <- <-;contradiction];destruct(evaluate(p,_)) as [z y] eqn:Y;injection E as <- <-.
lazymatch type of Y with evaluate(_,?x)=_=>destruct(same_memory_chain u x _ _ _ eq_refl Cu) as (Cx & Enter);
destruct(IHp Next x y ev rec tail _ (mapped_preserved _ _ _ _ B M:mapped x) Cx Place (same_memory_operands st x _ _ _ Mem Layout) Y Seen) as (Cy & Bound) end.
lazymatch goal with |-current_chain ?last _ _ _ /\ _=>destruct(same_memory_chain y last _ _ _ eq_refl Cy) as (Ct & Eq);split;[exact Ct|lia] end.
+ injection E as <- <-;lazymatch goal with |-current_chain ?last _ _ _ /\ _=>destruct(same_memory_chain u last _ _ _ eq_refl Cu) as (Ct & Eq);split;[exact Ct|lia] end.
Qed.
End Qz708.

Module Qz709.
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
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz15f Qz17e Qz93 Qz4ea Qz1b Qza4 Qz4c Qz4e1.
Import Qz4ee Qz4a Qz3c.
Import Qz4ef Qz4f0.
Import Qz4f1 Qz131.
Import Qz4f5 Qz4f8.
Import Qz2b0 Qz1a6.
Import Qz708 Qz707 Qz508 Qz507 Qz4f9 Qz4fb.
Definition push_opcode_charge p:=match first_debit p with
|Some(exist _ (w,q) _)=>if computed_push_suffix q then Some w else None|None=>None end.
Lemma paid_push_finish {F} q w (s paid t:state 64 F) ev rec tail rv r:
computed_push_suffix q=true ->mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
evaluate(function_body guestFn_charge_gas,set_locals (FEMPTY |+ (strlit "amount",ValWord w))(dec_clock s))=(Some(panSem.Return rv),paid) ->
evaluate(q,set_locals(locals s)paid)=(r,t) ->observed_push_exit r ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)+w2n w<=chain_weight s ((ev,rec)::tail).
Proof.
intros Q M Ch Place Layout Pay Rest Seen.
lazymatch type of Pay with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(same_memory_chain s entry _ _ _ eq_refl Ch) as (Ce & Before).
destruct(charge_placed_chain entry paid ev rec tail w rv M Ce Place eq_refl Pay) as (Cp & Debit).
pose proof(charge_preserves_operands entry paid ev rec tail rv (proj1 Ce) (same_memory_operands s entry _ _ _ eq_refl Layout) Pay) as Lp.
set(x:=set_locals(locals s)paid) in *.
destruct(same_memory_chain paid x _ _ _ eq_refl Cp) as (Cx & Wx).
destruct(computed_push_sound q Q x t ev rec tail r (mapped_preserved _ _ _ _ Pay M:mapped x) Cx Place (same_memory_operands paid x _ _ _ eq_refl Lp) Rest Seen) as (Ct & Bound);split;[exact Ct|lia].
Qed.
Theorem push_opcode_returns {F} p w (s t:state 64 F) ev rec tail ret:
push_opcode_charge p=Some w ->mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)+w2n w<=chain_weight s ((ev,rec)::tail).
Proof.
unfold push_opcode_charge;destruct(first_debit p) as [[[amount q] Eq]|];[|discriminate].
destruct(computed_push_suffix q) eqn:Q;[|discriminate];intros [= ->] M Ch Place Layout R;rewrite Eq in R.
destruct(literal_call_then_return _ _ _ _ _ q s t ret (proj1 M) (literal_charge_lookup w) R) as (v & paid & Pay & Rest).
exact(paid_push_finish q w s paid t ev rec tail v _ Q M Ch Place Layout Pay Rest I).
Qed.
Theorem push_opcode_fails {F} p w (s t:state 64 F) ev rec tail err:
push_opcode_charge p=Some w ->0<w2n w ->mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")err),t) ->failure_bound s t ev rec tail.
Proof.
unfold push_opcode_charge;destruct(first_debit p) as [[[amount q] Eq]|];[|discriminate].
destruct(computed_push_suffix q) eqn:Q;[|discriminate];intros [= ->] Pos M Ch Place Layout R;rewrite Eq in R.
assert(L:=literal_charge_lookup w);rewrite <-(proj1 M) in L.
destruct(exceptional_literal_prefix _ _ _ _ _ _ s t _ err L R) as [(u & Failed & End)|(v & paid & Pay & Rest)].
- lazymatch type of Failed with evaluate(_,?st)=_=>exact(failure_same s t _ _ _ (eq_trans End (charge_exception_unchanged st u _ err (proj1 M) Failed)) Ch) end.
- destruct(paid_push_finish q w s paid t ev rec tail v _ Q M Ch Place Layout Pay Rest eq_refl) as (Ct & Bound).
assert(B:runnable_bit s ev rec<=1) by(unfold runnable_bit;destruct(_ && _)%bool;lia);split;[exact Ct|lia].
Qed.
End Qz709.

Module Qz70a.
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
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz15f Qz17e Qz93 Qz4ea Qz1b Qza4 Qz4c Qz4e1.
Import Qz4ee Qz4a Qz3c.
Import Qz4ef Qz4f0.
Import Qz4f1 Qz131.
Import Qz4f5 Qz4f8 Qz4fb.
Import Qz507 Qz2b0 Qz1a6.
Import Qz508.
Lemma returning_pop_nonempty {F} (s t:state 64 F) sp ret:
eval s(gas_load(strlit "ev")16)=Some(ValWord sp) ->
evaluate(function_body guestFn_stack_pop,s)=(Some(panSem.Return ret),t) ->0<w2n sp.
Proof.
intros Stack Run;destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & fin & Read & Body & _).
change(eval s(gas_load(strlit "ev")16)=Some v) in Read;rewrite Stack in Read;injection Read as <-.
destruct(after_raise_guard _ _ _ _ _ _ _ Body) as (Guard & _).
destruct(N.eq_dec(w2n sp)0) as [Zero|Pos];[|lia];apply lemmas.w2n_eq_0 in Zero;subst sp.
change (Some(ValWord(n2w 1))=Some(ValWord(n2w 0):panSem.v 64)) in Guard;discriminate Guard.
Qed.
Theorem pop_preserves_operands {F} (s t:state 64 F) ev rec tail v:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
evaluate(function_body guestFn_stack_pop,s)=(Some(panSem.Return v),t) ->operand_layout t ev rec tail.
Proof.
intros M Ch Place (base & sp & cap & Region & B & S & C & Height & Range & Arena) Run.
assert(D:memaddrs s(ev+n2w 16)%w) by(apply(scalar_frame_access _ _ _ M (proj1 Place));vm_compute;congruence).
pose proof(frame_slot_read _ ev 16 sp (proj1 Ch) D S) as Read.
pose proof(returning_pop_nonempty s t sp v Read Run) as Pos.
destruct(stack_pop_frame s t ev sp v (proj1 Ch) Read Run) as (Gl & New & Other).
exists base,(sp-n2w 1)%w,cap;split;[exact Region|split;[|split;[exact New|split]]].
- unfold gas_cell;rewrite Other;[exact B|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq].
- unfold gas_cell;rewrite Other;[exact C|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq].
- split;[rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n sp);lia);change(w2n sp-1<=w2n cap);lia|split;[exact Range|]].
unfold child_arena in *;rewrite Gl;exact Arena.
Qed.
End Qz70a.

Module Qz70b.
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
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz15f Qz17e Qz93 Qz4ea Qz1b Qza4 Qz4c Qz4e1.
Import Qz4ee Qz4a Qz3c.
Import Qz4ef Qz4f0.
Import Qz4f1 Qz131.
Import Qz4f5 Qz4f8.
Import Qz507 Qz2b0 Qz1a6.

Import Qz709 Qz707 Qz70a Qz508 Qz4f9 Qz4fa Qz4fb.
Fixpoint pop_push_charge p:=match p with
|DecCall _ _ f [] q=>if bool_decide(f=strlit "stack_pop") then pop_push_charge q else None
|Seq _ _=>push_opcode_charge p|_=>None end.
Theorem pop_push_returns {F} p w:pop_push_charge p=Some w ->forall(s t:state 64 F) ev rec tail ret,
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)+w2n w<=chain_weight s ((ev,rec)::tail).
Proof.
induction p;intros Q start fin ev rec tail ret M Ch Place Layout Run;try discriminate Q.
- exact(push_opcode_returns _ _ _ _ _ _ _ _ Q M Ch Place Layout Run).
- destruct l as [|arg args];[|discriminate Q];change((if bool_decide(m0=strlit "stack_pop") then pop_push_charge p else None)=Some w) in Q.
destruct(bool_decide _) eqn:Name in Q;[apply bool_decide_spec in Name;subst|discriminate Q].
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & sh & v & z & u & _ & L & Pop & End & ->).
rewrite(proj1 M) in L;rewrite(lookup_body _ _ _ _ _ _ _ _ stack_lookup L) in Pop.
lazymatch type of Pop with evaluate(_,?st)=_=>destruct(same_memory_chain start st _ _ _ eq_refl Ch) as (Cs & Initial);
destruct(returned_pop_chain st z ev rec tail _ M Cs Place Pop) as (Cz & After);
pose proof(pop_preserves_operands st z ev rec tail _ M Cs Place (same_memory_operands start st _ _ _ eq_refl Layout) Pop) as Lz end.
lazymatch type of End with evaluate(_,?st)=_=>destruct(same_memory_chain z st _ _ _ eq_refl Cz) as (Ce & Enter);
destruct(IHp Q st u ev rec tail _ (mapped_preserved _ _ _ _ Pop M) Ce Place (same_memory_operands z st _ _ _ eq_refl Lz) End) as (Cu & Paid) end.
lazymatch goal with |-current_chain ?last _ _ _ /\ _=>destruct(same_memory_chain u last _ _ _ eq_refl Cu) as (Cf & Final);split;[exact Cf|lia] end.
Qed.
Theorem pop_push_fails {F} p w:pop_push_charge p=Some w ->0<w2n w ->forall(s t:state 64 F) ev rec tail err,
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")err),t) ->failure_bound s t ev rec tail.
Proof.
induction p;intros Q Pos start fin ev rec tail err M Ch Place Layout Run;try discriminate Q.
- exact(push_opcode_fails _ _ _ _ _ _ _ _ Q Pos M Ch Place Layout Run).
- destruct l as [|arg args];[|discriminate Q];change((if bool_decide(m0=strlit "stack_pop") then pop_push_charge p else None)=Some w) in Q.
destruct(bool_decide _) eqn:Name in Q;[apply bool_decide_spec in Name;subst|discriminate Q].
assert(L:lookup_code(code start)(strlit "stack_pop")(@nil(panSem.v 64))=Some(function_body guestFn_stack_pop,(FEMPTY,pop_decl))).
{ unfold lookup_code;rewrite(proj1 M),stack_lookup;match goal with |-context[bool_decide ?T]=>assert(B:bool_decide T=true) by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity. }
destruct(exceptional_binding _ _ _ [] _ _ _ _ start fin [] (strlit "EvmErr") err eq_refl L Run) as [(u & Bad & End)|(v & u & z & Pop & Body & End)].
+ lazymatch type of Bad with evaluate(_,?st)=_=>pose proof(pop_exception_memory st u (strlit "EvmErr") err (proj1 M) Bad) as Same end.
exact(failure_same start fin ev rec tail (eq_trans End Same) Ch).
+ lazymatch type of Pop with evaluate(_,?st)=_=>destruct(same_memory_chain start st _ _ _ eq_refl Ch) as (Cs & W);
destruct(returned_pop_chain st u ev rec tail v M Cs Place Pop) as (Cu & EqW);
pose proof(pop_keeps_runnable st u ev rec tail v M Cs Place Pop) as Bit;
pose proof(pop_preserves_operands st u ev rec tail v M Cs Place (same_memory_operands start st _ _ _ eq_refl Layout) Pop) as Lu;
change(runnable_bit st ev rec) with (runnable_bit start ev rec) in Bit end.
lazymatch type of Body with evaluate(_,?st)=_=>destruct(same_memory_chain u st _ _ _ eq_refl Cu) as (Ce & Enter);
destruct(IHp Q Pos st z ev rec tail err (mapped_preserved _ _ _ _ Pop M) Ce Place (same_memory_operands u st _ _ _ eq_refl Lu) Body) as (Cz & Paid);
change(runnable_bit st ev rec) with (runnable_bit u ev rec) in Paid end.
destruct(failure_same z fin ev rec tail End Cz) as (Cf & Final).
split;[exact Cf|lia].
Qed.
End Qz70b.

Module Qz70c.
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
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5.
Import Qz4e9 Qz1a8 Qz46d Qz4e1 Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4ec Qz2dc Qz251 Qz1c5 Qz1c2 Qz1bf Qz2c1 Qz1c6 Qz2e1 Qz125 Qz2ce Qz2f3 Qz7e.
Import Qz70b Qz709 Qz707 Qz508 Qz507.
Definition active_operands {F} (s:state 64 F):=forall ev rec tail,current_chain s ev rec tail ->operand_layout s ev rec tail.
Definition push_leaf (tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape))) (leaf:prog 64):=
match nullary_name leaf with Some(exist _ f _)=>match FLOOKUP tab f with Some([],(p,One))=>pop_push_charge p|_=>None end|_=>None end.
Definition reflected_push_opcode (b:word 8):=match dispatch_route (w2w b) dispatcher with Some(_,Some leaf)=>push_leaf guest_table leaf|_=>None end.
Lemma push_leaf_lookup tab leaf w:push_leaf tab leaf=Some w ->
exists f p,leaf=nullary_leaf f /\lookup_code tab f (@nil(panSem.v 64))=Some(p,(FEMPTY,One)) /\pop_push_charge p=Some w.
Proof.
unfold push_leaf;destruct(nullary_name leaf) as [[f Eq]|];[|discriminate].
destruct(FLOOKUP tab f) as [[args [p sh]]|] eqn:L;[|discriminate];destruct args,sh;try discriminate;intro Q.
exists f,p;split;[exact Eq|split;[|exact Q]];unfold lookup_code;rewrite L.
match goal with |-context[bool_decide ?T]=>assert(B:bool_decide T=true) by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem push_returned_event {F} (s t:state 64 F) b w j n:
mapped s ->frame_chain_layout s ->active_operands s ->reflected_push_opcode b=Some w ->gas_potential s n ->
event_step(dec_clock s)t(opcode_returned b j) ->exists m,gas_potential t m /\m+w2n w<=n.
Proof.
intros M Layout Operands Q Pot (pc & z & rv & Fetch & Byte & Grade & Run & End).
destruct(potential_head s n Pot) as (ev & rec & tail & Ev & Cur & Chain & ->).
assert(Ch:current_chain s ev rec tail) by(repeat split;assumption).
unfold reflected_push_opcode in Q;destruct(dispatch_route(w2w b)dispatcher) as [[steps [leaf|]]|] eqn:R in Q;try discriminate Q.
destruct(push_leaf_lookup _ _ _ Q) as (f & p & Leaf & L & Paid).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Op:has_word entry(strlit "op")(w2w b)) by reflexivity.
destruct(dispatch_route_sound _ _ _ R entry Op) as [_ [route _]];rewrite route,Leaf in Run.
destruct(nullary_leaf_returns _ _ entry z rv (proj1 M) L Run) as (v & u & Body & Mem & G).
lazymatch type of Body with evaluate(_,?st)=_=>destruct(same_memory_chain s st _ _ _ eq_refl Ch) as (Cs & Before);
destruct(pop_push_returns p w Paid st u ev rec tail v M Cs (Layout _ _ _ Ch) (same_memory_operands s st _ _ _ eq_refl (Operands _ _ _ Ch)) Body) as (Cu & Debit) end.
assert(Eq:memory_globals z=memory_globals u) by(unfold memory_globals;rewrite Mem,G;reflexivity).
destruct(same_memory_chain u t _ _ _ (eq_trans (f_equal (@memory_globals F) End) Eq) Cu) as ((Et & Ct & Next) & After).
exists(chain_weight t ((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.

Import Qz703 Qz2dd Qz4fb Qz2f0 Qz2e5.
Lemma push_dispatch_failure {F} (s t:state 64 F) ev rec tail b w err:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->has_word s(strlit "op")(w2w b) ->
reflected_push_opcode b=Some w ->0<w2n w ->evaluate(dispatcher,s)=(Some(Exception(strlit "EvmErr") err),t) ->
failure_bound s t ev rec tail.
Proof.
intros M Ch Place Operands Op Q Pos Run;unfold reflected_push_opcode in Q.
destruct(dispatch_route(w2w b)dispatcher) as [[steps [leaf|]]|] eqn:R in Q;try discriminate Q.
destruct(push_leaf_lookup _ _ _ Q) as (f & p & Leaf & L & Paid).
destruct(dispatch_route_sound _ _ _ R s Op) as (_ & Route & _);rewrite Route,Leaf in Run.
rewrite <-(proj1 M) in L;destruct(nullary_leaf_throws _ _ _ _ _ _ L Run) as (u & Body & Same).
set(en:=set_locals FEMPTY(dec_clock s)) in Body.
destruct(same_memory_chain s en _ _ _ eq_refl Ch) as (Ce & W).
destruct(pop_push_fails p w Paid Pos en u ev rec tail err M Ce Place (same_memory_operands s en _ _ _ eq_refl Operands) Body) as (Cu & Debit).
destruct(failure_same u t ev rec tail Same Cu) as (Ct & End).
change(runnable_bit en ev rec) with (runnable_bit s ev rec) in Debit;split;[exact Ct|lia].
Qed.
Theorem caught_push_debit {F} (s t:state 64 F) b w n:
mapped s ->empty_word s ->frame_chain_layout s ->active_operands s ->
(forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->runnable_bit s ev rec=1) ->
reflected_push_opcode b=Some w ->0<w2n w ->gas_potential s n ->failed_frame_call (dec_clock s)t b ->
exists m,gas_potential t m /\m<n.
Proof.
intros M Em Layout Operands Ready Q Pos Pot (pc & u & z & exn & Run & Handler & End).
destruct(potential_head s n Pot) as (ev & rec & tail & Ev & Cur & Chain & ->).
assert(Ch:current_chain s ev rec tail) by(repeat split;assumption).
specialize(Ready _ _ Ev Cur);specialize(Layout _ _ _ Ch).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in Run end.
destruct(same_memory_chain s en _ _ _ eq_refl Ch) as (Ce & Initial).
destruct(push_dispatch_failure en z ev rec tail b w exn M Ce Layout (same_memory_operands s en _ _ _ eq_refl (Operands _ _ _ Ch)) eq_refl Q Pos Run) as (Cz & Debit).
change(runnable_bit en ev rec) with (runnable_bit s ev rec) in Debit;rewrite Ready in Debit.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st) in Handler end.
assert(Mz:mapped z) by exact(mapped_preserved _ _ _ _ Run (M:mapped en)).
assert(Emz:empty_word z) by exact(global_word_after _ _ _ _ (strlit "evm_empty") (Em:empty_word en) Run).
assert(Err:FLOOKUP(locals caught)(strlit "err")=Some exn) by(unfold caught;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(caught_handler_body caught u exn (proj1 Mz) Err Handler) as (err & ls & fin & rv & _ & Slot & Body & Out).
set(inner:=set_locals ls(dec_clock caught)) in Body.
destruct(same_memory_chain z inner _ _ _ eq_refl Cz) as (Ci & Eq).
destruct(handler_preserves_placed_chain inner fin ev rec tail err rv Mz Emz Ci Layout Slot Body) as (Cf & Pay).
change(runnable_bit inner ev rec) with (runnable_bit z ev rec) in Pay.
destruct(same_memory_chain fin t _ _ _ (f_equal (@memory_globals F)(eq_trans End Out)) Cf) as ((Et & Ct & Next) & Final).
exists(chain_weight t ((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.
End Qz70c.

Module Qz70d.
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
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5.
Import Qz4e9 Qz1a8 Qz46d Qz4e1 Qz46e Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4ec Qz2dc Qz251 Qz1c5 Qz1c2 Qz1bf Qz2c1 Qz1c6 Qz2e1 Qz125 Qz2ce Qz2f3 Qz7e.
Import Qz4fb Qz702 Qz2e5 Qz2f0 Qz2df Qz2dd.
Import Qzc Qz250 Qz703 Qz2e2 Qz2d1 Qz2e4 Qz2e0 Qz2d3.
Import SourceSemantics.
Import Qz704 Qz70c.
Definition push_positive b:=match reflected_push_opcode b with Some w=>0 <? w2n w|None=>false end.
Definition push_event e:=match e with opcode_failed b _ _|opcode_returned b _=>push_positive b|_=>false end.
End Qz70d.

Module Qz70e.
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
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz15f Qz17e Qz93 Qz1b Qza4 Qz4c Qz4e1.
Import Qz4ee Qz4a Qz3c.
Import Qz4ef Qz4f0.
Import Qz4f1 Qz131.
Import Qz4f5 Qz4f8 Qz4fb.
Import Qz1a6.
Import Qz507.
Import Qz509 Qz1ad Qz4b Qz2b0.
Import Qz50e Qz50d Qz50b Qz4ea Qz707 Qz508.
Lemma above_heap_operands {F} (s t:state 64 F) ev rec tail:
globals t=globals s ->(forall a,w2n rec<=w2n a ->memory t a=memory s a) ->
current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)=chain_weight s ((ev,rec)::tail) /\operand_layout t ev rec tail.
Proof.
intros G W Ch Place Layout.
pose proof(parent_cells_above ev rec tail (w2n rec) Place (N.le_refl _)) as Cells.
destruct Ch as (Ev & Cur & Chain);split;[split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|]]|].
- exact(transport_spill_chain s t ev rec _ _ Chain (fun f I=>proj2(Cells f I)) W).
- split;[exact(total_footprint s t _ _ Cells W)|apply(operand_layout_transport s t _ _ _ G);[|exact Layout]].
pose proof(proj1(placed_basic _ _ _ Place)) as Room;destruct Place as (_ & Low & _);intros i In;unfold gas_cell;apply W;destruct In as [<-|[<-|[<-|[]]]];rewrite frame_slot_offset by lia;lia.
Qed.
Theorem immediate_suffix_returned {F} (s t:state 64 F) ev rec tail hp n ret:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->w2n heap_limit<=w2n rec ->
has_word s(strlit "nbytes")n ->w2n n<=32 ->evaluate(immediate_suffix,s)=(Some(panSem.Return ret),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail).
Proof.
intros M Ch Place Layout Hp Cap Low N Size Run.
destruct(immediate_buffer_allocated s t hp n ret M Hp Cap N Run) as (x & last & Mx & Mem & G & Mk & Tmp & Len & Fit & R & End).
destruct(immediate_buffer_return x last hp n hp ret Mx Tmp Len Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) R) as (u & z & Mu & Gu & Outside & Push & Last).
assert(Globals:globals u=globals s).
{ rewrite Gu,G,FUPDATE_EQ;apply fmap_eq_flookup;intro k;rewrite FLOOKUP_UPDATE;destruct(decide _) as [E|];[subst k;symmetry;exact Hp|reflexivity]. }
assert(Keep:forall a,w2n rec<=w2n a ->memory u a=memory s a) by(intros a H;rewrite Outside by(right;lia);rewrite Mem;reflexivity).
destruct(above_heap_operands s u ev rec tail Globals Keep Ch Place Layout) as (Cu & Eq & Lu).
destruct(checked_push_suffix_sound immediate_push_end u z ev rec tail _ ltac:(vm_compute;reflexivity) Mu Cu Place Lu Push I) as (Cz & Bound).
destruct(same_memory_chain z t _ _ _ (eq_trans End Last) Cz) as (Ct & Final);split;[exact Ct|lia].
Qed.
End Qz70e.

Module Qz70f.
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
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz15f Qz17e Qz93 Qz1b Qza4 Qz4c Qz4e1.
Import Qz4ee Qz4a Qz3c.
Import Qz4ef Qz4f0.
Import Qz4f1 Qz131.
Import Qz4f5 Qz4f8 Qz4fb.
Import Qz1a6.
Import Qz507.
Import Qz509 Qz1ad Qz4b Qz2b0.
Import Qz50e Qz50d Qz50b Qz4ea Qz707 Qz508.
Import Qz70e.
Theorem immediate_push_returned {F} (s t:state 64 F) ev rec tail hp n ret:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->w2n heap_limit<=w2n rec ->
has_word s(strlit "nbytes")n ->w2n n<=32 ->evaluate(function_body guestFn_op_push,s)=(Some(panSem.Return ret),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)+w2n(immediate_price n)<=chain_weight s ((ev,rec)::tail).
Proof.
intros M Ch Place Lay Hp Cap Low N Size Run;rewrite(immediate_charge_selected s n N) in Run.
destruct(literal_call_then_return _ _ _ _ _ _ s t ret (proj1 M) (literal_charge_lookup(immediate_price n)) Run) as (v & paid & Pay & Tail).
lazymatch type of Pay with evaluate(_,?st)=_=>set(entry:=st) in Pay end.
destruct(same_memory_chain s entry _ _ _ eq_refl Ch) as (Ce & W).
destruct(charge_placed_chain entry paid ev rec tail _ v M Ce Place eq_refl Pay) as (Cp & Debit).
pose proof(charge_preserves_operands entry paid _ _ _ _ (proj1 Ce)(same_memory_operands s entry _ _ _ eq_refl Lay) Pay) as Lp.
destruct(charge_gas_frame entry paid ev v (proj1 Ce) Pay) as (G & _).
set(x:=set_locals(locals s)paid) in Tail.
destruct(same_memory_chain paid x _ _ _ eq_refl Cp) as (Cx & Wx).
assert(Hx:FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp)) by(change(FLOOKUP(globals paid)(strlit "heap_ptr")=Some(ValWord hp));rewrite G;exact Hp).
destruct(immediate_suffix_returned x t ev rec tail hp n ret (mapped_preserved _ _ _ _ Pay M) Cx Place
(same_memory_operands paid x _ _ _ eq_refl Lp) Hx Cap Low N Size Tail) as (Ct & Bound);split;[exact Ct|lia].
Qed.
End Qz70f.

Module Qz710.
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
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz15f Qz17e Qz93 Qz1b Qza4 Qz4c Qz4e1.
Import Qz4ee Qz4a Qz3c.
Import Qz4ef Qz4f0.
Import Qz4f1 Qz131.
Import Qz4f5 Qz4f8 Qz4fb.
Import Qz1a6.
Import Qz507.
Import Qz509 Qz1ad Qz4b Qz2b0.
Import Qz50e Qz50d Qz50b Qz4ea Qz707 Qz508.
Import Qz70e.
Import Qz70f.
Definition push_argument (b:N):exp 64 :=
if b=?95 then Const(n2w 0) else Op Sub [Var Local(strlit "op");Const(n2w 95)].
Definition push_leaf b:prog 64 :=
Seq(panLang.Call(Some(None,None))(strlit "op_push")[push_argument b])(panLang.Return(Const(n2w 0))).
Definition routed_leaf b:option(prog 64) :=
match dispatch_route(n2w b) dispatcher with Some(_,leaf)=>leaf|None=>None end.
Definition push_bytes:=List.map N.of_nat (List.seq 95 33).
Example reflected_push_routes:
List.map routed_leaf push_bytes=List.map(fun b=>Some(push_leaf b))push_bytes.
Proof. vm_compute;reflexivity. Qed.
Lemma map_agree_inside {A B} (f g:A->B) xs x:
List.map f xs=List.map g xs ->List.In x xs ->f x=g x.
Proof. induction xs as [|y ys IH];cbn;[tauto|];intros Eq [<-|In];injection Eq as H T;[exact H|exact(IH T In)]. Qed.
Lemma push_byte_route b:95<=b<=127 ->routed_leaf b=Some(push_leaf b).
Proof.
intros Range;apply(map_agree_inside _ _ _ _ reflected_push_routes).
unfold push_bytes;apply List.in_map_iff;exists(N.to_nat b);split;[apply N2Nat.id|apply List.in_seq;lia].
Qed.
Lemma push_argument_value {F} (s:state 64 F) b:
95<=b<=127 ->has_word s(strlit "op")(n2w b) ->eval s(push_argument b)=Some(ValWord(n2w(b-95))).
Proof.
intros Range O;unfold push_argument;destruct(b=?95) eqn:E.
- apply N.eqb_eq in E;subst;reflexivity.
- cbn [eval extra.OPT_MMAP];rewrite O. change (Some(@ValWord 64 (n2w b-n2w 95)%w)=Some(ValWord(n2w(b-95)))).
assert(Table:List.map(fun i:N=>w2n(n2w i-n2w 95:word 64)%w)push_bytes=List.map(fun i:N=>w2n(n2w(i-95):word 64))push_bytes) by(vm_compute;reflexivity).
assert(In:List.In b push_bytes) by(apply List.in_map_iff;exists(N.to_nat b);split;[apply N2Nat.id|apply List.in_seq;lia]).
f_equal;f_equal;apply word_eq_w2n;exact(map_agree_inside _ _ _ _ Table In).
Qed.
End Qz710.

Module Qz711.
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
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz15f Qz17e Qz93 Qz1b Qza4 Qz4c Qz4e1.
Import Qz4ee Qz4a Qz3c.
Import Qz4ef Qz4f0.
Import Qz4f1 Qz131.
Import Qz4f5 Qz4f8 Qz4fb.
Import Qz1a6.
Import Qz507.
Import Qz509 Qz1ad Qz4b Qz2b0.
Import Qz50e Qz50d Qz50b Qz4ea Qz707 Qz508.
Import Qz70e.
Import Qz70f Qz710.
Definition push_locals (n:word 64):=FEMPTY |+ (strlit "nbytes",ValWord n).
Lemma push_code_lookup n:
lookup_code guest_table(strlit "op_push")[ValWord n]=Some(function_body guestFn_op_push,(push_locals n,One)).
Proof.
unfold lookup_code;assert(L:FLOOKUP guest_table(strlit "op_push")=Some([(strlit "nbytes",One)],(function_body guestFn_op_push,One))) by(vm_compute;reflexivity).
rewrite L;match goal with |- context [bool_decide ?P]=>assert(B:bool_decide P=true) by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Lemma push_leaf_returns {F} b (s t:state 64 F) rv:
95<=b<=127 ->code s=guest_table ->has_word s(strlit "op")(n2w b) ->
evaluate(push_leaf b,s)=(Some(panSem.Return rv),t) ->
exists v u,evaluate(function_body guestFn_op_push,set_locals(push_locals(n2w(b-95)))(dec_clock s))=(Some(panSem.Return v),u) /\memory_globals t=memory_globals u.
Proof.
intros Range C O Run;unfold push_leaf in Run;rewrite(evaluate_eqn(Seq _ _)) in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _)) in Run;cbn [evaluate_body extra.OPT_MMAP] in Run.
rewrite(push_argument_value s b Range O),C in Run;cbn [option.OPTION_BIND] in Run;rewrite push_code_lookup in Run.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(function_body guestFn_op_push,_)) as [[r|] u] eqn:Body;try discriminate Run.
destruct r;try discriminate Run;destruct(negb _) in Run;[discriminate Run|].
rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;destruct(_<=?_) in Run;[injection Run as _ <-|discriminate Run].
repeat eexists.
Qed.
Theorem push_dispatch_returned {F} b (s t:state 64 F) ev rec tail hp rv:
95<=b<=127 ->has_word s(strlit "op")(n2w b) ->mapped s ->
current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->w2n heap_limit<=w2n rec ->
evaluate(dispatcher,s)=(Some(panSem.Return rv),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)+w2n(immediate_price(n2w(b-95)))<=chain_weight s ((ev,rec)::tail).
Proof.
intros Range O M Ch Place Lay Hp Cap Low Run;pose proof(push_byte_route b Range) as L.
unfold routed_leaf in L;destruct(dispatch_route _ _) as [[cost [leaf|]]|] eqn:R;try discriminate L;injection L as ->.
destruct(dispatch_route_sound _ _ _ R s O) as [_ [Path _]];rewrite Path in Run.
destruct(push_leaf_returns b s t rv Range (proj1 M) O Run) as (v & u & Call & End).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in Call end.
destruct(same_memory_chain s entry _ _ _ eq_refl Ch) as (Ce & We).
assert(N:has_word entry(strlit "nbytes")(n2w(b-95))) by(unfold has_word,entry,push_locals;cbn [locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32) by(rewrite w2n_n2w;rewrite N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
destruct(immediate_push_returned entry u ev rec tail hp _ v M Ce Place (same_memory_operands s entry _ _ _ eq_refl Lay) Hp Cap Low N Size Call) as (Cu & D).
destruct(same_memory_chain u t _ _ _ End Cu) as (Ct & Wt);split;[exact Ct|lia].
Qed.
End Qz711.

Module Qz712.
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
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz15f Qz17e Qz93 Qz1b Qza4 Qz4c Qz4e1.
Import Qz4ee Qz4a Qz3c.
Import Qz4ef Qz4f0.
Import Qz4f1 Qz131.
Import Qz4f5 Qz4f8 Qz4fb.
Import Qz1a6.
Import Qz507.
Import Qz509 Qz1ad Qz4b Qz2b0.
Import Qz50e Qz50d Qz50b Qz4ea Qz707 Qz508.
Import Qz70e.
Import Parameters.
Import Qz711 Qz5f.
Lemma operand_heap_bounds {F} (s:state 64 F) ev rec tail:guest_arenas s ->operand_layout s ev rec tail ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=w2n heap_limit /\w2n heap_limit<=w2n rec.
Proof.
intros (hp & fp & sp & (Hp & Fp & Sp) & Base & Cap & Low & Frame & Scratch & Align)
(_ & _ & _ & _ & _ & _ & _ & _ & _ & fp' & sp' & Fp' & Sp' & Bound).
rewrite Fp in Fp';injection Fp' as <-;exists hp;split;[exact Hp|change(w2n hp<=scratchStart /\scratchStart<=w2n rec);lia].
Qed.
Theorem installed_push_dispatch_returned {F} b (s t:state 64 F) ev rec tail rv:
95<=b<=127 ->has_word s(strlit "op")(n2w b) ->mapped s ->
current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->guest_arenas s ->
evaluate(dispatcher,s)=(Some(panSem.Return rv),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)+w2n(immediate_price(n2w(b-95)))<=chain_weight s ((ev,rec)::tail).
Proof.
intros Byte Op M Ch Place Layout Arenas Run;destruct(operand_heap_bounds s ev rec tail Arenas Layout) as (hp & Hp & Cap & Low).
exact(push_dispatch_returned b s t ev rec tail hp rv Byte Op M Ch Place Layout Hp Cap Low Run).
Qed.
End Qz712.

Module Qz713.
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
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz15f Qz17e Qz93 Qz1b Qza4 Qz4c Qz4e1.
Import Qz4ee Qz4a Qz3c.
Import Qz4ef Qz4f0.
Import Qz4f1 Qz131.
Import Qz4f5 Qz4f8 Qz4fb.
Import Qz1a6.
Import Qz507.
Import Qz509 Qz1ad Qz4b Qz2b0.
Import Qz50e Qz50d Qz50b Qz4ea Qz707 Qz508.
Import Qz70e.
Import Parameters.
Import Qz711 Qz5f.
Import Qz712 Qz710.
Definition push_byte_price (b:N):N:=if b=?95 then 2 else 3.
Lemma push_byte_price_checked b:95<=b<=127 ->w2n(immediate_price(n2w(b-95)))=push_byte_price b.
Proof.
intros Range.
assert(Table:List.map(fun i=>w2n(immediate_price(n2w(i-95))))push_bytes=List.map push_byte_price push_bytes) by(vm_compute;reflexivity).
apply(map_agree_inside _ _ _ _ Table);apply List.in_map_iff;exists(N.to_nat b);split;[apply N2Nat.id|apply List.in_seq;lia].
Qed.
Theorem returning_push_debit_bytes {F} b (s t:state 64 F) ev rec tail rv:
95<=b<=127 ->has_word s(strlit "op")(n2w b) ->mapped s ->
current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->guest_arenas s ->
evaluate(dispatcher,s)=(Some(panSem.Return rv),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)+push_byte_price b<=chain_weight s ((ev,rec)::tail).
Proof.
intros Range O M Ch Place Layout Arenas Run;rewrite <-(push_byte_price_checked b Range).
exact(installed_push_dispatch_returned b s t ev rec tail rv Range O M Ch Place Layout Arenas Run).
Qed.
End Qz713.

Module Qz714.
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
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5.
Import Qz4e9 Qz1a8 Qz46d Qz4e1 Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4ec Qz2dc Qz251 Qz1c5 Qz1c2 Qz1bf Qz2c1 Qz1c6 Qz2e1 Qz125 Qz2ce Qz2f3 Qz7e.
Import Qz70b Qz709 Qz707 Qz508 Qz507.
Import Qz70c Qz713 Qz5f.
Theorem immediate_returned_event {F} (s t:state 64 F) b j n:
mapped s ->frame_chain_layout s ->active_operands s ->guest_arenas s ->95<=w2n b<=127 ->gas_potential s n ->
event_step(dec_clock s)t(opcode_returned b j) ->exists m,gas_potential t m /\m+push_byte_price(w2n b)<=n.
Proof.
intros M Layout Operands Arenas Range Pot (pc & z & rv & Fetch & Byte & Grade & Run & End).
destruct(potential_head s n Pot) as (ev & rec & tail & Ev & Cur & Chain & ->).
assert(Ch:current_chain s ev rec tail) by(repeat split;assumption).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
destruct(same_memory_chain s entry _ _ _ eq_refl Ch) as (Ce & Before).
assert(Op:has_word entry(strlit "op")(n2w(w2n b))) by reflexivity.
destruct(returning_push_debit_bytes (w2n b) entry z ev rec tail rv Range Op M Ce (Layout _ _ _ Ch)
(same_memory_operands s entry _ _ _ eq_refl (Operands _ _ _ Ch)) Arenas Run) as (Cz & Pay).
destruct(same_memory_chain z t _ _ _ (f_equal (@memory_globals F) End) Cz) as ((Et & Ct & Next) & After).
exists(chain_weight t ((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.
End Qz714.

Module Qz715.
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
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5.
Import Qz4e9 Qz1a8 Qz46d Qz4e1 Qz46e Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4ec Qz2dc Qz251 Qz1c5 Qz1c2 Qz1bf Qz2c1 Qz1c6 Qz2e1 Qz125 Qz2ce Qz2f3 Qz7e.
Import Qz4fb Qz702 Qz2e5 Qz2f0 Qz2df Qz2dd.
Import Qzc Qz250 Qz703 Qz2e2 Qz2d1 Qz2e4 Qz2e0 Qz2d3.
Import SourceSemantics.
Import Qz704 Qz70c.
Import Qz70d Qz714 Qz713 Qz5f.
Definition immediate_byte (b:word 8):bool:=(95<=?w2n b) && (w2n b<=?127).






Lemma immediate_byte_range b:immediate_byte b=true ->95<=w2n b<=127.
Proof. unfold immediate_byte;rewrite Bool.andb_true_iff,!N.leb_le;auto. Qed.
End Qz715.

Module Qz716.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import Qz5 Qz3 Qz480 Qz45.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz4f6 Qz4f1 Qz4a.
Fixpoint excludes_evm_call (depth:nat) (f:funname):bool:=
match depth with O=>false|S d=>
match FLOOKUP guest_table f with Some(_,(p,_))=>avoids_exception(strlit "EvmErr")(excludes_evm_call d)p
|None=>false end end.
Lemma excludes_evm_call_sound {F} depth f (vs:list(panSem.v 64)) b ls rt:
excludes_evm_call depth f=true ->lookup_code guest_table f vs=Some(b,(ls,rt)) ->
@excludes_tag(strlit "EvmErr") F b.
Proof.
revert F f vs b ls rt;induction depth as [|d IH];intros F f vs b ls rt A L;[discriminate A|].
cbn [excludes_evm_call] in A;unfold lookup_code in L;
destruct(FLOOKUP guest_table f) as [[args [body sh]]|] eqn:Lookup;[|discriminate A];
destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
apply(avoids_exception_sound _ (excludes_evm_call d));[intros; eapply IH;eassumption|exact A].
Qed.
Definition push_helpers:=map strlit ["heap_mark";"alloc";"buffer_read";"u256_from_be";"heap_release"].
Example reflected_push_helpers:List.forallb(excludes_evm_call 5)push_helpers=true.
Proof. vm_compute;reflexivity. Qed.
Theorem push_helper_excludes_evm {F} f (vs:list(panSem.v 64)) b ls rt:List.In f push_helpers ->
lookup_code guest_table f vs=Some(b,(ls,rt)) ->@excludes_tag(strlit "EvmErr") F b.
Proof.
intros In L;apply(excludes_evm_call_sound 5 f vs b ls rt);[exact(proj1(List.forallb_forall _ _) reflected_push_helpers f In)|exact L].
Qed.
End Qz716.

Module Qz717.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3c Qz63 Qz5 Qz716 Qz4f6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma push_helper_bind_exception {F} name sh f es p (s t:state 64 F) err:
List.In f push_helpers ->code s=guest_table ->
evaluate(DecCall name sh f es p,s)=(Some(Exception(strlit "EvmErr")err),t) ->
exists vs b ls rt val z u,extra.OPT_MMAP(eval s)es=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
evaluate(p,set_var name val(set_locals(locals s)z))=(Some(Exception(strlit "EvmErr")err),u) /\t=leave_local s u name.
Proof.
intros In C;rewrite evaluate_eqn;cbn [evaluate_body].
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate].
destruct(lookup_code _ _ _) as [[b [ls rt]]|] eqn:Look;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(b,_)) as [[r|] z] eqn:B;[destruct r|];try discriminate 1.
- destruct(_ && _)%bool;[|discriminate];destruct(evaluate(p,_)) as [r u] eqn:U.
intros [= -> <-];exists vs,b,ls,rt,v,z,u;exact(conj eq_refl(conj Look(conj B(conj U eq_refl)))).
- intros [= -> -> <-];rewrite C in Look;exfalso;exact(push_helper_excludes_evm f vs b ls rt In Look (set_locals ls(dec_clock s)) z err C B).
Qed.
Lemma push_helper_seq_exception {F} f es p (s t:state 64 F) err:
List.In f push_helpers ->code s=guest_table ->
evaluate(Seq(Call(Some(None,None))f es)p,s)=(Some(Exception(strlit "EvmErr")err),t) ->
exists u,evaluate(Call(Some(None,None))f es,s)=(None,u) /\evaluate(p,u)=(Some(Exception(strlit "EvmErr")err),t).
Proof.
intros In C;rewrite(evaluate_eqn(Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(Call _ _ _,s)) as [[r|] u] eqn:R.
- intros [= -> <-];exfalso;refine(@avoids_exception_sound (strlit "EvmErr")(fun g=>bool_decide(g=f)) _ F (Call(Some(None,None))f es) _ s u err C R).
+ intros G g vs b ls rt A L;apply bool_decide_spec in A;subst;exact(push_helper_excludes_evm _ _ _ _ _ In L).
+ cbn [avoids_exception];apply bool_decide_spec;reflexivity.
- intros Run;exists u;auto.
Qed.
End Qz717.

Module Qz718.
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
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz15f Qz17e Qz93 Qz1b Qza4 Qz4c Qz4e1.
Import Qz4ee Qz4a Qz3c.
Import Qz4ef Qz4f0.
Import Qz4f1 Qz131.
Import Qz4f5 Qz4f8 Qz4fb.
Import Qz1a6.
Import Qz507.
Import Qz509 Qz1ad Qz4b Qz2b0.
Import Qz50e Qz50d Qz50b Qz4ea Qz707 Qz508.
Import Qz70e.
Import Qz717 Qz716 Qz50c Qz464.
Lemma immediate_alloc_exception {F} (s t:state 64 F) hp n ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->has_word s(strlit "nbytes")n ->
evaluate(immediate_suffix,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
exists (x last:state 64 F),mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\has_word x(strlit "nbytes")n /\
w2n hp+32<=w2n heap_limit /\evaluate(immediate_buffer,x)=(Some(Exception(strlit "EvmErr")ret),last) /\memory_globals t=memory_globals last.
Proof.
intros M Hp Hcap N E;destruct(push_helper_bind_exception _ _ (strlit "heap_mark") _ _ _ _ _ ltac:(cbn;tauto) (proj1 M) E) as (vs & pc & ls & sh & v & u & z & A & L & Mark & Rest & ->);injection A as <-.
assert(Fn:FLOOKUP(code s)(strlit "heap_mark")=Some([],(panLang.Return(Var Global(strlit "heap_ptr")),One))) by(rewrite(proj1 M);exact heap_mark_entry).
pose proof(mark_keeps_memory s u _ _ _ _ _ _ Fn L Mark) as Mu.
destruct(mark_binding_return _ _ _ _ _ s u _ _ Fn Hp L Mark) as (Gu & Cu & ->).
destruct(push_helper_bind_exception _ _ (strlit "alloc") _ _ (set_var(strlit "mark")(ValWord hp)(set_locals(locals s)u)) _ _ ltac:(cbn;tauto) (eq_trans Cu(proj1 M)) Rest) as (vs & b & ls' & sh' & v & mid & last & Args & Look & Alloc & Tail & ->);injection Args as <-.
unfold lookup_code in Look;change(code(set_var _ _ _)) with (code u) in Look;rewrite Cu,(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st) in Alloc end.
destruct(heap_alloc_return entry mid (n2w 32) v (eq_trans Cu(proj1 M)) eq_refl Alloc) as (p & Ptr & Fits & Top & -> & Mm & Gm).
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord p)) in Ptr;rewrite Gu,Hp in Ptr;injection Ptr as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,last end.
assert(Map:mapped mid) by(exact(mapped_preserved _ _ _ _ Alloc (mapped_preserved _ _ _ _ Mark M):mapped mid)).
split;[exact Map|split;[exact(eq_trans Mm Mu)|split;[change(globals mid=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))));rewrite Gm;change(globals entry) with (globals u);rewrite Gu;reflexivity|]]].
repeat first[exact Tail|reflexivity|split|unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N|exact(N.le_trans _ _ _ (Fits Hcap) Top)].
Qed.

Lemma immediate_buffer_exception {F} (s t:state 64 F) dst n mark ret:
mapped s ->has_word s(strlit "tmp")dst ->has_word s(strlit "nbytes")n ->has_word s(strlit "mark")mark ->w2n n<=32 ->
w2n dst+32<dimword 64 ->evaluate(immediate_buffer,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
exists (x z:state 64 F),mapped x /\globals x=globals s |+ (strlit "heap_ptr",ValWord mark) /\unchanged_around_bytes s x (w2n dst)(w2n n) /\
evaluate(immediate_push_end,x)=(Some(Exception(strlit "EvmErr")ret),z) /\memory_globals t=memory_globals z.
Proof.
intros M D N Mk Size Room Run.
lazymatch eval hnf in immediate_buffer with Seq ?p ?q=>destruct(push_helper_seq_exception (strlit "buffer_read") _ q s t ret ltac:(cbn;tauto) (proj1 M) Run) as (u & Read & Body) end.
lazymatch type of Read with evaluate(Call _ _ [?a;?b;?c;?d;?e],_)=_=>destruct(buffer_call_range s u a b c d e n dst (proj1 M) N D ltac:(change(dimword 64) with 18446744073709551616;lia) ltac:(lia) Read) as (Lu & Gu & W) end.
assert(Code:code u=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
destruct(push_helper_bind_exception _ _ (strlit "u256_from_be") _ _ _ _ _ ltac:(cbn;tauto) Code Body) as (vs & pc & ls & sh & v & y & z & _ & Look & Decode & Rest & ->).
assert(Cu:code u=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
rewrite Cu in Look;assert(Ok:arithmetic_reader 5 (strlit "u256_from_be")=true) by(vm_compute;reflexivity).
pose proof(arithmetic_reader_sound 5 _ Ok _ _ _ _ Look (set_locals ls(dec_clock u)) y _ Cu Decode) as Same;injection Same as Mem Gy.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(entry:=st) in Rest;destruct(push_helper_seq_exception (strlit "heap_release") _ q entry z ret ltac:(cbn;tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Decode) Cu) Rest) as (x & Release & Tail) end.
assert(Ce:code entry=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Decode) Cu)).
assert(Me:has_word entry(strlit "mark")mark) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Mk).
destruct(release_mark_effect entry x mark Ce Me Release) as (_ & Mx & Gx).
exists x,z;split;[exact(mapped_preserved _ _ _ _ Release (mapped_preserved _ _ _ _ Decode (mapped_preserved _ _ _ _ Read M)):mapped x)|].
split;[rewrite Gx;change(globals entry) with (globals y);change(globals y=globals u) in Gy;rewrite Gy,Gu;reflexivity|split;[|auto]].
intros a H;rewrite Mx;change(memory y a=memory s a);rewrite Mem;exact(W a H).
Qed.

Theorem immediate_suffix_exception {F} (s t:state 64 F) ev rec tail hp n ret:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->w2n heap_limit<=w2n rec ->
has_word s(strlit "nbytes")n ->w2n n<=32 ->evaluate(immediate_suffix,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail).
Proof.
intros M Ch Place Layout Hp Cap Low N Size Run.
destruct(immediate_alloc_exception s t hp n ret M Hp Cap N Run) as (x & last & Mx & Mem & G & Mk & Tmp & Len & Fit & R & End).
destruct(immediate_buffer_exception x last hp n hp ret Mx Tmp Len Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) R) as (u & z & Mu & Gu & Outside & Push & Last).
assert(Globals:globals u=globals s).
{ rewrite Gu,G,FUPDATE_EQ;apply fmap_eq_flookup;intro k;rewrite FLOOKUP_UPDATE;destruct(decide _) as [E|];[subst k;symmetry;exact Hp|reflexivity]. }
assert(Keep:forall a,w2n rec<=w2n a ->memory u a=memory s a) by(intros a H;rewrite Outside by(right;lia);rewrite Mem;reflexivity).
destruct(above_heap_operands s u ev rec tail Globals Keep Ch Place Layout) as (Cu & Eq & Lu).
destruct(checked_push_suffix_sound immediate_push_end u z ev rec tail _ ltac:(vm_compute;reflexivity) Mu Cu Place Lu Push eq_refl) as (Cz & Bound).
destruct(same_memory_chain z t _ _ _ (eq_trans End Last) Cz) as (Ct & Final);split;[exact Ct|lia].
Qed.
End Qz718.

Module Qz719.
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
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz15f Qz17e Qz93 Qz1b Qza4 Qz4c Qz4e1.
Import Qz4ee Qz4a Qz3c.
Import Qz4ef Qz4f0.
Import Qz4f1 Qz131.
Import Qz4f5 Qz4f8 Qz4fb.
Import Qz1a6.
Import Qz507.
Import Qz509 Qz1ad Qz4b Qz2b0.
Import Qz50e Qz50d Qz50b Qz4ea Qz707 Qz508.
Import Qz70e.
Import Qz718 Qz4f9 Qz4fa.
Theorem immediate_push_exception {F} (s t:state 64 F) ev rec tail hp n ret:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->w2n heap_limit<=w2n rec ->
has_word s(strlit "nbytes")n ->w2n n<=32 ->evaluate(function_body guestFn_op_push,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
failure_bound s t ev rec tail.
Proof.
intros M Ch Place Lay Hp Cap Low N Size Run;rewrite(immediate_charge_selected s n N) in Run.
assert(L:=literal_charge_lookup(immediate_price n));rewrite <-(proj1 M) in L.
destruct(exceptional_literal_prefix _ _ _ _ _ _ s t (strlit "EvmErr") ret L Run) as [(u & Failed & End)|(v & paid & Pay & Tail)].
{ lazymatch type of Failed with evaluate(_,?st)=_=>pose proof(charge_exception_unchanged st u _ ret (proj1 M) Failed) as Same end.
exact(failure_same s t ev rec tail (eq_trans End Same) Ch). }
lazymatch type of Pay with evaluate(_,?st)=_=>set(entry:=st) in Pay end.
destruct(same_memory_chain s entry _ _ _ eq_refl Ch) as (Ce & W).
destruct(charge_placed_chain entry paid ev rec tail _ v M Ce Place eq_refl Pay) as (Cp & Debit).
pose proof(charge_preserves_operands entry paid _ _ _ _ (proj1 Ce)(same_memory_operands s entry _ _ _ eq_refl Lay) Pay) as Lp.
destruct(charge_gas_frame entry paid ev v (proj1 Ce) Pay) as (G & _).
set(x:=set_locals(locals s)paid) in Tail.
destruct(same_memory_chain paid x _ _ _ eq_refl Cp) as (Cx & Wx).
assert(Hx:FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp)) by(change(FLOOKUP(globals paid)(strlit "heap_ptr")=Some(ValWord hp));rewrite G;exact Hp).
destruct(immediate_suffix_exception x t ev rec tail hp n ret (mapped_preserved _ _ _ _ Pay M) Cx Place
(same_memory_operands paid x _ _ _ eq_refl Lp) Hx Cap Low N Size Tail) as (Ct & Bound).
assert(Bit:runnable_bit s ev rec<=1) by(unfold runnable_bit;destruct(_ && _)%bool;lia).
assert(Pos:0<w2n(immediate_price n)) by(unfold immediate_price;destruct(bool_decide _);[change(0<2)|change(0<3)];lia).
split;[exact Ct|lia].
Qed.
End Qz719.

Module Qz71a.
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
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz15f Qz17e Qz93 Qz1b Qza4 Qz4c Qz4e1.
Import Qz4ee Qz4a Qz3c.
Import Qz4ef Qz4f0.
Import Qz4f1 Qz131.
Import Qz4f5 Qz4f8 Qz4fb.
Import Qz1a6.
Import Qz507.
Import Qz509 Qz1ad Qz4b Qz2b0.
Import Qz50e Qz50d Qz50b Qz4ea Qz707 Qz508.
Import Qz70e.
Import Qz70f Qz710.
Import Qz719 Qz711.
Lemma push_leaf_exception {F} b (s t:state 64 F) rv:
95<=b<=127 ->code s=guest_table ->has_word s(strlit "op")(n2w b) ->
evaluate(push_leaf b,s)=(Some(Exception(strlit "EvmErr")rv),t) ->
exists u,evaluate(function_body guestFn_op_push,set_locals(push_locals(n2w(b-95)))(dec_clock s))=(Some(Exception(strlit "EvmErr")rv),u) /\memory_globals t=memory_globals u.
Proof.
intros Range C O Run;unfold push_leaf in Run;rewrite(evaluate_eqn(Seq _ _)) in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _)) in Run;cbn [evaluate_body extra.OPT_MMAP] in Run.
rewrite(push_argument_value s b Range O),C in Run;cbn [option.OPTION_BIND] in Run;rewrite push_code_lookup in Run.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(function_body guestFn_op_push,_)) as [[r|] u] eqn:Body;try discriminate Run.
destruct r;try discriminate Run.
- destruct(negb _) in Run;[discriminate Run|];rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;destruct(_<=?_) in Run;discriminate Run.
- injection Run as -> -> <-;exists u;auto.
Qed.
Theorem push_dispatch_exception {F} b (s t:state 64 F) ev rec tail hp rv:
95<=b<=127 ->has_word s(strlit "op")(n2w b) ->mapped s ->
current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->w2n heap_limit<=w2n rec ->
evaluate(dispatcher,s)=(Some(Exception(strlit "EvmErr")rv),t) ->
failure_bound s t ev rec tail.
Proof.
intros Range O M Ch Place Lay Hp Cap Low Run;pose proof(push_byte_route b Range) as L.
unfold routed_leaf in L;destruct(dispatch_route _ _) as [[cost [leaf|]]|] eqn:R;try discriminate L;injection L as ->.
destruct(dispatch_route_sound _ _ _ R s O) as [_ [Path _]];rewrite Path in Run.
destruct(push_leaf_exception b s t rv Range (proj1 M) O Run) as (u & Call & End).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in Call end.
destruct(same_memory_chain s entry _ _ _ eq_refl Ch) as (Ce & We).
assert(N:has_word entry(strlit "nbytes")(n2w(b-95))) by(unfold has_word,entry,push_locals;cbn [locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32) by(rewrite w2n_n2w;rewrite N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
destruct(immediate_push_exception entry u ev rec tail hp _ rv M Ce Place (same_memory_operands s entry _ _ _ eq_refl Lay) Hp Cap Low N Size Call) as (Cu & D).
destruct(failure_same u t _ _ _ End Cu) as (Ct & Wt);change(runnable_bit entry ev rec) with (runnable_bit s ev rec) in D;split;[exact Ct|lia].
Qed.
End Qz71a.

Module Qz71b.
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
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5.
Import Qz4e9 Qz1a8 Qz46d Qz4e1 Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4ec Qz2dc Qz251 Qz1c5 Qz1c2 Qz1bf Qz2c1 Qz1c6 Qz2e1 Qz125 Qz2ce Qz2f3 Qz7e.
Import Qz70b Qz709 Qz707 Qz508 Qz507.
Import Qz70c Qz71a Qz712 Qz5f Qz703 Qz2dd Qz4fb Qz2f0 Qz2e5.
Theorem caught_immediate_debit {F} (s t:state 64 F) b n:
mapped s ->empty_word s ->frame_chain_layout s ->active_operands s ->
(forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->runnable_bit s ev rec=1) ->
guest_arenas s ->95<=w2n b<=127 ->gas_potential s n ->failed_frame_call (dec_clock s)t b ->
exists m,gas_potential t m /\m<n.
Proof.
intros M Em Layout Operands Ready Arenas Range Pot (pc & u & z & exn & Run & Handler & End).
destruct(potential_head s n Pot) as (ev & rec & tail & Ev & Cur & Chain & ->).
assert(Ch:current_chain s ev rec tail) by(repeat split;assumption).
specialize(Ready _ _ Ev Cur);specialize(Layout _ _ _ Ch).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in Run end.
destruct(same_memory_chain s en _ _ _ eq_refl Ch) as (Ce & Initial).
destruct(operand_heap_bounds s ev rec tail Arenas (Operands _ _ _ Ch)) as (hp & Hp & Cap & Low).
destruct(push_dispatch_exception (w2n b) en z ev rec tail hp exn Range eq_refl M Ce Layout (same_memory_operands s en _ _ _ eq_refl (Operands _ _ _ Ch)) Hp Cap Low Run) as (Cz & Debit).
change(runnable_bit en ev rec) with (runnable_bit s ev rec) in Debit;rewrite Ready in Debit.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st) in Handler end.
assert(Mz:mapped z) by exact(mapped_preserved _ _ _ _ Run (M:mapped en)).
assert(Emz:empty_word z) by exact(global_word_after _ _ _ _ (strlit "evm_empty") (Em:empty_word en) Run).
assert(Err:FLOOKUP(locals caught)(strlit "err")=Some exn) by(unfold caught;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(caught_handler_body caught u exn (proj1 Mz) Err Handler) as (err & ls & fin & rv & _ & Slot & Body & Out).
set(inner:=set_locals ls(dec_clock caught)) in Body.
destruct(same_memory_chain z inner _ _ _ eq_refl Cz) as (Ci & Eq).
destruct(handler_preserves_placed_chain inner fin ev rec tail err rv Mz Emz Ci Layout Slot Body) as (Cf & Pay).
change(runnable_bit inner ev rec) with (runnable_bit z ev rec) in Pay.
destruct(same_memory_chain fin t _ _ _ (f_equal (@memory_globals F)(eq_trans End Out)) Cf) as ((Et & Ct & Next) & Final).
exists(chain_weight t ((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.
End Qz71b.

Module Qz71c.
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
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5.
Import Qz4e9 Qz1a8 Qz46d Qz4e1 Qz46e Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4ec Qz2dc Qz251 Qz1c5 Qz1c2 Qz1bf Qz2c1 Qz1c6 Qz2e1 Qz125 Qz2ce Qz2f3 Qz7e.
Import Qz4fb Qz702 Qz2e5 Qz2f0 Qz2df Qz2dd.
Import Qzc Qz250 Qz703 Qz2e2 Qz2d1 Qz2e4 Qz2e0 Qz2d3.
Import SourceSemantics.
Import Qz704 Qz70c.
Import Qz70d Qz715 Qz714 Qz713 Qz71b.
Definition immediate_event e:=match e with opcode_returned b _|opcode_failed b _ _=>immediate_byte b|_=>false end.
End Qz71c.

Module Qz71d.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz72 Qz263 Qz7e Qzbe Qz277 Qzce Qz3 Qz5 Qz304 Qz313 Qz6e6 Qz312.
Open Scope N_scope.
Definition insertion_wrapper_table insertion:=fold_left add_counted_call trie_wrappers (trie_ops_table
|+ (strlit "_mpt_insert_node",insertion) |+ (strlit "_mpt_delete_node_body",packed_delete_cost)
|+ (strlit "_node_rlp_fill",bounded_fill_cost)).
Local Opaque trie_ops_table packed_delete_cost bounded_fill_cost.


Local Transparent trie_ops_table packed_delete_cost bounded_fill_cost.
End Qz71d.

Module Qz71e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Definition setter_args_ok known (f:funname) (args:list(exp 64)):bool:=
if bool_decide(f=strlit "mpt_set") then match args with
|[_;_;Const n;_;_]=> w2n n<=?32
|[_;_;Var Local k;_;_]=>known && bool_decide(k=strlit "klen")
|_=>false end else true.
Definition binds_short k f:=bool_decide(k=strlit "klen") && bool_decide(f=strlit "rlp_encode_word").
Fixpoint short_setters (known:bool) (p:prog 64):bool:=
match p with
|Seq a b=>short_setters known a && short_setters false b
|If _ a b=>short_setters known a && short_setters known b
|While _ b|Dec _ _ _ b=>short_setters false b
|DecCall k _ f args b=>setter_args_ok known f args && short_setters (binds_short k f) b
|Call (Some(_,Some(_,(_,h)))) f args=>setter_args_ok known f args && short_setters false h
|Call _ f args=>setter_args_ok known f args
|_=>true end.
Definition short_setter_entry (d:funname*(list(varname*shape)*(prog 64*shape))) :=short_setters false (fst(snd(snd d))).
Example all_setter_sites_checked:forallb short_setter_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma checked_setter_body f ps b sh:FLOOKUP guest_table f=Some(ps,(b,sh)) ->short_setters false b=true.
Proof.
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst)) f=Some(ps,(b,sh)) ->short_setters false b=true).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _) as [v|] eqn:L;[|discriminate].
intros [= ->];apply ALOOKUP_In in L;apply List.in_rev in L;pose proof all_setter_sites_checked as A.
rewrite forallb_forall in A;exact(A _ L).
Qed.
End Qz71e.

Module Qz71f.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Inductive key_fact:=Unknown | Bytes | Nibbles | InsertEntry.
Definition for_callee (f:funname):=if bool_decide(f=strlit "mpt_set") then Bytes
else if bool_decide(f=strlit "_mpt_insert_node") then InsertEntry else Unknown.
Definition nibble_args:list(exp 64):=map (fun k=>Var Local(strlit k)) ["m";"key";"klen"].
Definition same_arg (e wanted:exp 64):=match e,wanted with
|Var Local a,Var Local b=>bool_decide(a=b)
|RField i(Var Local a),RField j(Var Local b)=>N.eqb i j && bool_decide(a=b)
|Const a,Const b=>bool_decide(a=b)
|_,_=>false end.
Fixpoint same_args es xs:=match es,xs with
|[],[]=>true|e::tail,x::rest=>same_arg e x && same_args tail rest|_,_=>false end.
Lemma same_arg_sound e x:same_arg e x=true ->e=x.
Proof.
destruct e,x;cbn [same_arg];try discriminate;
repeat match goal with |- context[match ?z with _=>_ end]=>destruct z;try discriminate end;
intros H;first [apply bool_decide_spec in H;congruence|
apply andb_true_iff in H as [A B];apply N.eqb_eq in A;apply bool_decide_spec in B;congruence].
Qed.
Lemma same_args_sound es xs:same_args es xs=true ->es=xs.
Proof. revert xs;induction es;intros [|x xs];cbn;try discriminate;auto.
intro H;apply andb_true_iff in H as [A B];rewrite(same_arg_sound _ _ A),(IHes _ B);reflexivity. Qed.
Definition after_binding tag k f (args:list(exp 64)):=match tag with
|Bytes=>if bool_decide(k=strlit "nk") && bool_decide(f=strlit "mpt_nibble_key") &&
same_args args nibble_args then Nibbles else Unknown
|_=>Unknown end.
Definition after_decl tag k:=match tag with Nibbles=>if bool_decide(k=strlit "nk") then Unknown else Nibbles|_=>Unknown end.
Definition insertion_signature (p:prog 64):=match p with Dec a _ _ (Dec b _ _ (Dec c _ _ (Seq(While _ _) _)))=>
bool_decide(a=strlit "result") && bool_decide(b=strlit "slot") && bool_decide(c=strlit "go")|_=>false end.
Definition allow_insert tag f args:=if bool_decide(f=strlit "_mpt_insert_node") then
match tag with Nibbles=>same_args args set_insert_args|_=>false end else true.
Fixpoint check_keys tag (p:prog 64):bool:=
(if insertion_signature p then match tag with InsertEntry=>true|_=>false end else true) &&
match p with
|Seq a b=>check_keys tag a && check_keys Unknown b
|If _ a b=>check_keys tag a && check_keys tag b
|While _ b=>check_keys Unknown b
|Dec k _ _ b=>check_keys(after_decl tag k)b
|DecCall k _ f args b=> match for_callee f with Unknown=>check_keys(after_binding tag k f args)b|_=>false end
|Call (Some(_,Some(_,(_,h)))) f args=>allow_insert tag f args && check_keys Unknown h
|Call _ f args=>allow_insert tag f args
|_=>true end.
Definition key_entry(d:funname*(list(varname*shape)*(prog 64*shape))):=check_keys(for_callee(fst d))(fst(snd(snd d))).
Example guest_keys_checked:forallb key_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example body_marked:insertion_signature(function_body guestFn__mpt_insert_node)=true.
Proof. reflexivity. Qed.
End Qz71f.

Module Qz720.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz1 Qz3e Qz63 Qze5.
Open Scope N_scope.
Local Opaque evaluate.
Definition nibble_length_result (length:word 64) (ret:panSem.v 64):=exists ptr w,
ret=panSem.RStruct[ptr;ValWord w] /\ (w=n2w 64 \/ w=(n2w 2*length)%w).
Definition nibble_returns {F} (p:prog 64):=forall (s t:state 64 F) len ret,
has_word s(strlit "klen")len ->evaluate(p,s)=(Some(panSem.Return ret),t) ->nibble_length_result len ret.
Lemma nibble_seq {F} a b:framed(strlit "klen")a=true ->@nibble_returns F a ->@nibble_returns F b ->@nibble_returns F (Seq a b).
Proof.
intros Frame A B s t len ret Len E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s)) as [[r|]u] eqn:R;[injection E as -> ->;eapply A;eassumption|].
eapply B;[unfold has_word;rewrite(framed_sound _ _ Frame s u None R I);exact Len|exact E].
Qed.
Lemma nibble_if {F} g a b:@nibble_returns F a ->@nibble_returns F b ->@nibble_returns F (If g a b).
Proof.
intros A B s t len ret Len E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s g) as [[[w]| | ]|];try discriminate;destruct(negb _) in E;[eapply A|eapply B];eassumption.
Qed.
Lemma nibble_alloc {F} name sh f es p:strlit "klen"<>name ->@nibble_returns F p ->@nibble_returns F (DecCall name sh f es p).
Proof.
intros D P s t len ret Len E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & rv & u & last & _ & _ & _ & Tail & _).
eapply P;[|exact Tail];unfold has_word;cbn [set_var locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact Len.
Qed.
Lemma nibble_no_return {F} p:frame_statement p=true ->@nibble_returns F p.
Proof. intros C s t len ret _ E;exact(False_rect _ (frame_statement_exit p C s t ret E)). Qed.
Theorem mpt_nibble_key_length {F}:@nibble_returns F (function_body guestFn_mpt_nibble_key).
Proof.
cbn [function_body guestFn_mpt_nibble_key body].
repeat first [apply nibble_seq;[reflexivity| |]|apply nibble_if|apply nibble_alloc;[discriminate|]|solve[apply nibble_no_return;reflexivity]].
all:intros s t len ret Len E;rewrite evaluate_eqn in E;cbn [evaluate_body eval extra.OPT_MMAP] in E;
try discriminate E;try rewrite Len in E;destruct(FLOOKUP _ _) as [ptr|] eqn:P in E;try discriminate;
cbn [option.OPTION_BIND ValWord andb list.EVERY forallb List.map pan_op option_map] in E.
all:destruct(_<=?_) in E;try discriminate E;injection E as <- _.
all: eexists;eexists;split;[reflexivity|].
- left;reflexivity.
- right;reflexivity.
Qed.
Corollary short_key_nibbles {F} (s t:state 64 F) len ret:
has_word s(strlit "klen")len ->w2n len<=32 ->
evaluate(function_body guestFn_mpt_nibble_key,s)=(Some(panSem.Return ret),t) ->
exists ptr w,ret=panSem.RStruct[ptr;ValWord w] /\ w2n w<=64.
Proof.
intros L Size E;destruct(mpt_nibble_key_length s t len ret L E) as (ptr & w & R & [->| ->]);
eexists;eexists;split;[exact R| |exact R|];[reflexivity|].
replace (n2w 2*len)%w with (n2w(2*w2n len):word 64) by(rewrite <-word_mul_n2w,n2w_w2n;reflexivity).
rewrite w2n_n2w,N.mod_small;[lia|change(2*w2n len<18446744073709551616);lia].
Qed.
End Qz720.

Module Qz721.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz71e.
Definition known_short {F} (s:state 64 F) known:=known=true ->exists w,has_word s(strlit "klen")w /\w2n w<=32.
Definition setter_site_fact {F} p (s:state 64 F):=exists known,short_setters known p=true /\known_short s known.
Lemma unknown_short {F} (s:state 64 F):known_short s false.
Proof. discriminate. Qed.
Definition encoder_fact {F} :=forall (s t:state 64 F) args b ls sh v,
code s=guest_table ->entry_call s(strlit "rlp_encode_word")args b ls sh ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
exists w,v=ValWord w /\w2n w<=32.
Local Opaque guest_table evaluate.
Lemma checked_called_setters {F} (s:state 64 F) f es b ls sh:
code s=guest_table ->entry_call s f es b ls sh ->short_setters false b=true.
Proof.
intros C (vs & _ & Look & _);unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP guest_table f) as [[ps [p rt]]|] eqn:D;[|discriminate].
lazymatch type of Look with (if ?ok then _ else _)=_=>destruct ok end;[|discriminate].
injection Look as <- _ _;exact(checked_setter_body _ _ _ _ D).
Qed.
Lemma setter_site_child {F} p (s:state 64 F) q u:@encoder_fact F ->
code s=guest_table ->child_run p s q u ->setter_site_fact p s ->setter_site_fact q u.
Proof.
intros Enc C Step (known & Syntax & Bound);destruct Step;cbn [short_setters] in Syntax.
- exists false;auto using unknown_short.
- exists known;apply andb_true_iff in Syntax;tauto.
- exists false;apply andb_true_iff in Syntax;split;[tauto|apply unknown_short].
- exists known;destruct(negb _);apply andb_true_iff in Syntax;tauto.
- exists false;split;[eapply checked_called_setters;eassumption|apply unknown_short].
- exists false;split;[eapply checked_called_setters;eassumption|apply unknown_short].
- exists false;auto using unknown_short.
- exists false;split;[exact Syntax|apply unknown_short].
- exists false;apply andb_true_iff in Syntax;split;[tauto|apply unknown_short].
- exists(binds_short key f);apply andb_true_iff in Syntax;split;[tauto|].
unfold known_short,binds_short;intro Mark;apply andb_true_iff in Mark as [K Fn];apply bool_decide_spec in K,Fn;subst key f.
destruct(Enc s u args body ls rt val C H H0) as (w & -> & Small).
exists w;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Small].
Qed.
Theorem setter_site_reached {F} root (start:state 64 F) p s:
@encoder_fact F ->code start=guest_table ->short_setters false root=true ->
reached root start p s ->setter_site_fact p s.
Proof.
intros Enc C Entry R;induction R;[exists false;auto using unknown_short|].
exact(setter_site_child _ _ _ _ Enc (path_code _ _ C _ _ R) H IHR).
Qed.
End Qz721.

Module Qz722.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz71e.
Import Qz721 Qz313.
Local Opaque guest_table.
Lemma setter_arg_length {F} known (s:state 64 F) args vs:
known_short s known ->setter_args_ok known(strlit "mpt_set")args=true ->
OPT_MMAP(eval s)args=Some vs ->
exists a b w d e,vs=[a;b;ValWord w;d;e] /\w2n w<=32.
Proof.
intros Known OK Args;destruct args as [|a [|b [|l [|d [|e tail]]]]];try discriminate OK;try solve[destruct l;try destruct v;discriminate OK].
destruct tail;[|destruct l;try destruct v;discriminate OK].
assert(Len:exists w,eval s l=Some(ValWord w) /\ w2n w<=32).
{ destruct l;cbn [setter_args_ok] in OK;try discriminate OK.
- eexists;split;[reflexivity|apply N.leb_le;exact OK ].
- destruct v;[|discriminate OK];change(known && bool_decide(m=strlit "klen")=true) in OK.
apply andb_true_iff in OK as [K Eq];apply bool_decide_spec in Eq;subst m;exact(Known K). }
destruct Len as (w & V & Small);cbn [OPT_MMAP] in Args;rewrite V in Args.
destruct(eval s a), (eval s b), (eval s d), (eval s e);try discriminate Args.
injection Args as <-;repeat eexists;exact Small.
Qed.
Theorem setter_parameters {F} known (s:state 64 F) args pc ls sh:
known_short s known ->setter_args_ok known(strlit "mpt_set")args=true ->code s=guest_table ->
entry_call s(strlit "mpt_set")args pc ls sh ->
exists w,has_word(set_locals ls(dec_clock s))(strlit "klen")w /\w2n w<=32.
Proof.
intros K Ok C (vs & Args & Look & _);destruct(setter_arg_length known s args vs K Ok Args) as (a & b & w & d & e & -> & Small).
unfold lookup_code in Look;rewrite C,declmpt_set in Look.
lazymatch type of Look with (if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as Pc Ls Sh;subst pc ls sh;exists w;split;[|exact Small].
unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qz722.

Module Qz723.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qz3ac Qz3ab Qz3a9 Qz384 Qz63 Qz2a0 Qz3e Qz1 Qz3 Qz5 Qz8c Qz3c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition short_encoding (ret:panSem.v 64):=exists size,ret=ValWord(n2w size) /\ 1<=size<=9.
Lemma short_guard_result {F} g a b tail (s t:state 64 F) ret:
evaluate(Seq(If g (Seq(StoreByte a b)(panLang.Return(Const(n2w 1)))) Skip)tail,s)=(Some(panSem.Return ret),t) ->
short_encoding ret \/ evaluate(tail,s)=(Some(panSem.Return ret),t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body] in E;destruct(eval s g) as [[[w]| |]|];try discriminate E.
destruct(negb _);[|rewrite(evaluate_eqn Skip) in E;auto].
destruct(evaluate(Seq _ _,s)) as [[r|]u] eqn:R.
- injection E as -> ->;destruct(after_byte_store _ _ _ _ _ _ R) as (z & _ & End).
left;exists 1;split;[exact(proj1(encoding_return z _ (Const(n2w 1)) _ _ eq_refl End))|lia].
- rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite fix_clock_evaluate in R.
destruct(evaluate(StoreByte a b,s)) as [[r|]z];[discriminate|rewrite evaluate_eqn in R;discriminate].
Qed.
Theorem encoded_index_size {F} (s t:state 64 F) ret:code s=guest_table ->
evaluate(word_encoder,s)=(Some(panSem.Return ret),t) ->short_encoding ret.
Proof.
intros C E;destruct(short_guard_result _ _ _ _ _ _ _ E) as [Done|Tail];[exact Done|].
destruct(short_guard_result _ _ _ _ _ _ _ Tail) as [Done|Long];[exact Done|].
destruct(returned_bind_state _ _ _ _ _ _ _ _ Long) as (vs & pc & ls & sh & rv & mid & last & Args & Look & Run & Rest & _).
cbn [OPT_MMAP eval] in Args;destruct(FLOOKUP(locals s)(strlit "w")) as [v|];[injection Args as <-|discriminate].
assert(D:FLOOKUP guest_table(strlit "rlp_be_len")=Some([(strlit "v",One)],(function_body guestFn_rlp_be_len,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;lazymatch type of Look with (if ?ok then _ else _)=_=>destruct ok eqn:Accept in Look end;[|discriminate Look].
injection Look as Pc Ls Sh;subst pc ls sh.
apply Bool.andb_true_iff in Accept as [_ Types];apply bool_decide_spec in Types;inversion Types as [|? ? ? ? Shape Other];subst.
destruct v as [[w]| |];try discriminate Shape.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(V:has_word entry(strlit "v")w) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(rlp_be_length_result entry mid w rv V Run) as (n & -> & Bound).
destruct(after_byte_store _ _ _ _ _ _ Rest) as (u & Byte & More).
destruct(returning_sequence (put_be_field (strlit "w")) word_result u last ret eq_refl More) as (z & Call & End).
assert(Nz:has_word z(strlit "ll")(n2w n)).
{ unfold has_word;rewrite(framed_sound (strlit "ll") (put_be_field(strlit "w")) eq_refl u z None Call I),(store_byte_locals _ _ _ _ Byte).
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Rv:eval z (Op asm.Add [Const(n2w 1);Var Local(strlit "ll")])=Some(ValWord(n2w(1+n)))).
{ cbn [eval OPT_MMAP];rewrite Nz;change(Some(ValWord((n2w 1:word 64)+(n2w n+n2w 0))%w)=Some(ValWord(n2w(1+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
exists(1+n);split;[exact(proj1(encoding_return _ _ _ _ _ Rv End))|lia].
Qed.
End Qz723.

Module Qz724.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz71e.
Import lemmas.
Import Qz1d Qz71e Qz721 Qz722 Qz723 Qz3ab.
Local Opaque guest_table evaluate.
Theorem index_encoder_fact {F}:@encoder_fact F.
Proof.
intros s t args b ls sh v C (vs & _ & Look & _) E.
assert(D:FLOOKUP guest_table(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(word_encoder,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look.
lazymatch type of Look with (if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as B _ _;subst b;destruct(encoded_index_size (set_locals ls(dec_clock s)) t v C E) as (n & -> & Small).
exists(n2w n);split;[reflexivity|];rewrite w2n_n2w,N.mod_small;[lia|change(n<18446744073709551616);lia].
Qed.
Theorem installed_setter_arguments {F} (start s:state 64 F) kind args b ls sh:
code start=guest_table ->reached Qz1d.entry_call start (Call kind(strlit "mpt_set")args)s ->
Qz7e.entry_call s(strlit "mpt_set")args b ls sh ->
exists n,has_word(set_locals ls(dec_clock s))(strlit "klen")n /\w2n n<=32.
Proof.
intros C Site Args;destruct(setter_site_reached Qz1d.entry_call start _ s index_encoder_fact C eq_refl Site) as (known & Q & K).
eapply (setter_parameters known s args b ls sh K);[|exact(path_code _ _ C _ _ Site)|exact Args].
destruct kind as [[dst [[tag [key h]]|]]|];cbn [short_setters] in Q;try exact Q;apply andb_true_iff in Q;tauto.
Qed.
End Qz724.

Module Qz725.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz71e.
Import Qz71f Qz315 Qz720.
Definition key_holds {F} tag (s:state 64 F):Prop:=match tag with
|Unknown=>True|Bytes=>exists w,has_word s(strlit "klen")w /\w2n w<=32
|Nibbles=>exists ptr n,FLOOKUP(locals s)(strlit "nk")=Some(panSem.RStruct[ptr;ValWord n]) /\w2n n<=64
|InsertEntry=>exists n,has_word s(strlit "klen")n /\has_word s(strlit "level")(n2w 0) /\w2n n<=64 end.
Local Opaque guest_table evaluate.
Lemma checked_nibble_binding {F} (s u:state 64 F) tag key f args b ls sh v:
code s=guest_table ->key_holds tag s ->entry_call s f args b ls sh ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->
key_holds (after_binding tag key f args)(set_var key v(set_locals(locals s)u)).
Proof.
intros C K (vs & Args & Look & _) E;destruct tag;cbn [after_binding];try exact I.
destruct(_ && _)%bool eqn:Check;[|exact I].
apply andb_true_iff in Check as [Mark As];apply andb_true_iff in Mark as [Key Fn].
apply bool_decide_spec in Key,Fn;apply same_args_sound in As;subst key f args.
destruct K as (len & L & Small);cbn [nibble_args List.map OPT_MMAP eval] in Args;rewrite L in Args.
destruct(FLOOKUP(locals s)(strlit "m")) as [m|],(FLOOKUP(locals s)(strlit "key")) as [k|];try discriminate Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],
(function_body guestFn_mpt_nibble_key,Comb[One;One]))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;lazymatch type of Look with (if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as B Ls Sh;subst b ls sh.
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(B:has_word entry(strlit "klen")len) by(unfold entry,has_word;cbn [locals set_locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(short_key_nibbles entry u len v B Small E) as (ptr & n & -> & Bound).
exists ptr,n;split;[cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Bound].
Qed.
Lemma declared_key_holds {F} (s:state 64 F) tag key val:key_holds tag s ->
key_holds(after_decl tag key)(set_var key val s).
Proof.
destruct tag;cbn [after_decl];try exact(fun _=>I).
intros (ptr & n & P & B);destruct(bool_decide _) eqn:K;[exact I|].
exists ptr,n;split;[|exact B];cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _) as [Eq|Ne];[subst key;assert(T:bool_decide(strlit "nk"=strlit "nk")=true) by(apply bool_decide_spec;reflexivity);congruence|exact P].
Qed.
End Qz725.

Module Qz726.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz71e.
Import Qz71f Qz315 Qz720.
Import Qz1d Qz724 Qz725 Qz312 Qz314 Qzd2 Qz17.
Local Opaque evaluate.
Lemma key_function_checked f ps b sh:FLOOKUP guest_table f=Some(ps,(b,sh)) ->check_keys(for_callee f)b=true.
Proof.
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst)) f=Some(ps,(b,sh)) ->check_keys(for_callee f)b=true).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _) as [v|] eqn:L;[|discriminate].
intros [= ->];apply ALOOKUP_In in L;apply List.in_rev in L;pose proof guest_keys_checked as A.
rewrite forallb_forall in A;exact(A _ L).
Qed.
Local Opaque guest_table.
Lemma key_callee_checked {F} (s:state 64 F) f args b ls sh:
code s=guest_table ->Qz7e.entry_call s f args b ls sh ->check_keys(for_callee f)b=true.
Proof.
intros C (vs & _ & Look & _);unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP guest_table f) as [[ps [p rt]]|] eqn:D;[|discriminate Look].
lazymatch type of Look with (if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as <- _ _;exact(key_function_checked _ _ _ _ D).
Qed.
Lemma key_callee_state {F} (start s:state 64 F) tag kind f args b ls sh:
code start=guest_table ->reached Qz1d.entry_call start(Call kind f args)s ->
key_holds tag s ->allow_insert tag f args=true ->Qz7e.entry_call s f args b ls sh ->
key_holds(for_callee f)(set_locals ls(dec_clock s)).
Proof.
intros C Site K Ok Args;unfold for_callee;destruct(bool_decide(f=strlit "mpt_set")) eqn:S.
- apply bool_decide_spec in S;subst f;exact(installed_setter_arguments start s kind args b ls sh C Site Args).
- destruct(bool_decide(f=strlit "_mpt_insert_node")) eqn:I;[|exact Logic.I].
apply bool_decide_spec in I;subst f;unfold allow_insert in Ok.
change(match tag with Nibbles=>same_args args set_insert_args|_=>false end=true) in Ok.
destruct tag;try discriminate Ok;apply same_args_sound in Ok;subst args.
destruct K as (ptr & n & P & Size);destruct(set_insert_arguments s ptr n b ls sh P Args (path_code _ _ C _ _ Site)) as (_ & Len & Zero).
exists n;auto.
Qed.
Definition reached_key_fact {F} p (s:state 64 F):=exists tag,check_keys tag p=true /\key_holds tag s.
Theorem installed_keys {F} (start:state 64 F) p s:code start=guest_table ->
reached Qz1d.entry_call start p s ->reached_key_fact p s.
Proof.
intros C R;induction R.
- exists Unknown;split;reflexivity.
- destruct IHR as (tag & Syn & K).
pose proof(path_code _ _ C _ _ R) as Code.
destruct H;cbn [check_keys] in Syn;apply andb_true_iff in Syn as [_ Syn].
+ exists(after_decl tag x);split;[exact Syn|apply declared_key_holds;exact K].
+ exists tag;apply andb_true_iff in Syn;tauto.
+ exists Unknown;apply andb_true_iff in Syn;split;[tauto|exact I].
+ exists tag;destruct(negb _);apply andb_true_iff in Syn;tauto.
+ exists(for_callee f);split;[eapply key_callee_checked;eassumption|].
eapply(key_callee_state start s tag kind f args body ls rt C R K);[|exact H].
destruct kind as [[dst [[exc [key h]]|]]|];try exact Syn;apply andb_true_iff in Syn;tauto.
+ pose proof(key_callee_checked s f args body ls rt Code H) as Ch.
exists(for_callee f);split;[exact Ch|destruct(for_callee f);try discriminate Syn;exact I].
+ exists Unknown;exact(conj Syn I).
+ exists Unknown;exact(conj Syn I).
+ exists Unknown;apply andb_true_iff in Syn;split;[tauto|exact I].
+ exists(after_binding tag key f args);destruct(for_callee f);try discriminate Syn;split;[exact Syn|].
exact(checked_nibble_binding s u tag key f args body ls rt val Code K H H0).
Qed.
Theorem reached_short_insertion {F} (start s:state 64 F):code start=guest_table ->
reached Qz1d.entry_call start (function_body guestFn__mpt_insert_node)s ->
key_holds InsertEntry s.
Proof.
intros C Site;destruct(installed_keys start _ s C Site) as (tag & Syn & K).
assert(Sound:forall p,check_keys tag p=true ->insertion_signature p=true ->match tag with InsertEntry=>true|_=>false end=true).
{ intros p Q Sig;destruct p;cbn [check_keys] in Q;apply andb_true_iff in Q as [Mark _];rewrite Sig in Mark;exact Mark. }
pose proof(Sound _ Syn body_marked) as Mark;destruct tag;try discriminate Mark;exact K.
Qed.
End Qz726.

Module Qz727.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz304 Qz7a Qz303 Qz30d Qz312 Qz2 Qz1 Qzd2 Qz5d Qzbd Qz17 Qz7e Qzc.
Open Scope N_scope.
Import Qz105 Qz4c Qz4d Qz1b Qz308 Qz307 Qz8c Qz3e Qz61.
Local Opaque evaluate.
Definition write_parent_link:=If (Cmp asm.Equal (Var Local(strlit "slot"))(Const(n2w 0)))
(Assign Local(strlit "result")(Var Local(strlit "r")))
(Store(Var Local(strlit "slot"))(Var Local(strlit "r"))):prog 64.
Definition rotate_cursor:=Seq(Assign Local(strlit "node")(Var Local(strlit "next_node")))
(Seq(Assign Local(strlit "slot")(Var Local(strlit "next_slot")))final_level_copy).
Example insertion_tail_shape:insert_tail=Seq write_parent_link rotate_cursor.
Proof. reflexivity. Qed.
Lemma parent_link_write {F} (s t:state 64 F) slot r:
has_word s(strlit "slot")slot ->has_word s(strlit "r")r ->
evaluate(write_parent_link,s)=(None,t) ->
forall a,memory t a=if bool_decide(slot<>n2w 0 /\a=slot) then panSem.Word r else memory s a.
Proof.
intros S R E;unfold write_parent_link in E;pose proof(branch_guard s _ slot (n2w 0) S) as G.
destruct(bool_decide(slot=n2w 0)) eqn:Test.
- apply bool_decide_spec in Test;subst slot;rewrite(take_true _ _ _ _ G) in E.
rewrite(assign_from_word _ _ _ _ _ R E);intro a;destruct(bool_decide _) eqn:A;[apply bool_decide_spec in A;tauto|reflexivity].
- assert(N:slot<>n2w 0) by(intro U;subst;discriminate Test).
rewrite(take_false _ _ _ _ G) in E.
destruct(stored_word s t (Var Local(strlit "slot"))(Var Local(strlit "r")) slot r S R E) as (_ & Hit & Rest);intro a;destruct(bool_decide(slot<>n2w 0 /\ a=slot)) eqn:A.
+ apply bool_decide_spec in A;destruct A as [_ ->];exact Hit.
+ apply Rest;intro Eq;assert(T:bool_decide(slot<>n2w 0 /\ a=slot)=true) by(apply bool_decide_spec;auto);congruence.
Qed.
Lemma rotate_memory {F} (s t:state 64 F):evaluate(rotate_cursor,s)=(None,t) ->memory t=memory s.
Proof.
intro E;destruct(sequence_normal _ _ _ _ E) as (u & A & Tail);destruct(sequence_normal _ _ _ _ Tail) as (v & B & C).
unfold final_level_copy in C;repeat match goal with
|H:evaluate(Assign Local _ _,_)=(None,_)|-_=>rewrite evaluate_eqn in H;cbn [evaluate_body] in H;
destruct(eval _ _) in H;[|discriminate H];destruct(is_valid_value _ _ _ _) in H;[injection H as <-|discriminate H]
end;reflexivity.
Qed.
Theorem insertion_tail_heap {F} (s t:state 64 F) slot r:
has_word s(strlit "slot")slot ->has_word s(strlit "r")r ->
evaluate(insert_tail,s)=(None,t) ->
forall a,memory t a=if bool_decide(slot<>n2w 0 /\ a=slot) then panSem.Word r else memory s a.
Proof.
intros S R E;rewrite insertion_tail_shape in E;destruct(sequence_normal _ _ _ _ E) as (u & A & B).
rewrite(rotate_memory _ _ B);exact(parent_link_write s u slot r S R A).
Qed.
End Qz727.

Module Qz728.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz304 Qz7a Qz303 Qz30d Qz312 Qz2 Qz1 Qzd2 Qz5d Qzbd Qz17 Qz7e Qzc.
Open Scope N_scope.
Import Qz105 Qz4c Qz4d Qz1b Qz308 Qz307 Qz8c Qz3e Qz61.
Import asm.
Import Qz30b Qz727.
Local Opaque evaluate.
Definition child_setup addr delta:prog 64:=
Seq(Assign Local(strlit "r")(Var Local(strlit "node")))
(Seq(Assign Local(strlit "next_node")(panLang.Load One addr))
(Seq(Assign Local(strlit "next_slot")addr)(advance_by delta))).
Definition child_address branch:exp 64:=if branch:bool then
Op Add[Var Local(strlit "node");panLang.Const(n2w 32);Panop Mul[Var Local(strlit "idx");panLang.Const(n2w 8)]]
else Op Add[Var Local(strlit "node");panLang.Const(n2w 48)].
Example checked_child_setups:
extension_matched=child_setup(child_address false)(Var Local(strlit "pl")) /\
branch_descends=child_setup(child_address true)(panLang.Const(n2w 1)).
Proof. split;reflexivity. Qed.
Lemma read_child_pointer {F} (s:state 64 F) addr v:
eval s(panLang.Load One addr)=Some v ->
exists p w,eval s addr=Some(ValWord p) /\memory s p=panSem.Word w /\v=ValWord w.
Proof.
cbn [eval];destruct(eval s addr) as [[[p]| |]|] eqn:A;
destruct(is_wf_shape _ _) eqn:Sh;try discriminate.
cbn [ValWord mem_load mem_load_f];destruct(classical_dec _);[|discriminate].
destruct(memory s p) as [w] eqn:M;intros [= <-];exists p,w;auto.
Qed.
Lemma assigned_value {F} (s t:state 64 F) key e:
evaluate(Assign Local key e,s)=(None,t) ->exists v,eval s e=Some v /\t=set_var key v s.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval s e) as [v|];[|discriminate];destruct(is_valid_value _ _ _ _);[intros [= <-];eauto|discriminate].
Qed.
Lemma child_address_frame {F} (s:state 64 F) branch v:
eval(set_var(strlit "next_node")v s)(child_address branch)=eval s(child_address branch).
Proof. destruct branch;cbn [child_address eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. Qed.
Definition next_child_link {F} (s:state 64 F):=exists slot child,
has_word s(strlit "next_slot")slot /\has_word s(strlit "next_node")child /\memory s slot=panSem.Word child.
Theorem child_setup_link {F} branch delta (s t:state 64 F) node:
has_word s(strlit "node")node ->evaluate(child_setup(child_address branch)delta,s)=(None,t) ->
memory t=memory s /\has_word t(strlit "r")node /\next_child_link t.
Proof.
intros Node E;destruct(sequence_normal _ _ _ _ E) as (u & Save & Body).
destruct(sequence_normal _ _ _ _ Body) as (v & Fetch & Tail).
destruct(sequence_normal _ _ _ _ Tail) as (z & Slot & Advance).
destruct(sequence_normal _ _ _ _ Advance) as (y & Level & Go).
destruct(assigned_value _ _ _ _ Go) as (gv & _ & ->);destruct(assigned_value _ _ _ _ Level) as (lv & _ & ->).
destruct(assigned_value _ _ _ _ Slot) as (sv & Address & ->).
destruct(assigned_value _ _ _ _ Fetch) as (cv & Read & ->).
destruct(read_child_pointer _ _ _ Read) as (p & w & At & M & ->).
rewrite child_address_frame,At in Address;injection Address as <-.
rewrite(assign_from_word _ _ _ _ _ Node Save) in *.
split;[reflexivity|];split.
- unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exists p,w;unfold has_word;cbn [set_var set_locals locals memory];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End Qz728.

Module Qz729.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz304 Qz7a Qz303 Qz30d Qz312 Qz2 Qz1 Qzd2 Qz5d Qzbd Qz17 Qz7e Qzc.
Open Scope N_scope.
Import Qz105 Qz4c Qz4d Qz1b Qz308 Qz307 Qz8c Qz3e Qz61.
Import asm.
Import Qz30b Qz727.
Local Opaque evaluate.
Import Qz728.
Definition cursor_link {F} (s:state 64 F):=exists slot node,has_word s(strlit "slot")slot /\
has_word s(strlit "node")node /\(slot<>n2w 0 ->memory s slot=panSem.Word node).
Lemma rotate_child {F} (s t:state 64 F) slot child:
has_word s(strlit "next_slot")slot ->has_word s(strlit "next_node")child ->
evaluate(rotate_cursor,s)=(None,t) ->has_word t(strlit "slot")slot /\has_word t(strlit "node")child.
Proof.
intros S N E;destruct(sequence_normal _ _ _ _ E) as (u & A & Tail).
destruct(sequence_normal _ _ _ _ Tail) as (v & B & C).
destruct(assigned_value _ _ _ _ C) as (lv & _ & ->).
rewrite(assign_from_word _ _ _ _ _ N A) in *.
assert(Su:has_word (set_var(strlit "node")(ValWord child)s)(strlit "next_slot")slot) by
(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact S).
rewrite(assign_from_word _ _ _ _ _ Su B).
unfold has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
End Qz729.

Module Qz72a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz304 Qz7a Qz303 Qz30d Qz312 Qz2 Qz1 Qzd2 Qz5d Qzbd Qz17 Qz7e Qzc.
Open Scope N_scope.
Import Qz105 Qz4c Qz4d Qz1b Qz308 Qz307 Qz8c Qz3e Qz61.
Import asm.
Import Qz30b Qz727.
Local Opaque evaluate.
Import Qz728 Qz729 Qz96 Qz51 Qz305 Qz3c Qz95.
Definition descent_effect {F} (s t:state 64 F) node:=
inactive(strlit "go")t \/ (memory t=memory s /\has_word t(strlit "r")node /\next_child_link t).
Definition descent_arm {F} p:=forall (s t:state 64 F) node, code s=guest_table ->
has_word s(strlit "node")node ->inactive(strlit "go")s ->evaluate(p,s)=(None,t) ->descent_effect s t node.
Definition descent_temp k:=k<>strlit "node" /\k<>strlit "go" /\k<>strlit "r" /\k<>strlit "next_slot" /\k<>strlit "next_node".
Lemma descent_arm_off {F} p:framed(strlit "go")p=true ->@descent_arm F p.
Proof.
intros Q s t node _ _ Off E;left;unfold inactive,has_word in *;rewrite(framed_sound _ _ Q s t None E I);exact Off.
Qed.
Lemma descent_arm_if {F} g a b:@descent_arm F a ->@descent_arm F b ->@descent_arm F (If g a b).
Proof.
intros A B s t node C N Off E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s g) as [[[w]| |]|];try discriminate E;destruct(negb _) in E;[eapply A|eapply B];eassumption.
Qed.
Lemma descent_scope {F} k v (s z u:state 64 F) node:descent_temp k ->
memory z=memory s ->descent_effect(set_var k v(set_locals(locals s)z))u node ->descent_effect s(leave_local s u k)node.
Proof.
intros (_ & G & R & P & W) M [Off|(Heap & Saved & p & w & Ps & Ws & Cell)].
- left;eapply leave_word;[exact G|exact Off].
- right;split;[exact(eq_trans Heap M)|split;[exact(leave_word _ _ _ _ _ R Saved)|]].
exists p,w;split;[exact(leave_word _ _ _ _ _ P Ps)|split;[exact(leave_word _ _ _ _ _ W Ws)|exact Cell]].
Qed.
Lemma scoped_arm {F} k v p (s z u:state 64 F) node:
descent_temp k ->@descent_arm F p ->code z=guest_table ->memory z=memory s ->
has_word s(strlit "node")node ->inactive(strlit "go")s ->
evaluate(p,set_var k v(set_locals(locals s)z))=(None,u) ->descent_effect s (leave_local s u k) node.
Proof.
intros T P C M N Off E;apply(descent_scope k v s z u node T M);apply(P (set_var k v(set_locals(locals s)z)) u node C);[| |exact E];
destruct T as (D & G & _);unfold inactive,has_word in *;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma descent_arm_dec {F} k sh e p:descent_temp k ->@descent_arm F p ->@descent_arm F (Dec k sh e p).
Proof.
intros T B s t node C N Off E;destruct(normal_decl _ _ _ _ _ _ E) as (v & u & _ & Run & ->).
apply(scoped_arm k v p s s u node T B C eq_refl N Off);destruct s;exact Run.
Qed.
Lemma descent_arm_read {F} k sh f args p:descent_temp k ->erase_read_env f=true ->@descent_arm F p ->
@descent_arm F (DecCall k sh f args p).
Proof.
intros T Read B s t node C N Off E;destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & v & z & u & _ & L & Run & Body & ->).
rewrite C in L;pose proof(erase_reads_sound _ Read vs pc ls rt L (set_locals ls(dec_clock s)) z _ C Run) as M.
apply(scoped_arm k v p s z u node T B (eq_trans(evaluate_code_invariant _ _ _ _ Run) C) (f_equal fst M) N Off Body).
Qed.
Theorem active_child_arms {F}:@descent_arm F insert_extension /\@descent_arm F insert_branch.
Proof.
split.
all:repeat first [solve[apply descent_arm_off;reflexivity]|apply descent_arm_if|apply descent_arm_dec;[repeat split;discriminate|]|
apply descent_arm_read;[repeat split;discriminate|vm_compute;reflexivity|]|
solve[intros s t node C N Off E;right;exact(child_setup_link false (Var Local(strlit "pl")) s t node N E)]|
solve[intros s t node C N Off E;right;exact(child_setup_link true (panLang.Const(n2w 1)) s t node N E)]].
Qed.
End Qz72a.

Module Qz72b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz306 Qz304 Qz303 Qz191 Qz3e Qz3c Qz7e Qz105 Qz305 Qz2 Qz1 Qz95 Qz7a Qz5.
Open Scope N_scope.
Import Ast.
Import Qz3 Qz49 Qz8c Qz3e Qz195 Qz192 Qz194 Qzd7 Qz63 Qz13.
Import list.
Import Qz309 Qz7f Qz307.
Import Qz30a Qz308 Qz1b Qz61 Qz46.
Local Opaque evaluate guest_table.
Import Qz30b Qz4d Qzf.
Import Qz30c Qz64 Qz4c Qz9a.
Import Qz625.
Definition cache_cell (node a:word 64):Prop:=
a=(node+n2w 8)%w \/ a=(node+n2w 16)%w \/ a=(node+n2w 24)%w.
Lemma cache_store_value {F} (s t:state 64 F) node i:
has_word s(strlit "nd")node ->
evaluate(panLang.Store(increment(strlit "nd")(n2w i))(panLang.Const(n2w 0)),s)=(None,t) ->
forall a,memory t a=if bool_decide(a=(node+n2w i)%w) then panSem.Word(n2w 0) else memory s a.
Proof.
intros Nd E;destruct(stored_word s t _ (panLang.Const(n2w 0)) _ (n2w 0) (increment_eval _ _ _ _ Nd) eq_refl E) as (_ & Hit & Miss).
intro a;destruct(bool_decide(a=(node+n2w i)%w)) eqn:K;[apply bool_decide_spec in K;subst;exact Hit|].
apply Miss;intro Eq;subst a;assert(B:bool_decide((node+n2w i)%w=(node+n2w i)%w)=true) by(apply bool_decide_spec;reflexivity);congruence.
Qed.
Theorem invalidate_cache_value {F} (s t:state 64 F) node:
code s=guest_table ->has_word s(strlit "node")node ->evaluate(invalidate_site,s)=(None,t) ->
forall a,memory t a=if bool_decide(cache_cell node a) then panSem.Word(n2w 0) else memory s a.
Proof.
intros Code Node E;destruct(ordinary_call_exit _ _ _ _ _ E I) as (vs & pc & ls & rt & val & u & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Node in Args;injection Args as <-.
unfold lookup_code in L;rewrite Code,invalidate_lookup in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Nd:has_word entry(strlit "nd")node) by(unfold entry,has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(return_after_store _ _ _ _ _ _ Run) as (x & A & Tail).
destruct(return_after_store _ _ _ _ _ _ Tail) as (y & B & Rest).
destruct(return_after_store _ _ _ _ _ _ Rest) as (z & C & End).
destruct(invalidate_store entry x node 8 Nd A) as (Nx & M1).
destruct(invalidate_store x y node 16 Nx B) as (Ny & M2).
destruct(invalidate_store y z node 24 Ny C) as (_ & M3).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate].
intro a;change(memory z a=if bool_decide(cache_cell node a) then panSem.Word(n2w 0) else memory s a);rewrite(cache_store_value y z node 24 Ny C a),(cache_store_value x y node 16 Nx B a),(cache_store_value entry x node 8 Nd A a).
unfold cache_cell;repeat match goal with |-context[if bool_decide ?P then _ else _]=>destruct(bool_decide P) eqn:? end;
try reflexivity;repeat match goal with H:bool_decide _=true|-_=>apply bool_decide_spec in H end;
repeat match goal with H:bool_decide ?P=false|-_=>assert(~P) by(intro V;apply (proj2(bool_decide_spec _)) in V;congruence);clear H end;tauto.
Qed.
End Qz72b.

Module Qz72c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz304 Qz7a Qz303 Qz30d Qz312 Qz2 Qz1 Qzd2 Qz5d Qzbd Qz17 Qz7e Qzc.
Open Scope N_scope.
Import Qz105 Qz4c Qz4d Qz1b Qz308 Qz307 Qz8c Qz3e Qz61.
Import asm.
Import Qz30b Qz727.
Local Opaque evaluate.
Import Qz728 Qz729 Qz96 Qz51 Qz305 Qz3c Qz95.
Import Qz72a Qz72b Qz625 Qz9b.
Definition choice_cache_effect {F} (s t:state 64 F) node:=inactive(strlit "go")t \/
((forall a,memory t a=if bool_decide(cache_cell node a) then panSem.Word(n2w 0) else memory s a) /\
has_word t(strlit "r")node /\next_child_link t).
Theorem active_choice_cache {F} (s t:state 64 F) node:
code s=guest_table ->has_word s(strlit "node")node ->inactive(strlit "go")s ->
evaluate(insert_choice,s)=(None,t) ->choice_cache_effect s t node.
Proof.
intros Code N Off E;let p:=eval hnf in insert_choice in change(evaluate(p,s)=(None,t)) in E.
pose proof(branch_guard s _ node (n2w 0) N) as Guard;destruct(bool_decide(node=n2w 0)) eqn:Null.
- rewrite(take_true _ _ _ _ Guard) in E;left;unfold inactive,has_word in *;
lazymatch type of E with evaluate(?cmd,s)=_=>rewrite(framed_sound (strlit "go") cmd eq_refl s t None E I) end;exact Off.
- rewrite(take_false _ _ _ _ Guard) in E;destruct(normal_decl _ _ _ _ _ _ E) as (val & fin & _ & Run & ->).
set(entry:=set_var(strlit "k")val s) in *;destruct(sequence_normal _ _ _ _ Run) as (u & Check & Tail).
pose proof(mpt_fail_guard _ _ entry u Code Check) as ->;destruct(sequence_normal _ _ _ _ Tail) as (z & Inval & Choose).
assert(En:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(invalidate_footprint entry z node Code En Inval) as [Loc _].
assert(Nz:has_word z(strlit "node")node) by(unfold has_word;rewrite Loc;exact En).
assert(Offz:inactive(strlit "go")z) by(unfold inactive,has_word;rewrite Loc;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Off).
assert(Arm:descent_effect z fin node).
{ lazymatch type of Choose with evaluate(?cmd,z)=_=>assert(B:@descent_arm F cmd) end.
{ apply descent_arm_if;[apply descent_arm_off;reflexivity|apply descent_arm_if;[exact(proj1 active_child_arms)|exact(proj2 active_child_arms)]]. }
exact(B z fin node (eq_trans(evaluate_code_invariant _ _ _ _ Inval) Code) Nz Offz Choose). }
destruct Arm as [Stop|(Mem & R & p & w & P & W & Cell)].
+ left;eapply leave_word;[discriminate|exact Stop].
+ right;split.
* intro a;change(memory fin a=if bool_decide(cache_cell node a) then panSem.Word(n2w 0) else memory s a);rewrite Mem;exact(invalidate_cache_value entry z node Code En Inval a).
* split;[eapply leave_word;[discriminate|exact R]|exists p,w;split;[eapply leave_word;[discriminate|exact P]|split;[eapply leave_word;[discriminate|exact W]|exact Cell]]].
Qed.
End Qz72c.

Module Qz72d.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz304 Qz7a Qz303 Qz30d Qz312 Qz2 Qz1 Qzd2 Qz5d Qzbd Qz17 Qz7e Qzc.
Open Scope N_scope.
Import Qz105 Qz4c Qz4d Qz1b Qz308 Qz307 Qz8c Qz3e Qz61.
Import asm.
Import Qz30b Qz727.
Local Opaque evaluate.
Import Qz728.
Import Qz729 Qz72b Qz625.
Definition cursor_or_empty {F} (s:state 64 F):=cursor_link s \/ has_word s(strlit "node")(n2w 0).
Definition repaired_cache (slot node a:word 64):=cache_cell node a /\ ~(slot<>n2w 0 /\ a=slot).
Lemma cache_repair_tail {F} (s v t:state 64 F) node slot:
(slot<>n2w 0 ->memory s slot=panSem.Word node) ->
(forall a,memory v a=if bool_decide(cache_cell node a) then panSem.Word(n2w 0) else memory s a) ->
has_word v(strlit "slot")slot ->has_word v(strlit "r")node ->next_child_link v ->
evaluate(insert_tail,v)=(None,t) ->
cursor_or_empty t /\ forall a,memory t a=if bool_decide(repaired_cache slot node a) then panSem.Word(n2w 0) else memory s a.
Proof.
intros Link Cached S R (p & child & Ps & Cs & Read) Tail.
pose proof(insertion_tail_heap v t slot node S R Tail) as Write.
assert(Final:forall a,memory t a=if bool_decide(repaired_cache slot node a) then panSem.Word(n2w 0) else memory s a).
{ intro a;rewrite Write,Cached;unfold repaired_cache.
destruct(bool_decide(slot<>n2w 0 /\a=slot)) eqn:Hit;destruct(bool_decide(cache_cell node a)) eqn:Cache;
destruct(bool_decide(cache_cell node a /\ ~(slot<>n2w 0 /\ a=slot))) eqn:Both;try reflexivity;
repeat match goal with H:bool_decide _=true|-_=>apply bool_decide_spec in H end;
repeat match goal with H:bool_decide ?P=false|-_=>assert(~P) by(intro V;apply (proj2(bool_decide_spec _)) in V;congruence);clear H end;
try tauto;destruct Hit as [N ->];symmetry;apply Link,N. }
split;[|exact Final].
rewrite insertion_tail_shape in Tail;destruct(sequence_normal _ _ _ _ Tail) as (u & Parent & Rotate).
assert(U:has_word u(strlit "next_slot")p /\has_word u(strlit "next_node")child).
{ unfold has_word;rewrite(framed_sound (strlit "next_slot")write_parent_link eq_refl v u None Parent I),(framed_sound (strlit "next_node")write_parent_link eq_refl v u None Parent I);auto. }
destruct(rotate_child u t p child (proj1 U)(proj2 U) Rotate) as [P C].
destruct(decide(child=n2w 0)) as [->|Nonzero];[right;exact C|left].
exists p,child;split;[exact P|split;[exact C|intros Nz]].
rewrite(Cached p) in Read;destruct(bool_decide(cache_cell node p)) eqn:Cl;[injection Read as <-;contradiction|].
rewrite Final;destruct(bool_decide(repaired_cache slot node p)) eqn:H;[|exact Read].
apply bool_decide_spec in H as [H _];apply (proj2(bool_decide_spec _)) in H;congruence.
Qed.
End Qz72d.

Module Qz72e.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz304 Qz7a Qz303 Qz30d Qz312 Qz2 Qz1 Qzd2 Qz5d Qzbd Qz17 Qz7e Qzc.
Open Scope N_scope.
Import Qz105 Qz4c Qz4d Qz1b Qz308 Qz307 Qz8c Qz3e Qz61.
Import asm.
Import Qz30b Qz727.
Local Opaque evaluate.
Import Qz728 Qz729 Qz96 Qz51 Qz305 Qz3c Qz95.
Import Qz72a Qz72b Qz625 Qz9b.
Import Qz72c Qz72d.
Definition row_cache_effect {F} (s t:state 64 F):=inactive(strlit "go")t \/
(cursor_or_empty t /\exists node slot,has_word s(strlit "node")node /\has_word s(strlit "slot")slot /\
forall a,memory t a=if bool_decide(repaired_cache slot node a) then panSem.Word(n2w 0) else memory s a).
Definition cache_row {F} p:=forall (s t:state 64 F),code s=guest_table ->cursor_or_empty s ->
evaluate(p,s)=(None,t) ->row_cache_effect s t.
Definition cursor_temp k:=k<>strlit "node" /\k<>strlit "slot" /\k<>strlit "go".
Lemma decl_cursor {F} k val (s:state 64 F):cursor_temp k ->cursor_or_empty s ->cursor_or_empty(set_var k val s).
Proof.
intros(Dn & Ds & Dg) [(slot & node & S & N & Old)|Z];[left;exists slot,node|right];unfold has_word in *;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence.
Qed.
Lemma leave_cursor {F} k (s t:state 64 F):cursor_temp k ->cursor_or_empty t ->cursor_or_empty(leave_local s t k).
Proof.
intros(Dn & Ds & _) [(slot & node & S & N & Old)|Z];[left;exists slot,node;split;[eapply leave_word;eassumption|split;[eapply leave_word;eassumption|exact Old]]|right;eapply leave_word;eassumption].
Qed.
Lemma cache_row_decl {F} k sh e p:cursor_temp k ->@cache_row F p ->@cache_row F(Dec k sh e p).
Proof.
intros Temp B s t C Cur E;destruct(normal_decl _ _ _ _ _ _ E) as (v & z & _ & Body & ->).
destruct(B (set_var k v s) z C (decl_cursor k v s Temp Cur) Body) as [Off|(Link & node & slot & N & S & Data)].
- left;eapply leave_word;[exact(proj2(proj2 Temp))|exact Off].
- right;split;[exact(leave_cursor k s z Temp Link)|exists node,slot].
destruct Temp as (Dn & Ds & _);unfold has_word in *;cbn [set_var set_locals locals] in N,S;rewrite FLOOKUP_UPDATE in N,S;repeat destruct(decide _) in *;intuition congruence.
Qed.
Lemma null_choice_stops {F} (s t:state 64 F):has_word s(strlit "node")(n2w 0) ->inactive(strlit "go")s ->
evaluate(insert_choice,s)=(None,t) ->inactive(strlit "go")t.
Proof.
intros N Off E;let p:=eval hnf in insert_choice in change(evaluate(p,s)=(None,t)) in E.
rewrite(take_true _ _ _ s (branch_guard s _ _ (n2w 0) N)) in E.
unfold inactive,has_word in *;lazymatch type of E with evaluate(?p,s)=_=>rewrite(framed_sound (strlit "go") p eq_refl s t None E I) end;exact Off.
Qed.
Theorem insert_row_cache {F}:@cache_row F insert_row.
Proof.
repeat(apply cache_row_decl;[repeat split;discriminate|]).
intros s t C Cur E;destruct(sequence_normal _ _ _ _ E) as (u & Reset & Rest).
destruct(sequence_normal _ _ _ _ Rest) as (v & Choice & Tail).
destruct(assigned_value _ _ _ _ Reset) as (zero & [= <-] & ->).
set(entry:=set_var(strlit "go")(ValWord(n2w 0))s) in *.
assert(Off:inactive(strlit "go")entry) by(unfold inactive,has_word,entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Stop:inactive(strlit "go")v ->row_cache_effect s t).
{ intro V;left;unfold inactive,has_word;rewrite(framed_sound (strlit "go")insert_tail eq_refl v t None Tail I);exact V. }
destruct Cur as [(slot & node & S & N & Old)|Z].
- assert(Nu:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(active_choice_cache entry v node C Nu Off Choice) as [Done|(Mem & R & Child)];[apply Stop,Done|].
assert(Sv:has_word v(strlit "slot")slot).
{ unfold has_word;rewrite(framed_sound (strlit "slot")insert_choice eq_refl entry v None Choice I);unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact S. }
destruct(cache_repair_tail s v t node slot Old Mem Sv R Child Tail) as [Link Data].
right;split;[exact Link|exists node,slot;auto].
- apply Stop;apply(null_choice_stops entry v);[unfold has_word,entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Z|exact Off|exact Choice].
Qed.
End Qz72e.

Module Qz72f.
Import Base Classical.
Import words.
Import lemmas.
Import panSem.
Import Qz39b.
Open Scope N_scope.
Definition clears_only (m n:word_heap):=forall a,n a=m a \/ n a=Word(n2w 0).
Definition occupied (m:word_heap)(a:word 64):N:=if bool_decide(m a=Word(n2w 0)) then 0 else 1.
Lemma zero_word_decided:bool_decide(Word(n2w 0:word 64)=Word(n2w 0))=true.
Proof. apply bool_decide_spec;reflexivity. Qed.
Lemma occupied_le m n a:clears_only m n ->occupied n a<=occupied m a.
Proof.
intros H;unfold occupied;destruct(H a) as [->|Z];[reflexivity|rewrite Z,zero_word_decided;apply N.le_0_l].
Qed.
Lemma occupied_drop m n a:clears_only m n ->n a<>m a ->occupied n a<occupied m a.
Proof.
intros H Diff;destruct(H a) as [Eq|Z];[contradiction|].
unfold occupied;rewrite Z,zero_word_decided;destruct(bool_decide(m a=Word(n2w 0))) eqn:E.
- apply bool_decide_spec in E;congruence.
- reflexivity.
Qed.
Fixpoint occupied_prefix (size:nat)(m:word_heap):N:=match size with
|O=>0|S k=>occupied_prefix k m+occupied m(n2w(N.of_nat k)) end.
Lemma prefix_cap k m:occupied_prefix k m<=N.of_nat k.
Proof.
induction k;[reflexivity|];cbn [occupied_prefix];rewrite Nat2N.inj_succ;unfold occupied;destruct(bool_decide _);lia.
Qed.
Lemma prefix_mono k m n:clears_only m n ->occupied_prefix k n<=occupied_prefix k m.
Proof.
intros H;induction k;[reflexivity|];cbn [occupied_prefix];apply N.add_le_mono;[exact IHk|apply occupied_le,H].
Qed.
Lemma prefix_drop k m n:clears_only m n ->forall i,(i<k)%nat ->
n(n2w(N.of_nat i))<>m(n2w(N.of_nat i)) ->occupied_prefix k n<occupied_prefix k m.
Proof.
intros H;induction k as [|k IH];intros i Bound Diff;[lia|];cbn [occupied_prefix].
destruct(Nat.eq_dec i k) as [->|Ne].
- pose proof(prefix_mono k m n H);pose proof(occupied_drop m n _ H Diff);lia.
- specialize(IH i ltac:(lia) Diff);pose proof(occupied_le m n (n2w(N.of_nat k)) H);lia.
Qed.
Definition occupied_heap:=occupied_prefix(N.to_nat(dimword 64)).


Lemma nat_projection_lt a b:a<b ->(N.to_nat a<N.to_nat b)%nat.
Proof. lia. Qed.
End Qz72f.

Module Qz730.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz304 Qz7a Qz303 Qz30d Qz312 Qz2 Qz1 Qzd2 Qz5d Qzbd Qz17 Qz7e Qzc.
Open Scope N_scope.
Import Qz105 Qz4c Qz4d Qz1b Qz308 Qz307 Qz8c Qz3e Qz61.
Import asm.
Import Qz30b Qz727.
Local Opaque evaluate.
Import Qz728 Qz729 Qz96 Qz51 Qz305 Qz3c Qz95.
Import Qz72a Qz72b Qz625 Qz9b.
Import Qz72c Qz72d.
Import Qz72e Qz72f.


Local Opaque occupied_heap.
Definition changed_heap {F} (s t:state 64 F):=exists a,memory t a<>memory s a.
Theorem continuing_row_heap {F} (s t:state 64 F):
code s=guest_table ->cursor_or_empty s ->evaluate(insert_row,dec_clock s)=(None,t) ->
~inactive(strlit "go")t ->cursor_or_empty t /\clears_only(memory s)(memory t).
Proof.
intros Code Link E Active;destruct(insert_row_cache (dec_clock s) t Code Link E) as [Stop|(Next & node & slot & _ & _ & Foot)].
- contradiction.
- split;[exact Next|];intro a;rewrite Foot;destruct(bool_decide(repaired_cache slot node a));auto.
Qed.
Inductive continuing_insert_prefix {F} (s:state 64 F):state 64 F->N->Prop:=
| here_insert_prefix:continuing_insert_prefix s s 0
| extend_insert_prefix u t k:continuing_insert_prefix s u k ->
evaluate(insert_row,dec_clock u)=(None,t) ->~inactive(strlit "go")t ->
continuing_insert_prefix s t (k+if bool_decide(changed_heap u t) then 1 else 0).
End Qz730.

Module Qz731.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz304 Qz7a Qz303 Qz30d Qz312 Qz2 Qz1 Qzd2 Qz5d Qzbd Qz17 Qz7e Qzc.
Open Scope N_scope.
Import Qz105 Qz4c Qz4d Qz1b Qz308 Qz307 Qz8c Qz3e Qz61.
Import asm.
Import Qz30b Qz727.
Local Opaque evaluate.
Import Qz3c3.
Definition changing_slots:=map strlit ["node";"slot";"level";"result";"go"].
Definition words_in {F} names (s:state 64 F):=forall key,List.In key names ->exists w,has_word s key w.
Fixpoint encode_slots {F} names (s:state 64 F):N:=match names with
|[]=>0|key::tail=>ordered_index w2n s key+dimword 64*encode_slots tail s end.
Definition bank_size (names:list mlstring):=dimword 64^N.of_nat(List.length names).
Lemma slot_bank_bound {F} names (s:state 64 F):encode_slots names s<bank_size names.
Proof.
unfold bank_size;induction names as [|a xs IH];[reflexivity|];cbn [List.length encode_slots];rewrite Nat2N.inj_succ,N.pow_succ_r'.
assert(B:ordered_index w2n s a<dimword 64).
{ unfold ordered_index;destruct(FLOOKUP(locals s)a) as [[[w]| |]|];try reflexivity;apply w2n_lt. }
change(dimword 64) with 18446744073709551616 in *;lia.
Qed.
Lemma bank_injection {F} names (s t:state 64 F):
words_in names s ->words_in names t ->encode_slots names s=encode_slots names t ->
forall k,List.In k names ->FLOOKUP(locals s)k=FLOOKUP(locals t)k.
Proof.
induction names as [|a xs IH];intros S T E k M;[inversion M|].
destruct(S a (or_introl eq_refl)) as (v & V);destruct(T a (or_introl eq_refl)) as (w & W).
cbn [encode_slots] in E;rewrite(ordered_index_word _ _ _ _ V),(ordered_index_word _ _ _ _ W) in E.
assert(C:encode_slots xs s=encode_slots xs t /\w2n v=w2n w).
{ pose proof(w2n_lt v);pose proof(w2n_lt w);change(dimword 64) with 18446744073709551616 in *;lia. }
destruct C as [Tail Word];destruct M as [<-|Inside].
- unfold has_word in V,W;rewrite V,W;apply(f_equal (@n2w 64)) in Word;rewrite !n2w_w2n in Word;congruence.
- eapply IH;[intros y Y;exact(S y(or_intror Y))|intros y Y;exact(T y(or_intror Y))|exact Tail|exact Inside].
Qed.
Lemma row_keeps_scalar_slots {F} names (s t:state 64 F):
words_in names s ->evaluate(insert_row,s)=(None,t) ->words_in names t.
Proof.
intros B E k H;destruct(B k H) as (w & W).
pose proof(shape_checked_sound k insert_row eq_refl s t None E I) as Sh.
unfold slot_shape in Sh;unfold has_word in *;rewrite W in Sh.
destruct(FLOOKUP(locals t)k) as [[[v]| |]|];try discriminate Sh;exists v;reflexivity.
Qed.
End Qz731.

Module Qz732.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz304 Qz7a Qz303 Qz30d Qz312 Qz2 Qz1 Qzd2 Qz5d Qzbd Qz17 Qz7e Qzc.
Open Scope N_scope.
Import Qz105 Qz4c Qz4d Qz1b Qz308 Qz307 Qz8c Qz3e Qz61.
Import asm.
Import Qz30b Qz727.
Local Opaque evaluate.
Import Qz3c3.
Import Qz731 Qz63 Qz3c Qz305.
Definition writable (names:list mlstring) k:=existsb(fun x=>bool_decide(k=x))names.
Fixpoint writes_locals names (p:prog 64):bool:=match p with
|Dec k _ _ b|DecCall k _ _ _ b=>writes_locals(k::names)b
|Seq a b|If _ a b=>writes_locals names a && writes_locals names b
|Assign Local k _|panLang.Call(Some(Some(Local,k),None)) _ _=>writable names k
|panLang.Call(Some(None,None)) _ _|panLang.Store _ _|panLang.Skip|panLang.Return _=>true
|_=>false end.
Definition same_outside {F} names (s t:state 64 F):=forall k,~List.In k names ->
FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Lemma outside_bind {F} names key (s z u:state 64 F) v:
same_outside(key::names)(set_var key v(set_locals(locals s)z))u ->
same_outside names s(leave_local s u key).
Proof.
intros H k D;destruct(decide(k=key)) as [->|Dif].
- unfold leave_local;cbn [set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _);congruence.
- rewrite(leave_other_local s u key k ltac:(congruence)),H by (cbn;intuition congruence).
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma writable_distinct names k key:writable names key=true ->~List.In k names ->k<>key.
Proof.
intros H D ->;apply existsb_exists in H as (v & Inside & Eq);apply bool_decide_spec in Eq;congruence.
Qed.
Theorem writes_locals_sound {F} p:forall names,writes_locals names p=true ->forall (s t:state 64 F),
evaluate(p,s)=(None,t) ->same_outside names s t.
Proof.
induction p;intros names Q st fin E;cbn [writes_locals] in Q;try discriminate Q.
all:try solve[intros k D;lazymatch type of E with evaluate(?cmd,?initial)=(None,?last)=>exact(framed_sound k cmd eq_refl initial last None E I) end].
- destruct(normal_decl _ _ _ _ _ _ E) as(v & u & _ & Run & ->).
eapply(outside_bind names m st st u v);destruct st;exact(IHp _ Q _ _ Run).
- destruct v;try discriminate Q;intros k D;refine(framed_sound k (Assign Local m e) _ st fin None E I).
cbn [framed];apply Bool.negb_true_iff;destruct(bool_decide(k=m)) eqn:Eq;[|reflexivity].
apply bool_decide_spec in Eq;exfalso;exact(writable_distinct names k m Q D Eq).
- destruct(sequence_normal _ _ _ _ E) as(u & A & B);apply andb_true_iff in Q as [Qa Qb].
intros k D;rewrite(IHp2 _ Qb u fin B k D);apply(IHp1 _ Qa st u A k D).
- apply andb_true_iff in Q as [Qa Qb];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e) as [[[w]| |]|];try discriminate E;destruct(negb _) in E;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as [[[[kind key]|][handler|]]|];try destruct kind;try discriminate Q.
all:intros k D;lazymatch type of E with evaluate(?cmd,?a)=(None,?b)=>refine(framed_sound k cmd _ a b None E I) end;cbn [framed];try reflexivity.
apply Bool.negb_true_iff;destruct(bool_decide(k=key)) eqn:Eq;[|reflexivity].
apply bool_decide_spec in Eq;exfalso;exact(writable_distinct names k key Q D Eq).
- destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & b & ls & rt & val & z & u & _ & _ & _ & Run & ->).
exact(outside_bind names m st z u val (IHp _ Q _ _ Run)).
Qed.
Example row_writes_checked:writes_locals changing_slots insert_row=true.
Proof. reflexivity. Qed.
Lemma row_outside_slots {F} (s t:state 64 F):evaluate(insert_row,s)=(None,t) ->same_outside changing_slots s t.
Proof. apply(writes_locals_sound insert_row changing_slots row_writes_checked). Qed.
End Qz732.

Module Qz733.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz304 Qz7a Qz303 Qz30d Qz312 Qz2 Qz1 Qzd2 Qz5d Qzbd Qz17 Qz7e Qzc.
Open Scope N_scope.
Import Qz105 Qz4c Qz4d Qz1b Qz308 Qz307 Qz8c Qz3e Qz61.
Import asm.
Import Qz30b Qz727.
Local Opaque evaluate.
Import Qz728 Qz729 Qz305 Qz3c Qz95.
Import Qz72a Qz72b Qz625 Qz9b.
Import Qz72c Qz72d.
Import Qz7f Qz50 Qz51 Qz52 Qz96 Qz72.
Definition forget_heap {F} (s:state 64 F):=set_memory(fun _=>panSem.Word(n2w 0))s.
Definition insertion_ambient {F} (s:state 64 F):=forget_heap(Qz50.state_frame s).
Definition quiet_normal {F} p:=forall (s t:state 64 F),code s=guest_table ->evaluate(p,s)=(None,t) ->
insertion_ambient t=insertion_ambient s.
Local Opaque guest_table.
Definition min_only f:=bool_decide(f=strlit "min").
Lemma read_body_ambient {F} allow f ps p sh:
@observed_env F _ (@forget_heap F) allow ->FLOOKUP guest_table f=Some(ps,(p,sh)) ->
Qz51.read_only allow p=true ->@observed_call F _ (@forget_heap F) f.
Proof.
intros Env D Q vs b ls rt L;unfold lookup_code in L;rewrite D in L.
lazymatch type of L with (if ?ok then _ else _)=_=>destruct ok in L end;[|discriminate L].
injection L as <- _ _;exact(read_only_observation (@forget_heap F) allow Env p Q).
Qed.
Lemma min_ambient_env {F}:@observed_env F _ (@forget_heap F) min_only.
Proof.
intros f H;apply bool_decide_spec in H;subst f.
refine(read_body_ambient no_reads _ [(strlit "a",One);(strlit "b",One)] (function_body guestFn_min) One _ _ _).
- intros name X;discriminate X.
- vm_compute;reflexivity.
- reflexivity.
Qed.
Lemma prefix_ambient {F}:@observed_call F _ (@forget_heap F)(strlit "common_prefix_length").
Proof.
refine(read_body_ambient min_only _ [(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)] (function_body guestFn_common_prefix_length) One min_ambient_env _ _).
- vm_compute;reflexivity.
- reflexivity.
Qed.
Lemma readonly_quiet {F} p:Qz51.read_only no_reads p=true ->@quiet_normal F p.
Proof. intros Q s t Code E;exact(read_only_observation (@forget_heap F) no_reads (fun _ X=>False_rect _ (Bool.diff_false_true X)) _ Q s t None Code E). Qed.
Lemma quiet_store {F} a b:@quiet_normal F (panLang.Store a b).
Proof.
intros s t _ E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s a) as [[[p]| |]|],(eval s b) as [v|];try discriminate E.
destruct(mem_stores _ _ _ _) in E;[injection E as <-;reflexivity|discriminate E].
Qed.
Lemma quiet_seq {F} p q:@quiet_normal F p ->@quiet_normal F q ->@quiet_normal F(Seq p q).
Proof.
intros P Q s t C E;destruct(sequence_normal _ _ _ _ E) as (u & A & B).
exact(eq_trans(Q u t (eq_trans(evaluate_code_invariant _ _ _ _ A)C) B)(P s u C A)).
Qed.
Lemma quiet_if {F} g p q:@quiet_normal F p ->@quiet_normal F q ->@quiet_normal F(If g p q).
Proof.
intros P Q s t C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as [[[w]| |]|];try discriminate E.
destruct(negb _) in E;[exact(P s t C E)|exact(Q s t C E)].
Qed.
Lemma quiet_invalidate {F}:@quiet_normal F invalidate_site.
Proof.
intros s t Code E;destruct(ordinary_call_exit _ _ _ _ _ E I) as (vs & b & ls & rt & val & u & _ & Look & Run & _ & ->).
unfold lookup_code in Look;rewrite Code,invalidate_lookup in Look.
lazymatch type of Look with (if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as <- _ _;destruct(return_after_store _ _ _ _ _ _ Run) as (x & A & Tail).
destruct(return_after_store _ _ _ _ _ _ Tail) as (y & B & Rest).
destruct(return_after_store _ _ _ _ _ _ Rest) as (z & C & End).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate End].
change(insertion_ambient z=insertion_ambient s).
rewrite(quiet_store _ _ y z (eq_trans(evaluate_code_invariant _ _ _ _ B)(eq_trans(evaluate_code_invariant _ _ _ _ A)Code)) C).
rewrite(quiet_store _ _ x y (eq_trans(evaluate_code_invariant _ _ _ _ A)Code) B).
exact(quiet_store _ _ (set_locals ls(dec_clock s)) x Code A).
Qed.
End Qz733.

Module Qz734.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz304 Qz7a Qz303 Qz30d Qz312 Qz2 Qz1 Qzd2 Qz5d Qzbd Qz17 Qz7e Qzc.
Open Scope N_scope.
Import Qz105 Qz4c Qz4d Qz1b Qz308 Qz307 Qz8c Qz3e Qz61.
Import asm.
Import Qz30b Qz727.
Local Opaque evaluate.
Import Qz728 Qz729 Qz305 Qz3c Qz95.
Import Qz72a Qz72b Qz625 Qz9b.
Import Qz72c Qz72d.
Import Qz7f Qz50 Qz51 Qz52 Qz96 Qz72.
Import Qz733.
Local Opaque guest_table evaluate.
Definition live_ambient {F} p:=forall (s t:state 64 F),code s=guest_table ->inactive(strlit "go")s ->
evaluate(p,s)=(None,t) ->inactive(strlit "go")t \/insertion_ambient t=insertion_ambient s.
Lemma quiet_live {F} p:@quiet_normal F p ->@live_ambient F p.
Proof. intros Q s t C _ E;right;exact(Q s t C E). Qed.
Lemma frozen_live {F} p:framed(strlit "go")p=true ->@live_ambient F p.
Proof. intros Q s t C Off E;left;unfold inactive,has_word in *;rewrite(framed_sound _ _ Q s t None E I);exact Off. Qed.
Lemma if_live {F} g p q:@live_ambient F p ->@live_ambient F q ->@live_ambient F(If g p q).
Proof.
intros P Q s t C Off E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as [[[w]| |]|];try discriminate E.
destruct(negb _) in E;[exact(P s t C Off E)|exact(Q s t C Off E)].
Qed.
Lemma prefix_live {F} p q:framed(strlit "go")p=true ->@quiet_normal F p ->@live_ambient F q ->@live_ambient F(Seq p q).
Proof.
intros G P Q s t C Off E;destruct(sequence_normal _ _ _ _ E) as (u & A & B).
assert(U:inactive(strlit "go")u) by(unfold inactive,has_word;rewrite(framed_sound _ _ G s u None A I);exact Off).
destruct(Q u t (eq_trans(evaluate_code_invariant _ _ _ _ A) C) U B) as [Stop|Same];[auto|right;exact(eq_trans Same(P s u C A))].
Qed.
Lemma dec_live {F} k sh e p:k<>strlit "go" ->@live_ambient F p ->@live_ambient F(Dec k sh e p).
Proof.
intros D P s t C Off E;destruct(normal_decl _ _ _ _ _ _ E) as (v & u & _ & Run & ->).
assert(U:inactive(strlit "go")(set_var k v s)) by(unfold inactive,has_word in *;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
destruct(P (set_var k v s) u C U Run) as [Stop|Same];[left;eapply leave_word;eassumption|right;exact Same].
Qed.
Lemma prefix_call_live {F} k sh f args p:k<>strlit "go" ->@observed_call F _ (@forget_heap F) f ->
@live_ambient F p ->@live_ambient F(DecCall k sh f args p).
Proof.
intros D Read P s t C Off E;destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & v & z & u & _ & Look & Run & Body & ->).
rewrite C in Look;pose proof(Read vs pc ls rt Look (set_locals ls(dec_clock s)) z _ C Run) as Same.
set(entry:=set_var k v(set_locals(locals s)z)) in *.
assert(U:inactive(strlit "go")entry) by(unfold inactive,has_word,entry in *;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
destruct(P entry u (eq_trans(evaluate_code_invariant _ _ _ _ Run) C) U Body) as [Z|Pass].
- left;eapply leave_word;eassumption.
- right;exact(eq_trans Pass Same).
Qed.
Lemma quiet_fail_guard {F} g args:@quiet_normal F (If g (panLang.Call(Some(None,None))(strlit "mpt_fail")args) panLang.Skip).
Proof. intros s t C E;rewrite(mpt_fail_guard g args s t C E);reflexivity. Qed.
Theorem choice_live {F}:@live_ambient F insert_choice.
Proof.
repeat first [solve[apply frozen_live;reflexivity]|solve[apply quiet_live,readonly_quiet;reflexivity]|
apply if_live|apply dec_live;[discriminate|]|apply prefix_call_live;[discriminate|exact prefix_ambient|]|
apply prefix_live;[reflexivity|first[apply quiet_fail_guard|apply quiet_invalidate]|]].
Qed.
Lemma tail_quiet {F}:@quiet_normal F insert_tail.
Proof. rewrite insertion_tail_shape;apply quiet_seq;[apply quiet_if;[apply readonly_quiet;reflexivity|apply quiet_store]|apply readonly_quiet;reflexivity]. Qed.
Definition quiet_or_off {F} p:=forall (s t:state 64 F),code s=guest_table ->evaluate(p,s)=(None,t) ->
inactive(strlit "go")t \/insertion_ambient t=insertion_ambient s.
Lemma scope_quiet_or_off {F} k sh e p:k<>strlit "go" ->@quiet_or_off F p ->@quiet_or_off F(Dec k sh e p).
Proof.
intros D P s t C E;destruct(normal_decl _ _ _ _ _ _ E) as (v & u & _ & Body & ->).
destruct(P (set_var k v s) u C Body) as [Off|Same];[left;eapply leave_word;eassumption|right;exact Same].
Qed.
Theorem row_quiet_or_off {F}:@quiet_or_off F insert_row.
Proof.
repeat(apply scope_quiet_or_off;[discriminate|]);intros s t C E;destruct(sequence_normal _ _ _ _ E) as (u & Reset & Rest).
destruct(sequence_normal _ _ _ _ Rest) as (v & Choose & Tail).
destruct(assigned_value _ _ _ _ Reset) as (zero & [= <-] & ->).
set(entry:=set_var(strlit "go")(ValWord(n2w 0))s) in *.
assert(Off:inactive(strlit "go")entry) by(unfold inactive,has_word,entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(choice_live entry v C Off Choose) as [V|Same].
- left;unfold inactive,has_word;rewrite(framed_sound (strlit "go")insert_tail eq_refl v t None Tail I);exact V.
- right;exact(eq_trans(tail_quiet v t (eq_trans(evaluate_code_invariant _ _ _ _ Choose)C) Tail)Same).
Qed.
End Qz734.

Module Qz735.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import Qzf.
Open Scope N_scope.
Local Opaque evaluate.
Lemma terminating_repeat_changes_state {F} p (s u t:state 64 F) r:
clock u<clock s ->evaluate(p,s)=(r,t) ->evaluate(p,u)=(r,t) ->r<>Some TimeOut ->
set_clock(clock s)u<>s.
Proof.
intros Less First Next Done Same.
pose proof(evaluate_add_clock_eq p u r t (clock s-clock u)(conj Next Done)) as Extra.
replace(clock u+(clock s-clock u)) with (clock s) in Extra by lia.
rewrite Same,First in Extra;injection Extra as Eq.
pose proof(f_equal (@clock 64 F) Eq) as C;cbn [clock set_clock] in C;lia.
Qed.
Theorem terminating_while_changes_state {F} g b (s u t:state 64 F) body_result r:
enters_loop g s=true ->evaluate(b,dec_clock s)=(body_result,u) ->repeats_loop body_result=true ->
evaluate(While g b,s)=(r,t) ->r<>Some TimeOut ->set_clock(clock s)u<>s.
Proof.
intros Guard Body Again Run Done;unfold enters_loop in Guard.
destruct(eval s g) as [[[w]|fs|nm fs]|] eqn:G;try discriminate Guard.
apply Bool.andb_true_iff in Guard as [Take Tick];apply Bool.negb_true_iff in Tick.
pose proof(evaluate_clock _ _ _ _ Body) as Smaller;cbn [clock dec_clock set_clock] in Smaller.
apply(terminating_repeat_changes_state (While g b) s u t r);[apply N.eqb_neq in Tick;lia|exact Run| |exact Done].
rewrite(evaluate_eqn(While g b)) in Run;cbn [evaluate_body] in Run;rewrite G,Take,Tick,fix_clock_evaluate,Body in Run.
destruct body_result as [result|];[destruct result|];try discriminate Again;exact Run.
Qed.
End Qz735.

Module Qz736.
Import Base Classical.
Import panLang.
Import panSem.
Import Qz10 Qz735.
Import List.
Import ListNotations.
Open Scope N_scope.
Section Walk.
Context {F X:Type} (p:prog 64) (charge:prog 64->N) (valid:state 64 F->Prop)
(phase index:state 64 F->N) (environment:state 64 F->X) (size terminal edge:N).
Hypothesis index_bound:forall s,valid s ->index s<size.
Hypothesis restore:forall s u,valid s ->valid u ->index s=index u ->environment s=environment u ->
set_clock(clock s)u=s.
Hypothesis advance:forall s r t k,valid s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->
source_work charge p s=Some k ->
k<=terminal \/ exists u h,valid u /\clock u<clock s /\phase u<=phase s /\
(phase u=phase s ->environment u=environment s) /\
evaluate(p,u)=(r,t) /\source_work charge p u=Some h /\ k<=edge+h.
Definition visit_id (s:state 64 F):=phase s*size+index s.
Lemma equal_id s u:valid s ->valid u ->visit_id s=visit_id u ->phase s=phase u /\index s=index u.
Proof.
intros S U;unfold visit_id;pose proof(index_bound s S);pose proof(index_bound u U);intro E.
destruct(N.lt_trichotomy (phase s)(phase u)) as [L|[Eq|G]];[|subst;split;lia|].
all:exfalso;first [assert((phase s+1)*size<=phase u*size) by(apply N.mul_le_mono_r;lia)|
assert((phase u+1)*size<=phase s*size) by(apply N.mul_le_mono_r;lia)];nia.
Qed.
Theorem phased_fine_work s r t k:valid s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->
source_work charge p s=Some k ->k<=terminal+edge*((1+phase s)*size).
Proof.
intros S Run Done Work.
assert(Trace:forall f st j,clock st=f ->valid st ->evaluate(p,st)=(r,t) ->source_work charge p st=Some j ->
exists path:list N,NoDup path /\(forall id,In id path ->exists u,valid u /\id=visit_id u /\
clock u<=f /\phase u<=phase st /\(phase u=phase st ->environment u=environment st) /\evaluate(p,u)=(r,t)) /\
j<=terminal+edge*N.of_nat(length path)).
{ induction f as [f IH] using (well_founded_induction N.lt_wf_0).
intros st j <- V E W;destruct(advance st r t j V E Done W) as [Stop|(u & h & Vu & Lt & Le & Env & EU & WU & Paid)].
- exists [];split;[constructor|split;[intros x H;inversion H|cbn;lia]].
- destruct(IH (clock u) Lt u h eq_refl Vu EU WU) as (xs & ND & Seen & Cost).
exists(visit_id st::xs);split.
+ constructor;[|exact ND];intro In0;destruct(Seen _ In0) as (z & Vz & Id & Cl & Ph & Same & EZ).
destruct(equal_id st z V Vz Id) as [P K].
apply(terminating_repeat_changes_state p st z t r ltac:(lia) E EZ Done).
apply(restore st z V Vz K);rewrite(Same ltac:(lia)),(Env ltac:(lia));reflexivity.
+ split.
* intros x [<-|Member];[exists st;repeat split;auto;lia|].
destruct(Seen x Member) as (z & Vz & Id & Cl & Ph & Same & EZ).
exists z;split;[exact Vz|split;[exact Id|split;[lia|split;[lia|split;[|exact EZ]]]]].
intro Eq;rewrite(Same ltac:(lia)),(Env ltac:(lia));reflexivity.
* cbn [length];rewrite Nat2N.inj_succ;nia. }
destruct(Trace (clock s) s k eq_refl S Run Work) as (xs & ND & Seen & Cost).
set(cap:=(1+phase s)*size).
assert(Incl:incl xs (List.map N.of_nat (seq 0 (N.to_nat cap)))).
{ intros x I;destruct(Seen x I) as (u & V & -> & _ & Le & _).
apply in_map_iff;exists(N.to_nat(visit_id u));split;[apply N2Nat.id|apply in_seq].
assert(visit_id u<cap) by(unfold visit_id,cap;pose proof(index_bound u V);pose proof(N.mul_le_mono_r _ _ size Le);nia);lia. }
pose proof(NoDup_incl_length ND Incl) as Count;rewrite length_map,length_seq in Count;unfold cap in Count;nia.
Qed.
End Walk.
End Qz736.

Module Qz737.
Import Base.
Import panLang.
Import panSem.
Import Qz21 Qz1f Qz10.
Import List.
Import ListNotations.
Open Scope N_scope.

Import words.
Import panProps.
Import Qzf Qz7b Qz17 Qz11.
Import Qz736.
Theorem phased_while_fine {F X} charge g b (valid:state 64 F->Prop)
(phase index:state 64 F->N)(env:state 64 F->X) size price:
@fine_budget F charge b price ->(forall s,valid s ->mapped s) ->
(forall s,valid s ->index s<size) ->
(forall s u,valid s ->valid u ->index s=index u ->env s=env u ->set_clock(clock s)u=s) ->
(forall s r u,valid s ->0<clock s ->evaluate(b,dec_clock s)=(r,u) ->repeats_loop r=true ->
(valid u /\phase u<=phase s /\(phase u=phase s ->env u=env s)) \/ enters_loop g u=false) ->
forall s r t k,valid s ->evaluate(While g b,s)=(r,t) ->r<>Some TimeOut ->
source_work charge (While g b) s=Some k ->
k<=charge(While g b)+(charge(While g b)+price)*(1+(1+phase s)*size).
Proof.
intros cost Map Index Restore Step start r t k V Run NT Work;set(guard:=charge(While g b)).
assert(Bound:k<=guard+(guard+price)+(guard+price)*((1+phase start)*size)).
{ eapply(phased_fine_work (While g b) charge valid phase index env size (guard+(guard+price)) (guard+price) Index Restore);
[|exact V|exact Run|exact NT|exact Work].
intros s out st h small E good W.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold enters_loop in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[v]|xs|nm xs]|];try solve [left;injection W as <-;unfold guard;lia].
destruct (bool_decide (v=n2w 0));cbn [negb andb] in W,E;[left;injection W as <-;unfold guard;lia|].
destruct (clock s=?0) eqn:Z;[left;injection W as <-;unfold guard;lia|apply N.eqb_neq in Z].
cbn [andb negb] in W. destruct (evaluate(b,dec_clock s)) as [res u] eqn:B.
assert (nt:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct (source_work_total charge b (dec_clock s)) as [j J].
pose proof (cost (dec_clock s) _ _ _ (Map s small) B nt J) as cap.
rewrite <-source_work_unfold,J in W.
destruct (repeats_loop res) eqn:R.
2:{ left;injection W as <-;unfold guard;lia. }
assert (tail:evaluate(While g b,u)=(out,st)) by (destruct res as [res|];[destruct res|];try discriminate R;exact E).
destruct (source_work_total charge (While g b) u) as [a A];rewrite A in W;injection W as <-.
destruct(Step s res u small ltac:(lia) B R) as [(U & Le & Stable)|stop].
- right;exists u,a;pose proof(evaluate_clock _ _ _ _ B) as Less.
cbn [clock dec_clock set_clock] in Less.
split;[exact U|split;[lia|split;[exact Le|split;[exact Stable|split;[exact tail|split;[exact A|unfold guard;lia]]]]]].
- rewrite source_work_unfold in A;cbn [work_layer] in A;rewrite stop in A;injection A as <-;left;unfold guard;lia. }
unfold guard in *;nia.
Qed.
End Qz737.

Module Qz738.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz304 Qz7a Qz303 Qz30d Qz312 Qz2 Qz1 Qzd2 Qz5d Qzbd Qz17 Qz7e Qzc.
Open Scope N_scope.
Import Qz105 Qz4c Qz4d Qz1b Qz308 Qz307 Qz8c Qz3e Qz61.
Import asm.
Import Qz30b Qz727.
Local Opaque evaluate.
Import Qz728 Qz729 Qz96 Qz51 Qz305 Qz3c Qz95.
Import Qz72a Qz72b Qz625 Qz9b.
Import Qz72c Qz72d.
Import Qz730 Qz72f Qz732 Qz731 Qz734 Qz733 Qz72e Qz737 Qz50 Qzba Qz1d9 Qz78 Qz10 Qzf.
Import FunctionalExtensionality.
Definition fallback_state {F} (entry s:state 64 F):=mapped s /\cursor_or_empty s /\
words_in changing_slots s /\same_outside changing_slots entry s.
Definition insertion_environment {F} (s:state 64 F):=(memory s,insertion_ambient s).
Lemma reconstruct_insert_state {F} (entry s u:state 64 F):
fallback_state entry s ->fallback_state entry u ->
encode_slots changing_slots s=encode_slots changing_slots u ->
insertion_environment s=insertion_environment u ->set_clock(clock s)u=s.
Proof.
intros (_ & _ & Ws & Fs) (_ & _ & Wu & Fu) Bank [= Mem Env].
assert(Loc:locals u=locals s).
{ apply fmap_eq_flookup;intro key;destruct(classical_dec(List.In key changing_slots)) as [In0|Out].
- symmetry;exact(bank_injection changing_slots s u Ws Wu Bank key In0).
- rewrite(Fs key Out),(Fu key Out);reflexivity. }
clear Ws Wu Fs Fu Bank;destruct s,u;cbn in *;subst;reflexivity.
Qed.
Definition insertion_fallback_iterations:=1+(1+dimword 64)*bank_size changing_slots.
Definition insertion_fallback_loop:=4+(4+segment_price insert_row insert_step_ticks)*insertion_fallback_iterations.
Lemma row_no_continue {F} (s t:state 64 F):evaluate(insert_row,s)<>(Some panSem.Continue,t).
Proof. exact(Qzba.no_continue_checked insert_row eq_refl s t). Qed.
Local Opaque occupied_heap bank_size encode_slots insert_row segment_price.
End Qz738.

Module Qz739.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz304 Qz7a Qz303 Qz30d Qz312 Qz2 Qz1 Qzd2 Qz5d Qzbd Qz17 Qz7e Qzc.
Open Scope N_scope.
Import Qz105 Qz4c Qz4d Qz1b Qz308 Qz307 Qz8c Qz3e Qz61.
Import asm.
Import Qz30b Qz727.
Local Opaque evaluate.
Import Qz728 Qz729 Qz96 Qz51 Qz305 Qz3c Qz95.
Import Qz72a Qz72b Qz625 Qz9b.
Import Qz72c Qz72d.
Import Qz730 Qz72f Qz732 Qz731 Qz734 Qz733 Qz72e Qz737 Qz50 Qzba Qz1d9 Qz78 Qz10 Qzf.
Import FunctionalExtensionality.
Import Qz738 Qz314.
Definition fallback_entry_price:=declaration_work insertion_prologue
(1+insertion_fallback_loop+(1+operand_steps(Var Local(strlit "result"):exp 64))).
Local Opaque insertion_fallback_loop.
End Qz739.

Module Qz73a.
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
Import Qz3 Qz1 Qz4d Qz49 Qz5 Qz60 Qza4 Qz14e Qz19 Qz2 Qz1b Qz46 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz15f Qz63 Qza6 Qz5f Qz131 Qz37b Qz93 Qz17e Qz17 Qz37e.
Import Qz37c Qz61 Qz4c.
Import Qza1 Qz199.
Import Qza0 Qz4b Qz8b.
Import Parameters.
Import alist.
Import Qz37f Qz380 Qz381 Qz46 Qza1 Qz63 Qz3c.
Import Qz382.
Import Qz7e Qz1 Qz2 Qz3e Qz4d Qz60 Qz1b Qz385.
Import Qz386 Qz51 Qz52 Qzdb Qz387.
Import Qz388 Qz389 Qzca.
Import Qz38a Qz19d.
Import Qz7a Qz78 Qz1d9 Qz7b Qz32 Qz30f Qz304 Qz301 Qz17 Qzc Qzb Qz303.
Import Qz38b Qzba Qzce Qz7d Qz313 Qz263 Qz72 Qzbe Qz277 Qz77.
Import Qz1d Qz6e6 Qz726 Qz312 Qz71d.
Import Qz739.
Definition fallback_set_price:=Eval vm_compute in match normal_lookup
(insertion_wrapper_table fallback_entry_price)(strlit "mpt_set") with Some n=>n|None=>0 end.
End Qz73a.

Module Qz73b.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.



Definition bounded_address_array {F}(s:state 64 F)(tab array:word 64) (count:N):=
forall j,j<count ->let slot:=indexed_word array (n2w j) 8 in
w2n slot+8<=w2n tab /\exists key,memory s slot=panSem.Word key /\w2n key+27<=w2n tab.
End Qz73b.

Module Qz73c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz3 Qz7f Qz3d Qz29f Qzdb Qz346 Qz4c Qz3e Qz5d3 Qz5d4 Qz5df Qz1a3 Qz5 Qz4ba Qz8c Qz7e Qz1.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz73b Qz46 Qz163 Qz64 Qz4d Qz63 Qz36.
Definition listed_address_slot := Op asm.Add[Var Local(strlit "al_addrs");
Panop Mul[increment warm_index(n2w 1);panLang.Const(n2w 8)]] : exp 64.
Definition listed_address_store := panLang.Store listed_address_slot (panLang.Load One(increment(strlit "acc")(n2w 0))).
Definition first_address_store : prog 64 := panLang.Store (Var Local(strlit "al_addrs")) (panLang.Load One(Op asm.Add[Var Global(strlit "be");panLang.Const(n2w 32)])).
Import Qz1a2 Qz194 Qze6.
Definition listed_address_loop:prog 64:=match find_binding(strlit "al_addrs")tx_body with
|Some(DecCall _ _ _ _ (Seq _ (Dec _ _ _ (Dec _ _ _ (Seq loop _)))))=>loop
|_=>panLang.Skip end.


Lemma array_slot_number array j:w2n array+j*8<dimword 64 ->
w2n(indexed_word array(n2w j)8)=w2n array+j*8.
Proof. intro Small;unfold indexed_word;rewrite word_mul_n2w;apply frame_slot_offset;exact Small. Qed.
Lemma extend_address_array {F}(s t:state 64 F) tab array j key:
bounded_address_array s tab array j ->w2n array+(j+1)*8<=w2n tab ->w2n key+27<=w2n tab ->
memory t(indexed_word array(n2w j)8)=panSem.Word key ->
(forall cell,cell<>indexed_word array(n2w j)8 ->memory t cell=memory s cell) ->
bounded_address_array t tab array (j+1).
Proof.
intros B End Low W Keep i I;pose proof(w2n_lt tab) as Fit;pose proof(array_slot_number array j ltac:(lia)) as Last.
destruct(N.eq_dec i j) as[->|Ne].
- split;[lia|exists key;auto].
- destruct(B i ltac:(lia)) as(R & k & V & K);split;[exact R|exists k;split;[|exact K]].
rewrite Keep;[exact V|intro Eq;pose proof(array_slot_number array i ltac:(lia)) as Earlier;rewrite Eq in Earlier;lia].
Qed.
Lemma copy_address_value {F}(s t:state 64 F) a e dst src w:
eval s a=Some(ValWord dst) ->eval s e=Some(ValWord src) ->memory s src=panSem.Word w ->
evaluate(panLang.Store a (panLang.Load One e),s)=(None,t) ->
memory t dst=panSem.Word w /\forall cell,cell<>dst ->memory t cell=memory s cell.
Proof.
intros A S Mem Run;pose proof Run as R;rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite A in R.
destruct(eval s(panLang.Load One e)) as[v|] eqn:L in R;[|discriminate].
destruct(scalar_load_word s e v L) as(k & ->);pose proof(read_cell_word s e src k S L) as Cell;rewrite Mem in Cell;injection Cell as <-.
exact(proj2(stored_word s t a _ dst w A L Run)).
Qed.
Lemma first_address_initialized {F}(s t:state 64 F) tab array be key:
has_word s(strlit "al_addrs")array ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->
memory s(be+n2w 32)%w=panSem.Word key ->w2n array+8<=w2n tab ->w2n key+27<=w2n tab ->
evaluate(first_address_store,s)=(None,t) ->bounded_address_array t tab array 1.
Proof.
intros A Be Cell Room Low Run.
assert(Ptr:eval s(Op asm.Add[Var Global(strlit "be");panLang.Const(n2w 32)])=Some(ValWord(be+n2w 32)%w)).
{ cbn [eval extra.OPT_MMAP];rewrite Be;reflexivity. }
destruct(copy_address_value s t (Var Local(strlit "al_addrs")) _ array _ key A Ptr Cell Run) as(W & Frame).
assert(Z:indexed_word array(n2w 0)8=array) by(unfold indexed_word;rewrite word_mul_n2w;apply(proj1 WORD_ADD_0)).
apply(extend_address_array s t tab array 0 key);[intros j J;lia|lia|exact Low|rewrite Z;exact W|rewrite Z;exact Frame].
Qed.
Lemma listed_address_initialized {F}(s t:state 64 F) tab array j record key:
has_word s(strlit "al_addrs")array ->has_word s warm_index(n2w j) ->has_word s(strlit "acc")record ->
memory s record=panSem.Word key ->w2n array+(j+2)*8<=w2n tab ->w2n key+27<=w2n tab ->
bounded_address_array s tab array (j+1) ->evaluate(listed_address_store,s)=(None,t) ->
bounded_address_array t tab array (j+2).
Proof.
intros A I Rec Cell Room Low Old Run.
assert(Dst:eval s listed_address_slot=Some(ValWord(indexed_word array(n2w(j+1))8))).
{ cbn [listed_address_slot eval extra.OPT_MMAP];rewrite A,(increment_eval s _ _ _ I).
unfold indexed_word;rewrite word_add_n2w;change(Some(ValWord(array+((n2w(j+1)*n2w 8)+n2w 0))%w)=Some(ValWord(array+n2w(j+1)*n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(increment_eval s _ _ (n2w 0) Rec) as Src;rewrite(proj1 WORD_ADD_0) in Src.
destruct(copy_address_value s t _ _ _ record key Dst Src Cell Run) as(W & Keep).
replace (j+2) with ((j+1)+1) by lia;apply(extend_address_array s t tab array (j+1) key Old ltac:(lia) Low W Keep).
Qed.
End Qz73c.

Module Qz73d.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qz199 Qzd7.
Import Qz4d Qz162 Qz4d3 Qz4d4 Qz49 Qz4c Qza8 Qz4b.
Local Opaque evaluate guest_table.
Theorem new_message_heap_prefix {F}(s t:state 64 F) ret:code s=guest_table ->
evaluate(function_body guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->
exists m,heap_ptr_at s m /\ret=ValWord m /\
(w2n m+176<=dimword 64 ->forall cell,w2n cell+8<=w2n m ->memory t cell=memory s cell).
Proof.
intros C E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 176) val C eq_refl B) as(m & Hp & Space & Lim & -> & Mem & G) end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in Body end.
assert(M:has_word entry(strlit "m")m) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(call_then_return _ _ _ _ _ _ Body) as(args & p & ls2 & rt2 & val & z & A & L2 & Clear & End).
cbn [extra.OPT_MMAP eval] in A;rewrite M in A;injection A as <-.
pose proof(returned_expression _ _ _ _ End) as V;change(FLOOKUP(locals entry)(strlit "m")=Some ret) in V;rewrite M in V;injection V as <-.
apply return_local_state in End;subst last;exists m;split;[exact Hp|split;[reflexivity|]].
assert(Ce:code entry=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ B) C).
unfold lookup_code in L2;rewrite Ce,memzero_lookup_region in L2;destruct(_ && _)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
intros Room cell Low;lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(cleared_range st z m 176 _ eq_refl eq_refl ltac:(reflexivity) Room Clear) as Keep end.
change(memory z cell=memory s cell);rewrite Keep by(left;exact Low);change(memory u cell=memory s cell);rewrite Mem;reflexivity.
Qed.
End Qz73d.

Module Qz73e.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz7f Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz196 Qz195 Qz191 Qz51.
Import Qz4d0 Qz194 Qz19b.
Import Qz4d1 Qz46c Qz4ba Qz31c.
Local Opaque guest_table guestAst evaluate.
Theorem timed_message_operand {F} mark fn body arg sites (start en:state 64 F) msg:
caller_catalogue mark fn body arg sites ->code start=guest_table ->reached Qz1d.entry_call start body en ->has_word en(strlit "msg")msg ->
exists p s,clock en<clock s /\List.In p sites /\reached Qz1d.entry_call start p s /\has_word s arg msg /\memory_globals en=memory_globals s.
Proof.
intros ((D & P) & Header & Off & Initial & Fn & Only & Args) C R Ptr.
destruct(reached_incoming _ _ _ D P Qz1d.entry_call start en body C Initial Off R Header) as(p & s & At & Edge & [Bad|(f & xs & ls & sh & Name & Here & Enter & ->)]);[discriminate Bad|].
unfold message_named in Name;apply bool_decide_spec in Name;subst f.
assert(Marked:invokes_name fn p=true).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];cbn [invokes_name];apply bool_decide_spec;reflexivity. }
pose proof(reached_selected _ _ _ _ _ C At Marked) as Member;change(List.In p (route_sites fn)) in Member;rewrite Only in Member.
rewrite List.Forall_forall in Args;specialize(Args _ Member).
assert(xs=[Var Local arg]) by(destruct p;cbn [calls_here] in Args,Here;tauto || congruence || intuition congruence).
subst xs;destruct Enter as(vs & A & L & Tick).
cbn [extra.OPT_MMAP eval] in A;destruct(FLOOKUP(locals s)arg) as[v|] eqn:V in A;[injection A as <-|discriminate].
unfold lookup_code in L;rewrite(path_code _ _ C _ _ At),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <-|discriminate].
unfold has_word in Ptr;cbn [set_locals locals] in Ptr;change(Some v=Some(ValWord msg)) in Ptr;injection Ptr as ->.
exists p,s;split;[change(clock s-1<clock s);lia|auto].
Qed.
Theorem timed_root_message {F}(start x:state 64 F) msg:code start=guest_table ->
reached Qz1d.entry_call start root_open x ->has_word x(strlit "msg")msg ->
exists en,clock x=clock en /\reached Qz1d.entry_call start process_body en /\has_word en(strlit "msg")msg /\memory_globals x=memory_globals en.
Proof.
intros C Site Msg;destruct root_parent_chain as(A & B & D & G).
destruct(recover_sole_parent _ _ _ _ _ A C Site eq_refl) as(s1 & At1 & E1).
destruct(recover_sole_parent _ _ _ _ _ B C At1 eq_refl) as(s2 & At2 & E2).
destruct(recover_sole_parent _ _ _ _ _ D C At2 eq_refl) as(s3 & At3 & E3).
destruct(recover_sole_parent _ _ _ _ _ G C At3 eq_refl) as(en & At & E).
change(child_run (Seq depth_guard_command guarded_open) en guarded_open s3) in E.
inversion E;subst;match goal with R:evaluate(depth_guard_command,_)=(None,_) |- _=>apply depth_guard_state in R;subst end.
unfold guarded_open in E3;inversion E3;subst;match goal with R:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in R;injection R as <- end.
unfold parent_bind in E2;inversion E2;subst;unfold parent_cont_bind in E1;inversion E1;subst.
exists en;split;[reflexivity|];split;[exact At|split;[|reflexivity]];unfold has_word in Msg|-*;cbn [set_locals set_var locals] in Msg;rewrite !FLOOKUP_UPDATE in Msg;exact Msg.
Qed.
Theorem timed_snapshot {F}(start x:state 64 F):code start=guest_table ->
reached Qz1d.entry_call start process_launch_tail x ->exists s z,clock x<=clock s /\
reached Qz1d.entry_call start prepared s /\evaluate(snapshot_store,z)=(None,x) /\memory_globals z=memory_globals s /\exists w,has_word z(strlit "snapshot")w.
Proof.
intros Code X;destruct snapshot_origins as((D & P) & (D1 & P1) & (D2 & P2)).
destruct(reached_incoming _ _ _ D P Qz1d.entry_call start x process_launch_tail Code eq_refl eq_refl X eq_refl)
as(p & z & At & Edge & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
pose proof(child_clock_bound _ _ _ _ Edge) as T1.
apply before_start_exact in Mark;subst p;unfold snapshot_before_start in Edge;inversion Edge;subst.
destruct(reached_incoming _ _ _ D1 P1 Qz1d.entry_call start z snapshot_before_start Code eq_refl eq_refl At eq_refl)
as(p & v & R & Step & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
pose proof(child_clock_bound _ _ _ _ Step) as T2.
apply snapshot_bind_exact in Mark;subst p.
assert(Mem:memory_globals z=memory_globals v /\exists w,has_word z(strlit "snapshot")w).
{ unfold root_snapshot_bind in Step;inversion Step;subst.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(args & _ & L & _);
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One))) by(vm_compute;reflexivity);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ Code _ _ R) Fn L) as Bad;discriminate Bad end.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(args & _ & L & _);
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One))) by(vm_compute;reflexivity);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ Code _ _ R) Fn L) as Eq;match goal with B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rewrite Eq in B end end.
split;[|match goal with H:shape_of ?a=One |- _=>destruct(shaped_one a H) as[w ->];exists w;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity end].
match goal with B:evaluate(panLang.Return _,?st)=(_,?last) |- _=>exact(read_only_sound (fun _=>false) ltac:(intros f Bad;discriminate Bad) (panLang.Return(Var Global(strlit "journal_n"))) eq_refl st last _ (path_code _ _ Code _ _ R) B) end. }
destruct(reached_incoming _ _ _ D2 P2 Qz1d.entry_call start v root_snapshot_bind Code eq_refl eq_refl R eq_refl)
as(p & s & Prep & Before & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
pose proof(child_clock_bound _ _ _ _ Before) as T3.
apply prepared_exact in Mark;subst p;rewrite root_prepare_tail_shape in Before;inversion Before;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
exists s,z;split;[eapply N.le_trans;[exact T1|eapply N.le_trans;[exact T2|exact T3]]|auto].
Qed.


Theorem timed_preparation_origin {F}(start s:state 64 F):code start=guest_table ->
reached Qz1d.entry_call start prepared s ->exists x u en z ret,clock s<=clock x /\
reached Qz1d.entry_call start root_open x /\
reached Qz1d.entry_call start (function_body guestFn_frame_open) en /\
evaluate(function_body guestFn_frame_open,en)=(Some(panSem.Return ret),z) /\
has_word en(strlit "kind")(n2w 0) /\ (exists msg,has_word en(strlit "msg")msg /\has_word x(strlit "msg")msg) /\memory_globals en=memory_globals x /\ memory_globals u=memory_globals z /\
reached Qz1d.entry_call start after_open_site u /\ evaluate(preparation,u)=(None,s).
Proof.
intros C R;destruct preparation_origins as(A & B & D).
destruct(recover_sole_parent _ _ _ _ _ A C R eq_refl) as(u & Ready & Step);pose proof(child_clock_bound _ _ _ _ Step) as T1;unfold after_open_site in Step;inversion Step;subst.
destruct(recover_sole_parent _ _ _ _ _ B C Ready eq_refl) as(v & Skip & Next);pose proof(child_clock_bound _ _ _ _ Next) as T2;unfold root_open_cont in Next;inversion Next;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
destruct(recover_sole_parent _ _ _ _ _ D C Skip eq_refl) as(x & Open & Call).
pose proof(child_clock_bound _ _ _ _ Call) as T3.
pose proof(path_code _ _ C _ _ Open) as Cx;unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
assert(Fn:FLOOKUP guest_table(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(function_body guestFn_frame_open,One))) by(vm_compute;reflexivity);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx Fn L) as Bad;discriminate Bad end.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof E as(vs & Args & L & _) end.
cbn [extra.OPT_MMAP eval loc] in Args;destruct(FLOOKUP(locals x)(strlit "msg")) as[msg|] eqn:Vmsg in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(function_body guestFn_frame_open,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cx,Fn in L;destruct(_ && _)%bool eqn:Shape in L;[injection L as EQ1 EQ2 EQ3;try subst|discriminate L].
apply andb_true_iff in Shape as(_ & Rel);apply bool_decide_spec in Rel;inversion Rel as[|a v aa vv Sh Rest];subst;destruct(shaped_one msg (eq_sym Sh)) as[m ->].
match goal with E:evaluate(_,?en)=(Some(panSem.Return ?ret),?z) |- _=>
lazymatch type of Ready with reached _ _ _ ?u=>exists x,u,en,z,ret end end.
split;[eapply N.le_trans;[exact T1|eapply N.le_trans;[exact T2|exact T3]]|];split;[exact Open|split;[eapply reached_child;[exact Open|eapply bound_run;eassumption]|split;[assumption|]]].
split;[unfold has_word;cbn [set_locals locals];vm_compute;reflexivity|split;[exists m;split;[unfold has_word;cbn [set_locals locals];vm_compute;reflexivity|exact Vmsg]|split;[reflexivity|split;[reflexivity|auto]]]].
Qed.
End Qz73e.

Module Qz73f.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz7f Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz196 Qz195 Qz191 Qz51.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz4d9.
Import Qz4da Qz4bf Qz192 Qze6.
Definition budget_node:=match split_launch launch_tail with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition budget_mark(p:prog 64):=match p with Dec k One (Op asm.Sub [Const w;RField 0 _]) _=>bool_decide(k=strlit "regular_budget")&&bool_decide(w=n2w 16777216)|_=>false end.
Definition validated_tail:=match charge_binding with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition validate_to_budget:=spine_route budget_mark charge_binding.
Definition after_validate_steps:=spine_route budget_mark validated_tail.
Definition gas_store_site:=root_stores root_after_stores.
Definition after_regular_budget:=match budget_node with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition after_min_binding:=match after_regular_budget with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.






Example validation_budget_checked:unique_route validate_to_budget budget_mark charge_binding budget_node /\slot_route(strlit "intrinsic")after_validate_steps validated_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Lemma validation_tail_checks:unique_route after_validate_steps budget_mark validated_tail budget_node.
Proof. exact(proj2(proj1 validation_budget_checked)). Qed.
End Qz73f.

Module Qz740.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz249 Qz242 Qzc Qz10 Qz19b Qz191 Qz248 Qz2c8 Qz2b8 Qz195 Qz2b7 Qz5 Qz3 Qz7e Qzdb Qz1 Qz7f Qz51.
Open Scope N_scope.

Definition funding_prefix:=before_mark process_message_binding root_after_stores.









Local Opaque evaluate guest_table root_after_stores message_continuation function_body.
Local Lemma single_binding table (fn key:mlstring) (body:prog 64) (m:word 64) pc ls rt:
FLOOKUP table fn=Some([(key,One)],(body,One)) ->
lookup_code table fn [ValWord m]=Some(pc,(ls,rt)) ->
pc=body /\FLOOKUP ls key=Some(ValWord m).
Proof.
intros D;unfold lookup_code;rewrite D;cbn [List.length];destruct(_ && _)%bool;
[intros [= <- <- <-];split;[reflexivity|change (FLOOKUP (FEMPTY |+ (key,ValWord m)) key=Some(ValWord m));rewrite FLOOKUP_UPDATE;destruct(decide _);congruence]|discriminate].
Qed.
End Qz740.

Module Qz741.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz7f Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191 Qz51.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz4d9.
Import Qz4da Qz4bf Qz192 Qze6.
Import Qz73f Qz196.
Import lemmas.
Lemma budget_origin {F}(start s:state 64 F):code start=guest_table ->reached Qz1d.entry_call start budget_node s ->
exists regular floor,FLOOKUP(locals s)(strlit "intrinsic")=Some(intrinsic_tuple regular floor) /\w2n regular<=16777216.
Proof.
intros C At;pose proof(proj1 validation_budget_checked) as Plan.
destruct(recover_route _ _ _ _ _ _ Plan C At) as(pre & R & Steps).
change(follows_route(binding_tail::after_validate_steps) charge_binding pre budget_node s) in Steps.
destruct Steps as(q & u & [= <-] & Edge & More).
assert(Cp:code pre=guest_table) by exact(path_code _ _ C _ _ R).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ Plan Cp Edge) as(pc & ls & rt & value & z & Enter & B & ->).
destruct Enter as(vs & A & L & _).
assert(Fn:FLOOKUP guest_table(strlit "validate_transaction")=Some([(strlit "tx",One);(strlit "sender",One)],(function_body guestFn_validate_transaction,Comb[One;One;One]))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cp Fn L) as ->.
destruct(validate_gas_terms (set_locals ls(dec_clock pre)) _ _ Cp B) as(gas & reg & floor & _ & -> & _ & Cap & _).
exists reg,floor;split;[|lia].
lazymatch type of More with follows_route _ _ ?st _ _=>set(cv:=st) in More end.
rewrite(lexical_slot _ _ _ _ (strlit "intrinsic") cv s validation_tail_checks (proj2 validation_budget_checked) (eq_trans(evaluate_code_invariant _ _ _ _ B) Cp) More).
unfold cv;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz741.

Module Qz742.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Local Opaque evaluate.
Import Qz387 Qz8c Qz249.
Import Ast.
Import Qzd7 Qze6 Qz3b6.
Import lemmas.
Import Qz3e.
Import alist.
Import panProps.
Import Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Import asm.
Import Qz3b7 Qz7f Qz4c Qze5 Qza4.
Import Qz3b8 Qz3b9.
Import Qz123 Qz1b Qz7 Qz77 Qz31 Qz29f Qz3ae Qz51 Qz33d.
Import Qz64 Qz46.
Import Qzca Qz3bc Qz75 Qz3bb.
Import Parameters.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Local Opaque guest_table.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Local Opaque guest_table.
Import Qz3c7 ProtectedGlobal Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz319 Qz31a.
Import Qz1a3 Qz43d Qz43e Qz440 Qz441 Qz346 Qz327 Qz323 Qz2f7 Qz2f9 Qz2f6 Qz2f5.
Import Qz442 Qz443 Qz447 Qz444 Qz31c Qz43c.
Local Opaque guestAst guest_table evaluate.
Import Qz354 Qz355 Qz353 Qz19d.
Import Qz448 Qz4da.
Definition root_constructor_mark(p:prog 64):=match p with DecCall k One f [] _=>bool_decide(k=strlit "m") &&bool_decide(f=strlit "msg_new")|_=>false end.
End Qz742.

Module Qz743.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.

Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz31c Qz73e Qz73f Qz19a Qz740 Qz741 Qz4dc.
Local Opaque guest_table guestAst evaluate route_body creation_body create_route.
Lemma lexical_clock {F} ds p(s:state 64 F) q t:follows_route ds p s q t -> clock t<=clock s.
Proof. intro R;exact(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ R)). Qed.
Lemma local_system_message_funded {F}(start last:state 64 F) msg:
code start=guest_table ->reached Qz1d.entry_call start system_route last ->has_word last(strlit "m")msg ->
(forall s,reached Qz1d.entry_call start system_constructor s ->clock last<=clock s ->mapped s /\guest_arenas s) ->
allocated_operand last msg /\gas_cell last msg 40=panSem.Word(n2w 30000000).
Proof.
intros C Site M Source;destruct(recover_route _ _ _ _ _ _ system_constructor_route C Site) as(en & At & Steps).
destruct(Source en At (lexical_clock _ _ _ _ _ Steps)) as(Map & Arena);rewrite(proj1 system_fields_shape),(proj2 system_fields_shape) in Steps.
destruct Steps as(q & u & [= <-] & New & Rest).
assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One))) by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) as Bad;discriminate Bad end.
- lazymatch goal with E:Qz7e.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) as Eq;rewrite Eq in B;
pose proof(mapped_preserved _ _ _ _ B Map) as Mu;
destruct(constructed_region st _ _ (proj1 Map) Arena B) as(m & -> & Region) end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st) in Rest end.
assert(W:has_word entry(strlit "m")m) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Fact:system_fact false entry m) by(split;[exact Mu|split;[exact W|split;[exact Region|discriminate]]]).
destruct(installed_system_fields entry last m Fact Rest) as(_ & Ml & R & G).
unfold has_word in Ml,M;rewrite M in Ml;injection Ml as <-;specialize(G eq_refl);split;[apply region_funded;[exact R|unfold cell_nat;rewrite G;vm_compute;discriminate]|exact G].
Qed.
Lemma local_transaction_region_at_call {F}(start s:state 64 F) msg:mapped start ->
(forall en,reached Qz1d.entry_call start transaction_constructor en ->clock s<=clock en ->guest_arenas en) ->
reached Qz1d.entry_call start invoke_message s ->has_word s(strlit "m")msg ->allocated_region s msg.
Proof.
intros Map Source Site Msg;destruct(recover_route _ _ _ _ _ _ transaction_constructor_route (proj1 Map) Site) as(en & At & Steps).
pose proof(lexical_clock _ _ _ _ _ Steps) as Earlier.
assert(Me:mapped en) by(split;[exact(path_code _ _ (proj1 Map) _ _ At)|rewrite(reached_domain _ _ _ _ At);exact(proj2 Map)]).
change(follows_route(binding_tail::tx_fields_steps)transaction_constructor en invoke_message s) in Steps.
destruct Steps as(q & u & [= <-] & Edge & Tail).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ transaction_constructor_route (proj1 Me) Edge) as(pc & ls & rt & val & z & Enter & B & ->).
destruct Enter as(vs & _ & L & _);assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L) as ->.
destruct(constructed_region (set_locals ls(dec_clock en)) z val (proj1 Me)(Source en At Earlier) B) as(m & -> & hp & fp & sp & Ptr & Ord & Below).
lazymatch type of Tail with follows_route _ _ ?st _ _=>set(bound:=st) in Tail end.
assert(Mb:mapped bound) by exact(mapped_preserved _ _ _ _ B Me).
destruct priced_heap_prefix as(AC & HC & SC & LC).
pose proof(lexical_slot _ _ _ _ (strlit "m") bound s tx_fields_unique LC (proj1 Mb) Tail) as LocalM.
unfold has_word in Msg;rewrite LocalM in Msg;unfold bound in Msg;cbn [set_var set_locals locals] in Msg;rewrite FLOOKUP_UPDATE in Msg;injection Msg as ->.
pose proof(lexical_prefix _ _ _ _ _ bound s tx_fields_unique SC (proj1 Mb) Tail) as Path.
assert(Ab:guest_arenas bound) by(exists hp,fp,sp;split;[exact Ptr|exact Ord]).
destruct(caller_path_arenas _ _ _ _ _ _ tx_setup_arenas_sound Path AC Mb Ab) as(hp2 & fp2 & sp2 & P2 & O2).
destruct(before_mark_state _ _ _ _ _ Path) as(last & E & Same);change(evaluate(tx_before_message,bound)=(None,last)) in E.
set(low:=w2n msg+176).
assert(Low:allocated_through low (globals bound)) by(exists hp;split;[exact(proj1 Ptr)|change(low<=w2n hp<=scratchStart);unfold ordered_arenas in Ord;lia]).
destruct(credit_check_sound _ (unrelated_heap_floor low) _ (tx_heap_env_sound low) _ HC bound last None Mb Low E Logic.I) as(out & G & Limit).
pose proof(f_equal snd Same) as Gl;change(globals last=globals s) in Gl;rewrite Gl,(proj1 P2) in G;injection G as <-.
exists hp2,fp2,sp2;auto;unfold low in *;tauto.
Qed.


Lemma local_ordinary_caller_funding {F}(start last:state 64 F) msg:code start=guest_table ->
reached Qz1d.entry_call start (plain_route(strlit "process_message")) last ->
has_word last(strlit "msg")msg ->
(forall s ptr,clock last<=clock s ->reached Qz1d.entry_call start route_body s ->has_word s(strlit "msg")ptr ->allocated_operand s ptr) ->
message_operand last msg.
Proof.
intros C At Msg Source;destruct(recover_route _ _ _ _ _ _ ordinary_route_checked C At) as(entry & R & Steps).
pose proof(lexical_clock _ _ _ _ _ Steps) as Earlier.
change(follows_route(out_path++[seq_first;conditional_no])route_body entry (plain_route(strlit "process_message")) last) in Steps.
destruct(follows_app _ _ _ _ _ _ Steps) as(p & u & Prefix & Suffix).
pose proof(output_prefix_slot entry u p (path_code _ _ C _ _ R) Prefix) as eq_slot.
destruct eq_slot as(L & ->);apply ordinary_selector_state in Suffix;subst last.
assert(Me:has_word entry(strlit "msg")msg) by(unfold has_word;rewrite <-L;exact Msg).
destruct(output_prefix_funded entry u _ msg (path_code _ _ C _ _ R) Me (Source entry msg Earlier R Me) Prefix) as(_ & _ & Fund).
exact(allocated_message_operand _ _ Fund).
Qed.




Import Qz742 Qz443.
Definition earlier_constructors {F}(start:state 64 F) threshold:=forall p s,
(p=system_constructor \/p=transaction_constructor) ->reached Qz1d.entry_call start p s ->
threshold<=clock s ->guest_arenas s.
End Qz743.

Module Qz744.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz743 Qz512.
Import Qz1b.
Fixpoint message_field_writes(p:prog 64):bool:=match p with
| Seq a b=>message_field_writes a &&message_field_writes b
| panLang.Skip=>true
| Store(Op asm.Add[Var Local key;Const off]) _=>bool_decide(key=strlit "m") && (w2n off <? 176)
|_=>false end.
End Qz744.

Module Qz745.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz3 Qz7f Qz3d Qz29f Qzdb Qz346 Qz4c Qz3e Qz5d3 Qz5d4 Qz5df Qz1a3 Qz5 Qz4ba Qz8c Qz7e Qz1.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz73b Qz46 Qz163 Qz64 Qz4d Qz63 Qz36.
Import Qz73c Qz3c Qz1b Qz60 Qz58 Qz159 Qz191 Qz31 Qz465 Qz1a2 Qz194.
Import panProps.
Definition address_record_expr:=Op asm.Add[panLang.Load One(increment(strlit "tx")(n2w 208));
Panop Mul[Var Local warm_index;panLang.Const(n2w 24)]]:exp 64.
Definition address_row_body:=match listed_address_loop with While _ row=>row|_=>panLang.Skip end.
Definition address_count_bump:=panLang.Assign Local(strlit "nkeys")(Op asm.Add[Var Local(strlit "nkeys");panLang.Load One(increment(strlit "acc")(n2w 16))]):prog 64.
Example address_row_code:address_row_body=Dec(strlit "acc") One address_record_expr
(Seq listed_address_store(Seq address_count_bump bump_index)).
Proof. reflexivity. Qed.
Definition decoded_address_inputs {F}(s:state 64 F)(tx records array tab:word 64)(count:N):=
memory s (tx+n2w 208)%w=panSem.Word records /\ w2n(tx+n2w 208)%w+8<=w2n array /\
forall j,j<count ->let row:=indexed_word records(n2w j)24 in
w2n row+8<=w2n array /\exists k,memory s row=panSem.Word k /\w2n k+27<=w2n tab.
Lemma decoded_address_frame {F}(s t:state 64 F) tx records array tab n:
decoded_address_inputs s tx records array tab n ->
(forall a,w2n a+8<=w2n array ->memory t a=memory s a) ->
decoded_address_inputs t tx records array tab n.
Proof.
intros(V & Low & Rows) Keep;split;[rewrite Keep by exact Low;exact V|split;[exact Low|]].
intros j J;destruct(Rows j J) as(B & k & K & L);split;[exact B|exists k;rewrite Keep by exact B;auto].
Qed.
Lemma address_record_selected {F}(s:state 64 F) tx records j v:
has_word s(strlit "tx")tx ->has_word s warm_index(n2w j) ->
memory s(tx+n2w 208)%w=panSem.Word records ->eval s address_record_expr=Some v ->
v=ValWord(indexed_word records(n2w j)24).
Proof.
intros T I Cell V;destruct(addition_inputs s _ _ _ V) as(p & q & L & Scale & ->).
pose proof(read_cell_word _ _ _ _ (increment_eval s _ _ _ T) L) as W;rewrite Cell in W;injection W as <-.
cbn [eval extra.OPT_MMAP] in Scale;rewrite I in Scale;change(Some(ValWord(n2w j*n2w 24)%w)=Some(ValWord q)) in Scale;injection Scale as <-;reflexivity.
Qed.
Theorem address_row_copies {F}(s t:state 64 F) tx records array tab n j:
has_word s(strlit "tx")tx ->has_word s(strlit "al_addrs")array ->has_word s warm_index(n2w j) ->
decoded_address_inputs s tx records array tab n ->bounded_address_array s tab array (j+1) ->
j<n ->w2n array+(n+1)*8<=w2n tab ->
evaluate(address_row_body,s)=(None,t) ->
decoded_address_inputs t tx records array tab n /\bounded_address_array t tab array(j+2) /\
has_word t warm_index(n2w(j+1)).
Proof.
intros T A I Rows Old J Room Run;pose proof Run as Orig;rewrite address_row_code in Run.
destruct(normal_decl _ _ _ _ _ _ Run) as(v & last & V & Body & ->).
destruct Rows as(C & Low & All);pose proof(address_record_selected s tx records j v T I C V) as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in * end.
destruct(seq_done _ _ _ _ Body) as(u & Put & Tail);destruct(seq_done _ _ _ _ Tail) as(z & Bump & Next).
destruct(assignment_state _ _ _ _ Bump) as(w & _ & ->);destruct(assignment_state _ _ _ _ Next) as(w2 & _ & ->).
pose proof(All j J) as(_ & key & Cell & KeyLow).
assert(Ae:has_word en(strlit "al_addrs")array) by(apply bind_other;[discriminate|exact A]).
assert(Ie:has_word en warm_index(n2w j)) by(apply bind_other;[discriminate|exact I]).
assert(Re:has_word en(strlit "acc")(indexed_word records(n2w j)24)) by apply bind_same.
pose proof(listed_address_initialized en u tab array j _ key Ae Ie Re Cell ltac:(lia) KeyLow Old Put) as Extended.
assert(Dst:eval en listed_address_slot=Some(ValWord(indexed_word array(n2w(j+1))8))).
{ cbn [listed_address_slot eval extra.OPT_MMAP];rewrite Ae,(increment_eval en _ _ _ Ie),word_add_n2w.
unfold indexed_word;change(Some(ValWord(array+((n2w(j+1)*n2w 8)+n2w 0))%w)=Some(ValWord(array+n2w(j+1)*n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(increment_eval en _ _ (n2w 0) Re) as Src;rewrite(proj1 WORD_ADD_0) in Src.
destruct(copy_address_value en u _ _ _ _ _ Dst Src Cell Put) as(_ & Frame).
assert(Below:forall a,w2n a+8<=w2n array ->memory u a=memory s a).
{ intros a L;apply Frame;intro Eq;rewrite Eq in L;rewrite array_slot_number in L by(pose proof(w2n_lt tab);lia);lia. }
split;[exact(decoded_address_frame s u tx records array tab n (conj C(conj Low All)) Below)|split;[exact Extended|]].
pose proof(nested_stride_sound warm_index address_row_body 1 eq_refl s _ I) as Update;rewrite Orig in Update;rewrite word_add_n2w in Update;exact Update.
Qed.
End Qz745.

Module Qz746.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz3 Qz7f Qz3d Qz29f Qzdb Qz346 Qz4c Qz3e Qz5d3 Qz5d4 Qz5df Qz1a3 Qz5 Qz4ba Qz8c Qz7e Qz1.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz73b Qz46 Qz163 Qz64 Qz4d Qz63 Qz36.
Import Qz73c Qz3c Qz1b Qz60 Qz58 Qz191 Qz31 Qz465 Qz1a2 Qz194.
Import panProps.
Import Qz745 Qz3e.
Definition listed_address_guard:=Cmp asm.Less(Var Local warm_index)(Var Local(strlit "nal")):exp 64.
Lemma listed_address_test {F}(s:state 64 F) j n:w2n(n2w j:word 64)=j ->w2n(n2w n:word 64)=n ->
j<=n ->n<INT_MIN 64 ->has_word s warm_index(n2w j) ->has_word s(strlit "nal")(n2w n) ->
eval s listed_address_guard=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros J Nn Le Small I Nl;cbn [eval listed_address_guard];rewrite I,Nl;cbn [ValWord word_cmp].
rewrite word_lt_Zs;unfold Zs;rewrite J,Nn;destruct (N.leb_spec (INT_MIN 64) j);[lia|];destruct(N.leb_spec (INT_MIN 64) n);[lia|].
destruct(Z.ltb_spec (Z.of_N j)(Z.of_N n)),(N.ltb_spec j n);try lia;reflexivity.
Qed.
End Qz746.

Module Qz747.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3a3 Qz39b Qz46 Qz3 Qz5 Qz1.
Open Scope N_scope.
Import Qz25 Qz1b Qz7 Qz3e Qz7f Qz4c Qz4d Qza5 Qz6f Qz3c Qz60 Qz49 Qza8 Qz131 Qz2a0 Qz191 Qz17.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qz3f8 Qz26 Qz8c Qz387 Qz6.
Import Qz3f9.
Lemma wrapped_sponge_guard {F}(s:state 64 F) n i:
has_word s(strlit "n")(n2w n) ->has_word s(strlit "i")(n2w i) ->n<dimword 64 ->
eval s(fst(fst hash_parts))=Some(ValWord(if (i+136) mod dimword 64<=?n then n2w 1 else n2w 0)).
Proof.
intros N I Fit;change(eval s(Cmp NotLower (local_arg "n")(increment(strlit "i")(n2w 136)))=Some(ValWord(if (i+136) mod dimword 64<=?n then n2w 1 else n2w 0))).
cbn [eval];rewrite(increment_eval _ _ _ _ I),N,word_add_n2w;cbn [word_cmp ValWord];rewrite word_lo_w2n,!w2n_n2w,(N.mod_small n _ Fit).
destruct(N.ltb_spec n ((i+136)mod dimword 64)),(N.leb_spec ((i+136)mod dimword 64)n);try lia;reflexivity.
Qed.
Theorem wrapped_sponge_blocks {F} base n:forall (s t:state 64 F) i,
code s=guest_table ->has_word s(strlit "n")(n2w n) ->has_word s(strlit "i")(n2w i) ->
has_word s(strlit "stp")base ->i<=n ->n<dimword 64 ->evaluate(full_block_loop,s)=(None,t) ->
exists stop,has_word t(strlit "i")(n2w stop) /\stop<=n /\n-stop<136 /\
(forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
forall frame,disjoint_cells(cells frame)(keccak_lanes base) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intro s;remember(clock s) as fuel;revert s Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> t i C Nw I B Le Fit E;unfold full_block_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite(wrapped_sponge_guard s n i Nw I Fit) in E;destruct(N.leb_spec ((i+136)mod dimword 64)n) as[More|Done].
2:{ injection E as <-;exists i;split;[exact I|split;[exact Le|split;[|auto]]].
destruct(N.lt_ge_cases(i+136)(dimword 64));[rewrite N.mod_small in Done by lia;lia|lia]. }
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
destruct(clock s=?0) eqn:Tick;[discriminate E|];rewrite fix_clock_evaluate in E;fold hash_step in E.
destruct(evaluate(hash_step,dec_clock s)) as [[r|] u] eqn:Body.
{ pose proof(ordinary_or_raise_sound hash_step eq_refl _ _ _ Body) as Flow;destruct r;contradiction || discriminate E. }
change(evaluate(Seq(discard "keccak_absorb_block"[local_arg "stp";hash_ptr])
(Assign Local(strlit "i")(increment(strlit "i")(n2w 136))),dec_clock s)=(None,u)) in Body.
destruct(seq_done _ _ _ _ Body) as (v & Call & Next).
pose proof(discard_call_locals _ _ _ _ Call) as Lv.
assert(Iv:has_word v(strlit "i")(n2w i)) by (unfold has_word;rewrite Lv;exact I).
pose proof(evaluate_clock _ _ _ _ Body) as Dec.
destruct(assignment_state _ _ _ _ Next) as (w & V & ->);rewrite(increment_eval _ _ _ _ Iv),word_add_n2w in V;injection V as <-.
set(next:=set_var(strlit "i")(ValWord(n2w(i+136))) v) in *.
assert(Names:forall k,k<>strlit "i" ->FLOOKUP(locals next)k=FLOOKUP(locals s)k).
{ intros k D;unfold next;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lv;destruct(decide _);congruence ||reflexivity. }
assert(Inext:has_word next(strlit "i")(n2w(i+136))) by (unfold next,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(j:=(i+136)mod dimword 64).
assert(Cast:(n2w j:word 64)=n2w(i+136)) by(unfold j;pose proof(n2w_w2n(n2w(i+136):word 64)) as R;rewrite w2n_n2w in R;exact R).
rewrite <-Cast in Inext;apply N.eqb_neq in Tick;change(clock next<=clock s-1) in Dec.
destruct(IH(clock next) ltac:(lia) next eq_refl t j (eq_trans(evaluate_code_invariant _ _ _ _ Body) C)
ltac:(unfold has_word;rewrite Names by discriminate;exact Nw) Inext ltac:(unfold has_word;rewrite Names by discriminate;exact B) More Fit E)
as(k & Id & Bound & Small & Later & Keep).
exists k;split;[exact Id|split;[exact Bound|split;[exact Small|split]]].
- intros key Ne;rewrite(Later key Ne);apply Names;exact Ne.
- intros frame D Own;apply(Keep frame D);exact(sponge_call_frame (dec_clock s) v (local_arg "stp") hash_ptr base C B Call frame D Own).
Qed.
End Qz747.

Module Qz748.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3a3 Qz39b Qz46 Qz3 Qz5 Qz1.
Open Scope N_scope.
Import Qz25 Qz1b Qz7 Qz3e Qz7f Qz4c Qz4d Qza5 Qz6f Qz3c Qz60 Qz49 Qza8 Qz131 Qz2a0 Qz191 Qz17.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qz3f8 Qz26 Qz8c Qz387 Qz6.
Import Qz3f9 Qz14f Qza4 Qz19f Qz29f.
Import Qz3fa Qz29a Qz29c Qz29b ProtectedGlobal Qz2a5 Qza3 Qz7f Qz4d Qz46.
Import alignment.
Import Qz3fc Qz63.
Import Qz3fd Qz5.
Import Qz3fe Qz747.
Lemma word_length_hash_index {F} (s t:state 64 F) st pad out n ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "stp")st ->has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->
n<dimword 64 ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(hash_index_scope,s)=(Some(panSem.Return ret),t) ->
forall frame,hash_permissions frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Pad St Out Nw Fit Al Rs Rp Ro E frame P Own.
destruct(returned_decl _ _ _ _ _ _ _ E) as (zero & last & [= <-] & Body & ->).
set(entry:=set_var (strlit "i")(ValWord(n2w 0)) s) in *.
destruct(seq_return_after full_block_loop remainder_body entry last ret (fun a b v R=>ordinary_or_raise_sound full_block_loop eq_refl a b _ R) Body) as (u & Loop & Tail).
assert(S:has_word entry(strlit "stp")st) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact St).
assert(Ns:has_word entry(strlit "n")(n2w n)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
assert(Z:has_word entry(strlit "i")(n2w 0)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(wrapped_sponge_blocks st n entry u 0 C Ns Z S ltac:(lia) Fit Loop) as (stop & Idx & Le & Small & Other & W).
pose proof(full_globals_sound (strlit "keccak_pad") _ (@preserves_key_sound F _ 6) full_block_loop eq_refl entry u None C Loop) as Gu.
refine(hash_remainder_frame u last st pad out n _ ret (eq_trans(evaluate_code_invariant _ _ _ _ Loop) C) (eq_trans Gu Pad) _ _ _ Idx Le ltac:(lia) Small Al Rs Rp Ro Tail frame P _).
- unfold has_word;rewrite Other by discriminate;exact S.
- unfold has_word;rewrite Other by discriminate;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold has_word;rewrite Other by discriminate;exact Ns.
- exact(W frame (lane_separation frame st Rs (proj1 P)) Own).
Qed.
Theorem word_length_hash_frame {F} (s t:state 64 F) st pad out n ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->
n<dimword 64 ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(hash_body,s)=(Some(panSem.Return ret),t) ->
forall frame,hash_permissions frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw Fit As Ap Rs Rp Ro E frame P Own.
change hash_body with (Dec (strlit "stp") One (Var Global (strlit "keccak_st")) (Seq keccak_state_clear hash_index_scope)) in E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (value & last & V & Body & ->).
cbn [eval] in V;rewrite St in V;injection V as <-.
set(entry:=set_var(strlit "stp")(ValWord st)s) in *.
destruct(returning_sequence keccak_state_clear _ entry last ret eq_refl Body) as (u & Clear & Rest).
assert(S:eval entry(local_arg "stp")=Some(ValWord st)) by (unfold entry;cbn [eval local_arg set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(clear_call_range entry u (local_arg "stp") 200 st C S eq_refl eq_refl As Rs Clear) as (Gu & W).
pose proof(discard_call_locals _ _ _ _ Clear) as Lu.
refine(word_length_hash_index u last st pad out n ret (eq_trans(evaluate_code_invariant _ _ _ _ Clear) C) _ _ _ _ Fit Ap Rs Rp Ro Rest frame P _).
- rewrite Gu;exact Pad.
- unfold has_word;rewrite Lu;exact S.
- unfold has_word;rewrite Lu;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold has_word;rewrite Lu;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw.
- exact(frame_byte_range entry u _ _ W frame (proj1 P) Own).
Qed.

Lemma hash_call_word_length {F} (s t:state 64 F) src len dst st pad out n:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
eval s dst=Some(ValWord out) ->eval s len=Some(ValWord(n2w n)) ->
n<dimword 64 ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->
w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->
forall frame,hash_permissions frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw Fit As Ap Rs Rp Ro E frame P Own.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & rv & mid & Args & L & R & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite Out,Nw in Args;destruct(eval s src) as [v|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of R with evaluate(_,?entry)=_=>refine(word_length_hash_frame entry mid st pad out n rv C St Pad _ _ Fit As Ap Rs Rp Ro R frame P Own) end.
all:unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.

Lemma hash_call_length_operand {F}(s t:state 64 F) src len dst:
code s=guest_table ->evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->
exists w,eval s len=Some(ValWord w).
Proof.
intros C Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & sh & rv & mid & Args & Look & _).
cbn [extra.OPT_MMAP] in Args;destruct(eval s src) as[x|] in Args;[|discriminate Args].
destruct(eval s len) as[y|] eqn:L in Args;[|discriminate Args];destruct(eval s dst) as[z|] in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool eqn:OK in Look;[|discriminate Look].
apply Bool.andb_true_iff in OK as[_ Shapes];apply bool_decide_spec in Shapes;inversion Shapes as[|? ? ? ? _ Rest];subst.
inversion Rest as[|? ? ? ? Sy _];subst;destruct y as[[w]| |];try discriminate Sy;exists w;exact L.
Qed.
End Qz748.

Module Qz749.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz3 Qz7f Qz3d Qz29f Qzdb Qz346 Qz4c Qz3e Qz5d3 Qz5d4 Qz5df Qz1a3 Qz5 Qz4ba Qz8c Qz7e Qz1.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz73b Qz46 Qz163 Qz64 Qz4d Qz63 Qz36.
Import Qz73c Qz3c Qz1b Qz60 Qz58 Qz159 Qz191 Qz31 Qz465 Qz1a2 Qz194.
Import panProps.
Import Qz745 Qz746 Qz4be Qz7e Qz159.
Import Qz39b Qz3fa Qz3fc Qz401 Qz400 Qz73c Qz4da.
Import alignment.
Import Qz748.
Definition address_array_assertion (array bound:word 64) (n:N):heap_assertion.
Proof.
refine {|cells:=fun cell=>exists j,j<n /\cell=indexed_word array(n2w j)8;
holds:=fun mem=>forall j,j<n ->let slot:=indexed_word array(n2w j)8 in
w2n slot+8<=w2n bound /\exists k,mem slot=panSem.Word k /\w2n k+27<=w2n bound|}.
intros mem next Same Old j J;destruct(Old j J) as(Low & k & W & K);split;[exact Low|exists k;rewrite Same;[auto|exists j;auto]].
Defined.
End Qz749.

Module Qz74a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz3 Qz7f Qz3d Qz29f Qzdb Qz346 Qz4c Qz3e Qz5d3 Qz5d4 Qz5df Qz1a3 Qz5 Qz4ba Qz8c Qz7e Qz1.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz73b Qz46 Qz163 Qz64 Qz4d Qz63 Qz36.
Import Qz73c Qz3c Qz1b Qz60 Qz58 Qz159 Qz191 Qz31 Qz465 Qz1a2 Qz194.
Import panProps.
Import Qz745 Qz746 Qz4be Qz7e Qz159.
Definition after_listed_rows:=match find_binding(strlit "al_keys")tx_body with Some b=>b|_=>panLang.Skip end.
Definition address_output_builder:=match find_binding(strlit "al_addrs")tx_body with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition address_copy_path:=[seq_second;declaration_tail;declaration_tail;seq_second].
Example address_builder_code:address_output_builder=
Seq first_address_store(Dec(strlit "nkeys") One(panLang.Const(n2w 0))(Dec warm_index One(panLang.Const(n2w 0))(Seq listed_address_loop after_listed_rows))).
Proof. reflexivity. Qed.
End Qz74a.

Module Qz74b.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz1b Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.






Definition message_allocation_mark:=path_mark transaction_to_message transaction_route_mark.








Fixpoint write_receipt_fields(fs:list(N*exp 64)):prog 64:=match fs with
|[]=>Seq panLang.Skip panLang.Skip|(off,e)::tail=>Seq(Store(increment(strlit "te")(n2w off))e)(write_receipt_fields tail) end.
End Qz74b.

Module Qz74c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Local Opaque evaluate.
Import Qz387 Qz8c Qz249.
Import Ast.
Import Qzd7 Qze6 Qz3b6.
Import lemmas.
Import Qz3e.
Import alist.
Import panProps.
Import Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Import asm.
Import Qz3b7 Qz7f Qz4c Qze5 Qza4.
Import Qz3b8 Qz3b9.
Import Qz123 Qz1b Qz7 Qz77 Qz31 Qz29f Qz3ae Qz51 Qz33d.
Import Qz64 Qz46.
Import Qzca Qz3bc Qz75 Qz3bb.
Import Parameters.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Local Opaque guest_table.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Local Opaque guest_table.
Import Qz3c7 Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz31c Qz319 Qz31a.
Import Qz43d Qz43c Qz4cb Qz3a5.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz2f5 Qz319.
Import Parameters.
Import Qz31a Qz31b Qz31c Qz31d Qz31e.
Import Qz31f Qz316 Qz317 Qz318 Qz2f4.
Import Qz1a3 Qz162 Qz4b Qz5d4 Qz5d5 Qz5e0 Qz5dd Qz5df Qz5d3.
Import alignment.
Import Qz5e2 Qz436 Qz435 Qz43a Qz400.
Definition transaction_array_mark(p:prog 64):=match p with DecCall k _ f _ _=>
bool_decide(f=strlit "alloc") && List.existsb(fun name=>bool_decide(name=k))(map strlit ["al_addrs";"al_keys";"txh"])|_=>false end.
Example early_array_exclusion:forallb(excluded_entry transaction_array_mark early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_arrays {F} a b (s dest:state 64 F) p:
code s=guest_table ->excludes_site transaction_array_mark early_calls a=true ->transaction_array_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(reach_first _ _ _ _ Visit) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ early_array_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.


Example array_writers_exclusion:forallb(excluded_entry transaction_array_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz74c.

Module Qz74d.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Definition key_copy_body:=match after_listed_rows with
|DecCall _ _ _ _ (Dec _ _ _ (Seq _ (Seq (While _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (While _ inner) _))))) _)))=>inner|_=>panLang.Skip end.
Definition key_address_expr:=indexed_address(strlit "al_keys")(strlit "k")52.
Definition key_payload_expr:exp 64:=Op Add[Var Local(strlit "al_keys");Panop Mul[Var Local(strlit "k");panLang.Const(n2w 52)];panLang.Const(n2w 20)].
Definition key_copy_sources:=match key_copy_body with Seq(panLang.Call _ _ [_;a;_])(Seq(panLang.Call _ _ [_;b;_])_) =>(a,b)|_=>(panLang.Const(n2w 0),panLang.Const(n2w 0)) end.
Definition bump_named (x:mlstring):prog 64:=panLang.Assign Local x (increment x(n2w 1)).
Example key_copy_shape:key_copy_body=
Seq(copy_call key_address_expr(fst key_copy_sources)(panLang.Const(n2w 20)))
(Seq(copy_call key_payload_expr(snd key_copy_sources)(panLang.Const(n2w 32)))
(Seq(bump_named(strlit "k"))(bump_named(strlit "j")))).
Proof. reflexivity. Qed.
Definition key_cursor_room (keys:word 64)(k:N):=w2n keys+52*k<=heapEnd+32.
Theorem key_copy_iteration {F}(s t:state 64 F) keys k:
mapped s ->has_word s(strlit "al_keys")keys ->has_word s(strlit "k")(n2w k) ->key_cursor_room keys k ->
evaluate(key_copy_body,s)=(None,t) ->
has_word t(strlit "k")(n2w(k+1)) /\key_cursor_room keys(k+1) /\
forall a,w2n a+8<=w2n keys ->memory t a=memory s a.
Proof.
intros M Keys K Room Run;unfold key_cursor_room in *;rewrite key_copy_shape in Run.
destruct(seq_done _ _ _ _ Run) as(u & One & Tail);destruct(seq_done _ _ _ _ Tail) as(v & Two & Rest).
destruct(seq_done _ _ _ _ Rest) as(w & Inc & Next).
set(base:=indexed_word keys(n2w k)52).
assert(B:w2n base=w2n keys+k*52) by(unfold base,indexed_word;rewrite word_mul_n2w;apply frame_slot_offset;change heapEnd with 33806089704 in *;change(dimword 64) with 18446744073709551616 in *;lia).
assert(D:eval s key_address_expr=Some(ValWord base)) by(exact(indexed_eval s _ _ _ _ _ Keys K)).
destruct(Qz15f.copy_call_range s u key_address_expr (fst key_copy_sources) (panLang.Const(n2w 20)) base 20 (proj1 M) D eq_refl eq_refl ltac:(change heapEnd with 33806089704 in *;change(dimword 64) with 18446744073709551616 in *;lia) One) as(Lu & W1).
assert(Du:eval u key_address_expr=Some(ValWord base)) by(apply indexed_eval;unfold has_word;rewrite Lu;assumption).
assert(D2:eval u key_payload_expr=Some(ValWord(base+n2w 20)%w)).
{ unfold key_payload_expr;cbn [eval extra.OPT_MMAP];rewrite Lu;unfold has_word in Keys,K;rewrite Keys,K.
change(Some(ValWord(keys+((n2w k*n2w 52)+(n2w 20+n2w 0)))%w)=Some(ValWord((keys+n2w k*n2w 52)+n2w 20)%w));rewrite(proj1 WORD_ADD_0);rewrite WORD_ADD_ASSOC;reflexivity. }
assert(P:w2n(base+n2w 20)%w=w2n base+20) by(apply frame_slot_offset;change heapEnd with 33806089704 in *;change(dimword 64) with 18446744073709551616 in *;lia).
pose proof(mapped_preserved _ _ _ _ One M) as Mu.
destruct(Qz15f.copy_call_range u v key_payload_expr (snd key_copy_sources) (panLang.Const(n2w 32)) _ 32 (proj1 Mu) D2 eq_refl eq_refl ltac:(change heapEnd with 33806089704 in *;change(dimword 64) with 18446744073709551616 in *;lia) Two) as(Lv & W2).
assert(Writable:writable_base(base+n2w 20)%w).
{ apply NNPP;intro No;pose proof(memcpy_call_requires_destination u key_payload_expr (snd key_copy_sources) _ Mu D2 No) as Fail;unfold fails in Fail;change(evaluate(discard "memcpy" [key_payload_expr;snd key_copy_sources;panLang.Const(n2w 32)],u)=(None,v)) in Two;rewrite Two in Fail;exact Fail. }
unfold writable_base in Writable.
destruct(assignment_state _ _ _ _ Inc) as(kw & Vk & ->);destruct(assignment_state _ _ _ _ Next) as(jw & Vj & ->).
assert(Kv:has_word v(strlit "k")(n2w k)) by(unfold has_word;rewrite Lv,Lu;exact K).
rewrite(increment_eval _ _ _ _ Kv),word_add_n2w in Vk;injection Vk as <-.
split;[apply bind_other;[discriminate|apply bind_same]|split;[lia|]].
intros a Low;change(memory v a=memory s a);rewrite W2,W1 by(left;lia);reflexivity.
Qed.
End Qz74d.

Module Qz74e.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Definition key_outer_body:=match after_listed_rows with DecCall _ _ _ _ (Dec _ _ _ (Seq _ (Seq (While _ row) _)))=>row|_=>panLang.Skip end.
Definition key_outer_guard:=Cmp Less (Var Local(strlit "i"))(Var Local(strlit "nal")):exp 64.
Definition key_inner_guard:=Cmp Less (Var Local(strlit "j"))(Var Local(strlit "ns")):exp 64.
Definition key_area {F}(initial:state 64 F)(keys:word 64)(s:state 64 F):=
mapped s /\has_word s(strlit "al_keys")keys /\(exists k,has_word s(strlit "k")(n2w k) /\key_cursor_room keys k) /\
forall a,w2n a+8<=w2n keys ->memory s a=memory initial a.
Lemma key_area_locals {F}(initial s t:state 64 F) keys:key_area initial keys s ->mapped t ->
FLOOKUP(locals t)(strlit "al_keys")=FLOOKUP(locals s)(strlit "al_keys") ->
FLOOKUP(locals t)(strlit "k")=FLOOKUP(locals s)(strlit "k") ->memory t=memory s ->key_area initial keys t.
Proof. intros(_ & A & (k & K & R) & W) M Ak Kk Mem;split;[exact M|split;[unfold has_word;rewrite Ak;exact A|split;[exists k;unfold has_word;rewrite Kk;auto|intros a L;rewrite Mem;exact(W a L)]]]. Qed.
Lemma inner_keys_safe {F}(initial s t:state 64 F) keys:key_area initial keys s ->
evaluate(While key_inner_guard key_copy_body,s)=(None,t) ->key_area initial keys t.
Proof.
apply(normal_while_invariant (key_area initial keys) key_inner_guard key_copy_body eq_refl (fun _ H=>H)).
intros u v (M & Keys & (k & K & R) & W) Run.
destruct(key_copy_iteration u v keys k M Keys K R Run) as(Kv & Room & Keep).
split;[exact(mapped_preserved _ _ _ _ Run M)|split].
- unfold has_word;rewrite(Qz3e.framed_sound (strlit "al_keys") key_copy_body eq_refl _ _ _ Run Logic.I);exact Keys.
- split;[exists(k+1);auto|intros a L;rewrite Keep by exact L;exact(W a L)].
Qed.
End Qz74e.

Module Qz74f.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Definition key_allocation_tail:=match after_listed_rows with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition fields_after_key_copies:=match key_allocation_tail with Dec _ _ _ (Seq _ (Seq _ rest))=>rest|_=>panLang.Skip end.
End Qz74f.

Module Qz750.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz3 Qz7f Qz3d Qz29f Qzdb Qz346 Qz4c Qz3e Qz5d3 Qz5d4 Qz5df Qz1a3 Qz5 Qz4ba Qz8c Qz7e Qz1.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz73b Qz46 Qz163 Qz64 Qz4d Qz63 Qz36.
Import Qz73c Qz3c Qz1b Qz60 Qz58 Qz159 Qz191 Qz31 Qz465 Qz1a2 Qz194.
Import panProps.
Import Qz745 Qz746 Qz4be Qz7e Qz159.
Import Qz74a Qz4bf Qz4b Qz162.
Import alist.
Definition address_array_bytes:=Panop Mul[increment(strlit "nal")(n2w 1);panLang.Const(n2w 8)]:exp 64.
Definition address_array_allocation:=DecCall(strlit "al_addrs") One(strlit "alloc")[address_array_bytes]address_output_builder.


Example address_array_route:unique_route(binding_tail::address_copy_path)(binding_name "al_keys")address_array_allocation after_listed_rows.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma address_array_reserved {F}(s u:state 64 F) array n:
code s=guest_table ->heap_ptr_at s array ->w2n array<=w2n heap_limit ->
has_word s(strlit "nal")(n2w n) ->(n+1)*8<dimword 64 ->
child_run address_array_allocation s address_output_builder u ->
let stop:=heap_next array(n2w((n+1)*8)) in
has_word u(strlit "al_addrs")array /\w2n array+(n+1)*8<=w2n stop /\w2n stop<=w2n heap_limit /\
memory u=memory s /\globals u=globals s |+ (strlit "heap_ptr",ValWord stop) /\
locals u=locals s |+ (strlit "al_addrs",ValWord array).
Proof.
intros C H Fit Nl Small Edge;destruct(installed_binding_edge _ _ _ _ _ _ _ _ s u address_array_route C Edge) as(pc & ls & rt & ret & z & (vs & A & L & Tick) & Call & ->).
assert(Bytes:eval s address_array_bytes=Some(ValWord(n2w((n+1)*8)))).
{ cbn [address_array_bytes eval extra.OPT_MMAP];rewrite(increment_eval _ _ _ _ Nl);change(Some(ValWord((((n2w n:word 64)+n2w 1)*n2w 8)%w))=Some(ValWord(n2w((n+1)*8))));rewrite word_add_n2w,word_mul_n2w;reflexivity. }
cbn [extra.OPT_MMAP] in A;rewrite Bytes in A;injection A as <-.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(heap_alloc_return st z _ ret C eq_refl Call) as(p & Ptr & Space & Lim & -> & Mem & G) end.
change(heap_ptr_at s p) in Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
specialize(Space Fit);rewrite w2n_n2w,N.mod_small in Space by exact Small.
cbn zeta;split;[apply bind_same|split;[exact Space|split;[exact Lim|split;[exact Mem|split;[exact G|reflexivity]]]]].
Qed.
End Qz750.

Module Qz751.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Local Opaque evaluate.
Import Qz387 Qz8c Qz249.
Import Ast.
Import Qzd7 Qze6 Qz3b6.
Import lemmas.
Import Qz3e.
Import alist.
Import panProps.
Import Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Import asm.
Import Qz3b7 Qz7f Qz4c Qze5 Qza4.
Import Qz3b8 Qz3b9.
Import Qz123 Qz1b Qz7 Qz77 Qz31 Qz29f Qz3ae Qz51 Qz33d.
Import Qz64 Qz46.
Import Qzca Qz3bc Qz75 Qz3bb.
Import Parameters.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Local Opaque guest_table.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Local Opaque guest_table.
Import Qz3c7 Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz31c Qz319 Qz31a.
Import Qz43d Qz43c Qz4cb Qz3a5.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz2f5 Qz319.
Import Parameters.
Import Qz31a Qz31b Qz31c Qz31d Qz31e.
Import Qz31f Qz316 Qz317 Qz318 Qz2f4.
Import Qz1a3 Qz162 Qz4b Qz5d4 Qz5d5 Qz5e0 Qz5dd Qz5df Qz5d3.
Import alignment.
Import Qz5e2 Qz436 Qz435 Qz43a Qz400.
Import Qz4da Qz194 Qz1a2 Qz750 Qz4be Qz511 Qz4bf Qz74b Qz74a Qz4ba.
Definition environment_mark(p:prog 64):=match p with DecCall k _ f [] _=>bool_decide(f=strlit "te_new")|_=>false end.
Example env_writers_exclusion:forallb(excluded_entry environment_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example env_init_exclusion:forallb(excluded_entry environment_mark init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem transaction_environment_heap {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
environment_mark p=true ->reached Qz1d.entry_call s p u ->heap_in_range u.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq first_initializer after_mem_init)x p u) in Tail end.
destruct(reach_first _ _ _ _ Tail) as [(<- & <-)|(q & t & Edge2 & More)];[discriminate|].
inversion Edge2;subst.
- pose proof(excluded_reach environment_mark init_only env_init_exclusion first_initializer (set_locals ls(dec_clock s)) p u (proj1 M) eq_refl More);congruence.
- lazymatch goal with Init:evaluate(first_initializer,?st)=(None,?a) |- _=>
pose proof(first_initializer_arenas st a M Base Init) as (hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init) as (_ & _ & _ & _ & BaseA & _);
assert(InitRange:heap_in_range a) by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase) by(exact(eq_trans BaseA Base));
assert(Rel:releases_in_range_from after_mem_init a 0) by
(apply(all_release_values_valid after_mem_init a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(reached_heap_observer after_mem_init a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(generic_heap_observer after_mem_init a 0 C B Rel environment_mark env_writers_exclusion InitRange post_init_heap_frame p u More Mark (N.le_0_l _)) end.
Qed.
Definition environment_allocation:=match find_binding(strlit "te")tx_body with Some b=>b|_=>panLang.Skip end.
Definition environment_tail:=match environment_allocation with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition environment_steps:=spine_route (binding_name "al_addrs")environment_tail.
Example environment_to_addresses:unique_route(binding_tail::environment_steps)(binding_name "al_addrs")environment_allocation address_array_allocation /\
spine_check environment_steps (binding_name "al_addrs")(binding_name "al_addrs")environment_tail=true /\slot_route(strlit "te")environment_steps environment_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz751.

Module Qz752.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qz199 Qzd7.
Import Qz4d Qz162 Qz4d3 Qz4d4 Qz49 Qz4c Qza8 Qz4b.
Local Opaque evaluate guest_table.
Theorem new_transaction_environment {F}(s t:state 64 F) ret:code s=guest_table ->
evaluate(function_body guestFn_te_new,s)=(Some(panSem.Return ret),t) ->
exists te,heap_ptr_at s te /\ret=ValWord te /\heap_ptr_at t(heap_next te(n2w 200)) /\
(w2n te<=w2n heap_limit ->w2n te+200<=w2n(heap_next te(n2w 200))).
Proof.
intros C E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 200) val C eq_refl B) as(m & Hp & Space & Lim & -> & Mem & G) end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in Body end.
assert(M:has_word entry(strlit "te")m) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(call_then_return _ _ _ _ _ _ Body) as(args & p & ls2 & rt2 & val & z & A & L2 & Clear & End).
cbn [extra.OPT_MMAP eval] in A;rewrite M in A;injection A as <-.
pose proof(returned_expression _ _ _ _ End) as V;change(FLOOKUP(locals entry)(strlit "te")=Some ret) in V;rewrite M in V;injection V as <-.
apply return_local_state in End;subst last;exists m;split;[exact Hp|split;[reflexivity|split;[|exact Space]]].
assert(Ce:code entry=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ B) C).
unfold lookup_code in L2;rewrite Ce,memzero_lookup_region in L2;destruct(_ && _)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(memzero_keeps_globals st z _ Ce Clear) as Gz end.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next m(n2w 200))));rewrite Gz;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(heap_next m(n2w 200))));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz752.

Module Qz753.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Definition be_address(off:N):exp 64:=Op Add[Var Global(strlit "be");panLang.Const(n2w off)].
Definition write_beneficiary:=panLang.Store(be_address 32)(panLang.Load One(increment(strlit "hdr")(n2w 24))).
Fixpoint after_beneficiary(p:prog 64):prog 64:=match p with
|Seq(panLang.Store(Op Add[Var Global nm;panLang.Const off]) _) b=>if (w2n off=?32) &&bool_decide(nm=strlit "be") then b else after_beneficiary b
|Seq _ b=>after_beneficiary b|_=>panLang.Skip end.
Definition beneficiary_tail:=after_beneficiary setup_after_alloc.
Definition beneficiary_prefix:=before_mark(before_call "execute_block")beneficiary_tail.
Lemma eval_be_address {F}(s:state 64 F) be off:FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->
eval s(be_address off)=Some(ValWord(be+n2w off)%w).
Proof. intro H;cbn [be_address eval extra.OPT_MMAP];rewrite H;change(Some(ValWord(be+(n2w off+n2w 0))%w)=Some(ValWord(be+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Definition beneficiary_safe(p:prog 64):=forall F(s t:state 64 F) be,mapped s ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->
w2n be+120<dimword 64 ->evaluate(p,s)=(None,t) ->globals t=globals s /\memory t(be+n2w 32)%w=memory s(be+n2w 32)%w.
Lemma beneficiary_safe_store off e:40<=off<120 ->beneficiary_safe(panLang.Store(be_address off)e).
Proof. intros L F s t be M B Fit Run;split;[exact(proj2(store_keeps_bindings _ _ _ _ Run))|].
apply(store_above s t (be_address off) e (be+n2w off)%w (w2n be+40) M (eval_be_address s be off B));[rewrite frame_slot_offset by lia;lia|exact Run|rewrite frame_slot_offset by lia;lia].
Qed.
Lemma beneficiary_safe_seq p q:beneficiary_safe p ->beneficiary_safe q ->beneficiary_safe(Seq p q).
Proof. intros P Q F s t be M B Fit Run;destruct(seq_done _ _ _ _ Run) as(u & X & Y);destruct(P F s u be M B Fit X) as(G & W);
destruct(Q F u t be (mapped_preserved _ _ _ _ X M) ltac:(rewrite G;exact B) Fit Y) as(Gt & Wt);split;congruence. Qed.
Lemma beneficiary_prefix_safe:beneficiary_safe beneficiary_prefix.
Proof. repeat first[apply beneficiary_safe_seq|apply beneficiary_safe_store;lia|solve[intros F s t be M B Fit E;change(evaluate(panLang.Skip,s)=(None,t)) in E;rewrite evaluate_eqn in E;injection E as <-;auto]]. Qed.


Theorem beneficiary_at_block_setup {F}(s t:state 64 F) be hdr key:
mapped s ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->has_word s(strlit "hdr")hdr ->
w2n be+120<dimword 64 ->memory s(hdr+n2w 24)%w=panSem.Word key ->
evaluate(Seq write_beneficiary beneficiary_prefix,s)=(None,t) ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\memory t(be+n2w 32)%w=panSem.Word key.
Proof.
intros M B H Fit K Run;destruct(seq_done _ _ _ _ Run) as(u & Put & Rest).
pose proof(proj1(copy_address_value s u _ _ _ _ key (eval_be_address _ _ _ B)(increment_eval _ _ _ _ H) K Put)) as Cell.
pose proof(proj2(store_keeps_bindings _ _ _ _ Put)) as G;assert(Bu:FLOOKUP(globals u)(strlit "be")=Some(ValWord be)) by(rewrite G;exact B).
destruct(beneficiary_prefix_safe F u t be (mapped_preserved _ _ _ _ Put M) Bu Fit Rest) as(Gt & Keep);split;[rewrite Gt;exact Bu|rewrite Keep;exact Cell].
Qed.
End Qz753.

Module Qz754.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Definition beneficiary_header_mark(p:prog 64):=match p with Seq(panLang.Store(Op Add[Var Local dst;panLang.Const off])(Op Add[Var Local src;panLang.Const delta])) _=>
bool_decide(dst=strlit "h") && bool_decide(src=strlit "raw") &&(w2n off=?24)&&(w2n delta=?32)|_=>false end.


Definition header_address_site:=match prefix_target beneficiary_header_mark [] byte_tail with Some q=>q|_=>panLang.Skip end.
Definition header_raw_tail:=match payload_header_body with Dec _ _ _ (Dec _ _ _ q)=>q|_=>panLang.Skip end.
Definition before_byte_steps:=spine_route byte_prefix header_raw_tail.
Definition after_byte_steps:=spine_route beneficiary_header_mark byte_tail.
Definition qualified_byte:=path_mark(seq_second::after_byte_steps)beneficiary_header_mark.
Example raw_header_route:unique_route(declaration_tail::declaration_tail::before_byte_steps)qualified_byte payload_header_body (Seq byte_command byte_tail) /\
slot_route(strlit "raw")before_byte_steps header_raw_tail=true /\
unique_route(seq_second::after_byte_steps)beneficiary_header_mark (Seq byte_command byte_tail) header_address_site /\
slot_route(strlit "raw")after_byte_steps byte_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz754.

Module Qz755.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Lemma ssz_failure_never_returns {F}(s t:state 64 F) ret:evaluate(function_body guestFn_ssz_fail,s)<>(Some(panSem.Return ret),t).
Proof.
intro E;change(evaluate(Seq(Raise(strlit "SszErr")(loc "code"))(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(FLOOKUP(eshapes s) _),(eval s(loc "code"));try discriminate;destruct(_ && _)%bool;discriminate.
Qed.
Definition payload_length_gate:prog 64:=If(Cmp Lower(loc "len")(panLang.Const(n2w 540)))(discard "ssz_fail"[panLang.Const(n2w 50)])panLang.Skip.
Lemma successful_payload_length {F}(s t:state 64 F) ret n:code s=guest_table ->has_word s(strlit "len")n ->
evaluate(decoder,s)=(Some(panSem.Return ret),t) ->540<=w2n n.
Proof.
intros C Len Run;set(tail:=match decoder with Seq _ q=>q|_=>panLang.Skip end).
change(evaluate(Seq payload_length_gate tail,s)=(Some(panSem.Return ret),t)) in Run.
destruct(returning_sequence payload_length_gate tail s t ret eq_refl Run) as(u & Gate & _).
unfold payload_length_gate,loc in Gate;rewrite evaluate_eqn in Gate;cbn [evaluate_body eval] in Gate;rewrite Len in Gate;cbn [ValWord word_cmp] in Gate;rewrite word_lo_w2n in Gate;change(w2n(n2w 540:word 64)) with 540 in Gate.
destruct(N.ltb_spec(w2n n)540) as[Low|Good] in Gate;[|lia].
change(evaluate(discard "ssz_fail"[panLang.Const(n2w 50)],s)=(None,u)) in Gate.
destruct(ordinary_call_exit _ _ _ _ _ Gate Logic.I) as(vs & pc & ls & rt & val & z & Args & Look & Body & _).
assert(Fn:FLOOKUP guest_table(strlit "ssz_fail")=Some([(strlit "code",One)],(function_body guestFn_ssz_fail,One))) by(vm_compute;reflexivity).
rewrite C in Look;pose proof(Qz1a0.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
exfalso;eapply ssz_failure_never_returns;exact Body.
Qed.
Lemma decoded_beneficiary_range {F}(s t:state 64 F) ret (raw n bound:word 64):
code s=guest_table ->has_word s(strlit "len")n ->evaluate(decoder,s)=(Some(panSem.Return ret),t) ->
w2n raw+w2n n<=w2n bound ->w2n(raw+n2w 32)%w+27<=w2n bound.
Proof. intros C L E Fit;pose proof(successful_payload_length s t ret n C L E);rewrite frame_slot_offset by(pose proof(w2n_lt bound);lia);lia. Qed.
End Qz755.

Module Qz756.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Import Qza5.

Import list.
Import option.
Definition expression_fits (bits:N)(e:exp 64):=forall F(s:state 64 F)v,eval s e=Some v ->exists w,v=ValWord w /\w2n w<2^bits.
Lemma or_upper x y bits:0<bits ->x<2^bits ->y<2^bits ->N.lor x y<2^bits.
Proof.
intros B X Y;destruct(N.eq_dec x 0) as[->|Nx];[rewrite N.lor_0_l;exact Y|].
destruct(N.eq_dec y 0) as[->|Ny];[rewrite N.lor_0_r;exact X|].
destruct(N.eq_dec(N.lor x y)0) as[->|Nz];[lia|].
apply(proj2(N.log2_lt_pow2 (N.lor x y) bits ltac:(lia)));rewrite N.log2_lor;apply N.max_lub_lt;[apply(proj1(N.log2_lt_pow2 x bits ltac:(lia))),X|apply(proj1(N.log2_lt_pow2 y bits ltac:(lia))),Y].
Qed.
Lemma bounded_load_byte e:expression_fits 8 (LoadByte e).
Proof.
intros F s v V;cbn [eval] in V;destruct(eval s e) as[[[a]| | ]|] in V;try discriminate V.
destruct(mem_load_byte _ _ _ _) as[x|] in V;try discriminate V;injection V as <-.
exists(w2w x);split;[reflexivity|unfold w2w;rewrite w2n_n2w;pose proof(w2n_lt x) as X;change (w2n x<256) in X;rewrite N.mod_small;[exact X|change(w2n x<18446744073709551616);lia]].
Qed.
Lemma bounded_lsl e bits shift:shift<64 ->expression_fits bits e ->
expression_fits (bits+shift)(panLang.Shift ast.Lsl e (panLang.Const(n2w shift))).
Proof.
intros Small Bound F s v V;cbn [eval] in V;destruct(eval s e) as[x|] eqn:First in V;try discriminate V.
destruct(Bound F s x First) as(w & -> & Fit);change(option.OPTION_MAP ValWord (wordLang.word_sh ast.Lsl w (w2n(n2w shift:word 64)))=Some v) in V;rewrite w2n_n2w,N.mod_small in V by(change(shift<18446744073709551616);lia).
unfold wordLang.word_sh in V;change(dimindex 64) with 64 in V;rewrite (proj2(N.leb_gt _ _) Small) in V;rewrite andb_false_r in V;injection V as <-.
exists(word_lsl w shift);split;[reflexivity|unfold word_lsl;change(dimindex 64-1) with 63;destruct(N.ltb_spec 63 shift);[lia|]].
rewrite w2n_n2w,N.pow_add_r;eapply N.le_lt_trans;[apply N.mod_le;discriminate|apply N.mul_lt_mono_pos_r;[pose proof(N.pow_nonzero 2 shift ltac:(discriminate));lia|exact Fit]].
Qed.
Lemma expression_fits_widen small big e:small<=big ->expression_fits small e ->expression_fits big e.
Proof. intros Le B F s v V;destruct(B F s v V) as(w & -> & W);exists w;split;[reflexivity|eapply N.lt_le_trans;[exact W|apply N.pow_le_mono_r;lia]]. Qed.
Lemma bitwise_or_list {F}(s:state 64 F) bits es:0<bits ->List.Forall(expression_fits bits)es ->
forall ws,extra.OPT_MMAP(eval s)es=Some ws ->exists words0,ws=map ValWord words0 /\
w2n (FOLDR word_or(n2w 0) words0:word 64)<2^bits.
Proof.
intros B All;induction All as[|e es E Rest IH];intros ws V;cbn [extra.OPT_MMAP] in V.
- injection V as <-;exists [];split;[reflexivity|change(0<2^bits);pose proof(N.pow_nonzero 2 bits ltac:(discriminate));lia].
- destruct(eval s e) as[v|] eqn:Ev in V;try discriminate V;destruct(extra.OPT_MMAP(eval s)es) as[tail|] eqn:T in V;try discriminate V;injection V as <-.
destruct(E F s v Ev) as(w & -> & W);destruct(IH tail T) as(words0 & -> & Fold).
exists(w::words0);split;[reflexivity|cbn [FOLDR];unfold word_or at 1;rewrite w2n_n2w;eapply N.le_lt_trans;[apply N.mod_le;discriminate|apply or_upper;assumption]].
Qed.
Lemma bounded_or es bits:0<bits ->List.Forall(expression_fits bits)es ->expression_fits bits(Op Or es).
Proof.
intros B All F s v V;cbn [eval] in V;destruct(extra.OPT_MMAP(eval s)es) as[ws|] eqn:E in V;try discriminate V.
destruct(bitwise_or_list s bits es B All ws E) as(words0 & -> & W).
destruct(EVERY _ _) in V;try discriminate V.
assert(Ids:MAP(fun x:panSem.v 64=>match x with Val(Word w)=>w|_=>ARB end)(map ValWord words0)=words0) by(clear -words0;induction words0 as[|w ws IH];[reflexivity|cbn [MAP map ValWord];f_equal;exact IH]).
rewrite Ids in V;injection V as <-;eexists;split;[reflexivity|exact W].
Qed.
End Qz756.

Module Qz757.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Import Qza5.

Import list.
Import Qz756.
Definition split_ssz_body:=function_body guestFn_ssz_split_var_list.
Definition split_first_decl:=match declaration_named(strlit "first")split_ssz_body with Some p=>p|_=>panLang.Skip end.
Definition split_first_value:=match split_first_decl with Dec _ _ e _=>e|_=>panLang.Const(n2w 0) end.
Definition split_first_tail:=match split_first_decl with Dec _ _ _ b=>b|_=>panLang.Skip end.
Example installed_split_first:expression_fits 32 split_first_value.
Proof.
apply bounded_or;[reflexivity|].
constructor;[apply (expression_fits_widen 8 32);[lia|apply bounded_load_byte]|].
constructor;[apply (expression_fits_widen (8+8) 32);[lia|apply bounded_lsl;[reflexivity|apply bounded_load_byte]]|].
constructor;[apply (expression_fits_widen (8+16) 32);[lia|apply bounded_lsl;[reflexivity|apply bounded_load_byte]]|].
constructor;[apply (expression_fits_widen (8+24) 32);[lia|apply bounded_lsl;[reflexivity|apply bounded_load_byte]]|constructor].
Qed.
Definition split_count_tail:=match declaration_named(strlit "count")split_first_tail with Some(Dec _ _ _ q)=>q|_=>panLang.Skip end.
Definition split_array_site:=match find_binding(strlit "arr")split_count_tail with Some p=>p|_=>panLang.Skip end.
Definition split_array_mark(p:prog 64):=match p with DecCall k _ f [Panop Mul [Var Local n;panLang.Const stride]] (Dec i _ _ (Dec prev _ _ _))=>
bool_decide(k=strlit "arr")&&bool_decide(f=strlit "alloc")&&bool_decide(n=strlit "count")&&(w2n stride=?16)&&bool_decide(prev=strlit "prev")|_=>false end.
Lemma installed_split_route:unique_route [declaration_tail;seq_second;declaration_tail;seq_second] split_array_mark split_first_decl split_array_site.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem allocated_split_count {F}(start last:state 64 F):code start=guest_table ->
reached Qz1d.entry_call start split_array_site last ->
exists count,has_word last(strlit "count")count /\w2n count<1073741824.
Proof.
intros C At;destruct(recover_route _ _ _ _ _ _ installed_split_route C At) as(s & Site & q1 & u & [= <-] & D1 & q2 & v & [= <-] & Guard & q3 & w & [= <-] & D2 & q4 & z & [= <-] & Lim & _ & ->).
inversion D1;subst;inversion Guard;subst;inversion D2;subst;inversion Lim;subst.
lazymatch goal with V:eval s _=Some ?v|-_=>destruct(installed_split_first F s v V) as(first & -> & Small) end.
lazymatch goal with V:eval ?st(panLang.Shift _ _ _)=Some ?v|-_=>
assert(I:has_word st(strlit "first")first) by(unfold has_word;lazymatch goal with G:evaluate(?guard,?u)=(None,st)|-_=>rewrite(Qz3e.framed_sound (strlit "first") guard eq_refl u st _ G Logic.I);apply bind_same end);
cbn [eval] in V;rewrite I in V;injection V as <- end.
exists(word_lsr first 2);split.
- unfold has_word;lazymatch goal with E:evaluate(?guard,_)=(None,?st)|-FLOOKUP(locals ?st)_=_=>rewrite(Qz3e.framed_sound (strlit "count") guard eq_refl _ _ _ E Logic.I);apply bind_same end.
- rewrite w2n_lsr;change(w2n first/4<1073741824);change(w2n first<4294967296) in Small;lia.
Qed.
End Qz757.

Module Qz758.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Definition prior_length_address(k:mlstring):exp 64:=Op Add[loc "arr";Panop Mul[Op Sub[Var Local k;panLang.Const(n2w 1)];panLang.Const(n2w 16)];panLang.Const(n2w 8)].
Lemma prior_length_eval {F}(s:state 64 F) k arr j:has_word s(strlit "arr")arr ->has_word s k(n2w j) ->
eval s(prior_length_address k)=Some(ValWord((arr-n2w 8)+n2w(j*16))%w).
Proof.
intros A I;cbn [prior_length_address loc eval extra.OPT_MMAP];rewrite A,I.
change(Some(ValWord(arr+(((n2w j-n2w 1)*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord((arr-n2w 8)+n2w(j*16))%w)).
rewrite <-word_mul_n2w;assert(W:(arr+(((n2w j-n2w 1)*n2w 16)+(n2w 8+n2w 0)))%w=((arr-n2w 8)+n2w j*n2w 16)%w) by stack_removeProof.wring;rewrite W;reflexivity.
Qed.
Definition below_split_array {F}(s t:state 64 F) (arr:word 64):=forall a,w2n a+16<=w2n arr ->memory t a=memory s a.
Lemma prior_length_store {F}(s t:state 64 F) k e arr j:mapped s ->has_word s(strlit "arr")arr ->has_word s k(n2w j) ->
8<=w2n arr<=w2n heap_limit ->j<1073741824 ->evaluate(panLang.Store(prior_length_address k)e,s)=(None,t) ->below_split_array s t arr.
Proof.
intros M A I Range J Run;pose proof(prior_length_eval s k arr j A I) as Addr.
assert(P:w2n(arr-n2w 8)%w=w2n arr-8) by(rewrite word_sub_w2n by(apply WORD_LS;exact(proj1 Range));reflexivity).
intros a Low;apply(store_above s t (prior_length_address k) e _ (w2n arr-8) M Addr);[rewrite frame_slot_offset by(change(w2n heap_limit) with 2952790016 in Range;change(dimword 64) with 18446744073709551616;lia);lia|exact Run|lia].
Qed.
Lemma split_pointer_store {F}(s t:state 64 F) e arr j:mapped s ->has_word s(strlit "arr")arr ->has_word s(strlit "i")(n2w j) ->
w2n arr<=w2n heap_limit ->j<1073741824 ->evaluate(panLang.Store(indexed_address(strlit "arr")(strlit "i")16)e,s)=(None,t) ->below_split_array s t arr.
Proof.
intros M A I Fit J Run;intros a Low;apply(store_above s t (indexed_address(strlit "arr")(strlit "i")16) e _ (w2n arr) M (indexed_eval _ _ _ _ _ _ A I));[unfold indexed_word;rewrite word_mul_n2w,frame_slot_offset by(change(w2n heap_limit) with 2952790016 in Fit;change(dimword 64) with 18446744073709551616;lia);lia|exact Run|lia].
Qed.
End Qz758.

Module Qz759.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Definition split_after_reserve:=match split_array_site with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition split_row:=match split_after_reserve with Dec _ _ _ (Dec _ _ _ (Seq (While _ row) _))=>row|_=>panLang.Skip end.
Definition split_loop_test:=Cmp Less(loc "i")(loc "count"):exp 64.
Definition previous_length_store:=panLang.Store(prior_length_address(strlit "i"))(Op Sub[loc "o";loc "prev"]).
Definition if_previous:prog 64:=If(Cmp Less(panLang.Const(n2w 0))(loc "i"))previous_length_store panLang.Skip.
Definition put_split_pointer:=panLang.Store(indexed_address(strlit "arr")(strlit "i")16)(Op Add[loc "p";loc "o"]).
Definition split_guard:=match split_row with Dec _ _ _ (Seq g _)=>g|_=>panLang.Skip end.
Definition split_offset:=match split_row with Dec _ _ e _=>e|_=>panLang.Const(n2w 0) end.
Lemma split_row_shape:split_row=Dec(strlit "o") One split_offset(Seq split_guard(Seq if_previous(Seq put_split_pointer(Seq(panLang.Assign Local(strlit "prev")(loc "o"))(panLang.Assign Local(strlit "i")(increment(strlit "i")(n2w 1))))))).
Proof. reflexivity. Qed.
Lemma previous_write_prefix {F}(s t:state 64 F) arr j:mapped s ->has_word s(strlit "arr")arr ->has_word s(strlit "i")(n2w j) ->
8<=w2n arr<=w2n heap_limit ->j<1073741824 ->evaluate(if_previous,s)=(None,t) ->below_split_array s t arr.
Proof.
intros M A I Fit J E;unfold if_previous in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s(Cmp Less(panLang.Const(n2w 0))(loc "i"))) as[[[w]| | ]|] in E;try discriminate E.
destruct(negb _) in E;[exact(prior_length_store s t _ _ arr j M A I Fit J E)|rewrite evaluate_eqn in E;injection E as <-;intros a _;reflexivity].
Qed.
Theorem split_row_prefix {F}(s t:state 64 F) arr j:mapped s ->has_word s(strlit "arr")arr ->has_word s(strlit "i")(n2w j) ->
8<=w2n arr<=w2n heap_limit ->j<1073741824 ->evaluate(split_row,s)=(None,t) ->
below_split_array s t arr /\has_word t(strlit "i")(n2w(j+1)).
Proof.
intros M A I Fit J Run;pose proof Run as Orig;rewrite split_row_shape in Run.
destruct(normal_decl _ _ _ _ _ _ Run) as(o & last & Ov & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in Body end.
destruct(seq_done _ _ _ _ Body) as(u & Check & Rest);destruct(seq_done _ _ _ _ Rest) as(v & Maybe & R);destruct(seq_done _ _ _ _ R) as(z & Put & Bumps).
assert(Me:mapped en) by exact M.
pose proof(arithmetic_read_only_sound _ (arithmetic_functions_sound 3) split_guard eq_refl en u _ (proj1 Me) Check) as Data.
assert(Ae:has_word en(strlit "arr")arr) by(apply bind_other;[discriminate|exact A]);assert(Ie:has_word en(strlit "i")(n2w j)) by(apply bind_other;[discriminate|exact I]).
assert(Au:has_word u(strlit "arr")arr) by(unfold has_word;rewrite(Qz3e.framed_sound _ split_guard eq_refl _ _ _ Check Logic.I);exact Ae).
assert(Iu:has_word u(strlit "i")(n2w j)) by(unfold has_word;rewrite(Qz3e.framed_sound _ split_guard eq_refl _ _ _ Check Logic.I);exact Ie).
assert(Av:has_word v(strlit "arr")arr) by(unfold has_word;rewrite(Qz3e.framed_sound _ if_previous eq_refl _ _ _ Maybe Logic.I);exact Au).
assert(Iv:has_word v(strlit "i")(n2w j)) by(unfold has_word;rewrite(Qz3e.framed_sound _ if_previous eq_refl _ _ _ Maybe Logic.I);exact Iu).
pose proof(mapped_preserved _ _ _ _ Check Me) as Mu;pose proof(previous_write_prefix u v arr j Mu Au Iu Fit J Maybe) as P.
pose proof(split_pointer_store v z _ arr j (mapped_preserved _ _ _ _ Maybe Mu) Av Iv (proj2 Fit) J Put) as W.
destruct(seq_done _ _ _ _ Bumps) as(y & Prev & Next);destruct(assignment_state _ _ _ _ Prev) as(pv & Pv & ->);destruct(assignment_state _ _ _ _ Next) as(iv & Iv0 & ->).
split.
- intros a Low;change(memory z a=memory s a);rewrite W,P by exact Low;pose proof(f_equal fst Data) as D;change(memory u=memory s) in D;rewrite D;reflexivity.
- pose proof(nested_stride_sound (strlit "i") split_row 1 eq_refl s _ I) as N;rewrite Orig in N;rewrite word_add_n2w in N;exact N.
Qed.
End Qz759.

Module Qz75a.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Lemma split_guard_value {F}(s:state 64 F) j n:has_word s(strlit "i")(n2w j) ->has_word s(strlit "count")(n2w n) ->
j<=n ->n<1073741824 ->eval s split_loop_test=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros I C Le Small;cbn [split_loop_test loc eval];rewrite I,C;cbn [ValWord word_cmp];rewrite word_lt_Zs;unfold Zs.
change(INT_MIN 64) with 9223372036854775808;rewrite !w2n_n2w;repeat rewrite N.mod_small by(change(dimword 64) with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 j);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec (Z.of_N j)(Z.of_N n)),(N.ltb_spec j n);try lia;reflexivity.
Qed.
Theorem split_loop_prefix {F} arr n:forall j(s t:state 64 F),mapped s ->has_word s(strlit "arr")arr ->
has_word s(strlit "i")(n2w j) ->has_word s(strlit "count")(n2w n) ->8<=w2n arr<=w2n heap_limit ->
j<=n ->n<1073741824 ->evaluate(While split_loop_test split_row,s)=(None,t) ->below_split_array s t arr.
Proof.
intros j s;remember(clock s) as fuel;revert j s Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros j s -> t M A I C Fit J N Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite(split_guard_value s j n I C J N) in Run.
destruct(N.ltb_spec j n) as[Lt|Done] in Run.
2:{ cbn in Run;injection Run as <-;intros a _;reflexivity. }
cbn [ValWord negb] in Run;change(bool_decide((n2w 1:word 64)=n2w 0)) with false in Run;cbn [negb] in Run.
destruct(clock s=?0) eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(split_row,dec_clock s)) as[[r|]u] eqn:Row in Run.
{ pose proof(byte_flow_sound split_row eq_refl _ _ _ Row) as Flow;destruct r;try discriminate;contradiction. }
destruct(split_row_prefix (dec_clock s) u arr j M A I Fit ltac:(lia) Row) as(W & Id).
assert(Au:has_word u(strlit "arr")arr) by(unfold has_word;rewrite(Qz3e.framed_sound (strlit "arr") split_row eq_refl _ _ _ Row Logic.I);exact A).
assert(Cu:has_word u(strlit "count")(n2w n)) by(unfold has_word;rewrite(Qz3e.framed_sound (strlit "count") split_row eq_refl _ _ _ Row Logic.I);exact C).
pose proof(evaluate_clock _ _ _ _ Row) as Time;change(clock u<=clock s-1) in Time.
pose proof(IH(clock u) ltac:(lia) (j+1) u eq_refl t (mapped_preserved _ _ _ _ Row M) Au Id Cu Fit ltac:(lia) N Run) as Rest.
intros a L;exact(eq_trans(Rest a L)(W a L)).
Qed.
End Qz75a.

Module Qz75b.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Definition split_end_store:=panLang.Store(prior_length_address(strlit "count"))(Op Sub[loc "len";loc "prev"]).
Definition split_result:=panLang.Return(panLang.RStruct[loc "arr";loc "count"]).
Lemma split_after_reserve_shape:split_after_reserve=
Dec(strlit "i")One(panLang.Const(n2w 0))(Dec(strlit "prev")One(loc "first")(Seq(While split_loop_test split_row)(Seq split_end_store split_result))).
Proof. reflexivity. Qed.
Lemma split_after_reserve_prefix {F}(s t:state 64 F) ret arr n:mapped s ->
has_word s(strlit "arr")arr ->has_word s(strlit "count")(n2w n) ->8<=w2n arr<=w2n heap_limit ->n<1073741824 ->
evaluate(split_after_reserve,s)=(Some(panSem.Return ret),t) ->below_split_array s t arr.
Proof.
intros M A C Fit N Run;rewrite split_after_reserve_shape in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(i & u & [= <-] & U & ->).
destruct(returned_decl _ _ _ _ _ _ _ U) as(prev & v & P & V & ->).
lazymatch type of V with evaluate(_,?st)=_=>set(en:=st) in V end.
assert(Ae:has_word en(strlit "arr")arr) by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact A]]).
assert(Ce:has_word en(strlit "count")(n2w n)) by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact C]]).
assert(I:has_word en(strlit "i")(n2w 0)) by(apply bind_other;[discriminate|apply bind_same]).
destruct(Qz8c.seq_return_after (While split_loop_test split_row) _ _ _ _ (fun st fin r E=>byte_flow_sound (While split_loop_test split_row) eq_refl st fin (Some(panSem.Return r)) E) V) as(z & Loop & Finish).
pose proof(split_loop_prefix arr n 0 en z M Ae I Ce Fit (N.le_0_l _) N Loop) as Keep.
assert(Az:has_word z(strlit "arr")arr) by(unfold has_word;rewrite(Qz3e.framed_sound (strlit "arr") (While split_loop_test split_row) eq_refl _ _ _ Loop Logic.I);exact Ae).
assert(Cz:has_word z(strlit "count")(n2w n)) by(unfold has_word;rewrite(Qz3e.framed_sound (strlit "count") (While split_loop_test split_row) eq_refl _ _ _ Loop Logic.I);exact Ce).
destruct(return_after_store _ _ _ _ _ _ Finish) as(last & Put & End).
pose proof(prior_length_store z last _ _ arr n (mapped_preserved _ _ _ _ Loop M) Az Cz Fit N Put) as W.
unfold split_result in End;rewrite evaluate_eqn in End;cbn [evaluate_body] in End;destruct(eval last _) in End;try discriminate End;destruct(_<=?_) in End;[injection End as _ <-|discriminate End];intros a L;change(memory last a=memory s a);exact(eq_trans(W a L)(Keep a L)).
Qed.
Theorem split_allocation_prefix {F}(s t:state 64 F) ret arr n:mapped s ->heap_ptr_at s arr ->8<=w2n arr<=w2n heap_limit ->
has_word s(strlit "count")(n2w n) ->n<1073741824 ->evaluate(split_array_site,s)=(Some(panSem.Return ret),t) ->
below_split_array s t arr.
Proof.
intros M H Fit Count N Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & val & u & last & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Count in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(heap_alloc_return st u _ val (proj1 M) eq_refl Call) as(h & Hp & _ & _ & -> & Mem & _) end.
change(heap_ptr_at s h) in Hp;unfold heap_ptr_at in Hp,H;rewrite H in Hp;injection Hp as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st) in Tail end.
assert(Ce:has_word en(strlit "count")(n2w n)) by(apply bind_other;[discriminate|exact Count]).
pose proof(split_after_reserve_prefix en last ret arr n (mapped_preserved _ _ _ _ Call M) (bind_same _ _ _) Ce Fit N Tail) as W.
intros a L;change(memory last a=memory s a);rewrite W by exact L;exact(f_equal(fun mem=>mem a)Mem).
Qed.
End Qz75b.

Module Qz75c.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75b.
Definition split_first_guard:=match split_ssz_body with Seq g _=>g|_=>panLang.Skip end.
Definition split_nonempty:=match split_ssz_body with Seq _ p=>p|_=>panLang.Skip end.
Lemma split_reserve_path:prefix_target split_array_mark [] split_nonempty=Some split_array_site.
Proof. reflexivity. Qed.
Theorem installed_split_prefix {F}(start s t:state 64 F) ret arr:mapped start ->mapped s ->reached Qz1d.entry_call start split_ssz_body s ->
heap_ptr_at s arr ->8<=w2n arr<=w2n heap_limit ->evaluate(split_ssz_body,s)=(Some(panSem.Return ret),t) ->below_split_array s t arr.
Proof.
intros Ms M Site H Fit Run;pose proof(proj1 Ms) as Cs;change(evaluate(Seq split_first_guard split_nonempty,s)=(Some(panSem.Return ret),t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(split_first_guard,s)) as[r u] eqn:G in Run.
pose proof(arithmetic_read_only_sound _ (arithmetic_functions_sound 3) split_first_guard eq_refl s u r (proj1 M) G) as MG.
destruct r as[r|] in G,MG,Run.
{ injection Run as _ <-;intros a _;exact(f_equal(fun obs=>fst obs a)MG). }
assert(Su:reached Qz1d.entry_call start split_nonempty u) by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ G)]).
destruct(checked_prefix_path _ _ _ _ split_reserve_path _ _ _ _ _ Su Run) as(b & last & P & At & _ & Body).
destruct(before_mark_state _ _ _ _ _ P) as(pre & Cut & Before).
pose proof(mapped_preserved _ _ _ _ G M) as Mu.
pose proof(arithmetic_read_only_sound _ (arithmetic_functions_sound 3) (before_mark split_array_mark split_nonempty) eq_refl u pre _ (proj1 Mu) Cut) as Clean.
assert(B:memory_globals b=memory_globals s) by(exact(eq_trans(eq_sym Before)(eq_trans Clean MG))).
assert(Hb:heap_ptr_at b arr) by(unfold heap_ptr_at;rewrite(f_equal snd B:globals b=globals s);exact H).
destruct(allocated_split_count start b Cs At) as(cnt & Count & Limit).
rewrite <-(n2w_w2n cnt) in Count.
assert(Mb:mapped b) by exact(path_mapped _ _ _ _ Ms At).
pose proof(split_allocation_prefix b last ret arr (w2n cnt) Mb Hb Fit Count Limit Body) as W.
destruct(caller_path_exit_memory _ _ _ _ _ P _ _ Body) as(z & R & Out);rewrite Run in R;injection R as <-.
intros a L;rewrite(f_equal fst Out:memory t=memory last),W by exact L;exact(f_equal(fun obs=>fst obs a)B).
Qed.
End Qz75c.

Module Qz75d.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.


Definition decoder_raw_mark(p:prog 64):=match p with Seq(panLang.Store(Op Add[Var Local k;panLang.Const off])(Var Local src)) _=>
bool_decide(k=strlit "pl") &&(w2n off=?0)&&bool_decide(src=strlit "p")|_=>false end.
Definition after_raw_install:=marked_tail decoder_raw_mark decoder.
End Qz75d.

Module Qz75e.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.
Lemma nonzero_division_data {F}(s t:state 64 F) r b:code s=guest_table ->has_word s(strlit "b")b ->b<>n2w 0 ->
evaluate(function_body guestFn_udivmod,s)=(r,t) ->memory_globals t=memory_globals s.
Proof.
intros C B NZ E;rewrite division_shape,evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(Guard:evaluate(zero_divisor_guard,s)=(None,s)).
{ rewrite evaluate_eqn;cbn [zero_divisor_guard function_body guestFn_udivmod body evaluate_body eval];rewrite B.
cbn [word_cmp ValWord];rewrite(bool_decide_eq_false_2 (b=n2w 0) NZ);change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;exact(read_only_sound no_reads no_reads_sound (Seq short_dividend_guard initialize_division) eq_refl s t r C E).
Qed.
Lemma ssz_offsets_data {F}:@preserves_data F (function_body guestFn_ssz_check_offsets).
Proof. apply(arithmetic_read_only_sound _ (arithmetic_functions_sound 3) _);vm_compute;reflexivity. Qed.
Definition fixed_count_tail:=match function_body guestFn_ssz_fixed_list_count with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Theorem fixed_count_data {F}(s t:state 64 F) ret size:code s=guest_table ->has_word s(strlit "sz")size ->size<>n2w 0 ->
evaluate(function_body guestFn_ssz_fixed_list_count,s)=(Some(panSem.Return ret),t) ->memory_globals t=memory_globals s.
Proof.
intros C Size Nonzero E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & last & Args & Look & Body & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Size in Args;destruct(FLOOKUP(locals s)(strlit "len")) as[v|] eqn:L in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite C,udivmod_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of Body with evaluate(_,?entry)=_=>pose proof(nonzero_division_data entry z _ size C eq_refl Nonzero Body) as D end.
lazymatch type of Tail with evaluate(_,?st)=_=>pose proof(arithmetic_read_only_sound _ (arithmetic_functions_sound 3) fixed_count_tail eq_refl st last _ (eq_trans(evaluate_code_invariant _ _ _ _ Body) C) Tail) as Rem end.
exact(eq_trans Rem D).
Qed.
End Qz75e.

Module Qz75f.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75c Qz75d Qz75e Qz180 Qza5.
Definition width_slots {F}(s:state 64 F)(keys:list mlstring):=forall k,List.In k keys ->forall v,FLOOKUP(locals s)k=Some v ->exists w,v=ValWord w.
Definition protects_payload keys(p:prog 64):=forall F(s t:state 64 F) pl scratch,
mapped s ->has_word s(strlit "pl")pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n pl ->w2n pl+136<dimword 64 ->width_slots s keys ->
evaluate(p,s)=(None,t) ->globals t=globals s /\memory t pl=memory s pl.
Lemma payload_protects_upper keys off e:0<off<136 ->protects_payload keys(panLang.Store(increment(strlit "pl")(n2w off))e).
Proof.
intros O F s t pl scratch M Pl Sc Below Fit Words Put;split;[exact(proj2(store_keeps_bindings _ _ _ _ Put))|].
eapply(store_above s t (increment(strlit "pl")(n2w off)) e _ (w2n pl+1) M (increment_eval _ _ _ _ Pl));[rewrite frame_slot_offset by lia;lia|exact Put|lia].
Qed.
Definition offset_destination(off:N):exp 64:=if off=?0 then Var Global(strlit "ssz_offs") else Op Add[Var Global(strlit "ssz_offs");panLang.Const(n2w off)].
Lemma payload_scratch_store keys off k:off<32 ->List.In k keys ->protects_payload keys(panLang.Store(offset_destination off)(Var Local k)).
Proof.
intros Off InK F s t pl scratch M Pl Sc Below Fit Words Put;split;[exact(proj2(store_keeps_bindings _ _ _ _ Put))|].
destruct(stored_value _ _ _ _ Put) as(v & V);destruct(Words k InK v V) as(w & ->).
assert(D:eval s(offset_destination off)=Some(ValWord(scratch+n2w off)%w)).
{ unfold offset_destination;destruct(N.eqb_spec off 0) as[->|Nz];[rewrite(proj1 WORD_ADD_0);exact Sc|].
cbn [eval extra.OPT_MMAP];rewrite Sc;change(Some(ValWord(scratch+(n2w off+n2w 0))%w)=Some(ValWord(scratch+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
apply(store_scalar_other _ _ _ _ _ _ D V Put);intro Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by lia;lia.
Qed.
Lemma payload_readonly keys p:arithmetic_read_only (arithmetic_reader 5) p=true ->protects_payload keys p.
Proof. intros H F s t pl scratch M _ _ _ _ _ E;pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) p H s t None(proj1 M)E) as Eq;split;[exact(f_equal snd Eq)|exact(f_equal(fun obs=>fst obs pl)Eq)]. Qed.
Lemma payload_prefix_seq keys x y:(forall k,Qz3e.framed k x=true) ->protects_payload keys x ->protects_payload keys y ->protects_payload keys(Seq x y).
Proof.
intros Frame X Y F s t pl scratch M P Sc Before Fit W E;destruct(seq_done _ _ _ _ E) as(u & H & T).
destruct(X F s u pl scratch M P Sc Before Fit W H) as(G & Mem).
assert(L:forall k,FLOOKUP(locals u)k=FLOOKUP(locals s)k) by(intro k;exact(Qz3e.framed_sound k x(Frame k)_ _ _ H Logic.I)).
assert(Pu:has_word u(strlit "pl")pl) by(unfold has_word;rewrite L;exact P).
assert(Wu:width_slots u keys) by(intros k K v;rewrite L;apply W,K).
destruct(Y F u t pl scratch (mapped_preserved _ _ _ _ H M) Pu ltac:(rewrite G;exact Sc) Before Fit Wu T) as(Gt & M2);split;congruence.
Qed.
Lemma payload_prefix_declare keys k sh op args body:k<>strlit "pl" ->protects_payload(k::keys)body ->
protects_payload keys(Dec k sh (Op op args)body).
Proof.
intros Diff Inner F s t pl scratch M P Sc Below Fit W E;destruct(normal_decl _ _ _ _ _ _ E) as(v & u & Ev & Body & ->).
destruct(op_returns_word s op args v Ev) as(w & ->).
assert(Wb:width_slots (set_var k(ValWord w)s)(k::keys)).
{ intros nm [<-|InK] v V;cbn [locals set_var set_locals] in V;rewrite FLOOKUP_UPDATE in V.
- destruct(decide(k=k)) in V;[injection V as <-;exists w;reflexivity|congruence].
- destruct(decide(k=nm)) as[->|Ne];[injection V as <-;eauto|exact(W nm InK v V)]. }
exact(Inner F (set_var k (ValWord w)s) u pl scratch M (bind_other _ _ _ _ _ Diff P) Sc Below Fit Wb Body).
Qed.
Definition payload_split_mark:=binding_name "txs".
Definition raw_to_split:=before_mark payload_split_mark after_raw_install.
Theorem payload_kept_to_split:protects_payload [] raw_to_split.
Proof.
repeat first[apply payload_prefix_seq;[intro;reflexivity| |]|apply payload_prefix_declare;[discriminate|]|
apply payload_protects_upper;lia|
apply(payload_scratch_store _ 0);[lia|cbn;auto]|apply(payload_scratch_store _ 8);[lia|cbn;auto]|
apply(payload_scratch_store _ 16);[lia|cbn;auto]|apply(payload_scratch_store _ 24);[lia|cbn;auto]|
apply payload_readonly;vm_compute;reflexivity].
Qed.
End Qz75f.

Module Qz760.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75c Qz75d Qz75e Qz180 Qza5.
Definition positive_payload_stores(p:prog 64):=forall F(s t:state 64 F)pl ret,mapped s ->has_word s(strlit "pl")pl ->
w2n pl+136<dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl /\memory t pl=memory s pl.
Lemma payload_return_base:positive_payload_stores(panLang.Return(loc "pl")).
Proof. intros F s t pl ret M P Fit E;pose proof(returned_expression _ _ _ _ E) as V;change(FLOOKUP(locals s)(strlit "pl")=Some ret) in V;rewrite P in V;injection V as <-;apply return_local_state in E;subst;auto. Qed.
Lemma payload_upper_step {F} off e(s t:state 64 F)pl:mapped s ->has_word s(strlit "pl")pl ->0<off<136 ->w2n pl+136<dimword 64 ->
evaluate(panLang.Store(increment(strlit "pl")(n2w off))e,s)=(None,t) ->has_word t(strlit "pl")pl /\memory t pl=memory s pl.
Proof.
intros M P O Fit Put;split;[unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Put));exact P|].
apply(store_above s t (increment(strlit "pl")(n2w off)) e _ (w2n pl+1) M (increment_eval _ _ _ _ P));[rewrite frame_slot_offset by lia;lia|exact Put|lia].
Qed.
Lemma payload_upper_cons off e p:0<off<136 ->positive_payload_stores p ->
positive_payload_stores(Seq(panLang.Store(increment(strlit "pl")(n2w off))e)p).
Proof.
intros Off Tail F s t pl ret M P Fit E;destruct(return_after_store _ _ _ _ _ _ E) as(u & Put & End).
destruct(payload_upper_step off e s u pl M P Off Fit Put) as(Pu & W).
destruct(Tail F u t pl ret (mapped_preserved _ _ _ _ Put M) Pu Fit End);split;congruence.
Qed.
Definition after_fixed_count:=match find_binding(strlit "nwd")(function_body guestFn_decode_payload) with Some(DecCall _ _ _ _ p)=>p|_=>panLang.Skip end.
Example installed_payload_upper:positive_payload_stores after_fixed_count.
Proof. repeat first[apply payload_upper_cons;[lia|]|apply payload_return_base]. Qed.
Definition payload_after_split:=match find_binding(strlit "txs")(function_body guestFn_decode_payload) with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Lemma payload_after_split_safe:positive_payload_stores payload_after_split.
Proof.
intros F s t pl ret M P Fit E;destruct(return_after_store _ _ _ _ _ _ E) as(u & Put & Rest);destruct(return_after_store _ _ _ _ _ _ Rest) as(v & Put2 & Bind).
destruct(payload_upper_step 32 _ s u pl M P ltac:(lia) Fit Put) as(Pu & Wu);pose proof(mapped_preserved _ _ _ _ Put M) as Mu.
destruct(payload_upper_step 40 _ u v pl Mu Pu ltac:(lia) Fit Put2) as(Pv & Wv);pose proof(mapped_preserved _ _ _ _ Put2 Mu) as Mv.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind) as(vs & pc & ls & rt & val & z & last & Args & Look & Body & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(function_body guestFn_ssz_fixed_list_count,One))) by(vm_compute;reflexivity).
cbn [extra.OPT_MMAP] in Args;let e:=match type of Args with context[eval v ?e]=>e end in destruct(eval v e) as[x|] eqn:X in Args;[|discriminate Args];injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Mv),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(fixed_count_data st z val (n2w 44) (proj1 Mv) eq_refl ltac:(discriminate) Body) as MG end.
set(bound:=set_var (strlit "nwd") val (set_locals(locals v) z)).
change(evaluate(after_fixed_count,bound)=(Some(panSem.Return ret),last)) in Tail.
assert(Mb:mapped bound) by exact(mapped_preserved _ _ _ _ Body Mv).
assert(Pb:has_word bound(strlit "pl")pl) by(apply bind_other;[discriminate|exact Pv]).
destruct(installed_payload_upper F bound last pl ret Mb Pb Fit Tail) as(Eq & W).
split;[exact Eq|change(memory last pl=memory s pl);rewrite W;change(memory z pl=memory s pl);rewrite(f_equal fst MG:memory z=memory v);congruence].
Qed.
End Qz760.

Module Qz761.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Definition payload_split_binding:=match find_binding(strlit "txs")(function_body guestFn_decode_payload) with Some p=>p|_=>panLang.Skip end.
Example payload_split_point:prefix_target payload_split_mark [strlit "pl"] after_raw_install=Some payload_split_binding.
Proof. reflexivity. Qed.
Theorem payload_keeps_base {F}(start s t:state 64 F) pl scratch hp ret:mapped start ->
reached Qz1d.entry_call start after_raw_install s ->has_word s(strlit "pl")pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n pl ->heap_ptr_at s hp ->w2n pl+136<=w2n hp ->w2n hp<=w2n heap_limit ->
evaluate(after_raw_install,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl /\memory t pl=memory s pl.
Proof.
intros M Site Pl Sc Below H Room Fit E;pose proof(path_mapped _ _ _ _ M Site) as Ms.
destruct(checked_prefix_path _ _ _ _ payload_split_point _ _ _ _ _ Site E) as(b & last & Path & R & Slots & Run).
destruct(before_mark_state _ _ _ _ _ Path) as(pre & Cut & Data).
assert(Small:w2n pl+136<dimword 64) by(pose proof(w2n_lt hp);lia).
destruct(payload_kept_to_split F s pre pl scratch Ms Pl Sc Below Small ltac:(intros k Bad;contradiction) Cut) as(G & W).
pose proof(f_equal fst Data) as Mem;pose proof(f_equal snd Data) as Gl;change(memory pre=memory b) in Mem;change(globals pre=globals b) in Gl.
assert(Hb:heap_ptr_at b hp) by(unfold heap_ptr_at;rewrite <-Gl,G;exact H).
assert(Pb:has_word b(strlit "pl")pl) by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact Pl).
pose proof(path_mapped _ _ _ _ M R) as Mb.
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ R Run) as(vs & pc & ls & rt & val & z & last2 & Args & Look & Visit & Call & Rc & Body).
assert(Fn:FLOOKUP guest_table(strlit "ssz_split_var_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One)],(split_ssz_body,Comb[One;One]))) by(vm_compute;reflexivity).
rewrite(proj1 Mb) in Look;pose proof(Qz1a0.lookup_body _ _ _ _ _ _ _ _ Fn Look) as Eq;subst pc.
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(installed_split_prefix start st z val hp M Mb Visit Hb ltac:(lia) Call pl ltac:(lia)) as Keep end.
lazymatch type of Body with evaluate(_,?bound)=_=>assert(P:has_word bound(strlit "pl")pl) by(apply bind_other;[discriminate|exact Pb]);destruct(payload_after_split_safe F bound last2 pl ret (path_mapped _ _ _ _ M Rc) P Small Body) as(Out & End) end.
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Run) as(final & Run2 & D);rewrite E in Run2;injection Run2 as <-.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs2 & pc2 & ls2 & rt2 & v2 & z2 & last3 & Args2 & Look2 & Call2 & Body2 & ->).
rewrite Args in Args2;injection Args2 as <-;rewrite(proj1 Mb),Look in Look2;injection Look2 as <- <- <-.
rewrite Call in Call2;injection Call2 as <- <-;rewrite Body in Body2;injection Body2 as <-.
split;[exact Out|pose proof(f_equal fst D) as Dt;change(memory t=memory last2) in Dt;rewrite Dt;rewrite End;change(memory z pl=memory s pl);rewrite Keep;change(memory b pl=memory s pl);rewrite <-Mem;exact W].
Qed.
End Qz761.

Module Qz762.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75e Qz180 Qza5.
Import Qz761 Qz75d Qz75c.
Theorem returned_payload_pointer {F}(start s t:state 64 F) raw pl scratch ret:mapped start ->reached Qz1d.entry_call start (function_body guestFn_decode_payload) s ->
has_word s(strlit "p")raw ->heap_ptr_at s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n pl ->w2n pl<=w2n heap_limit ->
evaluate(function_body guestFn_decode_payload,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl /\memory t pl=panSem.Word raw.
Proof.
intros M Site P Hp Sc Below Fit E;pose proof(path_mapped _ _ _ _ M Site) as Ms.
set(tail:=match function_body guestFn_decode_payload with Seq _ q=>q|_=>panLang.Skip end).
change(evaluate(Seq payload_length_gate tail,s)=(Some(panSem.Return ret),t)) in E.
destruct(returning_sequence payload_length_gate tail s t ret eq_refl E) as(a & Gate & Rest).
pose proof(arithmetic_read_only_sound _ (arithmetic_functions_sound 3) payload_length_gate eq_refl s a _ (proj1 Ms) Gate) as Data.
assert(Sa:reached Qz1d.entry_call start tail a) by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Gate)]).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ Sa Rest) as(vs & pc & ls & rt & val & z & end_ & Args & Look & Visit & Alloc & Bound & Stores).
injection Args as <-;pose proof(mapped_preserved _ _ _ _ Gate Ms) as Ma.
unfold lookup_code in Look;rewrite(proj1 Ma),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(heap_alloc_return st z (n2w 136) val (proj1 Ma) eq_refl Alloc) as(h & Ptr & Room & Lim & -> & Mem & G) end.
change(heap_ptr_at a h) in Ptr;unfold heap_ptr_at in Ptr,Hp;rewrite(f_equal snd Data:globals a=globals s),Hp in Ptr;injection Ptr as <-.
specialize(Room Fit);change(w2n pl+136<=w2n(heap_next pl(n2w 136))) in Room.
lazymatch type of Stores with evaluate(_,?st)=_=>set(b:=st) in Stores,Bound end.
assert(Pl:has_word b(strlit "pl")pl) by apply bind_same.
assert(Raw:has_word b(strlit "p")raw) by(apply bind_other;[discriminate|change(has_word a(strlit "p")raw);unfold has_word;rewrite(Qz3e.framed_sound (strlit "p") payload_length_gate eq_refl _ _ _ Gate Logic.I);exact P]).
destruct(return_after_store _ _ _ _ _ _ Stores) as(u & Put & End).
pose proof(increment_eval b (strlit "pl") pl (n2w 0) Pl) as Dest;rewrite(proj1 WORD_ADD_0) in Dest.
destruct(stored_word b u _ (loc "p") pl raw Dest Raw Put) as(_ & Cell & _).
destruct(store_keeps_bindings _ _ _ _ Put) as(L & G2).
assert(Pu:has_word u(strlit "pl")pl) by(unfold has_word;rewrite L;exact Pl).
assert(Gu:globals u=globals s |+ (strlit "heap_ptr",ValWord(heap_next pl(n2w 136)))) by(rewrite G2;change(globals b) with(globals z);rewrite G;change(globals a |+ (strlit "heap_ptr",ValWord(heap_next pl(n2w 136)))=globals s |+ (strlit "heap_ptr",ValWord(heap_next pl(n2w 136))));rewrite (f_equal snd Data:globals a=globals s);reflexivity).
assert(Su:reached Qz1d.entry_call start after_raw_install u) by(eapply reached_child;[exact Bound|exact(seq_right_run _ _ _ _ Put)]).
destruct(payload_keeps_base start u end_ pl scratch (heap_next pl(n2w 136)) ret M Su Pu ltac:(rewrite Gu,FLOOKUP_UPDATE;exact Sc) Below ltac:(unfold heap_ptr_at;rewrite Gu,FLOOKUP_UPDATE;reflexivity) Room Lim End) as(Rv & W).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Rest) as(args2 & body2 & loc2 & sh2 & val2 & end2 & final & Args2 & Look2 & Call2 & Tail2 & ->).
injection Args2 as <-;unfold lookup_code in Look2;rewrite(proj1 Ma),alloc_lookup_fields in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as BP LS RT;subst body2 loc2 sh2|discriminate Look2].
rewrite Alloc in Call2;injection Call2 as <- <-;unfold b in Stores;rewrite Stores in Tail2;injection Tail2 as <-;split;[exact Rv|change(memory end_ pl=panSem.Word raw);rewrite W;exact Cell].
Qed.
End Qz762.

Module Qz763.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qzd Qz29e.
Lemma normal_ssz_failure_guard {F}(s t:state 64 F) g err:code s=guest_table ->
evaluate(If g (discard "ssz_fail" [panLang.Const err]) panLang.Skip,s)=(None,t) ->
eval s g=Some(ValWord(n2w 0)).
Proof.
intros C G;rewrite evaluate_eqn in G;cbn [evaluate_body] in G.
destruct(eval s g) as[[[w]| | ]|] eqn:Test in G;try discriminate G.
destruct(decide(w=n2w 0)) as[->|NZ];[exact Test|].
rewrite(bool_decide_eq_false_2 _ NZ) in G.
destruct(ordinary_call_exit _ _ _ _ _ G Logic.I) as(vs & pc & ls & rt & val & z & Args & Look & Body & _).
assert(Fn:FLOOKUP guest_table(strlit "ssz_fail")=Some([(strlit "code",One)],(function_body guestFn_ssz_fail,One))) by(vm_compute;reflexivity).
rewrite C in Look;pose proof(Qz1a0.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
exfalso;eapply ssz_failure_never_returns;exact Body.
Qed.
Lemma offset_end_cell {F}(s t:state 64 F) offs fixed ret:code s=guest_table ->
has_word s(strlit "offs")offs ->has_word s(strlit "fixed")fixed ->
evaluate(offset_end,s)=(Some(panSem.Return ret),t) ->memory s offs=panSem.Word fixed.
Proof.
intros C O Fv E.
set(g:=Cmp NotEqual (panLang.Load One(loc "offs"))(loc "fixed"):exp 64).
change(evaluate(Seq(If g(discard "ssz_fail"[panLang.Const(n2w 12)]) panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t)) in E.
destruct(returning_sequence (If g(discard "ssz_fail"[panLang.Const(n2w 12)]) panLang.Skip) _ _ _ _ eq_refl E) as(u & Gate & _).
pose proof(normal_ssz_failure_guard _ _ _ _ C Gate) as Test.
destruct(eval s(panLang.Load One(loc "offs"))) as[[[w]| | ]|] eqn:Read.
2-4:change(match eval s(panLang.Load One(loc "offs")) with Some(Val(Word w))=>match eval s(loc "fixed") with Some(Val(Word y))=>Some(ValWord(if word_cmp NotEqual w y then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(ValWord(n2w 0:word 64))) in Test;rewrite Read in Test;discriminate Test.
- pose proof(unequal_guard_false s _ _ _ Read Test) as Eq;change(has_word s(strlit "fixed")w) in Eq;unfold has_word in Eq,Fv;rewrite Fv in Eq;injection Eq as <-.
exact(read_cell_word s (loc "offs") offs fixed O Read).
Qed.
Import Qz387 Qz8c.
Definition checked_offset_loop:=While (Cmp Less(loc "i")(loc "n")) offset_step.
Theorem checked_first_ssz_offset {F}(s t:state 64 F) offs fixed n ret:code s=guest_table ->
has_word s(strlit "offs")offs ->has_word s(strlit "fixed")fixed ->has_word s(strlit "n")n ->n<>n2w 0 ->
evaluate(offsets,s)=(Some(panSem.Return ret),t) ->memory s offs=panSem.Word fixed.
Proof.
intros C O Fix N NZ E.
change(evaluate(Seq offset_prefix (Dec(strlit "i") One(panLang.Const(n2w 0))(Seq checked_offset_loop offset_end)),s)=(Some(panSem.Return ret),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(G:evaluate(offset_prefix,s)=(None,s)).
{ change(evaluate(If(Cmp Equal(loc "n")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip,s)=(None,s));rewrite evaluate_eqn;cbn [evaluate_body eval loc];rewrite N;cbn [word_cmp ValWord];rewrite(bool_decide_eq_false_2 _ NZ);change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite G in E;destruct(returned_decl _ _ _ _ _ _ _ E) as(v & last & Init & Run & _).
set(en:=set_var(strlit "i") v s) in Run.
assert(No:@return_spec F (fun _=>False) checked_offset_loop) by(apply while_return_spec;intros a b w R;exact(ordinary_or_raise_sound offset_step eq_refl _ _ _ R)).
destruct(seq_return_after _ _ _ _ _ No Run) as(u & Loop & Tail).
assert(Cu:code u=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Loop) C)).
assert(Still:forall k,Qz3e.framed k checked_offset_loop=true ->FLOOKUP(locals u)k=FLOOKUP(locals en)k) by(intros k Q;exact(Qz3e.framed_sound _ _ Q _ _ _ Loop Logic.I)).
assert(Ou:has_word u(strlit "offs")offs) by(unfold has_word;rewrite Still by reflexivity;apply bind_other;[discriminate|exact O]).
assert(Fu:has_word u(strlit "fixed")fixed) by(unfold has_word;rewrite Still by reflexivity;apply bind_other;[discriminate|exact Fix]).
pose proof(offset_end_cell _ _ _ _ _ Cu Ou Fu Tail) as Cell.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 3) checked_offset_loop eq_refl en u _ C Loop) as Data.
rewrite(f_equal fst Data:memory u=memory s) in Cell;exact Cell.
Qed.
End Qz763.

Module Qz764.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qzd Qz29e.
Import Qz763.
Definition range_guard:exp 64:=Cmp NotEqual(panLang.Const(n2w 0))(Op Or[Cmp Lower(loc "o")(loc "fixed");Cmp Lower(loc "len")(loc "o")]).
Lemma passed_offset_range {F}(s:state 64 F) o fixed len:has_word s(strlit "o")o ->has_word s(strlit "fixed")fixed ->
has_word s(strlit "len")len ->eval s range_guard=Some(ValWord(n2w 0)) ->w2n fixed<=w2n o<=w2n len.
Proof.
intros O Fix L Test;cbn [range_guard loc eval extra.OPT_MMAP] in Test;rewrite O,Fix,L in Test;cbn [ValWord word_cmp] in Test;rewrite !word_lo_w2n in Test.
destruct(N.ltb_spec(w2n o)(w2n fixed)),(N.ltb_spec(w2n len)(w2n o));try discriminate Test;lia.
Qed.
Definition after_offset_range:=match offset_step with Dec _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Theorem checked_offset_row {F}(s t:state 64 F) offs i fixed len:code s=guest_table ->has_word s(strlit "offs")offs ->
has_word s(strlit "i")i ->has_word s(strlit "fixed")fixed ->has_word s(strlit "len")len ->
evaluate(offset_step,s)=(None,t) ->exists o,memory s(indexed_word offs i 8)=panSem.Word o /\w2n fixed<=w2n o<=w2n len.
Proof.
intros C O I Fix L E.
change(evaluate(Dec(strlit "o") One (panLang.Load One(indexed_address(strlit "offs")(strlit "i")8))(Seq(If range_guard(discard "ssz_fail"[panLang.Const(n2w 10)]) panLang.Skip)after_offset_range),s)=(None,t)) in E.
destruct(normal_decl _ _ _ _ _ _ E) as(v & last & Read & Run & _).
destruct(scalar_load_word _ _ _ Read) as(o & ->);pose proof(indexed_eval _ _ _ _ _ 8 O I) as Addr.
destruct(seq_done _ _ _ _ Run) as(u & Gate & _).
set(en:=set_var(strlit "o")(ValWord o)s) in Gate.
pose proof(normal_ssz_failure_guard en u range_guard (n2w 10) C Gate) as Good.
assert(Fen:has_word en(strlit "fixed")fixed) by(apply bind_other;[discriminate|exact Fix]).
assert(Len:has_word en(strlit "len")len) by(apply bind_other;[discriminate|exact L]).
exists o;split;[exact(read_cell_word _ _ _ _ Addr Read)|exact(passed_offset_range en o fixed len ltac:(apply bind_same) Fen Len Good)].
Qed.
End Qz764.

Module Qz765.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qzd Qz29e.
Import Qz763.
Import Qz764 Qz387 Qz8c.
Lemma offset_guard_value {F}(s:state 64 F) j n:has_word s(strlit "i")(n2w j) ->has_word s(strlit "n")(n2w n) ->
j<=n ->n<1073741824 ->eval s (Cmp Less(loc "i")(loc "n"))=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros I C Le Small;cbn [loc eval];rewrite I,C;cbn [ValWord word_cmp];rewrite word_lt_Zs;unfold Zs.
change(INT_MIN 64) with 9223372036854775808;rewrite !w2n_n2w;repeat rewrite N.mod_small by(change(dimword 64) with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 j);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec (Z.of_N j)(Z.of_N n)),(N.ltb_spec j n);try lia;reflexivity.
Qed.
Definition offset_in_range {F}(s:state 64 F) (offs fixed len:word 64) k:=exists o,memory s(indexed_word offs(n2w k)8)=panSem.Word o /\w2n fixed<=w2n o<=w2n len.
Theorem offset_loop_ranges {F} offs fixed len n k:forall j(s t:state 64 F),code s=guest_table ->
has_word s(strlit "offs")offs ->has_word s(strlit "fixed")fixed ->has_word s(strlit "len")len ->has_word s(strlit "n")(n2w n) ->
has_word s(strlit "i")(n2w j) ->j<=k<n ->n<1073741824 ->evaluate(checked_offset_loop,s)=(None,t) ->offset_in_range s offs fixed len k.
Proof.
intros j s;remember(clock s) as fuel;revert j s Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros j s -> t C O Fix L N I Bounds Small Run.
unfold checked_offset_loop in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite(offset_guard_value s j n I N ltac:(lia) Small),(proj2(N.ltb_lt j n) ltac:(lia)) in Run.
cbn [ValWord negb] in Run;change(bool_decide((n2w 1:word 64)=n2w 0)) with false in Run;cbn [negb] in Run.
destruct(clock s=?0) eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(offset_step,dec_clock s)) as[[r|]u] eqn:Row in Run.
{ pose proof(ordinary_or_raise_sound offset_step eq_refl _ _ _ Row) as Flow;destruct r;try discriminate Run;contradiction. }
destruct(N.eq_dec j k) as[->|Later];[exact(checked_offset_row (dec_clock s) u offs (n2w k) fixed len C O I Fix L Row)|].
assert(Stay:forall key,Qz3e.framed key offset_step=true ->FLOOKUP(locals u)key=FLOOKUP(locals s)key) by(intros key Q;exact(Qz3e.framed_sound _ _ Q _ _ _ Row Logic.I)).
assert(Id:has_word u(strlit "i")(n2w(j+1))) by(pose proof(nested_stride_sound (strlit "i") offset_step 1 eq_refl (dec_clock s) _ I) as Inc;rewrite Row,word_add_n2w in Inc;exact Inc).
pose proof(evaluate_clock _ _ _ _ Row) as Time;change(clock u<=clock s-1) in Time.
assert(Cu:code u=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Row) C)).
assert(Transfer:forall key w,Qz3e.framed key offset_step=true ->has_word s key w ->has_word u key w) by(intros key w Frame;unfold has_word;rewrite(Stay key Frame);auto).
destruct(IH(clock u) ltac:(lia) (j+1) u eq_refl t Cu (Transfer (strlit "offs") _ eq_refl O) (Transfer (strlit "fixed") _ eq_refl Fix) (Transfer (strlit "len") _ eq_refl L) (Transfer (strlit "n") _ eq_refl N) Id ltac:(lia) Small Run) as(o & Read & Range).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 3) offset_step eq_refl (dec_clock s) u _ C Row) as D;exists o;split;[rewrite <-(f_equal fst D:memory u=memory s);exact Read|exact Range].
Qed.
End Qz765.

Module Qz766.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qzd Qz29e.
Import Qz763.
Import Qz764 Qz387 Qz8c.
Import Qz765.
Theorem installed_ssz_offset_range {F}(s t:state 64 F) offs fixed len n k ret:code s=guest_table ->
has_word s(strlit "offs")offs ->has_word s(strlit "fixed")fixed ->has_word s(strlit "len")len ->has_word s(strlit "n")(n2w n) ->k<n ->n<1073741824 ->
evaluate(offsets,s)=(Some(panSem.Return ret),t) ->offset_in_range s offs fixed len k.
Proof.
intros C O Fix L N K Small E.
assert(NZ:(n2w n:word 64)<>n2w 0) by(intro Eq;apply(f_equal w2n) in Eq;rewrite w2n_n2w,N.mod_small in Eq by(change(n<18446744073709551616);lia);change(n=0) in Eq;lia).
change(evaluate(Seq offset_prefix (Dec(strlit "i") One(panLang.Const(n2w 0))(Seq checked_offset_loop offset_end)),s)=(Some(panSem.Return ret),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(G:evaluate(offset_prefix,s)=(None,s)).
{ change(evaluate(If(Cmp Equal(loc "n")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip,s)=(None,s));rewrite evaluate_eqn;cbn [evaluate_body eval loc];rewrite N;cbn [word_cmp ValWord];rewrite(bool_decide_eq_false_2 _ NZ);change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite G in E;destruct(returned_decl _ _ _ _ _ _ _ E) as(v & last & Init & Run & _).
set(en:=set_var(strlit "i") v s) in Run.
assert(No:@return_spec F (fun _=>False) checked_offset_loop) by(apply while_return_spec;intros a b w R;exact(ordinary_or_raise_sound offset_step eq_refl _ _ _ R)).
destruct(seq_return_after _ _ _ _ _ No Run) as(u & Loop & Tail).
injection Init as <-.
assert(Pass:forall key w,key<>strlit "i" ->has_word s key w ->has_word (set_var(strlit "i")(ValWord(n2w 0))s) key w) by(intros key w Ne H;apply bind_other;congruence).
exact(offset_loop_ranges offs fixed len n k 0 en u C (Pass (strlit "offs") offs ltac:(discriminate) O) (Pass (strlit "fixed") fixed ltac:(discriminate) Fix) (Pass (strlit "len") len ltac:(discriminate) L) (Pass (strlit "n") (n2w n) ltac:(discriminate) N) ltac:(apply bind_same) ltac:(lia) Small Loop).
Qed.
Theorem first_ssz_slice_fits {F}(s t:state 64 F) offs fixed len n ret (base high:word 64):code s=guest_table ->
has_word s(strlit "offs")offs ->has_word s(strlit "fixed")fixed ->has_word s(strlit "len")len ->has_word s(strlit "n")(n2w n) ->1<n<1073741824 ->
evaluate(offsets,s)=(Some(panSem.Return ret),t) ->w2n base+w2n len<=w2n high ->
exists lo hi,memory s offs=panSem.Word lo /\memory s(offs+n2w 8)%w=panSem.Word hi /\lo=fixed /\
w2n(base+lo)%w+w2n(hi-lo)%w<=w2n high.
Proof.
intros C O Fix L N Count E Fit.
assert(NZ:(n2w n:word 64)<>n2w 0) by(intro Eq;apply(f_equal w2n) in Eq;rewrite w2n_n2w,N.mod_small in Eq by(change(n<18446744073709551616);lia);change(n=0) in Eq;lia).
pose proof(checked_first_ssz_offset s t offs fixed (n2w n) ret C O Fix N NZ E) as First.
destruct(installed_ssz_offset_range s t offs fixed len n 1 ret C O Fix L N ltac:(lia) ltac:(lia) E) as(hi & Read & Range).
exists fixed,hi;split;[exact First|];split;[exact Read|];split;[reflexivity|].
rewrite word_sub_w2n by(apply WORD_LS;lia);unfold word_add;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt high);lia);lia.
Qed.
End Qz766.

Module Qz767.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qzd Qz29e.
Import Qz763.
Import Qz764 Qz387 Qz8c.
Import Qz765.
Import Qz766.
Theorem checked_slice_at_caller {F}(s t:state 64 F) args offs fixed len n (base high:word 64):code s=guest_table ->
extra.OPT_MMAP(eval s)args=Some[ValWord offs;ValWord(n2w n);ValWord fixed;ValWord len] ->1<n<1073741824 ->
evaluate(discard "ssz_check_offsets" args,s)=(None,t) ->w2n base+w2n len<=w2n high ->
exists hi,memory t offs=panSem.Word fixed /\memory t(offs+n2w 8)%w=panSem.Word hi /\w2n(base+fixed)%w+w2n(hi-fixed)%w<=w2n high.
Proof.
intros C A Count Run Fit;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & sh & val & z & Args & Look & Call & _ & ->).
rewrite A in Args;injection Args as <-;unfold lookup_code in Look;rewrite C,offsets_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls sh|discriminate Look].
lazymatch type of Call with evaluate(_,?x)=_=>set(en:=x) in * end.
destruct(first_ssz_slice_fits en z offs fixed len n val base high C eq_refl eq_refl eq_refl eq_refl Count Call Fit) as(lo & hi & First & Second & -> & Bound).
pose proof(ssz_offsets_data en z _ C Call) as Data;exists hi;change(memory z offs=panSem.Word fixed /\memory z(offs+n2w 8)%w=panSem.Word hi /\w2n(base+fixed)%w+w2n(hi-fixed)%w<=w2n high);rewrite(f_equal fst Data:memory z=memory en);tauto.
Qed.
End Qz767.

Module Qz768.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Definition payload_args:list(exp 64):=[Op Add [loc "np";loc "o_pl"];Op Sub [loc "o_vh";loc "o_pl"]].
Definition install_payload:=panLang.Store(increment(strlit "si")(n2w 0))(loc "pl").
Definition input_fields:=match find_binding(strlit "pl")(function_body guestFn_decode_stateless_input) with Some(DecCall _ _ _ _ (Seq _ q))=>q|_=>panLang.Skip end.
Definition input_payload_binding:=DecCall(strlit "pl") One (strlit "decode_payload") payload_args (Seq install_payload input_fields).
End Qz768.

Module Qz769.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Definition payload_offsets_site:=match prefix_target (fun p=>match p with Dec k _ _ _=>bool_decide(k=strlit "o_rq")|_=>false end) [] (function_body guestFn_decode_stateless_input) with Some(Dec _ _ _ q)=>q|_=>panLang.Skip end.
Definition request_offset_prefix:=before_mark(binding_name "pl")payload_offsets_site.
Definition put_offset off key:=panLang.Store(offset_destination off)(Var Local key).
Definition check_request_offsets:=discard "ssz_check_offsets"[Var Global(strlit "ssz_offs");panLang.Const(n2w 3);panLang.Const(n2w 44);loc "nlen"].
Lemma request_table_shape:request_offset_prefix=Seq(put_offset 0(strlit "o_pl"))(Seq(put_offset 8(strlit "o_vh"))(Seq(put_offset 16(strlit "o_rq"))(Seq check_request_offsets panLang.Skip))).
Proof. reflexivity. Qed.
Lemma put_table_word {F}(s t:state 64 F) off key scratch w:
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->has_word s key w ->evaluate(put_offset off key,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\memory t(scratch+n2w off)%w=panSem.Word w /\
(forall a,a<>(scratch+n2w off)%w ->memory t a=memory s a).
Proof.
intros Sc V Put;assert(A:eval s(offset_destination off)=Some(ValWord(scratch+n2w off)%w)).
{ unfold offset_destination;destruct(N.eqb_spec off 0) as[->|Nz];[rewrite(proj1 WORD_ADD_0);exact Sc|].
cbn [eval extra.OPT_MMAP];rewrite Sc;change(Some(ValWord(scratch+(n2w off+n2w 0))%w)=Some(ValWord(scratch+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(store_keeps_bindings _ _ _ _ Put) as(L & G);destruct(stored_word s t _ (Var Local key) _ _ A V Put) as(_ & Read & Other);tauto.
Qed.
Theorem checked_request_payload {F}(s t:state 64 F) scratch lo hi rq n base (limit:word 64):
code s=guest_table ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
has_word s(strlit "o_pl")lo ->has_word s(strlit "o_vh")hi ->has_word s(strlit "o_rq")rq ->has_word s(strlit "nlen")n ->
w2n scratch+16<dimword 64 ->w2n base+w2n n<=w2n limit ->
evaluate(request_offset_prefix,s)=(None,t) ->lo=n2w 44 /\w2n(base+lo)%w+w2n(hi-lo)%w<=w2n limit.
Proof.
intros C Sc Lo Hi Rq Len Room Fits E;rewrite request_table_shape in E.
destruct(seq_done _ _ _ _ E) as(a & S0 & T0);destruct(seq_done _ _ _ _ T0) as(b & S1 & T1);destruct(seq_done _ _ _ _ T1) as(c & S2 & T2);destruct(seq_done _ _ _ _ T2) as(d & Check & _).
destruct(put_table_word _ _ _ _ _ _ Sc Lo S0) as(La & Ga & Wa & _);rewrite(proj1 WORD_ADD_0) in Wa.
destruct(put_table_word a b 8 (strlit "o_vh") scratch hi ltac:(rewrite Ga;exact Sc) ltac:(unfold has_word;rewrite La;exact Hi) S1) as(Lb & Gb & Wb & B).
destruct(put_table_word b c 16 (strlit "o_rq") scratch rq ltac:(rewrite Gb,Ga;exact Sc) ltac:(unfold has_word;rewrite Lb,La;exact Rq) S2) as(Lc & Gc & Wc & D).
assert(A8:w2n(scratch+n2w 8)%w=w2n scratch+8) by(apply frame_slot_offset;lia).
assert(A16:w2n(scratch+n2w 16)%w=w2n scratch+16) by(apply frame_slot_offset;lia).
assert(R0:memory c scratch=panSem.Word lo) by(rewrite D,B by(intro Eq;apply(f_equal w2n) in Eq;lia);exact Wa).
assert(R8:memory c(scratch+n2w 8)%w=panSem.Word hi) by(rewrite D by(intro Eq;apply(f_equal w2n) in Eq;lia);exact Wb).
assert(Cc:code c=guest_table) by(rewrite(evaluate_code_invariant _ _ _ _ S2),(evaluate_code_invariant _ _ _ _ S1),(evaluate_code_invariant _ _ _ _ S0);exact C).
assert(Args:extra.OPT_MMAP(eval c)[Var Global(strlit "ssz_offs");panLang.Const(n2w 3);panLang.Const(n2w 44);loc "nlen"]=Some[ValWord scratch;ValWord(n2w 3);ValWord(n2w 44);ValWord n]) by(cbn [extra.OPT_MMAP eval loc];rewrite Gc,Gb,Ga,Sc,Lc,Lb,La,Len;reflexivity).
destruct(checked_slice_at_caller c d _ scratch (n2w 44) n 3 base limit Cc Args ltac:(lia) Check Fits) as(vh & X & Y & Bound).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) check_request_offsets eq_refl c d _ Cc Check) as Data.
rewrite(f_equal fst Data:memory d=memory c),R0 in X;injection X as ->;rewrite(f_equal fst Data:memory d=memory c),R8 in Y;injection Y as <-;auto.
Qed.
End Qz769.

Module Qz76a.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Definition request_keys:=map strlit ["si";"np";"o_pl";"o_vh"].
Lemma payload_after_offset_check:prefix_target(binding_name "pl")request_keys payload_offsets_site=Some input_payload_binding.
Proof. reflexivity. Qed.
End Qz76a.

Module Qz76b.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Definition request_payload_declarations:=match prefix_target (fun p=>match p with Dec k _ _ _=>bool_decide(k=strlit "o_pl")|_=>false end) [] (function_body guestFn_decode_stateless_input) with Some p=>p|_=>panLang.Skip end.
End Qz76b.

Module Qz76c.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76b.
Definition request_coordinates:=match prefix_target (fun p=>match p with Dec k _ _ _=>bool_decide(k=strlit "np")|_=>false end) [] (function_body guestFn_decode_stateless_input) with Some p=>p|_=>panLang.Skip end.
Definition request_minimum:=If(Cmp Lower(loc "nlen")(panLang.Const(n2w 44)))(discard "ssz_fail"[panLang.Const(n2w 81)])panLang.Skip.
End Qz76c.

Module Qz76d.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Definition input_record_allocation:=match find_binding(strlit "si")(function_body guestFn_decode_stateless_input) with Some q=>q|_=>panLang.Skip end.
End Qz76d.

Module Qz76e.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Definition outer_offset_site:=checked_suffix "ssz_check_offsets"(function_body guestFn_decode_stateless_input).
Definition outer_check:=discard "ssz_check_offsets"[Var Global(strlit "ssz_offs");panLang.Const(n2w 2);panLang.Const(n2w 16);loc "len"].
Definition outer_bindings:=match outer_offset_site with Seq _ q=>q|_=>panLang.Skip end.
End Qz76e.

Module Qz76f.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Local Definition input_decoder:=function_body guestFn_decode_stateless_input.
Fixpoint skip_input_prefix (j:nat)(p:prog 64):prog 64:=match j,p with S k,Seq _ q=>skip_input_prefix k q|_,_=>p end.
Definition input_prefix_tail j:=skip_input_prefix j input_decoder.
Definition input_prefix_command j:=match input_prefix_tail j with Seq x _=>x|_=>panLang.Skip end.
Lemma passed_ssz_guard_state {F}(s t:state 64 F) g e:code s=guest_table ->evaluate(If g(discard "ssz_fail"[panLang.Const e])panLang.Skip,s)=(None,t) ->
eval s g=Some(ValWord(n2w 0)) /\t=s.
Proof.
intros C E;pose proof(normal_ssz_failure_guard s t g e C E) as G;split;[exact G|];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite G in E;change(evaluate(panLang.Skip,s)=(None,t)) in E;rewrite evaluate_eqn in E;injection E;auto.
Qed.
End Qz76f.

Module Qz770.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast HostMemory GasLimit.
Import Parameters SourceSemantics.
Import Qze7 Qz83 Qz87 Qze Qz86 Qz1 Qz49 Qz8c Qze6 Qz6f Qz4b Qz3 Qz5 Qz63.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qze8 Qz2f5 Qz31b Qz46.
Lemma input_copy_globals {F}(s t:state 64 F) ret key:code s=guest_table ->evaluate(copy_tail,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof. intros C E;exact(run_keeps_key key (fun _=>false)(no_callees_checked key)(copy_tail,s) C eq_refl _ _ E). Qed.
Theorem input_reservation input base (s t:state 64 HostMemory) ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->w2n base<=w2n heap_limit ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(blob,s)=(Some(panSem.Return ret),t) ->
let next:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
ret=panSem.RStruct[ValWord base;ValWord(n2w(LENGTH input))] /\guest_input_length input<=copy_limit /\
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord next) /\
w2n base+guest_input_length input+8<=w2n next /\w2n next<=w2n heap_limit /\
FLOOKUP(globals t)(strlit "ssz_offs")=FLOOKUP(globals s)(strlit "ssz_offs").
Proof.
intros C Hp BaseFit Align Oracle Host Domain E;cbv zeta.
destruct(returned_input_blob input base s t ret C Hp Align Oracle Host Domain E) as(Result & Size & _).
split;[exact Result|];split;[exact Size|].
destruct(returned_decl _ _ _ _ _ _ _ E) as (len & fin & [= <-] & Main & ->).
lazymatch type of Main with evaluate(_,?a)=_=>set(start:=a) in * end.
destruct(seq_return_after _ _ start fin ret (shared_read_no_return _ _ _) Main) as (u & LengthRead & Guard).
assert(D:sh_memaddrs start (n2w(inputStart+8))) by (change(sh_memaddrs s(n2w(inputStart+8)));rewrite Domain;exact length_domain).
destruct(host_length_load input Local (strlit "len") start Oracle Host D) as (read & Read & ->).
rewrite evaluate_eqn in LengthRead;cbn [evaluate_body eval lookup_kvar] in LengthRead.
assert(Z:has_word start(strlit "len")(n2w 0)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Z in LengthRead;change(sh_mem_load Local (strlit "len") (n2w(inputStart+8)) 0 start=(None,u)) in LengthRead;rewrite Read in LengthRead;injection LengthRead as <-.
lazymatch type of Guard with evaluate(_,?a)=_=>set(after:=a) in * end.
apply after_trap_guard in Guard;[destruct Guard as [_ Bind]|exact C].
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind) as (vs & pc & ls & sh & val & mid & last & Args & L & Run & Tail & ->).
assert(Len:has_word after(strlit "len")(n2w(LENGTH input))) by (unfold after,has_word;cbn [set_ffi set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(extra.OPT_MMAP(eval after)[increment(strlit "len")(n2w 8)]=Some vs) in Args;cbn [extra.OPT_MMAP] in Args;rewrite(increment_eval after _ _ (n2w 8) Len) in Args;injection Args as <-.
unfold lookup_code in L;rewrite (C:code after=guest_table),alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(entry:=a) in * end.
assert(Narg:has_word entry(strlit "n")(n2w(LENGTH input)+n2w 8)%w) by (unfold entry,has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return entry mid _ _ C Narg Run) as (p & At & Space & Ceiling & -> & _ & G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p)) in At;rewrite Hp in At;injection At as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st) in * end.
assert(Cm:code cont=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Run) C)).
assert(Obs:forall key,FLOOKUP(globals last)key=FLOOKUP(globals mid)key) by(intro key;exact(input_copy_globals cont last ret key Cm Tail)).
change(w2n(n2w(LENGTH input):word 64)<=134217712) in Size.
specialize(Space BaseFit);rewrite frame_slot_offset in Space by(change(dimword 64) with 18446744073709551616;lia).
split;[change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord(heap_next base(n2w(LENGTH input)+n2w 8)%w)));rewrite Obs,G,FLOOKUP_UPDATE;reflexivity|].
split;[unfold guest_input_length;lia|];split;[exact Ceiling|].
change(FLOOKUP(globals last)(strlit "ssz_offs")=FLOOKUP(globals s)(strlit "ssz_offs"));rewrite Obs,G,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz770.

Module Qz771.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz17 Qz46 Qz63 Qz70 Qz3c Qzdb Qz49 Qz191 Qz75e Qz760 Qz243 Qz74f Qz194 Qz7f Qz4d Qz159 Qz19d Qz1b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition prior_record_words key size(p:prog 64):=forall F(s t:state 64 F) ptr a ret,
mapped s ->has_word s key ptr ->w2n ptr+size<dimword 64 ->w2n a<w2n ptr ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Lemma prior_return key size e:prior_record_words key size(panLang.Return e).
Proof. intros F s t ptr a ret M P Fit Before E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e);[destruct(_<=?_)|];try discriminate E;injection E as _ <-;reflexivity. Qed.
Lemma prior_field_store key size off e q:off<size ->prior_record_words key size q ->
prior_record_words key size(Seq(panLang.Store(increment key(n2w off))e)q).
Proof.
intros Off Tail F s t ptr a ret M P Fit Before E;destruct(return_after_store _ _ _ _ _ _ E) as(u & Put & Run).
assert(Pu:has_word u key ptr) by(unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Put));exact P).
rewrite(Tail F u t ptr a ret (mapped_preserved _ _ _ _ Put M) Pu Fit Before Run).
apply(store_above s u (increment key(n2w off)) e _ (w2n ptr) M (increment_eval _ _ _ _ P));[rewrite frame_slot_offset by lia;lia|exact Put|exact Before].
Qed.
Lemma prior_declare key size k sh e q:k<>key ->prior_record_words key size q ->prior_record_words key size(Dec k sh e q).
Proof.
intros Diff Tail F s t ptr a ret M P Fit Before E;destruct(returned_decl _ _ _ _ _ _ _ E) as(v & u & _ & Run & ->).
exact(Tail F (set_var k v s) u ptr a ret M (bind_other _ _ _ _ _ Diff P) Fit Before Run).
Qed.
Lemma prior_fixed_count key size k e sz lim q:k<>key ->sz<>n2w 0 ->prior_record_words key size q ->
prior_record_words key size(DecCall k One(strlit "ssz_fixed_list_count")[e;panLang.Const sz;panLang.Const lim]q).
Proof.
intros Diff NZ Tail F s t ptr a ret M P Fit Before E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & last & Args & Look & Call & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(function_body guestFn_ssz_fixed_list_count,One))) by(vm_compute;reflexivity).
cbn [extra.OPT_MMAP] in Args;destruct(eval s e) as[v|] eqn:V in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(fixed_count_data st z val sz (proj1 M) eq_refl NZ Call) as Clean end.
lazymatch type of Run with evaluate(_,?st)=_=>pose proof(Tail F st last ptr a ret (mapped_preserved _ _ _ _ Call M) (bind_other _ _ _ _ _ Diff P) Fit Before Run) as W end.
exact(eq_trans W(f_equal(fun obs=>fst obs a)Clean)).
Qed.
Definition request_record_fields:=match find_binding(strlit "rq")(function_body guestFn_decode_requests) with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Theorem request_fields_protect_earlier:prior_record_words(strlit "rq")80 request_record_fields.
Proof. repeat first[apply prior_declare;[discriminate|]|apply prior_fixed_count;[discriminate|discriminate|]|apply prior_field_store;[lia|]|apply prior_return]. Qed.
End Qz771.

Module Qz772.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qza5 Qz180.
Definition scratch_index:exp 64:=Op Add[Var Global(strlit "ssz_offs");Panop Mul[loc "i";panLang.Const(n2w 8)]].
Definition scratch_row args:=Seq(panLang.Store scratch_index(Op Or args))(panLang.Assign Local(strlit "i")(increment(strlit "i")(n2w 1))).
Lemma scratch_row_frame {F} args (s t:state 64 F) scratch a j:
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->has_word s(strlit "i")(n2w j) ->w2n scratch+8*j<w2n a ->
evaluate(scratch_row args,s)=(None,t) ->
memory t a=memory s a /\globals t=globals s /\has_word t(strlit "i")(n2w(j+1)).
Proof.
intros Sc I Before Run;destruct(seq_done _ _ _ _ Run) as(u & Put & Assign).
assert(Addr:eval s scratch_index=Some(ValWord(scratch+n2w(j*8))%w)).
{ cbn [scratch_index loc eval extra.OPT_MMAP];rewrite Sc,I;change(Some(ValWord(scratch+(n2w j*n2w 8+n2w 0))%w)=Some(ValWord(scratch+n2w(j*8))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
destruct(stored_value _ _ _ _ Put) as(v & V);destruct(op_returns_word _ _ _ _ V) as(w & ->).
assert(Diff:a<>(scratch+n2w(j*8))%w) by(intro Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt a);lia);lia).
pose proof(store_scalar_other s u _ _ _ _ Addr V Put a Diff) as Safe.
destruct(store_keeps_bindings _ _ _ _ Put) as(L & G).
assert(Iu:has_word u(strlit "i")(n2w j)) by(unfold has_word;rewrite L;exact I).
destruct(assignment_state _ _ _ _ Assign) as(v & V1 & ->);rewrite(increment_eval _ _ _ _ Iu),word_add_n2w in V1;injection V1 as <-.
split;[exact Safe|];split;[exact G|apply bind_same].
Qed.
Lemma scratch_guard_value {F}(s:state 64 F) j n:has_word s(strlit "i")(n2w j) ->
j<=n ->n<1073741824 ->eval s (Cmp Less(loc "i")(panLang.Const(n2w n)))=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros I Le Small;cbn [loc eval];rewrite I;cbn [ValWord word_cmp];rewrite word_lt_Zs;unfold Zs.
change(INT_MIN 64) with 9223372036854775808;rewrite !w2n_n2w;repeat rewrite N.mod_small by(change(dimword 64) with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 j);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec (Z.of_N j)(Z.of_N n)),(N.ltb_spec j n);try lia;reflexivity.
Qed.
Theorem scratch_scan_frame {F} args n scratch a:forall j(s t:state 64 F),
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->has_word s(strlit "i")(n2w j) ->
j<=n ->n<1073741824 ->w2n scratch+8*n<=w2n a ->
evaluate(While(Cmp Less(loc "i")(panLang.Const(n2w n)))(scratch_row args),s)=(None,t) ->
memory t a=memory s a /\globals t=globals s.
Proof.
intros j s;remember(clock s) as fuel;revert j s Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros j s -> t Sc I J Small Fit Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite(scratch_guard_value s j n I J Small) in Run.
destruct(N.ltb_spec j n) as[Next|Done] in Run;[|cbn in Run;injection Run as <-;auto].
cbn [ValWord negb] in Run;change(bool_decide((n2w 1:word 64)=n2w 0)) with false in Run;cbn [negb] in Run.
destruct(clock s=?0) eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(scratch_row args,dec_clock s)) as[[r|]u] eqn:Row in Run.
{ pose proof(byte_flow_sound (scratch_row args) eq_refl _ _ _ Row) as Flow;destruct r;try discriminate Run;contradiction. }
destruct(scratch_row_frame args (dec_clock s) u scratch a j Sc I ltac:(lia) Row) as(Mem & G & Iu).
pose proof(evaluate_clock _ _ _ _ Row) as Time;change(clock u<=clock s-1) in Time.
destruct(IH (clock u) ltac:(lia) (j+1) u eq_refl t ltac:(rewrite G;exact Sc) Iu ltac:(lia) Small Fit Run) as(Mt & Gt).
split;[exact(eq_trans Mt Mem)|exact(eq_trans Gt G)].
Qed.
End Qz772.

Module Qz773.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qza5 Qz180.
Import list.
Definition local_shapes {F}(s:state 64 F)(ctx:list(mlstring*shape)):=forall k sh,ALOOKUP ctx k=Some sh ->
forall v,FLOOKUP(locals s)k=Some v ->shape_of v=sh.
Lemma extend_local_shapes {F}(s:state 64 F) ctx k v sh:local_shapes s ctx ->shape_of v=sh ->
local_shapes(set_var k v s)((k,sh)::ctx).
Proof.
intros Prev Shape key expected Look val Read;cbn [ALOOKUP] in Look;cbn [set_var set_locals locals] in Read;rewrite FLOOKUP_UPDATE in Read.
destruct(decide(k=key)) as[->|Apart].
- injection Read as <-;injection Look as <-;exact Shape.
- exact(Prev key expected Look val Read).
Qed.
Definition scalar_source ctx(e:exp 64):=forall F(s:state 64 F) v,local_shapes s ctx ->eval s e=Some v ->exists w,v=Val w.
Lemma scalar_operation ctx op args:scalar_source ctx(Op op args).
Proof. intros F s v _ V;destruct(op_returns_word _ _ _ _ V) as(w & ->);eexists;reflexivity. Qed.
Lemma scalar_slot ctx k:ALOOKUP ctx k=Some One ->scalar_source ctx(Var Local k).
Proof. intros K F s v T V;pose proof(T k One K v V) as S;destruct v;[eauto|discriminate S|discriminate S]. Qed.
Lemma scalar_pair_field ctx k j:j<2 ->ALOOKUP ctx k=Some(Comb[One;One]) ->scalar_source ctx(RField j(Var Local k)).
Proof.
intros J K F s v T V;cbn [eval] in V;destruct(FLOOKUP(locals s)k) as[x|] eqn:X in V;[|discriminate V].
pose proof(T k _ K x X) as Shape;destruct x as[w|vs|nm fs];try discriminate Shape.
destruct vs as[|v0 [|v1 vs]];try discriminate Shape;destruct vs;try discriminate Shape;cbn [shape_of MAP] in Shape;injection Shape as S0 S1.
assert(J2:j=0 \/ j=1) by lia;destruct J2 as[->| ->];injection V as <-.
- destruct v0;[eauto|discriminate S0|discriminate S0].
- destruct v1;[eauto|discriminate S1|discriminate S1].
Qed.
End Qz773.

Module Qz774.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Definition decoder_heap_leaf name:=allocator_only name || preserves_key(strlit "heap_ptr") 3 name.
Lemma decoder_heap_leaf_sound {F} floor:@credit_env(allocated_through floor) F decoder_heap_leaf.
Proof.
intros f Test;apply Bool.orb_true_iff in Test as[Alloc|Frame];[exact(allocator_heap_floor floor f Alloc)|].
intros vs p ls sh Look s t v M (hp & H & Limits) E;exists hp;split;[|exact Limits].
rewrite(preserves_key_sound (strlit "heap_ptr") 3 f Frame vs p ls sh Look (set_locals ls s) t _ (proj1 M) E);exact H.
Qed.
Definition decoder_helpers:=map strlit ["trap_with";"udivmod";"ssz_fail";"ssz_check_offsets";"ssz_fixed_list_count";"ssz_split_var_list";"decode_bytes_list";"decode_requests";"decode_payload"].
Definition decoder_heap_table:=fold_left add_arena_routine decoder_helpers decoder_heap_leaf.
Lemma decoder_heap_sound {F} floor:@credit_env(allocated_through floor) F decoder_heap_table.
Proof. exact(fold_property add_arena_routine (@credit_env(allocated_through floor) F)
(@extend_credit_env (allocated_through floor)(unrelated_heap_floor floor) F) decoder_helpers decoder_heap_leaf (decoder_heap_leaf_sound floor)). Qed.
End Qz774.

Module Qz775.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Definition bytes_list_tail:=match function_body guestFn_decode_bytes_list with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
End Qz775.

Module Qz776.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75e Qz180 Qza5.
Import Qz761 Qz75d Qz75c.
Import Qz771 Qz772 Qz76f Qz763 Qz387 Qz8c.
Definition request_data:=function_body guestFn_decode_requests.
Definition request_initial_guard:=match request_data with Seq g _=>g|_=>panLang.Skip end.
Definition request_body:=match request_data with Seq _ q=>q|_=>panLang.Skip end.
Definition request_loop:=match request_body with Dec _ _ _ (Seq l _)=>l|_=>panLang.Skip end.
Definition request_row_args:=match request_loop with While _ (Seq (panLang.Store _ (Op Or args)) _)=>args|_=>[] end.
Definition request_offsets_call:=match request_body with Dec _ _ _ (Seq _ (Seq c _))=>c|_=>panLang.Skip end.
Definition allocate_requests:=DecCall(strlit "rq") One (strlit "alloc")[panLang.Const(n2w 80)]request_record_fields.
Lemma request_allocation_frame {F}(s t:state 64 F) ret a hp:mapped s ->heap_ptr_at s hp ->w2n a<w2n hp ->w2n hp<=w2n heap_limit ->
evaluate(allocate_requests,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M Hp Earlier Fit E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & last & Args & Look & Alloc & Tail & ->).
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 80) val (proj1 M) eq_refl Alloc) as(p & Ptr & Room & Cap & -> & Mem & G);pose proof(mapped_preserved _ _ _ _ Alloc (M:mapped en)) as Mz end.
change(heap_ptr_at s p) in Ptr;unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-;specialize(Room Fit);change(w2n hp+80<=w2n(heap_next hp(n2w 80))) in Room.
lazymatch type of Tail with evaluate(_,?en)=_=>pose proof(request_fields_protect_earlier F en last hp a ret Mz ltac:(apply bind_same) ltac:(pose proof(w2n_lt(heap_next hp(n2w 80)));lia) Earlier Tail) as W end.
change(memory last a=memory s a);rewrite W;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
Theorem request_decoder_frame {F}(s t:state 64 F) scratch hp a ret:mapped s ->heap_ptr_at s hp ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n a ->w2n a<w2n hp ->w2n hp<=w2n heap_limit ->
evaluate(request_data,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M H Sc Low Earlier Fit E;destruct(returning_sequence request_initial_guard request_body s t ret eq_refl E) as(b & Gate & Rest).
destruct(passed_ssz_guard_state s b _ _ (proj1 M) Gate) as(_ & ->).
destruct(returned_decl _ _ _ _ _ _ _ Rest) as(v & last & Init & Run & ->);injection Init as <-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s) in Run.
assert(No:@return_spec F (fun _=>False) request_loop) by(apply while_return_spec;intros x y v Run0;exact(ordinary_or_raise_sound (scratch_row request_row_args) eq_refl _ _ _ Run0)).
destruct(seq_return_after request_loop (Seq request_offsets_call allocate_requests) en last ret No Run) as(u & Scan & Rest2).
destruct(scratch_scan_frame request_row_args 5 scratch a 0 en u Sc ltac:(apply bind_same) ltac:(lia) ltac:(lia) Low Scan) as(W & Gu).
pose proof(mapped_preserved _ _ _ _ Scan (M:mapped en)) as Mu.
destruct(returning_sequence request_offsets_call allocate_requests u last ret eq_refl Rest2) as(z & Check & Alloc).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 4) request_offsets_call eq_refl u z _ (proj1 Mu) Check) as Read.
assert(Hz:heap_ptr_at z hp) by(unfold heap_ptr_at;rewrite(f_equal snd Read:globals z=globals u),Gu;exact H).
pose proof(request_allocation_frame z last ret a hp (mapped_preserved _ _ _ _ Check Mu) Hz Earlier Fit Alloc) as Result.
change(memory last a=memory s a);rewrite Result,(f_equal fst Read:memory z=memory u);exact W.
Qed.
End Qz776.

Module Qz777.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75e Qz180 Qza5.
Import Qz761 Qz75d Qz75c.
Import Qz771 Qz772 Qz76f Qz763 Qz387 Qz8c.
Import Qz773 Qz774 Qz775 Qz776.
Definition input_word_layout {F}(s:state 64 F) (si a scratch:word 64) ctx:=has_word s(strlit "si")si /\local_shapes s ctx /\
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) /\allocated_through(w2n a+8)(globals s).
Definition input_tail_frame first ctx (p:prog 64):=forall F(start s t:state 64 F) si a scratch ret,
mapped start ->reached Qz1d.entry_call start p s ->input_word_layout s si a scratch ctx ->
w2n si+96<dimword 64 ->w2n scratch+40<=w2n a ->(w2n a<w2n si+first \/ w2n si+96<=w2n a) ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Lemma input_tail_return first ctx e:input_tail_frame first ctx(panLang.Return e).
Proof. intros F start s t si a scratch ret M R L Fit Low Sep E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e);[destruct(_<=?_)|];try discriminate E;injection E as _ <-;reflexivity. Qed.
Lemma input_layout_bind {F}(s:state 64 F) si a scratch ctx k v sh:k<>strlit "si" ->shape_of v=sh ->
input_word_layout s si a scratch ctx ->input_word_layout(set_var k v s) si a scratch ((k,sh)::ctx).
Proof. intros Ne Sh (Si & T & Sc & Floor);split;[apply bind_other;assumption|];split;[exact(extend_local_shapes s ctx k v sh T Sh)|auto]. Qed.
Lemma input_tail_decl first ctx k sh e q:k<>strlit "si" ->input_tail_frame first ((k,sh)::ctx)q ->input_tail_frame first ctx(Dec k sh e q).
Proof.
intros Ne Rest F start s t si a scratch ret M R L Fit Low Sep E.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ R E) as(v & last & V & Sh & At & Body).
destruct(returned_decl _ _ _ _ _ _ _ E) as(v2 & last2 & V2 & Body2 & ->).
rewrite V in V2;injection V2 as <-;rewrite Body in Body2;injection Body2 as <-.
exact(Rest F start (set_var k v s) last si a scratch ret M At (input_layout_bind s si a scratch ctx k v sh Ne Sh L) Fit Low Sep Body).
Qed.
Lemma input_layout_equal {F}(s u:state 64 F) si a scratch ctx:locals u=locals s ->globals u=globals s ->
input_word_layout s si a scratch ctx ->input_word_layout u si a scratch ctx.
Proof. intros L G;unfold input_word_layout,has_word,local_shapes;rewrite L,G;auto. Qed.
Lemma input_tail_store first ctx off e q:first<=off<96 ->scalar_source ctx e ->input_tail_frame first ctx q ->
input_tail_frame first ctx(Seq(panLang.Store(increment(strlit "si")(n2w off))e)q).
Proof.
intros Off Scalar Rest F start s t si a scratch ret M R L Fit Low Sep E;destruct(return_after_store _ _ _ _ _ _ E) as(u & Put & Body).
destruct(store_keeps_bindings _ _ _ _ Put) as(Locs & Globs).
assert(At:reached Qz1d.entry_call start q u) by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Put)]).
rewrite(Rest F start u t si a scratch ret M At (input_layout_equal s u si a scratch ctx Locs Globs L) Fit Low Sep Body).
destruct(stored_value _ _ _ _ Put) as(v & V);destruct(Scalar F s v (proj1(proj2 L)) V) as(x & ->).
apply(store_scalar_other s u _ _ _ x (increment_eval _ _ _ _ (proj1 L)) V Put);intro Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by lia;lia.
Qed.
End Qz777.

Module Qz778.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75e Qz180 Qza5.
Import Qz761 Qz75d Qz75c.
Import Qz771 Qz772 Qz76f Qz763 Qz387 Qz8c.
Import Qz773 Qz774 Qz775 Qz776.
Import Qz777.
Definition callee_retains_input f args:=forall F(start s:state 64 F) vs pc ls rt (z:state 64 F) val a scratch,
mapped start ->mapped s ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,rt)) ->
reached Qz1d.entry_call start pc(set_locals ls(dec_clock s)) ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->allocated_through(w2n a+8)(globals s) ->
w2n scratch+40<=w2n a ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->memory z a=memory s a.
Lemma tail_binding_view {F} k sh f args q root (start s t:state 64 F) ret:
reached root start (DecCall k sh f args q) s ->evaluate(DecCall k sh f args q,s)=(Some(panSem.Return ret),t) ->
exists vs b ls rt val z last,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
reached root start b(set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=sh /\reached root start q(set_var k val(set_locals(locals s)z)) /\
evaluate(q,set_var k val(set_locals(locals s)z))=(Some(panSem.Return ret),last) /\t=leave_local s last k.
Proof.
intros R E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate E];destruct(lookup_code _ _ _) as[[b [ls rt]]|] eqn:L;[|discriminate E].
destruct(clock s=?0) eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as[[r|]z] eqn:Call;[destruct r|];try discriminate E.
destruct(_ && _)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_)) as[r last] eqn:Tail;injection E as -> <-.
assert(Entry:Qz7e.entry_call s f args b ls rt) by(exists vs;auto).
exists vs,b,ls,rt,v,z,last;split;[reflexivity|];split;[exact L|];split;[eapply reached_child;[exact R|eapply bound_run;exact Entry]|].
split;[exact Call|];split;[congruence|];split;[eapply reached_child;[exact R|eapply continuation_run;eassumption]|];auto.
Qed.
Lemma input_tail_bind first ctx k sh f args q:k<>strlit "si" ->decoder_heap_table f=true ->
preserves_key(strlit "ssz_offs") 6 f=true ->callee_retains_input f args ->
input_tail_frame first ((k,sh)::ctx)q ->input_tail_frame first ctx(DecCall k sh f args q).
Proof.
intros Diff KeepsHeap KeepsScratch Preserve Rest F start s t si a scratch ret M R L Fit Low Sep E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ R E) as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Call & Shape & At & Body & ->).
pose proof(path_mapped _ _ _ _ M R) as Ms;destruct L as(Si & Types & Sc & Floor).
pose proof(Preserve F start s vs pc ls rt z val a scratch M Ms Args Look Visit Sc Floor Low Call) as W.
rewrite(proj1 Ms) in Look.
pose proof(decoder_heap_sound (w2n a+8) f KeepsHeap vs pc ls rt Look (dec_clock s) z val Ms Floor Call) as Fz.
pose proof(preserves_key_sound (strlit "ssz_offs") 6 f KeepsScratch vs pc ls rt Look (set_locals ls(dec_clock s)) z _ (proj1 Ms) Call) as Sz.
assert(Base:input_word_layout(set_locals(locals s)z) si a scratch ctx) by(exact(conj Si(conj Types(conj (eq_trans Sz Sc) Fz)))).
lazymatch type of Body with evaluate(_,?st)=_=>exact(eq_trans(Rest F start st last si a scratch ret M At (input_layout_bind _ _ _ _ _ _ _ _ Diff Shape Base) Fit Low Sep Body) W) end.
Qed.
End Qz778.

Module Qz779.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz3c Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition strictly_before_array {F}(s t:state 64 F)(arr:word 64):=forall a,w2n a<w2n arr ->memory t a=memory s a.
Lemma positive_length_frame {F}(s t:state 64 F) k e arr j:mapped s ->has_word s(strlit "arr")arr ->has_word s k(n2w j) ->
8<=w2n arr<=w2n heap_limit ->0<j<1073741824 ->evaluate(panLang.Store(prior_length_address k)e,s)=(None,t) ->strictly_before_array s t arr.
Proof.
intros M A I Range J Run;pose proof(prior_length_eval s k arr j A I) as Addr.
assert(P:w2n(arr-n2w 8)%w=w2n arr-8) by(rewrite word_sub_w2n by(apply WORD_LS;exact(proj1 Range));reflexivity).
intros a Low;apply(store_above s t (prior_length_address k) e _ (w2n arr) M Addr);[rewrite frame_slot_offset by(change(w2n heap_limit) with 2952790016 in Range;change(dimword 64) with 18446744073709551616;lia);lia|exact Run|exact Low].
Qed.
Lemma guarded_length_frame {F}(s t:state 64 F) arr j:mapped s ->has_word s(strlit "arr")arr ->has_word s(strlit "i")(n2w j) ->
8<=w2n arr<=w2n heap_limit ->j<1073741824 ->evaluate(if_previous,s)=(None,t) ->strictly_before_array s t arr.
Proof.
intros M A I Fit J E;unfold if_previous in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(N.eq_dec j 0) as[->|Pos].
- assert(Z:eval s(Cmp Less(panLang.Const(n2w 0))(loc "i"))=Some(ValWord(n2w 0))) by(cbn [eval loc];rewrite I;reflexivity).
rewrite Z in E;change(evaluate(panLang.Skip,s)=(None,t)) in E;rewrite evaluate_eqn in E;injection E as <-;intros a _;reflexivity.
- destruct(eval s(Cmp Less(panLang.Const(n2w 0))(loc "i"))) as[[[w]| | ]|] in E;try discriminate E.
destruct(negb _) in E;[exact(positive_length_frame s t _ _ arr j M A I Fit ltac:(lia) E)|rewrite evaluate_eqn in E;injection E as <-;intros a _;reflexivity].
Qed.
Lemma written_pointer_frame {F}(s t:state 64 F) e arr j:mapped s ->has_word s(strlit "arr")arr ->has_word s(strlit "i")(n2w j) ->
w2n arr<=w2n heap_limit ->j<1073741824 ->evaluate(panLang.Store(indexed_address(strlit "arr")(strlit "i")16)e,s)=(None,t) ->strictly_before_array s t arr.
Proof.
intros M A I Fit J Run;intros a Low;apply(store_above s t (indexed_address(strlit "arr")(strlit "i")16) e _ (w2n arr) M (indexed_eval _ _ _ _ _ _ A I));[unfold indexed_word;rewrite word_mul_n2w,frame_slot_offset by(change(w2n heap_limit) with 2952790016 in Fit;change(dimword 64) with 18446744073709551616;lia);lia|exact Run|exact Low].
Qed.
Theorem strict_split_row {F}(s t:state 64 F) arr j:mapped s ->has_word s(strlit "arr")arr ->has_word s(strlit "i")(n2w j) ->
8<=w2n arr<=w2n heap_limit ->j<1073741824 ->evaluate(split_row,s)=(None,t) ->
strictly_before_array s t arr /\has_word t(strlit "i")(n2w(j+1)).
Proof.
intros M A I Fit J Run;pose proof Run as Orig;rewrite split_row_shape in Run.
destruct(normal_decl _ _ _ _ _ _ Run) as(o & last & Ov & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in Body end.
destruct(seq_done _ _ _ _ Body) as(u & Check & Rest);destruct(seq_done _ _ _ _ Rest) as(v & Maybe & R);destruct(seq_done _ _ _ _ R) as(z & Put & Bumps).
assert(Me:mapped en) by exact M.
pose proof(arithmetic_read_only_sound _ (arithmetic_functions_sound 3) split_guard eq_refl en u _ (proj1 Me) Check) as Data.
assert(Ae:has_word en(strlit "arr")arr) by(apply bind_other;[discriminate|exact A]);assert(Ie:has_word en(strlit "i")(n2w j)) by(apply bind_other;[discriminate|exact I]).
assert(Au:has_word u(strlit "arr")arr) by(unfold has_word;rewrite(Qz3e.framed_sound _ split_guard eq_refl _ _ _ Check Logic.I);exact Ae).
assert(Iu:has_word u(strlit "i")(n2w j)) by(unfold has_word;rewrite(Qz3e.framed_sound _ split_guard eq_refl _ _ _ Check Logic.I);exact Ie).
assert(Av:has_word v(strlit "arr")arr) by(unfold has_word;rewrite(Qz3e.framed_sound _ if_previous eq_refl _ _ _ Maybe Logic.I);exact Au).
assert(Iv:has_word v(strlit "i")(n2w j)) by(unfold has_word;rewrite(Qz3e.framed_sound _ if_previous eq_refl _ _ _ Maybe Logic.I);exact Iu).
pose proof(mapped_preserved _ _ _ _ Check Me) as Mu;pose proof(guarded_length_frame u v arr j Mu Au Iu Fit J Maybe) as P.
pose proof(written_pointer_frame v z _ arr j (mapped_preserved _ _ _ _ Maybe Mu) Av Iv (proj2 Fit) J Put) as W.
destruct(seq_done _ _ _ _ Bumps) as(y & Prev & Next);destruct(assignment_state _ _ _ _ Prev) as(pv & Pv & ->);destruct(assignment_state _ _ _ _ Next) as(iv & Iv0 & ->).
split.
- intros a Low;change(memory z a=memory s a);rewrite W,P by exact Low;pose proof(f_equal fst Data) as D;change(memory u=memory s) in D;rewrite D;reflexivity.
- pose proof(nested_stride_sound (strlit "i") split_row 1 eq_refl s _ I) as N;rewrite Orig in N;rewrite word_add_n2w in N;exact N.
Qed.
Theorem strict_split_loop {F} arr n:forall j(s t:state 64 F),mapped s ->has_word s(strlit "arr")arr ->
has_word s(strlit "i")(n2w j) ->has_word s(strlit "count")(n2w n) ->8<=w2n arr<=w2n heap_limit ->
j<=n ->n<1073741824 ->evaluate(While split_loop_test split_row,s)=(None,t) ->strictly_before_array s t arr.
Proof.
intros j s;remember(clock s) as fuel;revert j s Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros j s -> t M A I C Fit J N Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite(split_guard_value s j n I C J N) in Run.
destruct(N.ltb_spec j n) as[Lt|Done] in Run.
2:{ cbn in Run;injection Run as <-;intros a _;reflexivity. }
cbn [ValWord negb] in Run;change(bool_decide((n2w 1:word 64)=n2w 0)) with false in Run;cbn [negb] in Run.
destruct(clock s=?0) eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(split_row,dec_clock s)) as[[r|]u] eqn:Row in Run.
{ pose proof(byte_flow_sound split_row eq_refl _ _ _ Row) as Flow;destruct r;try discriminate;contradiction. }
destruct(strict_split_row (dec_clock s) u arr j M A I Fit ltac:(lia) Row) as(W & Id).
assert(Au:has_word u(strlit "arr")arr) by(unfold has_word;rewrite(Qz3e.framed_sound (strlit "arr") split_row eq_refl _ _ _ Row Logic.I);exact A).
assert(Cu:has_word u(strlit "count")(n2w n)) by(unfold has_word;rewrite(Qz3e.framed_sound (strlit "count") split_row eq_refl _ _ _ Row Logic.I);exact C).
pose proof(evaluate_clock _ _ _ _ Row) as Time;change(clock u<=clock s-1) in Time.
pose proof(IH(clock u) ltac:(lia) (j+1) u eq_refl t (mapped_preserved _ _ _ _ Row M) Au Id Cu Fit ltac:(lia) N Run) as Rest.
intros a L;exact(eq_trans(Rest a L)(W a L)).
Qed.
End Qz779.

Module Qz77a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition first_offset_test:=match split_first_tail with Seq(If g _ _) _=>g|_=>panLang.Const(n2w 0) end.
Lemma first_offset_nonzero_count {F}(s:state 64 F) first:has_word s(strlit "first")first ->
eval s first_offset_test=Some(ValWord(n2w 0)) ->0<w2n(word_lsr first 2).
Proof.
intros V G;rewrite w2n_lsr;change(0<w2n first/4).
destruct(N.lt_ge_cases (w2n first) 4) as[Small|Enough];[|lia].
assert(Cases:first=n2w 0 \/ first=n2w 1 \/ first=n2w 2 \/ first=n2w 3).
{ rewrite <-(n2w_w2n first) at 1 2 3 4;assert(w2n first=0 \/w2n first=1 \/w2n first=2 \/w2n first=3) by lia;intuition congruence. }
change(eval s(Cmp NotEqual(panLang.Const(n2w 0))(Op Or[Cmp Equal(loc "first")(panLang.Const(n2w 0));
Cmp NotEqual(Op And[loc "first";panLang.Const(n2w 3)])(panLang.Const(n2w 0));Cmp Lower(loc "len")(loc "first")]))=Some(ValWord(n2w 0))) in G.
cbn [eval loc extra.OPT_MMAP] in G;rewrite V in G;destruct Cases as[->|[->|[->| ->]]];
destruct(FLOOKUP(locals s)(strlit "len")) as[[[len]| | ]|] in G;cbn [ValWord word_cmp] in G;
try lazymatch type of G with context[(?a <+ ?b)%w]=>destruct(a <+ b)%w in G end;discriminate G.
Qed.
Theorem positive_allocated_count {F}(start last:state 64 F):code start=guest_table ->
reached Qz1d.entry_call start split_array_site last ->
exists count,has_word last(strlit "count")count /\0<w2n count<1073741824.
Proof.
intros C At;destruct(recover_route _ _ _ _ _ _ installed_split_route C At) as(s & Site & q1 & u & [= <-] & D1 & q2 & v & [= <-] & Guard & q3 & w & [= <-] & D2 & q4 & z & [= <-] & Lim & _ & ->).
inversion D1;subst;inversion Guard;subst;inversion D2;subst;inversion Lim;subst.
lazymatch goal with V:eval s _=Some ?v|-_=>destruct(installed_split_first F s v V) as(first & -> & Small) end.
assert(Positive:0<w2n(word_lsr first 2)).
{ set(st:=set_var(strlit "first")(ValWord first)s).
apply(first_offset_nonzero_count st first (bind_same _ _ _)).
assert(Cs:code st=guest_table) by(exact(eq_trans(reached_code _ _ _ _ Site) C)).
lazymatch goal with G:evaluate(_,set_var _ (ValWord first)s)=(None,?u)|-_=>exact(proj1(passed_ssz_guard_state st u first_offset_test (n2w 21) Cs G)) end. }
lazymatch goal with V:eval ?st(panLang.Shift _ _ _)=Some ?v|-_=>
assert(I:has_word st(strlit "first")first) by(unfold has_word;lazymatch goal with G:evaluate(?guard,?u)=(None,st)|-_=>rewrite(Qz3e.framed_sound (strlit "first") guard eq_refl u st _ G Logic.I);apply bind_same end);
cbn [eval] in V;rewrite I in V;injection V as <- end.
exists(word_lsr first 2);split.
- unfold has_word;lazymatch goal with E:evaluate(?guard,_)=(None,?st)|-FLOOKUP(locals ?st)_=_=>rewrite(Qz3e.framed_sound (strlit "count") guard eq_refl _ _ _ E Logic.I);apply bind_same end.
- split;[exact Positive|rewrite w2n_lsr;change(w2n first/4<1073741824);change(w2n first<4294967296) in Small;lia].
Qed.
End Qz77a.

Module Qz77b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz779 Qz77a Qz75b Qz75c Qz775 Qz49 Qz8c Qz63 Qz75d Qz2ff Qz4b Qz162 Qz1a0 Qz248 Qz2c8 Qz321 Qz51 Qz1af Qz464 Qz75e.
Lemma strict_after_reserve {F}(s t:state 64 F) ret arr n:mapped s ->
has_word s(strlit "arr")arr ->has_word s(strlit "count")(n2w n) ->8<=w2n arr<=w2n heap_limit ->0<n<1073741824 ->
evaluate(split_after_reserve,s)=(Some(panSem.Return ret),t) ->strictly_before_array s t arr.
Proof.
intros M A C Fit N Run;rewrite split_after_reserve_shape in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(i & u & [= <-] & U & ->).
destruct(returned_decl _ _ _ _ _ _ _ U) as(prev & v & P & V & ->).
lazymatch type of V with evaluate(_,?st)=_=>set(en:=st) in V end.
assert(Ae:has_word en(strlit "arr")arr) by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact A]]).
assert(Ce:has_word en(strlit "count")(n2w n)) by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact C]]).
assert(I:has_word en(strlit "i")(n2w 0)) by(apply bind_other;[discriminate|apply bind_same]).
destruct(Qz8c.seq_return_after (While split_loop_test split_row) _ _ _ _ (fun st fin r E=>byte_flow_sound (While split_loop_test split_row) eq_refl st fin (Some(panSem.Return r)) E) V) as(z & Loop & Finish).
pose proof(strict_split_loop arr n 0 en z M Ae I Ce Fit (N.le_0_l _) (proj2 N) Loop) as Keep.
assert(Az:has_word z(strlit "arr")arr) by(unfold has_word;rewrite(Qz3e.framed_sound (strlit "arr") (While split_loop_test split_row) eq_refl _ _ _ Loop Logic.I);exact Ae).
assert(Cz:has_word z(strlit "count")(n2w n)) by(unfold has_word;rewrite(Qz3e.framed_sound (strlit "count") (While split_loop_test split_row) eq_refl _ _ _ Loop Logic.I);exact Ce).
destruct(return_after_store _ _ _ _ _ _ Finish) as(last & Put & End).
pose proof(positive_length_frame z last _ _ arr n (mapped_preserved _ _ _ _ Loop M) Az Cz Fit N Put) as W.
unfold split_result in End;rewrite evaluate_eqn in End;cbn [evaluate_body] in End;destruct(eval last _) in End;try discriminate End;destruct(_<=?_) in End;[injection End as _ <-|discriminate End];intros a L;change(memory last a=memory s a);exact(eq_trans(W a L)(Keep a L)).
Qed.
Theorem strict_split_allocation {F}(s t:state 64 F) ret arr n:mapped s ->heap_ptr_at s arr ->8<=w2n arr<=w2n heap_limit ->
has_word s(strlit "count")(n2w n) ->0<n<1073741824 ->evaluate(split_array_site,s)=(Some(panSem.Return ret),t) ->
strictly_before_array s t arr.
Proof.
intros M H Fit Count N Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & val & u & last & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Count in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(heap_alloc_return st u _ val (proj1 M) eq_refl Call) as(h & Hp & _ & _ & -> & Mem & _) end.
change(heap_ptr_at s h) in Hp;unfold heap_ptr_at in Hp,H;rewrite H in Hp;injection Hp as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st) in Tail end.
assert(Ce:has_word en(strlit "count")(n2w n)) by(apply bind_other;[discriminate|exact Count]).
pose proof(strict_after_reserve en last ret arr n (mapped_preserved _ _ _ _ Call M) (bind_same _ _ _) Ce Fit N Tail) as W.
intros a L;change(memory last a=memory s a);rewrite W by exact L;exact(f_equal(fun mem=>mem a)Mem).
Qed.
Theorem installed_strict_split {F}(start s t:state 64 F) ret arr:mapped start ->mapped s ->reached Qz1d.entry_call start split_ssz_body s ->
heap_ptr_at s arr ->8<=w2n arr<=w2n heap_limit ->evaluate(split_ssz_body,s)=(Some(panSem.Return ret),t) ->strictly_before_array s t arr.
Proof.
intros Ms M Site H Fit Run;pose proof(proj1 Ms) as Cs;change(evaluate(Seq split_first_guard split_nonempty,s)=(Some(panSem.Return ret),t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(split_first_guard,s)) as[r u] eqn:G in Run.
pose proof(arithmetic_read_only_sound _ (arithmetic_functions_sound 3) split_first_guard eq_refl s u r (proj1 M) G) as MG.
destruct r as[r|] in G,MG,Run.
{ injection Run as _ <-;intros a _;exact(f_equal(fun obs=>fst obs a)MG). }
assert(Su:reached Qz1d.entry_call start split_nonempty u) by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ G)]).
destruct(checked_prefix_path _ _ _ _ split_reserve_path _ _ _ _ _ Su Run) as(b & last & P & At & _ & Body).
destruct(before_mark_state _ _ _ _ _ P) as(pre & Cut & Before).
pose proof(mapped_preserved _ _ _ _ G M) as Mu.
pose proof(arithmetic_read_only_sound _ (arithmetic_functions_sound 3) (before_mark split_array_mark split_nonempty) eq_refl u pre _ (proj1 Mu) Cut) as Clean.
assert(B:memory_globals b=memory_globals s) by(exact(eq_trans(eq_sym Before)(eq_trans Clean MG))).
assert(Hb:heap_ptr_at b arr) by(unfold heap_ptr_at;rewrite(f_equal snd B:globals b=globals s);exact H).
destruct(positive_allocated_count start b Cs At) as(cnt & Count & Limit).
rewrite <-(n2w_w2n cnt) in Count.
assert(Mb:mapped b) by exact(path_mapped _ _ _ _ Ms At).
pose proof(strict_split_allocation b last ret arr (w2n cnt) Mb Hb Fit Count Limit Body) as W.
destruct(caller_path_exit_memory _ _ _ _ _ P _ _ Body) as(z & R & Out);rewrite Run in R;injection R as <-.
intros a L;rewrite(f_equal fst Out:memory t=memory last),W by exact L;exact(f_equal(fun obs=>fst obs a)B).
Qed.
Theorem installed_strict_bytes_list {F}(start s t:state 64 F) ret arr:mapped start ->
reached Qz1d.entry_call start (function_body guestFn_decode_bytes_list) s ->
heap_ptr_at s arr ->8<=w2n arr<=w2n heap_limit ->
evaluate(function_body guestFn_decode_bytes_list,s)=(Some(panSem.Return ret),t) ->strictly_before_array s t arr.
Proof.
intros M R Hp Fit E;pose proof(path_mapped _ _ _ _ M R) as Ms.
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ R E) as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Call & Cont & Tail).
assert(Fn:FLOOKUP guest_table(strlit "ssz_split_var_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One)],(split_ssz_body,Comb[One;One]))) by(vm_compute;reflexivity).
rewrite(proj1 Ms) in Look;pose proof(Qz1a0.lookup_body _ _ _ _ _ _ _ _ Fn Look) as Eq;subst pc.
lazymatch type of Call with evaluate(_,?entry)=_=>pose proof(installed_strict_split start entry z val arr M Ms Visit Hp Fit Call) as Keep end.
lazymatch type of Tail with evaluate(_,?bound)=_=>pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 3) bytes_list_tail eq_refl bound last _ (proj1(path_mapped _ _ _ _ M Cont)) Tail) as Clean end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs2 & pc2 & ls2 & rt2 & v2 & z2 & last2 & Args2 & Look2 & Call2 & Tail2 & ->).
rewrite Args in Args2;injection Args2 as <-;rewrite(proj1 Ms),Look in Look2;injection Look2 as <- <- <-.
rewrite Call in Call2;injection Call2 as <- <-;rewrite Tail in Tail2;injection Tail2 as <-.
intros a Earlier;change(memory last a=memory s a);rewrite(f_equal fst Clean:memory last=memory z);apply Keep,Earlier.
Qed.
End Qz77b.

Module Qz77c.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75e Qz180 Qza5.
Import Qz761 Qz75d Qz75c.
Import Qz771 Qz772 Qz76f Qz763 Qz387 Qz8c.
Import Qz773 Qz774 Qz775 Qz776.
Import Qz777.
Import Qz778.
Import Qz77b.
Lemma requests_keep_input args:callee_retains_input(strlit "decode_requests")args.
Proof.
intros F start s vs pc ls rt z val a scratch M Ms A Look R Sc (hp & H & Earlier & Fit) Low E.
assert(Fn:FLOOKUP guest_table(strlit "decode_requests")=Some([(strlit "p",One);(strlit "len",One)],(request_data,One))) by(vm_compute;reflexivity).
rewrite(proj1 Ms) in Look;pose proof(Qz1a0.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
exact(request_decoder_frame (set_locals ls(dec_clock s)) z scratch hp a val Ms H Sc Low ltac:(lia) Fit E).
Qed.
Lemma witness_lists_keep_input args:callee_retains_input(strlit "decode_bytes_list")args.
Proof.
intros F start s vs pc ls rt z val a scratch M Ms A Look R Sc (hp & H & Earlier & Fit) Low E.
assert(Fn:FLOOKUP guest_table(strlit "decode_bytes_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One);(strlit "maxb",One)],(function_body guestFn_decode_bytes_list,Comb[One;One]))) by(vm_compute;reflexivity).
rewrite(proj1 Ms) in Look;pose proof(Qz1a0.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
exact(installed_strict_bytes_list start (set_locals ls(dec_clock s)) z val hp M R H ltac:(lia) E a ltac:(lia)).
Qed.
Lemma fixed_counts_keep_input e sz lim:sz<>n2w 0 ->callee_retains_input(strlit "ssz_fixed_list_count")[e;panLang.Const sz;panLang.Const lim].
Proof.
intros NZ F start s vs pc ls rt z val a scratch M Ms A Look R Sc Floor Low E.
assert(Fn:FLOOKUP guest_table(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(function_body guestFn_ssz_fixed_list_count,One))) by(vm_compute;reflexivity).
cbn [extra.OPT_MMAP] in A;destruct(eval s e) as[v|] eqn:V in A;[injection A as <-|discriminate A].
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of E with evaluate(_,?st)=_=>exact(f_equal(fun obs=>fst obs a)(fixed_count_data st z val sz (proj1 Ms) eq_refl NZ E)) end.
Qed.
End Qz77c.

Module Qz77d.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75e Qz180 Qza5.
Import Qz761 Qz75d Qz75c.
Import Qz771 Qz772 Qz76f Qz763.
Import Qz773 Qz774 Qz775 Qz776.
Import Qz777.
Import Qz387 Qz8c.
Lemma input_tail_reader first ctx p q:(forall k,Qz3e.framed k p=true) ->
arithmetic_read_only(arithmetic_reader 5)p=true ->Qz131.falls_through p=true ->
input_tail_frame first ctx q ->input_tail_frame first ctx(Seq p q).
Proof.
intros Frame Safe Fall Rest F start s t si a scratch ret M R (Si & Types & Sc & Floor) Fit Low Sep E.
destruct(returning_sequence p q s t ret Fall E) as(u & Read & Body).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) p Safe s u _ (proj1(path_mapped _ _ _ _ M R)) Read) as Data.
assert(At:reached Qz1d.entry_call start q u) by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Read)]).
assert(K:forall k,FLOOKUP(locals u)k=FLOOKUP(locals s)k) by(intro k;exact(Qz3e.framed_sound k p(Frame k)_ _ _ Read Logic.I)).
assert(L:input_word_layout u si a scratch ctx).
{ split;[unfold has_word;rewrite K;exact Si|];split;[intros k sh A v;rewrite K;exact(Types k sh A v)|];rewrite(f_equal snd Data:globals u=globals s);auto. }
rewrite(Rest F start u t si a scratch ret M At L Fit Low Sep Body);exact(f_equal(fun obs=>fst obs a)Data).
Qed.
Definition witness_scan args:=While(Cmp Less(loc "i")(panLang.Const(n2w 3)))(scratch_row args).
Lemma input_tail_scan first ctx args q:ALOOKUP ctx(strlit "i")=None ->input_tail_frame first ctx q ->
input_tail_frame first ctx(Dec(strlit "i") One(panLang.Const(n2w 0))(Seq(witness_scan args)q)).
Proof.
intros Fresh Rest F start s t si a scratch ret M R (Si & Types & Sc & Floor) Fit Low Sep E.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ R E) as(v & last & Init & _ & Rb & Run);injection Init as <-.
set(b:=set_var(strlit "i")(ValWord(n2w 0))s) in *.
assert(No:@return_spec F (fun _=>False)(witness_scan args)) by(apply while_return_spec;intros x y w Bad;exact(ordinary_or_raise_sound (scratch_row args) eq_refl _ _ _ Bad)).
destruct(seq_return_after (witness_scan args) q b last ret No Run) as(u & Loop & Body).
assert(Ru:reached Qz1d.entry_call start q u) by(eapply reached_child;[exact Rb|exact(seq_right_run _ _ _ _ Loop)]).
destruct(scratch_scan_frame args 3 scratch a 0 b u Sc ltac:(apply bind_same) ltac:(lia) ltac:(lia) ltac:(lia) Loop) as(W & G).
assert(K:forall k,k<>strlit "i" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k).
{ intros k Ne;assert(Frame:Qz3e.framed k(witness_scan args)=true) by(change(negb(bool_decide(k=strlit "i"))=true);rewrite bool_decide_eq_false_2 by exact Ne;reflexivity).
rewrite(Qz3e.framed_sound k _ Frame _ _ _ Loop Logic.I);unfold b;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(L:input_word_layout u si a scratch ctx).
{ split;[unfold has_word;rewrite K by discriminate;exact Si|];split.
- intros k sh A v;rewrite K by(intro Eq;subst k;congruence);exact(Types k sh A v).
- rewrite G;auto. }
pose proof(Rest F start u last si a scratch ret M Ru L Fit Low Sep Body) as End.
destruct(returned_decl _ _ _ _ _ _ _ E) as(v2 & final & Init & Run2 & ->);injection Init as <-;unfold b in Run;rewrite Run in Run2;injection Run2 as <-;exact(eq_trans End W).
Qed.
End Qz77d.

Module Qz77e.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75e Qz180 Qza5.
Import Qz761 Qz75d Qz75c.
Import Qz771 Qz772 Qz76f Qz763 Qz387 Qz8c.
Import Qz773 Qz774 Qz775 Qz776.
Import Qz777.
Import Qz778.
Import Qz77c Qz77d Qz768.
Ltac verify_input_tail := repeat first[
apply input_tail_store;[lia|first[apply scalar_operation|apply scalar_slot;reflexivity|apply scalar_pair_field;[lia|reflexivity]]|]|
apply input_tail_bind;[discriminate|vm_compute;reflexivity|vm_compute;reflexivity|first[apply requests_keep_input|apply witness_lists_keep_input|apply fixed_counts_keep_input;discriminate]|]|
apply input_tail_scan;[reflexivity|]|
apply input_tail_decl;[discriminate|]|
apply input_tail_reader;[intro;reflexivity|vm_compute;reflexivity|reflexivity|]|
apply input_tail_return].
Theorem input_fields_frame:input_tail_frame 8 [] input_fields.
Proof. verify_input_tail. Qed.
Definition input_witness_fields:=match Qz194.find_binding(strlit "rq") input_fields with
|Some(DecCall _ _ _ _ (Seq _ q))=>q|_=>panLang.Skip end.
Theorem witness_fields_frame:input_tail_frame 40 [] input_witness_fields.
Proof. verify_input_tail. Qed.
End Qz77e.

Module Qz77f.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz774.
Theorem decoder_allocation_floor {F}(s t:state 64 F) name sh body bytes hp ret:
arena_check decoder_heap_table body=true ->mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(DecCall name sh (strlit "alloc")[panLang.Const bytes]body,s)=(Some(panSem.Return ret),t) ->
allocated_through(w2n hp+w2n bytes)(globals t).
Proof.
intros Safe M Hp Fit E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & u & Args & Look & Alloc & Run & ->).
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(heap_alloc_return en z bytes v (proj1 M) eq_refl Alloc) as(p & H & Room & Cap & -> & _ & G);pose proof(mapped_preserved _ _ _ _ Alloc (M:mapped en)) as Mz end.
change(heap_ptr_at s p) in H;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
assert(Floor:allocated_through(w2n hp+w2n bytes)(globals z)) by(exists(heap_next hp bytes);split;[rewrite G,FLOOKUP_UPDATE;reflexivity|split;auto]).
lazymatch type of Run with evaluate(_,?en)=_=>exact(credit_check_sound _ (unrelated_heap_floor _) _ (decoder_heap_sound _) body Safe en u _ Mz Floor Run Logic.I) end.
Qed.
Definition payload_fields_body:=match function_body guestFn_decode_payload with Seq _ (DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Theorem payload_return_floor {F}(s t:state 64 F) pl ret:mapped s ->heap_ptr_at s pl ->w2n pl<=w2n heap_limit ->
evaluate(function_body guestFn_decode_payload,s)=(Some(panSem.Return ret),t) ->allocated_through(w2n pl+136)(globals t).
Proof.
intros M H Fit E;destruct(returning_sequence payload_length_gate (DecCall(strlit "pl") One(strlit "alloc")[panLang.Const(n2w 136)]payload_fields_body) s t ret eq_refl E) as(a & Gate & Run).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 3) payload_length_gate eq_refl s a _ (proj1 M) Gate) as Clean.
exact(decoder_allocation_floor a t _ _ payload_fields_body (n2w 136) pl ret eq_refl (mapped_preserved _ _ _ _ Gate M) ltac:(unfold heap_ptr_at;rewrite(f_equal snd Clean:globals a=globals s);exact H) Fit Run).
Qed.
End Qz77f.
