From Candidate Require Import ProofBatch0000 ProofBatch0021 ProofBatch0004 ProofBatch0046 ProofBatch0054 ProofBatch0028 ProofBatch0007 ProofBatch0002 ProofBatch0006 ProofBatch0018 ProofBatch0013 ProofBatch0014 ProofBatch0003 ProofBatch0053 ProofBatch0023 ProofBatch0011 ProofBatch0055 ProofBatch0056 ProofBatch0022 ProofBatch0036 ProofBatch0034 ProofBatch0035 ProofBatch0024 ProofBatch0008 ProofBatch0012 ProofBatch0057 ProofBatch0009 ProofBatch0062 ProofBatch0066 ProofBatch0001 ProofBatch0063 ProofBatch0026 ProofBatch0045 ProofBatch0039 ProofBatch0033 ProofBatch0058 ProofBatch0061 ProofBatch0043 ProofBatch0005 ProofBatch0010 ProofBatch0037 ProofBatch0031 ProofBatch0025 ProofBatch0040 ProofBatch0027 ProofBatch0059 ProofBatch0044 ProofBatch0060 ProofBatch0064 ProofBatch0052 ProofBatch0047 ProofBatch0051 ProofBatch0038 ProofBatch0029 ProofBatch0032 ProofBatch0020 ProofBatch0049 ProofBatch0042 ProofBatch0050 ProofBatch0048.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.

Module Qz1400.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzef8.
Import Qzf1e Qzf24 Qzf23 Qzef9.
Import Qz126 Qzf25 Qz125 Qz4e9.
Import Qz11f8.
Lemma nullary_indexed_dispatch {F}(s t:state 64 F)op f p ev rec r bs pl rows n bo arr tx log builder msg fence first:
(exists cost,dispatch_route op dispatcher=Some(cost,Some(nullary_leaf f))) ->lookup_code guest_table f (@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->
has_word s(strlit "op")op ->mapped s ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
(forall z out,evaluate(p,set_locals FEMPTY(dec_clock s))=(out,z) ->finish_or_error out ->
indexed_stack_state z ev rec bs pl rows n bo arr tx log builder msg fence first) ->
evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(cost & Route) Look Op M Live Body Run Flow.
destruct(dispatch_route_sound _ _ _ Route s Op)as(_ & Eq & _);rewrite Eq in Run.
unfold nullary_leaf in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(proj1 M),Look in Run;destruct(clock s=?0);[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals FEMPTY(dec_clock s)))as[[o|]u]eqn:Inner.
2:{ injection Run as <- <-;contradiction. }
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction].
eapply(indexed_stack_transfer u);[reflexivity|exact(Body u _ eq_refl Logic.I)].
- injection Run as <- <-;eapply(indexed_stack_transfer u);[reflexivity|exact(Body u _ eq_refl Flow)].
Qed.
End Qz1400.

Module Qz1401.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzef8.
Import Qzf1e Qzf24 Qzf23 Qzef9.
Import Qz126 Qzf25 Qz125 Qz4e9.
Lemma nullary_dispatch_frame {F}(s t:state 64 F)op f p r(P:state 64 F->Prop):
(forall x y,state_frame y=state_frame x ->P x ->P y) ->
(exists cost,dispatch_route op dispatcher=Some(cost,Some(nullary_leaf f))) ->lookup_code guest_table f (@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->
has_word s(strlit "op")op ->mapped s ->
(forall z out,clock s<>0 ->evaluate(p,set_locals FEMPTY(dec_clock s))=(out,z) ->finish_or_error out ->P z) ->
evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros Frame (cost & Route) Look Op M Body Run Flow.
destruct(dispatch_route_sound _ _ _ Route s Op)as(_ & Eq & _);rewrite Eq in Run.
unfold nullary_leaf in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(proj1 M),Look in Run;destruct(clock s=?0)eqn:Tick;[injection Run as <- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals FEMPTY(dec_clock s)))as[[o|]u]eqn:Inner.
2:{ injection Run as <- <-;contradiction. }
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction].
eapply(Frame u);[reflexivity|exact(Body u _ Tick eq_refl Logic.I)].
- injection Run as <- <-;eapply(Frame u);[reflexivity|exact(Body u _ Tick eq_refl Flow)].
Qed.
End Qz1401.

Module Qz1402.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import asm.
Import Parameters.
Import Qz13fa Qz13ee Qz13fd Qz13fc Qz13fb Qz13ff Qz13e8 Qz2f5 Qz90 Qz1bf Qz50 Qz45f Qzef9 Qz19d Qz17 Qzdb Qz3 Qz5 Qze5 Qz46 Qz484 Qz481 Qz45b Qz1d Qz125 Qz1c5 Qz1 Qzd8a Qz3c Qz7f Qzed7 Qz1400 Qz1401.
Import Qz126.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher.
Lemma positioned_catalog_call {F}(origin s t:state 64 F)ev rec left_arg right_arg i j sp r:
mapped s ->frame_record ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
swap_catalog_state origin s ev rec ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->launch_flow r ->
swap_catalog_state origin t ev rec.
Proof.
intros M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP guest_table(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(function_body guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(swap_catalog_data origin u (set_locals (locals s) u) ev rec eq_refl);exact(swap_positions_catalog_return origin en u ev rec i j sp _ M Fr eq_refl eq_refl Height FitsI FitsJ (swap_catalog_data origin s en ev rec eq_refl Live) Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.

Local Transparent dispatcher guest_table.
Definition extended_swap_byte (exchange:bool):N:=if exchange then 232 else 231.
Definition extended_swap_name (exchange:bool):=if exchange then strlit "op_exchange" else strlit "op_swapn".
Definition extended_swap_body (exchange:bool):=if exchange then function_body guestFn_op_exchange else function_body guestFn_op_swapn.
Lemma extended_swap_route exchange:
(exists cost,dispatch_route (n2w(extended_swap_byte exchange)) dispatcher=Some(cost,Some(nullary_leaf(extended_swap_name exchange)))) /\
lookup_code guest_table (extended_swap_name exchange) (@nil(panSem.v 64))=Some(extended_swap_body exchange,(FEMPTY,One)).
Proof.
destruct exchange;split;try solve[vm_compute;eexists;reflexivity];
unfold lookup_code;match goal with |-context[FLOOKUP guest_table ?f]=>match goal with |-_=Some(?p,_) =>
assert(H:FLOOKUP guest_table f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end;
match goal with |-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem extended_swap_frame {F} exchange(s t:state 64 F)ev rec:
eval s frame_opcode_fetch=Some(ValWord(n2w(extended_swap_byte exchange))) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St.
apply(dispatch_frame_from_catalog s t ev rec _ Fetch M Fr Low Gap St).
intros z r Run Good;set(en:=dispatch_entry s(n2w(extended_swap_byte exchange)))in *.
destruct(extended_swap_route exchange)as(Route & Look).
apply(nullary_catalog_dispatch en z _ _ _ (fun x=>swap_catalog_state s x ev rec) r Route Look eq_refl M
(fun x y=>swap_catalog_data s x y ev rec));[|exact Run|exact Good].
intros u out Body Flow.
set(entry:=set_locals FEMPTY(dec_clock en))in *.
assert(Live:swap_catalog_state s entry ev rec)by(exact(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))).
destruct exchange;
[refine(op_exchange_preserves ev rec (fun x=>swap_catalog_state s x ev rec) _ _ _ _ entry u out M Fr Live Body Flow)|
refine(op_swapn_preserves ev rec (fun x=>swap_catalog_state s x ev rec) _ _ _ _ entry u out M Fr Live Body Flow)];
first [exact(fun x (h:swap_catalog_state s x ev rec)=>proj1 h)
|exact(fun x y=>swap_catalog_data s x y ev rec)
|exact(fun stmt x y=>swap_catalog_phrase s stmt x y ev rec)
|exact(fun x y=>positioned_catalog_call s x y ev rec)].
Qed.
End Qz1402.

Module Qz1403.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzef8.
Import Qzf05 Qzf00.
Import Qzf08 Qzf41 Qzf40.
Import Qz1218 Qz2f0 Qz4c Qz2da Qz352 Qzd8c Qzef9 Qz950 Qz4ab Qz2e4.
Import Qz1219 Qz13c4 Qz250 Qz1c2 Qz64.
Import Qz13c5 Qz13c7 Qz13be.
Import Qz13cd Qz13cc Qz13ce Qz13cb Qz44e Qz2cd Qz13a3 Qzed0 Qz2cb Qz13cf Qz13d1.
Import Qz13d2 Qz13d3 Qz13d6 Qz62f Qz60f Qz13c1 Qzf43 Qz1d Qz19d Qz437 Qzf Qz22 Qz2c4 Qz5f Qz1c6.
Import SourceSemantics.

Import Qz13ea Qz13eb.
Import Qz13ec Qz1402 Qz13fa Qz13ff Qz484 Qz481 Qz1401 Qzf2b.
Definition bank_words {F}(origin x:state 64 F) ev rec:=executing_stack_state x ev rec /\observed_equal origin x ev rec.
Lemma bank_words_data {F}(origin x y:state 64 F)ev rec:
memory_globals y=memory_globals x ->bank_words origin x ev rec ->bank_words origin y ev rec.
Proof.
intros D (S & K);split;[exact(executing_stack_data x y ev rec D S)|].
intros a A;rewrite(f_equal fst D:memory y=memory x);exact(K a A).
Qed.
Lemma executing_positioned_call {F}(origin s t:state 64 F)ev rec left_arg right_arg i j sp r:
w2n rec+104<=w2n ev ->mapped s ->frame_record ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
bank_words origin s ev rec ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->launch_flow r ->
bank_words origin t ev rec.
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
apply(bank_words_data origin u (set_locals(locals s)u) ev rec eq_refl).
destruct Live as(L & W).
destruct(swap_positions_executing en u ev rec i j sp v M Fr Gap eq_refl eq_refl Height FitsI FitsJ L Body)as(N & K).
exact(conj N(fun a A=>eq_trans(K a A)(W a A))).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.


Theorem executing_extended_swap {F} exchange(s t:state 64 F) ev rec:
eval s frame_opcode_fetch=Some(ValWord(n2w(extended_swap_byte exchange))) ->mapped s ->frame_record ev ->
w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->evaluate(frame_dispatch_call,s)=(None,t) ->
executing_stack_state t ev rec /\observed_equal s t ev rec.
Proof.
intros Fetch M Fr Gap Live Call.
set(en:=dispatch_entry s(n2w(extended_swap_byte exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->bank_words s z ev rec).
{ intros z r Run Good;destruct(extended_swap_route exchange)as(Route & Look).
apply(nullary_catalog_dispatch en z _ _ _ (fun x=>bank_words s x ev rec) r Route Look eq_refl M
(fun x y=>bank_words_data s x y ev rec));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in *.
assert(S:bank_words s entry ev rec)by(exact(conj Live(fun _ _=>eq_refl))).
destruct exchange;
[refine(op_exchange_preserves ev rec (fun x=>bank_words s x ev rec) _ _ _ _ entry u out M Fr S Body Flow)|
refine(op_swapn_preserves ev rec (fun x=>bank_words s x ev rec) _ _ _ _ entry u out M Fr S Body Flow)];
first [exact(fun x (w:bank_words s x ev rec)=>proj1(proj1 w))
|exact(fun x y=>bank_words_data s x y ev rec)
|exact(fun x y a b i j sp r=>executing_positioned_call s x y ev rec a b i j sp r Gap)|idtac].
all:intros stmt x y fuel rr Checked Mx Fx ((St & Bk & R) & W) E Fw;split;
[exact(executing_stack_phrase stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Fw)|].
all:intros a A;rewrite(stack_phrase_cells stmt x y ev rec fuel rr Checked Mx Fx Gap (conj St(conj Bk R)) E Fw a(proj1 A));exact(W a A). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w(extended_swap_byte exchange)) k (proj1 M) Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Keep);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;split.
+ exact(executing_stack_data u t ev rec(f_equal (@memory_globals _)End)(executing_stack_exception entry u ev rec err v Mz Fr Gap Lz Arg Body)).
+ intros a Watch;rewrite(f_equal (@memory 64 F) End:memory t=memory u).
exact(eq_trans(caught_observed entry u ev rec err v Mz Fr Gap (proj1 Lz) Arg Body a Watch)(Keep a Watch)).
Qed.

Definition extended_bank_byte b:=(b=?231)||(b=?232)||swap_byte_check b.
Theorem extended_bank_byte_frame {F}(s t:state 64 F) ev rec hp b:
extended_bank_byte b=true ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
executing_stack_state s ev rec ->evaluate(frame_dispatch_call,s)=(None,t) ->
executing_stack_state t ev rec /\observed_equal s t ev rec.
Proof.
intros Check Fetch M Fr Low Gap Hp Hi Live Run;apply orb_true_iff in Check as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;subst b.
+ exact(executing_extended_swap false s t ev rec Fetch M Fr Gap Live Run).
+ exact(executing_extended_swap true s t ev rec Fetch M Fr Gap Live Run).
- exact(executing_swap_byte_frame s t ev rec hp b Old Fetch M Fr Low Gap Hp Hi Live Run).
Qed.
End Qz1403.

Module Qz1404.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import Qz5 Qz3 Qz1 Qzb Qzf96 Qz46 Qzdb Qze5 Qz17 Qz11e Qz11f Qz113c Qzedb Qzd91 Qz843 Qz2d4 Qz5f Qzef9 Qz2b2 Qz49 Qz64 Qz1a6 Qz4c Qzd8a.
Open Scope N_scope.

Import Qz1403 Qz13d2 Qz13cd Qz13cc Qz13be Qz13ce Qz1219 Qz2cb.
Import Qz1197 Qza4 Qz2cd.
Theorem continuation_frame_bank {F}(origin s t:state 64 F)ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->globals t=globals s ->
(forall a,w2n rec<=w2n a ->memory t a=memory s a) ->
bank_words origin s ev rec ->bank_words origin t ev rec.
Proof.
intros Fr Gap G Keep (((V & Cur & Empty & Stack) & Bank & Rc) & Old).
destruct Rc as(ev' & rec' & E0 & C0 & _ & Low & _ & Tag);unfold active_child in *;rewrite V in E0;injection E0 as <-;rewrite Cur in C0;injection C0 as <-.
assert(Fields:forall i,i<=232 ->gas_cell t ev i=gas_cell s ev i).
{ intros i Small;apply Keep;rewrite frame_slot_offset;[lia|].
destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
assert(R:forall i,i<64 ->gas_cell t rec i=gas_cell s rec i)by(intros;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia).
split;[split;[|split]|].
- unfold startup_stack,active_child,empty_word in *;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Fields by lia;now rewrite G.
- destruct Bank as(base & cap & top & Facts);exists base,cap,top;rewrite !Fields by lia;now rewrite G.
- exists ev,rec;unfold active_child;rewrite G;split;[exact V|split;[exact Cur|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
destruct Tag as[Root|Safe];[left;now rewrite R by lia|right].
change(saved_words_check(theWord(gas_cell t rec 48))(theWord(gas_cell t rec 56))=true);now rewrite !R by lia.
- intros a W;rewrite Keep;[exact(Old a W)|];destruct W as[[(i & I & ->)|Hi] _];[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|];lia.
Qed.

Lemma byte_below_record_frames {F}(origin s t:state 64 F) ev rec (dst:word 64) addr rhs:
frame_record ev ->w2n rec+104<=w2n ev ->bank_words origin s ev rec ->placed_frame_buffer s ev ->
eval s addr=Some(ValWord dst) ->
w2n dst<w2n rec ->
evaluate(StoreByte addr rhs,s)=(None,t) ->
bank_words origin t ev rec /\placed_frame_buffer t ev /\ spendable t ev=spendable s ev.
Proof.
intros Fr Gap Live Buf At Below Run.
destruct(byte_write_range addr rhs s t dst (w2n dst) 1 At ltac:(lia) Run)as(_ & G & W).
assert(High:forall a,w2n rec<=w2n a ->memory t a=memory s a)by(intros;apply W;right;lia).
assert(Field:forall i,i<=232 ->gas_cell t ev i=gas_cell s ev i).
{ intros;apply High;rewrite frame_slot_offset;[lia|];destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
split;[exact(continuation_frame_bank origin s t ev rec Fr Gap G High Live)|split].
- apply(buffer_fields_transfer s t ev);[now rewrite G|intros i I;apply Field;unfold buffer_offset in I;lia|exact Buf].
- unfold spendable,Qz2cd.cell_nat;rewrite !Field by lia;reflexivity.
Qed.
Lemma wrapped_base_below_record {F}(origin s:state 64 F) ev rec off:
bank_words origin s ev rec ->placed_frame_buffer s ev ->
dimword 64<=w2n(load_table(memory s)ev 24)+w2n off ->
w2n(load_table(memory s)ev 24+off)%w<w2n rec.
Proof.
intros Live (fp & Fp & Floor & Length & Fit) High.
destruct Live as(((_ & _ & _ & base & height & capacity & other & top & _ & _ & _ & _ & _ & _ & _ & Sp & Fp' & _ & Ord & _) & (unused & cap & top' & _ & _ & Sp' & Side & _) & _) & _).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in Sp';injection Sp' as <-.
set(mem:=load_table(memory s)ev 24)in *;pose proof(w2n_lt mem);pose proof(w2n_lt off).
unfold word_add;rewrite w2n_n2w.
replace(w2n mem+w2n off)with((w2n mem+w2n off-dimword 64)+1*dimword 64)at 1 by lia.
rewrite N.mod_add by discriminate;rewrite N.mod_small by lia;lia.
Qed.




Lemma buffer_byte_frames {F}(origin s t:state 64 F) ev rec offset addr rhs:
frame_record ev ->w2n rec+104<=w2n ev ->bank_words origin s ev rec ->placed_frame_buffer s ev ->
eval s addr=Some(ValWord(load_table(memory s)ev 24+offset)%w) ->
w2n offset<w2n(load_table(memory s)ev 32) ->
evaluate(StoreByte addr rhs,s)=(None,t) ->
bank_words origin t ev rec /\placed_frame_buffer t ev /\ spendable t ev=spendable s ev.
Proof.
intros Fr Gap Live Buf At Off Run.
pose proof Buf as(fp & Fp & Floor & Length & Fit).
pose proof Live as(((_ & _ & _ & base & height & capacity & other & top & _ & _ & _ & _ & _ & _ & _ & Sp & Fp' & _ & Ord & _) & (unused & cap & top' & _ & _ & Sp' & Side & _) & _) & _).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in Sp';injection Sp' as <-.
set(mem:=load_table(memory s)ev 24)in *;set(len:=load_table(memory s)ev 32)in *.
assert(Sum:w2n(mem+offset)%w=w2n mem+w2n offset)by(rewrite <-(n2w_w2n offset) at 1;apply frame_slot_offset;pose proof(w2n_lt top);lia).
eapply(byte_below_record_frames origin s t ev rec (mem+offset)%w addr rhs Fr Gap Live Buf At);[rewrite Sum;lia|exact Run].
Qed.
End Qz1404.

Module Qz1405.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz191 Qz248 Qzf65.
Import Qzf6c Qz31f Qz461.
Import Qz2b7 Qzf71 Qz970 Qzf6e Qzf6d Qz2b8 Qz2bf Qz7f.
Import Qzf6b Qzf72 Qz464 Qz255.
Import Qzf85 Qzf86 Qz161.
Import Qzf70 Qzf87.
Import Qzf8d Qzf88.
Import Qz684 Qzed4 Qzf8f Qzf83 Qz159 Qz64.
Import Qzd8a Qz4d4 Qz72 Qz2f8 Qz2f9 Qzde9.
Import Qzf96 Qzf23 Qzf1e Qzedb.
Theorem linked_expansion_memory {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:
frame_record ev ->guest_arenas t ->
(forall k,List.In k expansion_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->expansion_memory s t ev ->
linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Fr (h & fp & top & (Hp & Fp & Top) & _ & _ & Start & Order & Roof & _) Keys D Byte (Heap & High) ((Ev & Cur & Empty & Stack) & G).
assert(Field:forall off,List.In off [8;16;168;176;232] ->gas_cell t ev off=gas_cell s ev off).
{ intros off I;unfold gas_cell;apply High;[destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia| |];intro E;apply Qz64.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;cbn in I;intuition lia. }
split.
- split;[unfold active_child;rewrite Keys by(cbn;auto 9);exact Ev|split;[rewrite Keys by(cbn;auto 9);exact Cur|split;[destruct Empty as(v & Ve);exists v;rewrite Keys by(cbn;auto 9);exact Ve|]]].
destruct Stack as(base & height & cap & old & sp & B & S & C & Le & Cap & Place & Bound & OldTop & _ & _ & _ & Upper).
rewrite Keys in Top by(cbn;auto 9);rewrite OldTop in Top;injection Top as <-.
exists base,height,cap,fp,sp;rewrite !Field by(cbn;auto 6);split;[exact B|split;[exact S|split;[exact C|]]].
repeat first[assumption|split|rewrite Keys by(cbn;auto 9)].
- apply(linked_driver_heap_words s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G);try assumption.
+ intros k In;apply Keys;cbn in In|-*;tauto.
+ intros off I;apply Field;cbn;intuition congruence.
Qed.
End Qz1405.

Module Qz1406.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzf96 Qz4d4 Qzf6c Qz17 Qz4d Qzf6d Qz4c Qz7f Qze5 Qz5f Qzc Qz51 Qz1d Qz461 Qz2a0 Qz2bf Qzf6e.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import Qzf98 Qz1 Qz3 Qz49 Qz159 Qzdb Qz2e4 Qz152 Qzda Qzd91 Qz37f Qz55b Qzf95 Qzef9 Qz5.
Local Opaque evaluate.
Import Qzf99 Qzf96 Qz1405 Qzd8a Qz46.
Lemma clear_tail_memory {F}(s t:state 64 F) dst len base size newlen rv ev:
mapped s ->frame_record ev ->active_child s ev ->
eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w size)) ->
scratchStart<=w2n base ->w2n base+size<=w2n ev ->has_word s(strlit "nlen")newlen ->
evaluate(expansion_tail dst len,s)=(Some(panSem.Return rv),t) ->expansion_memory s t ev.
Proof.
intros M Fr Ev D N Low High New Run.
destruct(returning_sequence (dynamic_clear dst len) _ _ _ _ eq_refl Run)as(u & Clear & Rest).
destruct(returning_sequence (panLang.Store (gas_addr(strlit "ev")32) (Var Local(strlit "nlen"))) _ _ _ _ eq_refl Rest)as(v & Store & End).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(dynamic_clear_range s u dst len base size (proj1 M) D N ltac:(change(size+32<18446744073709551616);lia) ltac:(pose proof(w2n_lt ev);lia) Clear)as(Loc & G & W).
assert(V:eval u(Var Local(strlit "nlen"))=Some(ValWord newlen))by(change(has_word u(strlit "nlen")newlen);unfold has_word in *;now rewrite Loc).
assert(Eu:active_child u ev)by(unfold active_child;now rewrite G).
destruct(stored_word u v _ _ _ _ (gas_address_eval u _ ev 32 Eu) V Store)as(_ & _ & Keep).
assert(Final:memory t=memory v)by(rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity).
split.
- intros x X;rewrite Final,Keep;[apply W;left;lia|intro Eq;subst x;rewrite frame_slot_offset in X by(change(dimword 64)with 18446744073709551616;lia);pose proof(proj1 Fr);lia].
- intros x X N32 N40;rewrite Final,Keep by exact N32;apply W;right;lia.
Qed.
Theorem within_expansion_memory {F}(s t:state 64 F) ev
(base len cap size:N) rv:
mapped s ->frame_record ev ->active_child s ev ->
gas_cell s ev 24=Word(n2w base) ->gas_cell s ev 32=Word(n2w len) ->gas_cell s ev 40=Word(n2w cap) ->
has_word s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->
scratchStart<=base ->len+size<=cap ->base+cap<=w2n ev ->
evaluate(expand_body,s)=(Some(panSem.Return rv),t) ->
expansion_memory s t ev.
Proof.
intros M Fr Ev Base Len Cap Size NZ Floor Enough Limit Run.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64) then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,seq_from_skip in Run by(rewrite if_zero by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & R1 & B1 & ->).
rewrite(frame_slot_read s ev 32 _ Ev (scalar_frame_access s ev 32 M Fr ltac:(lia) eq_refl) Len)in R1;injection R1 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & R2 & B2 & ->).
change(eval s(frame_slot 40)=Some v2)in R2.
rewrite(frame_slot_read s ev 40 _ Ev (scalar_frame_access s ev 40 M Fr ltac:(lia) eq_refl) Cap)in R2;injection R2 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & R3 & B3 & ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:has_word cstate(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_same]).
assert(CS:has_word cstate(strlit "expand_by")(n2w size))by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact Size]]).
change(eval cstate(add_locals "len" "expand_by")=Some v3)in R3.
rewrite(add_locals_eval _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as <-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:has_word entry(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]).
assert(C:has_word entry(strlit "cap")(n2w cap))by(apply bind_other;[discriminate|apply bind_same]).
assert(New:has_word entry(strlit "nlen")(n2w(len+size)))by apply bind_same.
assert(Sz:has_word entry(strlit "expand_by")(n2w size))by(repeat(apply bind_other;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 0))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if ((n2w cap:word 64) <+ n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));rewrite (@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_ <? _)eqn:H;[apply N.ltb_lt in H;lia|reflexivity]. }
unfold capacity_body in B3;rewrite seq_from_skip in B3 by(rewrite if_zero by exact Test;rewrite evaluate_eqn;reflexivity).
assert(A:eval entry clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(frame_slot_read entry ev 24 _ Ev (scalar_frame_access s ev 24 M Fr ltac:(lia) eq_refl) Base)as Slot.
remember(frame_slot 24)as expr in Slot |-;unfold clear_address;fold expr || idtac;rewrite <-Heqexpr;cbn[eval extra.OPT_MMAP];rewrite Slot,L.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
pose proof(clear_tail_memory entry u3 clear_address expand_quantity (n2w(base+len)) size (n2w(len+size)) rv ev M Fr Ev A Sz
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) New B3)as Pu.
exact Pu.
Qed.
End Qz1406.

Module Qz1407.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzf96 Qz4d4 Qzf6c Qz17 Qz4d Qzf6d Qz4c Qz7f Qze5 Qz5f Qzc Qz51 Qz1d Qz461 Qz2a0 Qz2bf Qzf6e.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import Qzf98 Qz1 Qz3 Qz49 Qz159 Qzdb Qz2e4 Qz152 Qzda Qzd91 Qz37f Qz55b Qzf95 Qzef9 Qz5.
Local Opaque evaluate.
Import Qz11c7 Qzf99 Qz1b Qz4d4 Qzed4 Qzef3 Qzf97.
Import Qz11c9 Qz11cc Qz1406 Qzd8a Qz46.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzf96 Qz4d4 Qzf6c Qz17 Qz4d Qzf6d Qz4c Qz7f Qze5 Qz5f Qzc Qz51 Qz1d Qz461 Qz2a0 Qz2bf Qzf6e.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import Qzf98 Qz1 Qz3 Qz49 Qz159 Qzdb Qz2e4 Qz152 Qzda Qzd91 Qz37f Qz55b Qzf95 Qzef9 Qz5.
Import Qz11c7 Qzf99 Qz1b Qz4d4 Qzed4 Qz46 Qzef3 Qzf97.
Import Qz11c9 Qz3c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzf96 Qz4d4 Qzf6c Qz17 Qz4d Qzf6d Qz4c Qz7f Qze5 Qz5f Qzc Qz51 Qz1d Qz461 Qz2a0 Qz2bf Qzf6e.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import Qzf98 Qz1 Qz3 Qz49 Qz159 Qzdb Qz2e4 Qz152 Qzda Qzd91 Qz37f Qz55b Qzf95 Qzef9 Qz5.
Import Qzf99 Qz11cc Qzd8a.
Lemma reserve_and_clear_memory {F}(s t:state 64 F) ev
(fp sp base cap nc:word 64):
mapped s ->frame_record ev ->active_child s ev ->guest_arenas s ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n nc ->
gas_cell s ev 24=Word base ->has_word s(strlit "cap")cap ->has_word s(strlit "ncap")nc ->
evaluate(reserve_and_clear,s)=(None,t) ->
expansion_memory s t ev /\active_child t ev /\locals t=locals s /\gas_cell t ev 24=Word base /\w2n base+w2n nc<=w2n ev.
Proof.
intros M Fr Active Arena Fp Sp Ord Below Floor Covered Grow Base Cap New Run.
destruct(seq_done _ _ _ _ Run)as(u & Alloc & Rest);destruct(seq_done _ _ _ _ Rest)as(v & Clear & Store).
destruct(reserve_frame_effect s u _ fp sp (nc-cap)%w (proj1 M)Arena Fp Sp Ord
(eval_capacity_delta s cap nc Cap New) Alloc)as(Room & Au & Lu & Mu & ptr & Gu).
pose proof(w2n_lt ev)as Fit;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite word_sub_w2n in Room by(apply WORD_LS;exact Grow).
assert(Keys:forall k,List.In k expansion_global_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k I;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;cbn in I;intuition discriminate|reflexivity]. }
assert(Ev:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;auto 9);exact Active).
assert(Cu:has_word u(strlit "cap")cap)by(unfold has_word;now rewrite Lu).
assert(Nu:has_word u(strlit "ncap")nc)by(unfold has_word;now rewrite Lu).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Mapped.
assert(D:eval u slack_start=Some(ValWord(base+cap)%w)).
{ assert(Slot:eval u(frame_slot 24)=Some(ValWord base)).
{ apply(frame_slot_read u ev);[exact Ev|apply(scalar_frame_access u ev 24 Mapped Fr ltac:(lia) eq_refl)|unfold gas_cell;rewrite Mu;exact Base]. }
unfold slack_start;remember(frame_slot 24)as expr in Slot |- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Cu.
change(Some(ValWord(base+(cap+n2w 0))%w)=Some(ValWord(base+cap)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
set(amount:=w2n(nc-cap)%w).
assert(Count:eval u capacity_delta=Some(ValWord(n2w amount)))by(unfold amount;rewrite n2w_w2n;exact(eval_capacity_delta u cap nc Cu Nu)).
assert(Bytes:amount=w2n nc-w2n cap)by(unfold amount;rewrite word_sub_w2n by(apply WORD_LS;exact Grow);reflexivity).
assert(Start:w2n(base+cap)%w=w2n base+w2n cap)by(unfold word_add;rewrite w2n_n2w,N.mod_small by lia;reflexivity).
destruct(dynamic_clear_range u v slack_start capacity_delta (base+cap)%w amount (proj1 Mapped) D Count
ltac:(change(amount+32<18446744073709551616);lia) ltac:(lia) Clear)as(Lv & Gv & W).
pose proof(proj1(store_keeps_bindings _ _ _ _ Store))as Lt;pose proof(proj2(store_keeps_bindings _ _ _ _ Store))as Gt.
assert(Addr:eval v(gas_addr(strlit "ev")40)=Some(ValWord(ev+n2w 40)%w))by(apply gas_address_eval;now rewrite Gv).
assert(Nv:eval v(Var Local(strlit "ncap"))=Some(ValWord nc))by(change(has_word v(strlit "ncap")nc);unfold has_word;now rewrite Lv).
pose proof(proj2(proj2(stored_word _ _ _ _ _ _ Addr Nv Store)))as Wt.
assert(At:guest_arenas t).
{ destruct Au as(h & f & top & Ptr & Good);exists h,f,top;split;[unfold arena_pointers;rewrite Gt,Gv;exact Ptr|exact Good]. }
assert(High:forall a,w2n ev<=w2n a ->a<>(ev+n2w 40)%w ->memory t a=memory s a).
{ intros a H Diff;rewrite Wt by exact Diff;rewrite W by(right;lia);now rewrite Mu. }
split;[split|split;[unfold active_child;now rewrite Gt,Gv|split;[congruence|split;[|lia]]]].
- intros a H;rewrite Wt by(apply scratch_frame_slot_disjoint;try exact Fr;lia);rewrite W by(left;lia);now rewrite Mu.
- intros a H _ Dif;exact(High a H Dif).
- unfold gas_cell;rewrite High;[exact Base|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(proj1(Qz64.offset_equal ev 24 40 eq_refl eq_refl))in E;discriminate E].
Qed.
Theorem growth_arm_memory {F}(s t:state 64 F) ev
(fp sp base cap newlen:word 64):
mapped s ->frame_record ev ->active_child s ev ->guest_arenas s ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->
w2n cap<=w2n newlen ->w2n newlen+1024<dimword 64 ->
gas_cell s ev 24=Word base ->has_word s(strlit "cap")cap ->has_word s(strlit "nlen")newlen ->
evaluate(growth_arm,s)=(None,t) ->
expansion_memory s t ev /\active_child t ev /\gas_cell t ev 24=Word base /\w2n base+w2n newlen<=w2n ev /\
(forall k w,k<>cap_name ->has_word s k w ->has_word t k w).
Proof.
intros M Fr Active Arena Fp Sp Ord Below Floor Covered Increase Safe Base Cap New Run.
change(evaluate(Dec cap_name One initial_capacity(Seq growth_choice reserve_and_clear),s)=(None,t))in Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(v & u & Calc & Body & ->).
rewrite(doubled_capacity s cap Cap)in Calc;injection Calc as <-.
set(d:=(cap*n2w 2)%w);set(en:=set_var cap_name(ValWord d)s).
change(evaluate(Seq growth_choice reserve_and_clear,en)=(None,u))in Body.
destruct(seq_done _ _ _ _ Body)as(mid & Choose & Rest).
assert(L:has_word en(strlit "nlen")newlen)by(apply bind_other;[discriminate|exact New]).
pose proof(capacity_choice_run en mid d newlen (bind_same _ _ _) L Choose)as Eq;subst mid.
set(after:=choice_state en d newlen)in *;set(nc:=proposed_capacity d newlen).
assert(Cover:w2n newlen<=w2n nc)by apply(proposed_room _ _ Safe).
assert(Keep:forall k w,k<>cap_name ->has_word s k w ->has_word after k w).
{ intros k w Dif H;unfold after,choice_state;destruct(_ <? _);repeat(apply bind_other;[congruence|]);exact H. }
assert(Nc:has_word after cap_name nc)by(unfold after,choice_state,nc,proposed_capacity;destruct(_ <? _);apply bind_same).
assert(Ca:has_word after(strlit "cap")cap)by(apply Keep;[discriminate|exact Cap]).
assert(Same:memory_globals after=memory_globals s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Dom:memaddrs after=memaddrs s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Endian:be after=be s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Ma:mapped after)by(unfold after,choice_state;destruct(_ <? _);exact M).
assert(Aa:guest_arenas after)by(unfold after,choice_state;destruct(_ <? _);exact Arena).
assert(Gl:globals after=globals s)by exact(f_equal snd Same).
assert(Ba:gas_cell after ev 24=Word base)by(unfold gas_cell;rewrite(f_equal fst Same:memory after=memory s);exact Base).
destruct(reserve_and_clear_memory after u ev fp sp base cap nc
Ma Fr ltac:(unfold active_child;rewrite Gl;exact Active) Aa ltac:(now rewrite Gl) ltac:(now rewrite Gl) Ord Below Floor Covered ltac:(lia) Ba Ca Nc Rest)as(Pu & ActiveU & Lu & Bu & Room).
split;[|split;[exact ActiveU|]].
{ change(expansion_memory s u ev);unfold expansion_memory in *;rewrite <-(f_equal fst Same:memory after=memory s);exact Pu. }
split;[exact Bu|split;[lia|]].
intros k w Dif H;apply leave_word;[congruence|unfold has_word;rewrite Lu;apply Keep;assumption].
Qed.
Theorem growing_expansion_memory {F}(s t:state 64 F) ev
(base len cap size:N)(fp sp:word 64) rv:
mapped s ->frame_record ev ->active_child s ev ->guest_arenas s ->
gas_cell s ev 24=Word(n2w base) ->gas_cell s ev 32=Word(n2w len) ->gas_cell s ev 40=Word(n2w cap) ->
has_word s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=base ->base+cap<=w2n fp ->
cap<len+size ->len+size+1024<dimword 64 ->
evaluate(expand_body,s)=(Some(panSem.Return rv),t) ->
expansion_memory s t ev.
Proof.
intros M Fr Ev Arena Base Len Cap Size NZ Fp Sp Ord Below Floor Limit Growing Safe Run.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64) then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,seq_from_skip in Run by(rewrite if_zero by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & R1 & B1 & ->).
rewrite(frame_slot_read s ev 32 _ Ev (scalar_frame_access s ev 32 M Fr ltac:(lia) eq_refl) Len)in R1;injection R1 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & R2 & B2 & ->).
change(eval s(frame_slot 40)=Some v2)in R2.
rewrite(frame_slot_read s ev 40 _ Ev (scalar_frame_access s ev 40 M Fr ltac:(lia) eq_refl) Cap)in R2;injection R2 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & R3 & B3 & ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:has_word cstate(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_same]).
assert(CS:has_word cstate(strlit "expand_by")(n2w size))by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact Size]]).
change(eval cstate(add_locals "len" "expand_by")=Some v3)in R3.
rewrite(add_locals_eval _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as <-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:has_word entry(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]).
assert(C:has_word entry(strlit "cap")(n2w cap))by(apply bind_other;[discriminate|apply bind_same]).
assert(New:has_word entry(strlit "nlen")(n2w(len+size)))by apply bind_same.
assert(Sz:has_word entry(strlit "expand_by")(n2w size))by(repeat(apply bind_other;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 1))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if ((n2w cap:word 64) <+ n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 1:word 64)));rewrite (@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_ <? _)eqn:H;[reflexivity|apply N.ltb_ge in H;lia]. }
unfold capacity_body in B3.
destruct(returning_sequence (If expansion_cond growth_arm panLang.Skip) _ _ _ _ eq_refl B3)as(mid & Branch & Tail).
rewrite(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite Test in Branch.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Branch;cbn iota in Branch.

destruct(growth_arm_memory entry mid ev fp sp (n2w base)(n2w cap)(n2w(len+size)) M Fr Ev Arena Fp Sp Ord Below
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)
ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia) ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) Base C New Branch)as(Pm & ActiveM & Bm & Room & Keep).
rewrite !w2n_n2w,!N.mod_small in Room by lia.
assert(Mm:mapped mid)by exact(mapped_preserved _ _ _ _ Branch (M:mapped entry)).
assert(Lm:has_word mid(strlit "len")(n2w len))by(apply Keep;[discriminate|exact L]).
assert(A:eval mid clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(frame_slot_read mid ev 24 _ ActiveM (scalar_frame_access mid ev 24 Mm Fr ltac:(lia) eq_refl) Bm)as Slot.
unfold clear_address;remember(frame_slot 24)as expr in Slot |- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Lm.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
pose proof(clear_tail_memory mid u3 clear_address expand_quantity (n2w(base+len)) size (n2w(len+size)) rv ev Mm Fr ActiveM A (Keep (strlit "expand_by")(n2w size) ltac:(discriminate) Sz)
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) (Keep (strlit "nlen")(n2w(len+size)) ltac:(discriminate) New) Tail)as Pu.
change(expansion_memory entry u3 ev);destruct Pm as(Lo & Hi),Pu as(Lo' & Hi');split.
- intros x X;rewrite Lo' by exact X;exact(Lo x X).
- intros x X N32 N40;rewrite Hi' by assumption;exact(Hi x X N32 N40).
Qed.
End Qz1407.

Module Qz1408.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzf96 Qz4d4 Qzf6c Qz17 Qz4d Qzf6d Qz4c Qz7f Qze5 Qz5f Qzc Qz51 Qz1d Qz461 Qz2a0 Qz2bf Qzf6e.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import Qzf98 Qz1 Qz3 Qz49 Qz159 Qz2e4 Qz152 Qzda Qzd91 Qz37f Qz55b Qzf95 Qzef9 Qz5.
Import Qz11c7 Qz1b Qz4d4 Qzed4 Qz46 Qzef3 Qzf97.
Import Qz11c8 Qz4b.
Import Qz11c9 Qz3c.

Import Qz843 Qzdb.
Import Qzf99 Qz11cc.
Import Qz11cb Qz113c.
Import Qz11ca Qz11cd Qz11ce Qz11cf Qzd8a Qz1407.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Lemma reserve_buffer_capacity {F}(s t:state 64 F) ev
(fp sp base cap nc:word 64):
mapped s ->frame_record ev ->active_child s ev ->guest_arenas s ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n nc ->
gas_cell s ev 24=Word base ->has_word s(strlit "cap")cap ->has_word s(strlit "ncap")nc ->
evaluate(reserve_and_clear,s)=(None,t) ->
reserved_capacity t ev base nc.
Proof.
intros M Fr Ev0 Arena Fp Sp Ord Below Floor Covered Grow Base Cap New Run.
pose proof(reserve_and_clear_memory s t ev fp sp base cap nc M Fr Ev0 Arena Fp Sp Ord Below Floor Covered Grow Base Cap New Run)as(_ & _ & _ & Bt & _).
destruct(seq_done _ _ _ _ Run)as(u & Alloc & Rest);destruct(seq_done _ _ _ _ Rest)as(v & Clear & Store).
destruct(reserve_frame_effect s u _ fp sp (nc-cap)%w (proj1 M)Arena Fp Sp Ord
(eval_capacity_delta s cap nc Cap New) Alloc)as(Room & Au & Lu & Mu & ptr & Gu).
pose proof(w2n_lt ev)as Fit;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite word_sub_w2n in Room by(apply WORD_LS;exact Grow).
assert(Keys:forall k,List.In k expansion_global_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k I;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;cbn in I;intuition discriminate|reflexivity]. }
assert(Ev:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;auto 9);exact Ev0).
assert(Cu:has_word u(strlit "cap")cap)by(unfold has_word;now rewrite Lu).
assert(Nu:has_word u(strlit "ncap")nc)by(unfold has_word;now rewrite Lu).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Mapped.
assert(D:eval u slack_start=Some(ValWord(base+cap)%w)).
{ assert(Slot:eval u(frame_slot 24)=Some(ValWord base)).
{ apply(frame_slot_read u ev);[exact Ev|apply(scalar_frame_access u ev 24 Mapped Fr ltac:(lia) eq_refl)|unfold gas_cell;rewrite Mu;exact Base]. }
unfold slack_start;remember(frame_slot 24)as expr in Slot |- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Cu.
change(Some(ValWord(base+(cap+n2w 0))%w)=Some(ValWord(base+cap)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
set(amount:=w2n(nc-cap)%w).
assert(Count:eval u capacity_delta=Some(ValWord(n2w amount)))by(unfold amount;rewrite n2w_w2n;exact(eval_capacity_delta u cap nc Cu Nu)).
assert(Bytes:amount=w2n nc-w2n cap)by(unfold amount;rewrite word_sub_w2n by(apply WORD_LS;exact Grow);reflexivity).
assert(Start:w2n(base+cap)%w=w2n base+w2n cap)by(unfold word_add;rewrite w2n_n2w,N.mod_small by lia;reflexivity).
destruct(dynamic_clear_range u v slack_start capacity_delta (base+cap)%w amount (proj1 Mapped) D Count
ltac:(change(amount+32<18446744073709551616);lia) ltac:(lia) Clear)as(Lv & Gv & W).
pose proof(proj1(store_keeps_bindings _ _ _ _ Store))as Lt;pose proof(proj2(store_keeps_bindings _ _ _ _ Store))as Gt.
assert(Addr:eval v(gas_addr(strlit "ev")40)=Some(ValWord(ev+n2w 40)%w))by(apply gas_address_eval;now rewrite Gv).
assert(Nv:eval v(Var Local(strlit "ncap"))=Some(ValWord nc))by(change(has_word v(strlit "ncap")nc);unfold has_word;now rewrite Lv).
assert(SP:w2n sp<=scratchEnd)by(change scratchEnd with 2965299200;lia).
destruct(reserve_frame_end s u _ fp sp (nc-cap)%w (proj1 M) SP Fp Sp Ord (eval_capacity_delta s cap nc Cap New) Alloc)as(Gp & FitQ).
exists nc,(heap_next fp(nc-cap)%w);split;[exact Bt|split;[exact(proj1(proj2(stored_word _ _ _ _ _ _ Addr Nv Store)))|]].
split;[rewrite Gt,Gv,Gp,FLOOKUP_UPDATE;reflexivity|];rewrite word_sub_w2n in FitQ by(apply WORD_LS;exact Grow);repeat split;lia.
Qed.

Theorem chosen_buffer_capacity {F}(s t:state 64 F) ev
(fp sp base cap newlen:word 64):
mapped s ->frame_record ev ->active_child s ev ->guest_arenas s ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->
w2n cap<=w2n newlen ->w2n newlen+1024<dimword 64 ->
gas_cell s ev 24=Word base ->has_word s(strlit "cap")cap ->has_word s(strlit "nlen")newlen ->
evaluate(growth_arm,s)=(None,t) ->
reserved_capacity t ev base newlen.
Proof.
intros M Fr Ev0 Arena Fp Sp Ord Below Floor Covered Increase Safe Base Cap New Run.
change(evaluate(Dec cap_name One initial_capacity(Seq growth_choice reserve_and_clear),s)=(None,t))in Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(v & u & Calc & Body & ->).
rewrite(doubled_capacity s cap Cap)in Calc;injection Calc as <-.
set(d:=(cap*n2w 2)%w);set(en:=set_var cap_name(ValWord d)s).
change(evaluate(Seq growth_choice reserve_and_clear,en)=(None,u))in Body.
destruct(seq_done _ _ _ _ Body)as(mid & Choose & Rest).
assert(L:has_word en(strlit "nlen")newlen)by(apply bind_other;[discriminate|exact New]).
pose proof(capacity_choice_run en mid d newlen (bind_same _ _ _) L Choose)as Eq;subst mid.
set(after:=choice_state en d newlen)in *;set(nc:=proposed_capacity d newlen).
assert(Cover:w2n newlen<=w2n nc)by apply(proposed_room _ _ Safe).
assert(Keep:forall k w,k<>cap_name ->has_word s k w ->has_word after k w).
{ intros k w Dif H;unfold after,choice_state;destruct(_ <? _);repeat(apply bind_other;[congruence|]);exact H. }
assert(Nc:has_word after cap_name nc)by(unfold after,choice_state,nc,proposed_capacity;destruct(_ <? _);apply bind_same).
assert(Ca:has_word after(strlit "cap")cap)by(apply Keep;[discriminate|exact Cap]).
assert(Same:memory_globals after=memory_globals s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Dom:memaddrs after=memaddrs s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Endian:be after=be s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Ma:mapped after)by(unfold after,choice_state;destruct(_ <? _);exact M).
assert(Aa:guest_arenas after)by(unfold after,choice_state;destruct(_ <? _);exact Arena).
assert(Gl:globals after=globals s)by exact(f_equal snd Same).
assert(Ba:gas_cell after ev 24=Word base)by(unfold gas_cell;rewrite(f_equal fst Same:memory after=memory s);exact Base).
destruct(reserve_buffer_capacity after u ev fp sp base cap nc
Ma Fr ltac:(unfold active_child;rewrite Gl;exact Ev0) Aa ltac:(now rewrite Gl) ltac:(now rewrite Gl) Ord Below Floor Covered ltac:(lia) Ba Ca Nc Rest)as(c & f & Bc & Cc & PtrFinal & Low & Le & Fits).
exists c,f;repeat split;try assumption;lia.
Qed.

Theorem within_buffer_placement {F}(s t:state 64 F) ev
(base len cap size:N) rv:
mapped s ->frame_record ev ->active_child s ev ->guest_arenas s ->
gas_cell s ev 24=Word(n2w base) ->gas_cell s ev 32=Word(n2w len) ->gas_cell s ev 40=Word(n2w cap) ->
has_word s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->
scratchStart<=base ->len+size<=cap ->base+cap<=w2n ev ->
evaluate(expand_body,s)=(Some(panSem.Return rv),t) ->
placed_frame_buffer s ev ->placed_frame_buffer t ev.
Proof.
intros M Fr Ev0 Arena Base Len Cap Size NZ Floor Enough Limit Run Buf.
pose proof Ev0 as Ev.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64) then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,seq_from_skip in Run by(rewrite if_zero by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & R1 & B1 & ->).
rewrite(frame_slot_read s ev 32 _ Ev (scalar_frame_access s ev 32 M Fr ltac:(lia) eq_refl) Len)in R1;injection R1 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & R2 & B2 & ->).
change(eval s(frame_slot 40)=Some v2)in R2.
rewrite(frame_slot_read s ev 40 _ Ev (scalar_frame_access s ev 40 M Fr ltac:(lia) eq_refl) Cap)in R2;injection R2 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & R3 & B3 & ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:has_word cstate(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_same]).
assert(CS:has_word cstate(strlit "expand_by")(n2w size))by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact Size]]).
change(eval cstate(add_locals "len" "expand_by")=Some v3)in R3.
rewrite(add_locals_eval _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as <-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:has_word entry(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]).
assert(C:has_word entry(strlit "cap")(n2w cap))by(apply bind_other;[discriminate|apply bind_same]).
assert(New:has_word entry(strlit "nlen")(n2w(len+size)))by apply bind_same.
assert(Sz:has_word entry(strlit "expand_by")(n2w size))by(repeat(apply bind_other;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 0))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if ((n2w cap:word 64) <+ n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));rewrite (@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_ <? _)eqn:H;[apply N.ltb_lt in H;lia|reflexivity]. }
unfold capacity_body in B3;rewrite seq_from_skip in B3 by(rewrite if_zero by exact Test;rewrite evaluate_eqn;reflexivity).
assert(A:eval entry clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(frame_slot_read entry ev 24 _ Ev (scalar_frame_access s ev 24 M Fr ltac:(lia) eq_refl) Base)as Slot.
remember(frame_slot 24)as expr in Slot |-;unfold clear_address;fold expr || idtac;rewrite <-Heqexpr;cbn[eval extra.OPT_MMAP];rewrite Slot,L.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }

assert(R:reserved_capacity entry ev (n2w base) (n2w(len+size))).
{ destruct Buf as(f & Fp & _ & _ & EndCap);exists(n2w cap),f;split;[exact Base|split;[exact Cap|split;[exact Fp|]]].
unfold load_table in EndCap;unfold gas_cell in Base,Cap;rewrite Base,Cap in EndCap;cbn[theWord]in EndCap;rewrite !w2n_n2w,!N.mod_small in EndCap |- * by lia;repeat split;try assumption;repeat rewrite w2n_n2w,N.mod_small by lia;lia. }
change(placed_frame_buffer u3 ev);exact(expansion_tail_buffer entry u3 clear_address expand_quantity (n2w(base+len)) size (n2w base)(n2w(len+size)) rv ev M Fr Ev A Sz ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) New R B3).
Qed.

Theorem growing_buffer_placement {F}(s t:state 64 F) ev
(base len cap size:N)(fp sp:word 64) rv:
mapped s ->frame_record ev ->active_child s ev ->guest_arenas s ->
gas_cell s ev 24=Word(n2w base) ->gas_cell s ev 32=Word(n2w len) ->gas_cell s ev 40=Word(n2w cap) ->
has_word s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=base ->base+cap<=w2n fp ->
cap<len+size ->len+size+1024<dimword 64 ->
evaluate(expand_body,s)=(Some(panSem.Return rv),t) ->
placed_frame_buffer s ev ->placed_frame_buffer t ev.
Proof.
intros M Fr Ev0 Arena Base Len Cap Size NZ Fp Sp Ord Below Floor Limit Growing Safe Run Buf.
pose proof Ev0 as Ev.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64) then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,seq_from_skip in Run by(rewrite if_zero by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & R1 & B1 & ->).
rewrite(frame_slot_read s ev 32 _ Ev (scalar_frame_access s ev 32 M Fr ltac:(lia) eq_refl) Len)in R1;injection R1 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & R2 & B2 & ->).
change(eval s(frame_slot 40)=Some v2)in R2.
rewrite(frame_slot_read s ev 40 _ Ev (scalar_frame_access s ev 40 M Fr ltac:(lia) eq_refl) Cap)in R2;injection R2 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & R3 & B3 & ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:has_word cstate(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_same]).
assert(CS:has_word cstate(strlit "expand_by")(n2w size))by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact Size]]).
change(eval cstate(add_locals "len" "expand_by")=Some v3)in R3.
rewrite(add_locals_eval _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as <-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:has_word entry(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]).
assert(C:has_word entry(strlit "cap")(n2w cap))by(apply bind_other;[discriminate|apply bind_same]).
assert(New:has_word entry(strlit "nlen")(n2w(len+size)))by apply bind_same.
assert(Sz:has_word entry(strlit "expand_by")(n2w size))by(repeat(apply bind_other;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 1))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if ((n2w cap:word 64) <+ n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 1:word 64)));rewrite (@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_ <? _)eqn:H;[reflexivity|apply N.ltb_ge in H;lia]. }
unfold capacity_body in B3.
destruct(returning_sequence (If expansion_cond growth_arm panLang.Skip) _ _ _ _ eq_refl B3)as(mid & Branch & Tail).
rewrite(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite Test in Branch.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Branch;cbn iota in Branch.

destruct(growth_arm_memory entry mid ev fp sp (n2w base)(n2w cap)(n2w(len+size)) M Fr Ev0 Arena Fp Sp Ord Below
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)
ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia) ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) Base C New Branch)as(_ & ActiveM & Bm & Room & Keep).
rewrite !w2n_n2w,!N.mod_small in Room by lia.
assert(Mm:mapped mid)by exact(mapped_preserved _ _ _ _ Branch (M:mapped entry)).
assert(Lm:has_word mid(strlit "len")(n2w len))by(apply Keep;[discriminate|exact L]).
assert(A:eval mid clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(frame_slot_read mid ev 24 _ ActiveM (scalar_frame_access mid ev 24 Mm Fr ltac:(lia) eq_refl) Bm)as Slot.
unfold clear_address;remember(frame_slot 24)as expr in Slot |- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Lm.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
pose proof(chosen_buffer_capacity entry mid ev fp sp (n2w base)(n2w cap)(n2w(len+size)) M Fr Ev0 Arena Fp Sp Ord Below
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)
ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia) ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) Base C New Branch)as Reservation.
change(placed_frame_buffer u3 ev).
exact(expansion_tail_buffer mid u3 clear_address expand_quantity (n2w(base+len)) size (n2w base) (n2w(len+size)) rv ev Mm Fr ActiveM A (Keep (strlit "expand_by")(n2w size) ltac:(discriminate) Sz)
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) (Keep (strlit "nlen")(n2w(len+size)) ltac:(discriminate) New) Reservation Tail).
Qed.
End Qz1408.

Module Qz1409.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import Qz17 Qz46 Qze5 Qzd8a Qz5f Qz113c Qz5 Qz3 Qz49 Qz1 Qz1197 Qz1408 Qzf95 Qzdb Qzd91 Qz843 Qz51 Qz50 Qz1a6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma zero_expansion_layout {F}(s t:state 64 F)r:
has_word s(strlit "expand_by")(n2w 0) ->evaluate(function_body guestFn_extend_memory,s)=(r,t) ->
state_frame t=state_frame s.
Proof.
intros Zero Run;rewrite evaluate_eqn in Run;cbn[function_body guestFn_extend_memory body evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run.
unfold has_word in Zero;rewrite Zero in Run;change(word_cmp Equal (n2w 0)(n2w 0:word 64))with true in Run;cbn[ValWord]in Run.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Run;cbn iota in Run.
rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;reflexivity.
Qed.
Theorem bounded_expansion_buffer {F}(v out:state 64 F) ev amount rv fp sp:
mapped v ->frame_record ev ->active_child v ev ->guest_arenas v ->
FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->placed_frame_buffer v ev ->
has_word v(strlit "expand_by")amount ->w2n amount<274877906944 ->
evaluate(expand_body,v)=(Some(panSem.Return rv),out) ->placed_frame_buffer out ev.
Proof.
intros Mv Ev Active Arena Fp Sp Ord Below Buf Sz Small Expand.
destruct(classic(amount=n2w 0))as[->|Nonzero].
- apply(buffer_data_transfer v out ev);[|exact Buf].
pose proof(zero_expansion_layout v out _ Sz Expand)as E;change(memory_globals(state_frame out)=memory_globals(state_frame v));now rewrite E.
- pose proof Buf as(f & Fp' & Floor & Length & Cap);rewrite Fp in Fp';injection Fp' as <-.
pose proof(proj1(proj2 Ev))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Safe:w2n(load_table(memory v)ev 32)+w2n amount+1024<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
set(base:=load_table(memory v)ev 24)in *;set(len:=load_table(memory v)ev 32)in *;set(cap:=load_table(memory v)ev 40)in *.
assert(B:gas_cell v ev 24=Word(n2w(w2n base)))by(rewrite n2w_w2n;apply load_cell_word).
assert(L:gas_cell v ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply load_cell_word).
assert(C:gas_cell v ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;apply load_cell_word).
assert(Sz':has_word v(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ:n2w(w2n amount)<>(n2w 0:word 64))by(now rewrite n2w_w2n).
destruct(N.le_gt_cases (w2n len+w2n amount)(w2n cap))as[Within|Grow].
+ exact(within_buffer_placement v out ev
(w2n base)(w2n len)(w2n cap)(w2n amount) rv Mv Ev Active Arena B L C Sz' NZ Floor Within ltac:(lia) Expand Buf).
+ exact(growing_buffer_placement v out ev
(w2n base)(w2n len)(w2n cap)(w2n amount)fp sp rv Mv Ev Active Arena B L C Sz' NZ Fp Sp Ord ltac:(lia) Floor Cap Grow Safe Expand Buf).
Qed.
End Qz1409.

Module Qz140a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzf96 Qz4d4 Qzf6c Qz17 Qz4d Qzf6d Qz4c Qz7f Qze5 Qz5f Qzc Qz51 Qz1d Qz461 Qz2a0 Qz2bf Qzf6e.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import Qzf98 Qz1 Qz3 Qz49 Qz159 Qz2e4 Qz152 Qzda Qzd91 Qz37f Qz55b Qzf95 Qzef9 Qz5.
Import Qz11c7 Qz1b Qz4d4 Qzed4 Qz46 Qzef3 Qzf97.
Import Qz11c8 Qz4b.
Import Qz11c9 Qz3c.

Import Qz843 Qzdb.
Import Qzf99 Qz11cc.
Import Qz11cb Qz113c.
Import Qz11ca Qz11cd Qz11ce Qz11cf Qzd8a Qz1407.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1409 Qz2ff Qz7e Qz1a3 Qz50 Qz2a5 Qz2f5 Qz3e.
Lemma expansion_result_length {F}(s t:state 64 F)ev (len size:N) rv:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 32=Word(n2w len) ->
has_word s(strlit "expand_by")(n2w size) ->evaluate(expand_body,s)=(Some(panSem.Return rv),t) ->
gas_cell t ev 32=Word(n2w(len+size)).
Proof.
intros M Fr Ev Len Size Run.
destruct(classic(n2w size=(n2w 0:word 64)))as[Zero|NZ].
{ rewrite Zero in Size;pose proof(zero_expansion_layout s t _ Size Run)as Eq.
change(gas_cell(state_frame t)ev 32=Word(n2w(len+size)));rewrite Eq,<-word_add_n2w,Zero,(proj1 WORD_ADD_0);exact Len. }
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64) then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,seq_from_skip in Run by(rewrite if_zero by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & R1 & B1 & ->).
rewrite(frame_slot_read s ev 32 _ Ev (scalar_frame_access s ev 32 M Fr ltac:(lia) eq_refl) Len)in R1;injection R1 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & R2 & B2 & ->).
change(eval s(frame_slot 40)=Some v2)in R2.

destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & R3 & B3 & ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:has_word cstate(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_same]).
assert(CS:has_word cstate(strlit "expand_by")(n2w size))by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact Size]]).
change(eval cstate(add_locals "len" "expand_by")=Some v3)in R3.
rewrite(add_locals_eval _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as <-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:has_word entry(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]).
assert(New:has_word entry(strlit "nlen")(n2w(len+size)))by apply bind_same.
unfold capacity_body in B3.
destruct(returning_sequence (If expansion_cond growth_arm panLang.Skip) _ _ _ _ eq_refl B3)as(mid & Grow & Tail).
destruct(returning_sequence (dynamic_clear clear_address expand_quantity) _ _ _ _ eq_refl Tail)as(u & Clear & Rest).
destruct(returning_sequence (panLang.Store(gas_addr(strlit "ev")32)(Var Local(strlit "nlen"))) _ _ _ _ eq_refl Rest)as(v & Store & End).
assert(Em:active_child mid ev).
{ assert(K:FLOOKUP(globals mid)(strlit "ev")=FLOOKUP(globals entry)(strlit "ev")).
{ refine(full_globals_sound (strlit "ev") _ (preserves_key_sound _ 5) (If expansion_cond growth_arm panLang.Skip) _ entry mid None (proj1 M) Grow);vm_compute;reflexivity. }
unfold active_child;rewrite K;exact Ev. }
assert(Mm:mapped mid)by exact(mapped_preserved _ entry _ _ Grow M).
assert(Eu:active_child u ev).
{ assert(K:FLOOKUP(globals u)(strlit "ev")=FLOOKUP(globals mid)(strlit "ev")).
{ refine(full_globals_sound (strlit "ev") _ (preserves_key_sound _ 5) (dynamic_clear clear_address expand_quantity) _ mid u None (proj1 Mm) Clear);vm_compute;reflexivity. }
unfold active_child;rewrite K;exact Em. }
assert(Lm:has_word mid(strlit "nlen")(n2w(len+size))).
{ unfold has_word;rewrite(framed_sound (strlit "nlen") (If expansion_cond growth_arm panLang.Skip) eq_refl entry mid None Grow Logic.I);exact New. }
assert(Lu:has_word u(strlit "nlen")(n2w(len+size))).
{ unfold has_word;rewrite(framed_sound (strlit "nlen") (dynamic_clear clear_address expand_quantity) eq_refl mid u None Clear Logic.I);exact Lm. }
destruct(Qz4c.stored_word u v _ (Var Local(strlit "nlen")) _ _ (gas_address_eval u _ ev 32 Eu) Lu Store)as(_ & Val & _).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-.
all: exact Val.
Qed.
End Qz140a.

Module Qz140b.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qzc7 Qz49.
Import Qzc8.
Import backend_common.
Import Qzf9a Qzd7 Qz63 Qz159.
Import Qzf9b Qz3fb.
Import Qzf9c Qz2d6.
Local Opaque guest_table evaluate.
Import Qzfa7.
Import Qzfa8.
(* Coverage postcondition of extend_memory_cost1 and charge_with_memory. *)
Lemma ceil32_bounds {F}(s t:state 64 F)x z:
code s=guest_table ->has_word s(strlit "v")x ->evaluate(function_body guestFn_ceil32,s)=(Some(panSem.Return(ValWord z)),t) ->
z<>gas_ceiling_word ->w2n x<=w2n z /\w2n z mod 32=0 /\(w2n x mod 32=0 ->z=x).
Proof.
intros C X Run Fin;destruct(returned_decl _ _ _ _ _ _ _ Run)as(rem & u & Read & Tail & _).
cbn[eval extra.OPT_MMAP]in Read;rewrite X in Read.
change(Some(ValWord(n2w(N.land(w2n x)(N.ones 5))))=Some rem)in Read;rewrite N.land_ones in Read;change(2^5)with 32 in Read;injection Read as <-.
lazymatch type of Tail with evaluate(_,?en)=_=>set(st:=en)in Tail end.
set(r:=w2n x mod 32);assert(R:r<32)by(apply N.mod_lt;discriminate).
assert(V:has_word st(strlit "v")x)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Rem:has_word st(strlit "r")(n2w r))by reflexivity.
lazymatch type of Tail with evaluate(Seq(If ?g _ _) _,_)=_=>assert(G:eval st g=Some(ValWord(if bool_decide(n2w r=n2w 0:>word 64)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Rem;reflexivity) end.
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Path;destruct(bool_decide _)eqn:Z.
- change(FLOOKUP(locals st)(strlit "v")=Some(ValWord z))in Path;rewrite V in Path;injection Path as <-.
apply bool_decide_spec in Z;apply(f_equal w2n)in Z;rewrite w2n_n2w,N.mod_small in Z by(change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[exact Z|reflexivity]].
- destruct(returned_bind_state _ _ _ _ _ _ _ _ Path)as(vs & pc & ls & sh & val & mid & last & Args & L & Body & End & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite V,Rem in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code st)with(code s)in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply returned_expression in End;cbn[eval set_var set_locals locals]in End;rewrite FLOOKUP_UPDATE in End;injection End as ->.
lazymatch type of Body with evaluate(_,?en)=_=>destruct(nonsaturated_add_extent en mid x ((n2w 32)-(n2w r))%w (ValWord z) eq_refl eq_refl Body ltac:(intro Eq;injection Eq as Eq;contradiction))as(w & Eq & Exact)end.
injection Eq as <-;assert(Rw:w2n(n2w r:word 64)=r)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
rewrite word_sub_w2n in Exact by(apply WORD_LS;rewrite Rw;change(r<=32);lia).
rewrite Rw in Exact;change(w2n(n2w 32:word 64))with 32 in Exact.
pose proof(N.div_mod (w2n x) 32 ltac:(discriminate))as Parts;fold r in Parts.
assert(Rnz:r<>0).
{ intro R0;assert(T:bool_decide((n2w r:word 64)=n2w 0)=true)by(apply bool_decide_spec;rewrite R0;reflexivity);congruence. }
split;[lia|split;[replace(w2n z)with((w2n x/32+1)*32)by lia;apply N.mod_mul;discriminate|intro Al;unfold r in Rnz;contradiction]].
Qed.
End Qz140b.

Module Qz140c.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qzc7 Qz49.
Import Qzc8.
Import backend_common.
Import Qzf9a Qzd7 Qz63 Qz159.
Import Qzf9b Qz3fb.
Import Qzf9c Qz2d6.
Local Opaque guest_table evaluate.
Import Qzfa7.
Import Qzfa8.
Import Qz140b.
Lemma ceil32_small_upper {F}(s t:state 64 F)x z:
code s=guest_table ->has_word s(strlit "v")x ->evaluate(function_body guestFn_ceil32,s)=(Some(panSem.Return(ValWord z)),t) ->
w2n x<=68719476736 -> w2n z<=w2n x+32.
Proof.
intros C X Run Small;destruct(returned_decl _ _ _ _ _ _ _ Run)as(rem & u & Read & Tail & _).
cbn[eval extra.OPT_MMAP]in Read;rewrite X in Read.
change(Some(ValWord(n2w(N.land(w2n x)(N.ones 5))))=Some rem)in Read;rewrite N.land_ones in Read;change(2^5)with 32 in Read;injection Read as <-.
lazymatch type of Tail with evaluate(_,?en)=_=>set(st:=en)in Tail end.
set(r:=w2n x mod 32);assert(R:r<32)by(apply N.mod_lt;discriminate).
assert(V:has_word st(strlit "v")x)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Rem:has_word st(strlit "r")(n2w r))by reflexivity.
lazymatch type of Tail with evaluate(Seq(If ?g _ _) _,_)=_=>assert(G:eval st g=Some(ValWord(if bool_decide(n2w r=n2w 0:>word 64)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Rem;reflexivity) end.
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Path;destruct(bool_decide _)eqn:Z.
- change(FLOOKUP(locals st)(strlit "v")=Some(ValWord z))in Path;rewrite V in Path;injection Path as <-.
lia.
- destruct(returned_bind_state _ _ _ _ _ _ _ _ Path)as(vs & pc & ls & sh & val & mid & last & Args & L & Body & End & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite V,Rem in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code st)with(code s)in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply returned_expression in End;cbn[eval set_var set_locals locals]in End;rewrite FLOOKUP_UPDATE in End;injection End as ->.
assert(Rw:w2n(n2w r:word 64)=r)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
assert(Sub:w2n((n2w 32)-(n2w r):word 64)%w=32-r).
{ rewrite word_sub_w2n by(apply WORD_LS;rewrite Rw;change(r<=32);lia);now rewrite Rw. }
assert(Fit:w2n x+w2n((n2w 32)-(n2w r):word 64)%w<dimword 64)by(rewrite Sub;change(dimword 64)with 18446744073709551616;lia).
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(add_sat_no_overflow en mid x ((n2w 32)-(n2w r))%w (ValWord z) eq_refl eq_refl Fit Body)as Eq end.
injection Eq as ->;unfold word_add;rewrite w2n_n2w,N.mod_small by exact Fit;rewrite Sub;lia.
Qed.
End Qz140c.

Module Qz140d.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qzc7 Qz49.
Import Qzc8.
Import backend_common.
Import Qzf9a Qzd7 Qz63 Qz159.
Import Qzf9b Qz3fb.
Import Qzf9c Qz2d6.
Local Opaque guest_table evaluate.
Import Qzfa7 Qzfb3.
Import Qzfb4 Qzfb5.
Lemma small_memory_price_finite {F}(s t:state 64 F) x v:
code s=guest_table ->has_word s(strlit "size")x ->w2n x mod 32=0 ->w2n x/32<4294967296 ->
evaluate(function_body guestFn_memory_gas_cost,s)=(Some(panSem.Return v),t) ->v<>ValWord gas_ceiling_word.
Proof.
intros C X Al Small Run ->.
destruct(nonsaturated_memory_price s t x gas_ceiling_word C X Run (or_intror(conj Al Small)))
as(n & _ & Price & N);rewrite(N Al)in Price.
assert(B:w2n x/32<=4294967295)by lia;pose proof(memory_words_monotone _ _ B)as Cap.
change(memory_price_words 4294967295)with 36028809887088637 in Cap.
change(w2n gas_ceiling_word)with 18446744073709551615 in Price;lia.
Qed.
Lemma small_rounded_coverage {F}(s t:state 64 F) before after fee delta:
code s=guest_table ->has_word s(strlit "before")before ->has_word s(strlit "after")after ->
w2n after mod 32=0 ->w2n after/32<4294967296 ->
evaluate(rounding_decision,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
w2n after<=w2n before+w2n delta.
Proof.
intros C B A Al Small Run;destruct(N.lt_ge_cases(w2n before)(w2n after))as[Grow|Bound];[|lia].
unfold rounding_decision,function_body in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
assert(G:eval s(Cmp NotLower(Var Local(strlit "before"))(Var Local(strlit "after")))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite B,A;cbn[ValWord word_cmp];rewrite word_lo_w2n;assert(T:(w2n before <? w2n after)=true)by(now apply N.ltb_lt);rewrite T;reflexivity. }
pose proof(guard_return _ _ _ _ _ _ _ G Run)as Tail.
destruct(memory_cost_binding _ _ _ _ _ _ _ C A Tail)as(post & sz & cv & u & zz & Cpost & Apost & After & Cu & Lu & More).
assert(Bu:has_word u(strlit "before")before)by(unfold has_word;rewrite Lu,FLOOKUP_UPDATE;exact B).
destruct(memory_cost_binding _ _ _ _ _ _ _ Cu Bu More)as(pre & pz & bv & v & endp & Cpre & Bpre & Before & Cv & Lv & Guard).
pose proof(small_memory_price_finite post sz after cv Cpost Apost Al Small After)as Fin.
destruct(guarded_returns _ _ _ (panLang.Return _) _ _ eq_refl Guard)as(w & Test & Branch).
cbn[eval]in Test;rewrite Lv,FLOOKUP_UPDATE in Test;cbn in Test;rewrite Lu,FLOOKUP_UPDATE in Test.
destruct cv as[[ca]| |];try discriminate Test.
assert(NotMax:bool_decide(ca=gas_ceiling_word)=false)by(destruct(bool_decide(ca=gas_ceiling_word))eqn:H;[apply bool_decide_spec in H;exfalso;apply Fin;rewrite H;reflexivity|reflexivity]).
change(Some(ValWord(if bool_decide(ca=gas_ceiling_word)then n2w 1 else n2w 0))=Some(ValWord w))in Test.
rewrite NotMax in Test;injection Test as <-.
cbn iota in Branch.
apply returned_expression in Branch;cbn[eval extra.OPT_MMAP]in Branch;rewrite Lv,!FLOOKUP_UPDATE in Branch;cbn in Branch;rewrite Lu,!FLOOKUP_UPDATE in Branch.
unfold has_word in A,B;rewrite A,B in Branch.
destruct bv as[[cb]| |];try discriminate Branch;injection Branch as _ <-.
rewrite word_sub_w2n by(apply WORD_LS;lia);lia.
Qed.
End Qz140d.

Module Qz140e.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qzc7 Qz49.
Import Qzc8.
Import backend_common.
Import Qzf9a Qzd7 Qz63 Qz159.
Import Qzf9b Qz3fb.
Import Qzf9c Qz2d6.
Local Opaque guest_table evaluate.
Import Qzfa7.
Import Qzfaf Qz140c Qz140d Qz140b.
Lemma bound_small_ceil {F}(s t:state 64 F) key x name q rv:
w2n x<=68719476736 -> code s=guest_table ->has_word s name x ->evaluate(DecCall key One(strlit "ceil32")[Var Local name]q,s)=(Some(panSem.Return rv),t) ->
exists z (u last:state 64 F),code u=guest_table /\locals u=locals s |+ (key,ValWord z) /\w2n x<=w2n z /\
(w2n z mod 32=0 /\ w2n z<=w2n x+32) /\evaluate(q,u)=(Some(panSem.Return rv),last).
Proof.
intros Small C X Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & out & mid & last & Args & L & Body & Tail & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "ceil32")=Some([(strlit "v",One)],(function_body guestFn_ceil32,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>destruct(ceil32_lower en mid x out C eq_refl Body)as(z & -> & Le);
pose proof(ceil32_small_upper en mid x z C eq_refl Body Small)as Upper;
assert(Fin:z<>gas_ceiling_word)by(intro H;rewrite H in Upper;change(w2n gas_ceiling_word)with 18446744073709551615 in Upper;lia);
destruct(ceil32_bounds en mid x z C eq_refl Body Fin)as(_ & Al & _)end.
lazymatch type of Tail with evaluate(_,?st)=_=>exists z,st,last end;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)|auto 8].
Qed.
Theorem small_quoted_endpoint_extent {F}(s t:state 64 F)cur endpoint fee delta:
code s=guest_table ->has_word s(strlit "cur")cur ->has_word s(strlit "endp")endpoint ->w2n cur mod 32=0 ->
evaluate(rounding_calls,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
w2n endpoint<=68719476736 ->w2n endpoint<=w2n cur+w2n delta.
Proof.
intros C Cur Ep Al Run Small.
destruct(bound_ceil_local _ _ _ _ _ _ _ C Cur Run)as(before & u & last & Cu & Lu & _ & Same & Tail);specialize(Same Al);subst before.
assert(E:has_word u(strlit "endp")endpoint)by(unfold has_word;rewrite Lu,FLOOKUP_UPDATE;exact Ep).
destruct(bound_small_ceil _ _ _ _ _ _ _ Small Cu E Tail)as(after & v & z & Cv & Lv & Le & (Aligned & Upper) & Decision).
assert(B:has_word v(strlit "before")cur)by(unfold has_word;rewrite Lv,FLOOKUP_UPDATE;cbn;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
assert(A:has_word v(strlit "after")after)by(unfold has_word;rewrite Lv,FLOOKUP_UPDATE;reflexivity).
assert(W:w2n after/32<4294967296)by lia.
pose proof(small_rounded_coverage v z cur after fee delta Cv B A Aligned W Decision);lia.
Qed.
End Qz140e.

Module Qz140f.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qzc7 Qz49.
Import Qzc8.
Import backend_common.
Import Qzf9a Qzd7 Qz63 Qz159.
Import Qzf9b Qz3fb.
Import Qzf9c Qz2d6.
Local Opaque guest_table evaluate.
Import Qzfa8 Qzfaf Qzfa7 Qz51 Qzdb Qzd8a Qze5 Qz152 Qz2e4 Qz4c Qzda.
Import Qzfb0 Qz140e.
Theorem small_priced_range_fits {F}(s t:state 64 F)ev cur off size fee delta:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 32=panSem.Word cur ->
w2n cur mod 32=0 ->has_word s(strlit "s")off ->has_word s(strlit "n")size ->
evaluate(endpoint_pricing,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
w2n off+w2n size<=68719476736 ->w2n off+w2n size<=w2n cur+w2n delta.
Proof.
intros M Fr Ev Len Al Off Size Run Small.
unfold endpoint_pricing,function_body in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & out & mid & last & Args & L & Body & Tail & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Off,Size in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
assert(Fit:w2n off+w2n size<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
pose proof(add_sat_no_overflow entry mid off size out eq_refl eq_refl Fit Body)as ->.
set(endpoint:=(off+size)%w)in *.
assert(Exact:w2n endpoint=w2n off+w2n size)by(unfold endpoint,word_add;rewrite w2n_n2w,N.mod_small by exact Fit;reflexivity).
pose proof(@read_only_sound F (fun _=>false) ltac:(intros f Bad;discriminate Bad)(function_body guestFn_add_sat) eq_refl entry mid _ (proj1 M) Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
assert(Ep:has_word u(strlit "endp")endpoint)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(G:eval u(Cmp Equal(Var Local(strlit "endp"))(panLang.Const gas_ceiling_word))=Some(ValWord(if bool_decide(endpoint=gas_ceiling_word)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Ep;reflexivity).
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Branch;destruct(bool_decide(endpoint=gas_ceiling_word))eqn:Z.
{ apply bool_decide_spec in Z;rewrite Z in Exact;change(w2n gas_ceiling_word)with 18446744073709551615 in Exact;lia. }
destruct(returned_decl _ _ _ _ _ _ _ Branch)as(value & z & Read & More & _).
assert(Mu:mapped u)by(exact(mapped_preserved _ entry mid _ Body M)).
assert(Eu:active_child u ev)by(unfold active_child;rewrite(f_equal snd Data:globals u=globals s);exact Ev).
assert(Cu:gas_cell u ev 32=panSem.Word cur)by(unfold gas_cell;rewrite(f_equal fst Data:memory u=memory s);exact Len).
change(eval u(frame_slot 32)=Some value)in Read;rewrite(frame_slot_read u ev 32 cur Eu (scalar_frame_access u ev 32 Mu Fr ltac:(lia)eq_refl) Cu)in Read;injection Read as <-.
lazymatch type of More with evaluate(_,?st)=_=>set(v:=st)in More end.
assert(Cv:has_word v(strlit "cur")cur)by(unfold v,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ev':has_word v(strlit "endp")endpoint)by(unfold v,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ep).
pose proof(small_quoted_endpoint_extent v z cur endpoint fee delta (proj1 Mu) Cv Ev' Al More ltac:(lia));lia.
Qed.

Import Qzfb2 Qzfb1 Qz11f Qze2 Qz11e.
Local Opaque endpoint_pricing.
Theorem small_single_range_fits {F}(s t:state 64 F)ev cur a b c d h i j k fee delta:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 32=panSem.Word cur ->w2n cur mod 32=0 ->
FLOOKUP(locals s)(strlit "start")=Some(call_value a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(call_value h i j k) ->
evaluate(function_body guestFn_extend_memory_cost1,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k)<=68719476736 ->saturated_operand h i j k=n2w 0 \/
w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k)<=w2n cur+w2n delta.
Proof.
intros M Fr Ev Len Al Start Size E Fin.
destruct(decide(call_value h i j k=zero_value))as[Z|NZ].
{ injection Z as -> -> -> ->;left;reflexivity. }
right;unfold function_body in E;cbn[guestFn_extend_memory_cost1 body]in E.
lazymatch type of E with evaluate(DecCall _ _ _ _ ?q,_)=_=>destruct(quote_quad_binding s t (strlit "z")(strlit "size")(strlit "u256_is_zero")(strlit "a")(function_body guestFn_u256_is_zero)q (call_value h i j k)(n2w 0)_ M Size ltac:(vm_compute;reflexivity) eq_refl ltac:(intros en mid out A;exact(nonzero_test en mid h i j k out A NZ)) E)as(u & z & Mu & Du & Lu & Guard) end.
assert(Z:has_word u(strlit "z")(n2w 0))by(unfold has_word;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Guard with evaluate(Seq(If ?g _ _) _,_)=_=>assert(G:eval u g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Z;reflexivity) end.
pose proof(guard_return _ _ _ _ _ _ _ G Guard)as Calls.
assert(St:FLOOKUP(locals u)(strlit "start")=Some(call_value a b c d))by(rewrite Lu,FLOOKUP_UPDATE;exact Start).
destruct(saturated_local _ _ _ _ _ _ _ _ _ _ Mu St Calls)as(v & last & Mv & Dv & Lv & Next).
assert(Sz:FLOOKUP(locals v)(strlit "size")=Some(call_value h i j k))by(rewrite Lv,FLOOKUP_UPDATE;cbn;rewrite Lu,FLOOKUP_UPDATE;exact Size).
destruct(saturated_local _ _ _ _ _ _ _ _ _ _ Mv Sz Next)as(w & final & Mw & Dw & Lw & Run).
pose proof(eq_trans Dw(eq_trans Dv Du))as Data.
apply(small_priced_range_fits w final ev cur _ _ fee delta Mw Fr);try assumption.
+ unfold active_child;rewrite(f_equal snd Data:globals w=globals s);exact Ev.
+ unfold gas_cell;rewrite(f_equal fst Data:memory w=memory s);exact Len.
+ unfold has_word;rewrite Lw,FLOOKUP_UPDATE;cbn;rewrite Lv,FLOOKUP_UPDATE;reflexivity.
+ unfold has_word;rewrite Lw,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz140f.

Module Qz1410.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qzc7 Qz49.
Import Qzc8.
Import backend_common.
Import Qzf9a Qzd7 Qz63 Qz159.
Import Qzf9b Qz3fb.
Import Qzf9c Qz2d6.
Local Opaque guest_table evaluate.
Import Qzfa8 Qzfaf Qzfa7 Qz51 Qzdb Qzd8a Qze5 Qz152 Qz2e4 Qz4c Qzda.
Import Qzfb0 Qzfb1 Qz11f Qze2 Qz11e.
Local Opaque endpoint_pricing.
Import Qzfb2 Qzfaa Qz464.
Import Qzfbc Qz140f Qzfb7.
Lemma bounded_or_payable_quote {F}(s t:state 64 F) q rv a b c d h i j k:
mapped s ->FLOOKUP(locals s)(strlit "start")=Some(call_value a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(call_value h i j k) ->
evaluate(DecCall(strlit "x")(Comb[One;One])(strlit "extend_memory_cost1")[Var Local(strlit "start");Var Local(strlit "size")]q,s)=(Some(panSem.Return rv),t) ->
exists f dl(mid last:state 64 F),mapped mid /\memory_globals mid=memory_globals s /\
locals mid=locals s |+ (strlit "x",panSem.RStruct[ValWord f;ValWord dl]) /\evaluate(q,mid)=(Some(panSem.Return rv),last) /\memory t=memory last /\globals t=globals last /\
w2n dl<137438953472 /\w2n dl mod 32=0 /\
forall ev cur,frame_record ev ->active_child s ev ->gas_cell s ev 32=panSem.Word cur ->w2n cur mod 32=0 ->
(f<>gas_ceiling_word \/ w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k)<=68719476736) ->saturated_operand h i j k=n2w 0 \/
w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k)<=w2n cur+w2n dl.
Proof.
intros M Sa Sz Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & u & Args & Look & Body & Tail & Et).
cbn[extra.OPT_MMAP eval]in Args;rewrite Sa,Sz in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost1")=Some([(strlit "start",quad_shape);(strlit "size",quad_shape)],(function_body guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:Well in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
destruct(quote_one_size entry z val (proj1 M) Body)as(f & dl & -> & Bound).
destruct(aligned_single_expansion entry z _ (proj1 M) Body)as(f' & d' & Eq & Al);injection Eq as <- <-.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) _ single_quote_read_only entry z _ (proj1 M) Body)as Data.
lazymatch type of Tail with evaluate(_,?mid)=_=>exists f,dl,mid,u end.
split;[exact(mapped_preserved _ entry z _ Body M)|split;[exact Data|split;[reflexivity|split;[exact Tail|split;[rewrite Et;reflexivity|split;[rewrite Et;reflexivity|split;[exact Bound|split;[exact Al|]]]]]]]].
intros ev cur Fr Ev Cell A [Fin|Small].
- eapply(single_range_fits entry z ev cur);[exact M|exact Fr|exact Ev|exact Cell|exact A|reflexivity|reflexivity|exact Body|exact Fin].
- eapply(small_single_range_fits entry z ev cur);[exact M|exact Fr|exact Ev|exact Cell|exact A|reflexivity|reflexivity|exact Body|exact Small].
Qed.
End Qz1410.

Module Qz1411.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qzc7 Qz49.
Import Qzc8.
Import backend_common.
Import Qzf9a Qzd7 Qz63 Qz159.
Import Qzf9b Qz3fb.
Import Qzf9c Qz2d6.
Local Opaque guest_table evaluate.
Import Qzfa8 Qzfaf Qzfa7 Qz51 Qzdb Qzd8a Qze5 Qz152 Qz2e4 Qz4c Qzda.
Import Qzfb0 Qzfb1 Qz11f Qze2 Qz11e.
Local Opaque endpoint_pricing.
Import Qzfb2 Qzfaa Qz464.
Import Qzfbc Qz140a Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a6 Qz7f Qzfa8 Qza8 Qz941 Qz152 Qz2e4 Qzda Qzf95 Qz46.
Local Opaque guest_table evaluate.
Import Qz1410.
Theorem bounded_or_existing_charge_covers {F}(s t:state 64 F) rv ev(cur gas base:word 64) a b c d h i j k:
mapped s ->frame_record ev ->active_child s ev ->
FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->
FLOOKUP(locals s)(strlit "start")=Some(call_value a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(call_value h i j k) ->
gas_cell s ev 32=panSem.Word cur ->gas_cell s ev 64=panSem.Word gas ->
(w2n gas<18446744073709551615 \/
w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k)<=w2n cur \/ w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k)<=68719476736) ->w2n cur mod 32=0 ->
w2n cur<=scratchEnd ->
evaluate(function_body guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->
saturated_operand h i j k=n2w 0 \/
exists len,gas_cell t ev 32=panSem.Word len /\w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k)<=w2n len /\w2n len mod 32=0.
Proof.
intros M Fr Ev Bs Sa Sz M32 M64 Gb Al Limit Run.
destruct(frame_record_room ev Fr)as(Hi & _);change scratchEnd with 2965299200 in Hi.
unfold function_body in Run;cbn[guestFn_charge_with_memory body]in Run.
destruct(bounded_or_payable_quote s t _ rv a b c d h i j k M Sa Sz Run)as(f & dl & mid & last & Mm & MG & Lmid & Tail & Mtl & Gtl & Bd & Ald & Cov).
specialize(Cov ev cur Fr Ev M32 Al).
pose proof(f_equal fst MG:memory mid=memory s)as Mmid;pose proof(f_equal snd MG:globals mid=globals s)as Gmid.
(* total := add_sat(base, x.0) *)
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(vs & pc & ls & rt & val & z & u & Args & Look & Add & Tail2 & Elast).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lmid in Args;rewrite !FLOOKUP_UPDATE in Args;cbn in Args;rewrite Bs in Args;cbn in Args;injection Args as <-.
assert(FnA:FLOOKUP guest_table(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),FnA in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Add with evaluate(_,?en)=_=>set(aen:=en)in Add end.
assert(Ha:has_word aen(strlit "a")base)by(unfold aen,has_word;cbn;reflexivity).
assert(Hb:has_word aen(strlit "b")f)by(unfold aen,has_word;cbn;reflexivity).
pose proof(evaluate_code_invariant _ _ _ _ Add)as Cz.
(* charge_gas(total) *)
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(w:=st)in Tail2 end.
destruct(call_then_return _ _ _ _ _ _ Tail2)as(vs2 & pc2 & ls2 & sh2 & v2 & z2 & Ar2 & Lr2 & Cr2 & Tail3).
cbn[extra.OPT_MMAP eval]in Ar2;unfold w in Ar2;cbn[set_var set_locals locals]in Ar2;rewrite FLOOKUP_UPDATE in Ar2;cbn in Ar2.
assert(Vw:exists tot,val=ValWord tot).
{ destruct(decide(val=ValWord gas_ceiling_word))as[->|NE];[eexists;reflexivity|].
destruct(nonsaturated_add_extent aen z base f val Ha Hb Add NE)as(sum & -> & _);eexists;reflexivity. }
destruct Vw as(tot & ->);injection Ar2 as <-.
assert(FnG:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
assert(Cw:code w=guest_table)by(unfold w;cbn[set_var set_locals code];rewrite Cz;exact(proj1 Mm)).
unfold lookup_code in Lr2;rewrite Cw,FnG in Lr2;destruct(_ && _)%bool in Lr2;[injection Lr2 as <- <- <-|discriminate Lr2].
lazymatch type of Cr2 with evaluate(_,?en)=_=>set(gen:=en)in Cr2 end.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) _ add_read_only aen z _ ltac:(exact(proj1 Mm)) Add)as DataA.
pose proof(f_equal fst DataA:memory z=memory aen)as Mz;pose proof(f_equal snd DataA:globals z=globals aen)as Gz.
assert(Mgen:memory gen=memory s)by(unfold gen,w;cbn[memory set_var set_locals dec_clock set_clock];rewrite Mz;exact Mmid).
assert(Ggen:globals gen=globals s)by(unfold gen,w;cbn[globals set_var set_locals dec_clock set_clock];rewrite Gz;exact Gmid).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(rewrite Ggen;exact Ev).
assert(Amt:has_word gen(strlit "amount")tot)by(unfold gen,has_word;cbn;reflexivity).
assert(Ld:eval gen(gas_load(strlit "ev")64)=Some(ValWord gas)).
{ assert(Mz':mapped z)by exact(mapped_preserved _ aen z _ Add Mm).
assert(Mgn:mapped gen)by exact Mz'.
apply(frame_slot_read gen ev 64 gas EvG);[exact(scalar_frame_access gen ev 64 Mgn Fr ltac:(lia) eq_refl)|unfold gas_cell;transitivity(memory s(ev+n2w 64)%w);[rewrite <-Mgen;reflexivity|exact M64]]. }
destruct(charge_gas_debit gen z2 ev gas tot v2 EvG Amt Ld Cr2)as(after & _ & Debit).
assert(Span:saturated_operand h i j k=n2w 0 \/
w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k)<=w2n cur+w2n dl).
{ destruct Gb as[Gb|[Within|Small]];[apply Cov;left|right;lia|apply Cov;now right].
intro Ff;subst f;destruct(decide(ValWord tot=ValWord gas_ceiling_word))as[Eq|NE].
- injection Eq as ->;change(w2n gas_ceiling_word)with 18446744073709551615 in Debit;lia.
- destruct(nonsaturated_add_extent aen z base gas_ceiling_word(ValWord tot)Ha Hb Add NE)as(sum & Es & Ex);injection Es as <-.
change(w2n gas_ceiling_word)with 18446744073709551615 in Ex;pose proof(w2n_lt tot);change(dimword 64)with 18446744073709551616 in *;lia. }
destruct Span as[Zero|Cover];[left;exact Zero|right].
destruct(charge_gas_frame gen z2 ev v2 EvG Cr2)as(Gz2 & Mz2).
(* extend_memory(x.1) *)
destruct(call_then_return _ _ _ _ _ _ Tail3)as(vs3 & pc3 & ls3 & sh3 & v3 & z3 & Ar3 & Lr3 & Cr3 & Tail4).
cbn[extra.OPT_MMAP eval set_locals locals]in Ar3;unfold w in Ar3;cbn[set_var set_locals locals]in Ar3;rewrite FLOOKUP_UPDATE in Ar3;cbn in Ar3.
rewrite Lmid,FLOOKUP_UPDATE in Ar3;cbn in Ar3;injection Ar3 as <-.
assert(FnE:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(function_body guestFn_extend_memory,One)))by(vm_compute;reflexivity).
assert(Cz2:code z2=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Cr2);exact Cw).
unfold lookup_code in Lr3;cbn[code set_locals]in Lr3;rewrite Cz2,FnE in Lr3;destruct(_ && _)%bool in Lr3;[injection Lr3 as <- <- <-|discriminate Lr3].
lazymatch type of Cr3 with evaluate(_,?en)=_=>set(een:=en)in Cr3 end.
change(evaluate(expand_body,een)=(Some(panSem.Return v3),z3))in Cr3.
assert(Ne:forall o,o=24 \/o=32 \/o=40 ->memory een(ev+n2w o)%w=memory s(ev+n2w o)%w).
{ intros o Ko;change(memory z2(ev+n2w o)%w=memory s(ev+n2w o)%w);rewrite Mz2;[rewrite <-Mgen;reflexivity| |];
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Ge:globals een=globals s)by(change(globals z2=globals s);rewrite Gz2;exact Ggen).
assert(Me:mapped een)by exact(mapped_preserved _ gen z2 _ Cr2 (mapped_preserved _ aen z _ Add Mm)).
assert(Active:active_child een ev)by(unfold active_child;now rewrite Ge).
assert(L:gas_cell een ev 32=Word(n2w(w2n cur)))by(unfold gas_cell;rewrite Ne by auto;now rewrite n2w_w2n).
assert(SzE:has_word een(strlit "expand_by")(n2w(w2n dl)))by(rewrite n2w_w2n;unfold een,has_word;cbn;reflexivity).
pose proof(expansion_result_length een z3 ev (w2n cur) (w2n dl) v3 Me Fr Active L SzE Cr3)as L32.
rewrite <-word_add_n2w,!n2w_w2n in L32.
change(w2n cur<=2965299200)in Limit.
destruct(ret_state _ _ _ _ Tail4)as(Mt & _).
exists(cur+dl)%w;split;[unfold gas_cell;rewrite Mtl,Elast;transitivity(memory u(ev+n2w 32)%w);[reflexivity|rewrite Mt;exact L32]|].
rewrite wadd by(change(dimword 64)with 18446744073709551616;lia).
split;[lia|rewrite N.Div0.add_mod,Al,Ald;reflexivity].
Qed.












(* The first pop of both store instructions supplies the byte offset. *)
Definition first_store_offset_fits {F}(s:state 64 F)(cur:word 64)(width:N):Prop:=
forall z a b c d,
evaluate(function_body guestFn_stack_pop,set_locals FEMPTY(dec_clock s))=
(Some(panSem.Return(call_value a b c d)),z) ->
w2n(saturated_operand a b c d)+width<=w2n cur.
End Qz1411.

Module Qz1412.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qzf70 Qzf88.
Import Qzf89 Qzf94.
Import Qzf97 Qzf95.
Import Qzf99.

Import Qz4bf Qz4c1 Qz2f4 Qz3fb Qz431.
Import Qzf9e Qzf9d Qzf87.
Import Qzf9f Qzf9c.
Import alist.
Import Qzee5 Qzee1 Qzef4 Qz943 Qz941 Qz7e Qz2b7 Qz46 Qzee4.
Import Qzfa0 Qz93f Qzee7 Qz2b8 Qzfa2 Qzfa4 Qzfa3 Qz198.
Import Qzfbc Qzfbd Qzfb1 Qz1a8 Qz431 Qz11f Qz464 Qz2f4 Qz2f5 Qz942 Qzfb8 Qz152 Qz2e4 Qzd8a.
Import Qz159 Qz106 Qze2 Qzfbe Qz1411.
Import Qz107c.
Local Opaque evaluate guest_table guestAst.
Theorem bounded_byte_offset {F}(P:word 64->Prop)(e u:state 64 F) tg(ev cur gas:word 64):
mapped e ->frame_record ev ->active_child e ev ->
gas_cell e ev 32=panSem.Word cur ->gas_cell e ev 64=panSem.Word gas ->(w2n gas<18446744073709551615 \/(forall z a b c d,evaluate(function_body guestFn_stack_pop,set_locals FEMPTY(dec_clock e))=(Some(panSem.Return(call_value a b c d)),z) ->w2n(saturated_operand a b c d)+1<=w2n cur \/w2n(saturated_operand a b c d)+1<=68719476736 \/P(saturated_operand a b c d))) ->w2n cur mod 32=0 ->
w2n cur<=scratchEnd ->reached ms_body e tg u ->mem_ptr_mark tg=true ->
tg=ms_store /\exists len offset,gas_cell u ev 32=panSem.Word len /\has_word u(strlit "s")offset /\(w2n offset<w2n len \/P offset).
Proof.
intros M Fr Ev M32 M64 Gb Al Limit R Mq;destruct(gas_cell e ev 16)as[sp0]eqn:S16.
pose proof(proj1 M)as C;destruct(frame_record_room ev Fr)as(Hi & _);change scratchEnd with 2965299200 in Hi.
destruct ms_shape as(B0 & B1 & B2 & Bc & B3 & B4 & Bs & B5).
destruct mr_callees as(Mp & Mc & Msw & Mpc & _).
assert(Off:forall o o',o<280 ->o'<280 ->o<>o' ->(ev+n2w o)%w<>(ev+n2w o')%w).
{ intros o o' H1 H2 Ne Eq;apply(f_equal(@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(FSP:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,quad_shape)))by(vm_compute;reflexivity).
(* first stack_pop *)
rewrite B0 in R.
destruct(ms_decall e _ _ _ _ _ _ u C Mp Mq R)as(v1 & z1 & b1 & ls1 & rt1 & E1 & Run1 & Sh1 & R1).
rewrite(entry_body e _ _ _ _ _ _ _ _ C E1 FSP)in Run1.
assert(M1:mapped(set_locals ls1(dec_clock e)))by exact M.
destruct(stack_pop_frame(set_locals ls1(dec_clock e))z1 ev sp0 v1 Ev
(frame_slot_read _ ev 16 sp0 Ev(scalar_frame_access _ ev 16 M1 Fr ltac:(lia) eq_refl)S16)Run1)as(G1 & C16 & Mem1).
set(e1:=set_var(strlit "start")v1(set_locals(locals e)z1))in R1.
assert(Me1:mapped e1)by exact(mapped_preserved _ _ _ _ Run1 M1).
assert(Ge1:globals e1=globals e)by exact G1.
assert(Ke1:forall o,o<280 ->o<>16 ->memory e1(ev+n2w o)%w=memory e(ev+n2w o)%w).
{ intros o Ho N;exact(Mem1 _(Off o 16 Ho ltac:(lia) N)). }
(* second stack_pop *)
rewrite B1 in R1.
assert(C1:code e1=guest_table)by exact(proj1 Me1).
destruct(ms_decall e1 _ _ _ _ _ _ u C1 Mp Mq R1)as(v2 & z2 & b2 & ls2 & rt2 & E2 & Run2 & Sh2 & R2).
rewrite(entry_body e1 _ _ _ _ _ _ _ _ C1 E2 FSP)in Run2.
assert(Ev1:FLOOKUP(globals e1)(strlit "ev")=Some(ValWord ev))by(rewrite Ge1;exact Ev).
assert(M2:mapped(set_locals ls2(dec_clock e1)))by exact Me1.
destruct(stack_pop_frame(set_locals ls2(dec_clock e1))z2 ev(sp0-n2w 1)%w v2 Ev1
(frame_slot_read _ ev 16 _ Ev1(scalar_frame_access _ ev 16 M2 Fr ltac:(lia) eq_refl)C16)Run2)as(G2 & _ & Mem2).
set(e2:=set_var(strlit "value")v2(set_locals(locals e1)z2))in R2.
assert(Me2:mapped e2)by exact(mapped_preserved _ _ _ _ Run2 M2).
assert(Ge2:globals e2=globals e)by(transitivity(globals e1);[exact G2|exact Ge1]).
assert(Ke2:forall o,o<280 ->o<>16 ->memory e2(ev+n2w o)%w=memory e(ev+n2w o)%w).
{ intros o Ho N;transitivity(memory e1(ev+n2w o)%w);[exact(Mem2 _(Off o 16 Ho ltac:(lia) N))|exact(Ke1 o Ho N)]. }
assert(Ls2:FLOOKUP(locals e2)(strlit "start")=Some v1).
{ unfold e2,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
(* charge_with_memory(3, start, <1,0,0,0>) *)
rewrite B2,Bc in R2.
assert(C2:code e2=guest_table)by exact(proj1 Me2).
destruct(ms_seqcall e2 _ _ _ _ u C2 Mc Mq R2)as(e3 & Call3 & R3).
destruct(call_none _ _ _ _ Call3)as(b & ls & rt & vr & z & Entry & Run & ->).
assert(FCW:FLOOKUP guest_table(strlit "charge_with_memory")=Some([(strlit "base",One);(strlit "start",quad_shape);(strlit "size",quad_shape)],(function_body guestFn_charge_with_memory,One)))by(vm_compute;reflexivity).
rewrite(entry_body e2 _ _ _ _ _ _ _ _ C2 Entry FCW)in Run.
destruct(shape_is_quad v1 Sh1)as(a1 & b1' & c1 & d1 & ->).
assert(Locs:FLOOKUP ls(strlit "base")=Some(ValWord(n2w 3)) /\FLOOKUP ls(strlit "start")=Some(call_value a1 b1' c1 d1) /\ FLOOKUP ls(strlit "size")=Some(call_value(n2w 1)(n2w 0)(n2w 0)(n2w 0))).
{ destruct Entry as(vs & Args & Look & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ls2 in Args;cbn in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C2,FCW in Look;destruct(_ && _)%bool in Look;[injection Look as _ <- _|discriminate Look].
cbn;repeat split;reflexivity. }
destruct Locs as(Lb & Lst & Lsz).
set(en:=set_locals ls(dec_clock e2))in Run.
assert(Men:mapped en)by exact Me2.
assert(Evn:active_child en ev)by(unfold active_child;change(FLOOKUP(globals e2)(strlit "ev")=Some(ValWord ev));rewrite Ge2;exact Ev).
assert(Kn:forall o,o<280 ->o<>16 ->gas_cell en ev o=gas_cell e ev o).
{ intros o Ho N;unfold gas_cell;exact(Ke2 o Ho N). }
assert(Safe:w2n gas<18446744073709551615 \/
(w2n(saturated_operand a1 b1' c1 d1)+1<=w2n cur \/w2n(saturated_operand a1 b1' c1 d1)+1<=68719476736 \/P(saturated_operand a1 b1' c1 d1))).
{ destruct Gb as[Low|Fits];[now left|right].
destruct E1 as(vs & [= <-] & Look & _).
pose proof(proj1(proj2(mapped_call_signature e (strlit "stack_pop") [] [] (function_body guestFn_stack_pop) quad_shape b1 ls1 rt1 C FSP Look)))as Empty.
change(ls1=FEMPTY)in Empty;rewrite Empty in Run1.
exact(Fits z1 a1 b1' c1 d1 Run1). }
set(off:=saturated_operand a1 b1' c1 d1)in *.
assert(Class:exists len,gas_cell z ev 32=panSem.Word len /\(w2n off<w2n len \/ P off)).
{ destruct(classic(P off))as[Hp|Hn].
- destruct(gas_cell z ev 32)as[len];exists len;auto.
- assert(Bound:w2n gas<18446744073709551615 \/ w2n off+1<=w2n cur \/ w2n off+1<=68719476736)by tauto.
destruct(bounded_or_existing_charge_covers en z vr ev cur gas(n2w 3)a1 b1' c1 d1(n2w 1)(n2w 0)(n2w 0)(n2w 0)
Men Fr Evn Lb Lst Lsz ltac:(rewrite Kn by lia;exact M32) ltac:(rewrite Kn by lia;exact M64) Bound Al Limit Run)as[Zero|(len & Z32 & Cov & _)].
{ vm_compute in Zero;discriminate Zero. }
change(w2n(saturated_operand(n2w 1)(n2w 0)(n2w 0)(n2w 0)))with 1 in Cov.
exists len;split;[exact Z32|left;unfold off;lia]. }
destruct Class as(len & Z32 & Cov);unfold off in Cov.
set(e3:=set_locals(locals e2)z)in R3.
assert(Me3:mapped e3)by exact(mapped_preserved _ _ _ _ Run Men).
assert(C3:code e3=guest_table)by exact(proj1 Me3).
(* s := sat_word(start) *)
rewrite B3 in R3.
destruct(ms_decall e3 _ _ _ _ _ _ u C3 Msw Mq R3)as(v4 & z4 & b4 & ls4 & rt4 & E4 & Run4 & Sh4 & R4).
assert(FSW:FLOOKUP guest_table(strlit "sat_word")=Some([(strlit "v",quad_shape)],(function_body guestFn_sat_word,One)))by(vm_compute;reflexivity).
rewrite(entry_body e3 _ _ _ _ _ _ _ _ C3 E4 FSW)in Run4.
assert(Lv:FLOOKUP ls4(strlit "v")=Some(call_value a1 b1' c1 d1)).
{ destruct E4 as(vs & Args & Look & _).
cbn[extra.OPT_MMAP eval]in Args;unfold e3 in Args;cbn[set_locals locals]in Args;rewrite Ls2 in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C3,FSW in Look;destruct(_ && _)%bool in Look;[injection Look as _ <- _|discriminate Look].
cbn;reflexivity. }
pose proof(sat_word_result(set_locals ls4(dec_clock e3))z4 a1 b1' c1 d1 v4 Lv Run4)as ->.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) _ sat_read_only(set_locals ls4(dec_clock e3))z4 _ C3 Run4)as Data4.
pose proof(f_equal fst Data4:memory z4=memory e3)as Mz4;pose proof(f_equal snd Data4:globals z4=globals e3)as Gz4.
set(e4:=set_var(strlit "s")(ValWord(saturated_operand a1 b1' c1 d1))(set_locals(locals e3)z4))in R4.
(* the reach ends at the st8 node *)
assert(C4:code e4=guest_table)by(unfold e4;cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ Run4);exact C3).
rewrite B4 in R4.
assert(Ue:tg=ms_store /\u=e4).
{ destruct(reach_first _ _ _ _ R4)as[(Eq & _)|(p & st & Step & More)];[rewrite <-Eq in Mq;discriminate Mq|].
inversion Step;subst.
- destruct(reach_first _ _ _ _ More)as[(<- & <-)|(p' & st' & Step' & _)];[split;reflexivity|rewrite Bs in Step';inversion Step'].
- exfalso;rewrite B5 in More.
assert(Cst:code st=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ H4);exact C4).
destruct(ms_seqcall st _ _ _ _ u Cst Mpc Mq More)as(t' & _ & Rr).
destruct(reach_first _ _ _ _ Rr)as[(Eq & _)|(p' & st' & Step' & _)];[rewrite <-Eq in Mq;discriminate Mq|inversion Step']. }
destruct Ue as(-> & ->).
split;[reflexivity|exists len,(saturated_operand a1 b1' c1 d1);split].
- unfold gas_cell;change(memory z4(ev+n2w 32)%w=panSem.Word len);rewrite Mz4;exact Z32.
- split;[apply bind_same|exact Cov].
Qed.
Theorem classified_byte_offset {F}(P:word 64->Prop)(e u:state 64 F) tg(ev cur gas:word 64):
mapped e ->frame_record ev ->active_child e ev ->
gas_cell e ev 32=panSem.Word cur ->gas_cell e ev 64=panSem.Word gas ->(w2n gas<18446744073709551615 \/(forall z a b c d,evaluate(function_body guestFn_stack_pop,set_locals FEMPTY(dec_clock e))=(Some(panSem.Return(call_value a b c d)),z) ->w2n(saturated_operand a b c d)+1<=w2n cur \/P(saturated_operand a b c d))) ->w2n cur mod 32=0 ->
w2n cur<=scratchEnd ->reached ms_body e tg u ->mem_ptr_mark tg=true ->
tg=ms_store /\exists len offset,gas_cell u ev 32=panSem.Word len /\has_word u(strlit "s")offset /\(w2n offset<w2n len \/P offset).
Proof.
intros M Fr Ev L G [Low|Fits] Al Roof At Mark.
- exact(bounded_byte_offset P e u tg ev cur gas M Fr Ev L G (or_introl Low) Al Roof At Mark).
- apply(bounded_byte_offset P e u tg ev cur gas M Fr Ev L G);try assumption.
right;intros z a b c d R;destruct(Fits z a b c d R);tauto.
Qed.
Lemma mapped_byte_offset {F}(e u:state 64 F) tg(ev cur gas:word 64):
mapped e ->frame_record ev ->active_child e ev ->
gas_cell e ev 32=panSem.Word cur ->gas_cell e ev 64=panSem.Word gas ->w2n cur mod 32=0 ->
w2n cur<=scratchEnd ->reached ms_body e tg u ->mem_ptr_mark tg=true ->
tg=ms_store /\exists len offset,gas_cell u ev 32=panSem.Word len /\has_word u(strlit "s")offset /\(w2n offset<w2n len \/heapEnd<=w2n offset).
Proof.
intros M Fr Ev L G Al Roof At Mark;apply(bounded_byte_offset (fun off=>heapEnd<=w2n off) e u tg ev cur gas M Fr Ev L G);try assumption.
right;intros z a b c d Run;change heapEnd with 33806089704;lia.
Qed.


Theorem existing_or_nonsaturated_byte_offset {F}(e u:state 64 F) tg(ev cur gas:word 64):
mapped e ->frame_record ev ->active_child e ev ->
gas_cell e ev 32=panSem.Word cur ->gas_cell e ev 64=panSem.Word gas ->(w2n gas<18446744073709551615 \/first_store_offset_fits e cur 1) ->w2n cur mod 32=0 ->
w2n cur<=scratchEnd ->reached ms_body e tg u ->mem_ptr_mark tg=true ->
tg=ms_store /\exists len offset,gas_cell u ev 32=panSem.Word len /\has_word u(strlit "s")offset /\w2n offset<w2n len.
Proof.
intros M Fr Ev Len Gas Funds Al Limit At Mark.
assert(Class:w2n gas<18446744073709551615 \/(forall z a b c d,evaluate(function_body guestFn_stack_pop,set_locals FEMPTY(dec_clock e))=(Some(panSem.Return(call_value a b c d)),z) ->w2n(saturated_operand a b c d)+1<=w2n cur \/False)).
{ destruct Funds as[Low|Fits];[auto|right;intros;left;eapply Fits;eassumption]. }
destruct(classified_byte_offset (fun _=>False)e u tg ev cur gas M Fr Ev Len Gas Class Al Limit At Mark)
as(-> & len & off & L & O & [Fit|Bad]);[split;[reflexivity|exists len,off;auto]|contradiction].
Qed.

Theorem nonsaturated_byte_offset {F}(e u:state 64 F) tg(ev cur gas:word 64):
mapped e ->frame_record ev ->active_child e ev ->
gas_cell e ev 32=panSem.Word cur ->gas_cell e ev 64=panSem.Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->
w2n cur<=scratchEnd ->reached ms_body e tg u ->mem_ptr_mark tg=true ->
tg=ms_store /\exists len offset,gas_cell u ev 32=panSem.Word len /\has_word u(strlit "s")offset /\w2n offset<w2n len.
Proof. intros; eapply (existing_or_nonsaturated_byte_offset e u tg ev cur gas); eauto. Qed.
End Qz1412.

Module Qz1413.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz13c0 Qz2f3 Qz2f2 Qz2e0 Qz2cd Qz2c1 Qz1c6 Qzf43 Qz2c4 Qz1c5 Qz5 Qz7e Qz50 Qz1a3 Qz1d Qz17 Qz2ff Qz2a3 Qzd8a Qz2e3 Qz2d3 Qzf Qzdb Qz1bf Qz843 Qz46 Qz34e Qz1c2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Lemma active_gas_below_weight {F}(s:state 64 F) ev n:
active_child s ev ->gas_potential s n ->cell_nat s ev 64<n.
Proof.
intros Active (child & rec & chain & E & C & Spill & ->);unfold active_child in Active;rewrite Active in E;injection E as <-.
assert(Shape:exists tail,chain=(ev,rec)::tail)by(inversion Spill;subst;eauto).
destruct Shape as(tail & ->);change(cell_nat s ev 64<cell_nat s ev 64+cell_nat s ev 192+1+runnable_bit s ev rec+chain_weight s tail);lia.
Qed.
End Qz1413.

Module Qz1414.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import Qz5 Qz3 Qz1 Qzb Qzf96 Qz46 Qzdb Qze5 Qz17 Qz11e Qz11f Qz113c Qzedb Qzd91 Qz843 Qz2d4 Qz5f Qzef9 Qz2b2 Qz49 Qz64 Qz1a6 Qz4c Qzd8a.
Open Scope N_scope.

Import Qz1403 Qz13d2 Qz13cd Qz13cc Qz13be Qz13ce Qz1219 Qz2cb.
Import Qz1197 Qza4 Qz2cd.
Import asm.
Import extra.
Import Qz1404 Qzfbe Qz1412 Qzfbd Qz7e Qz19d Qz2ff Qzd91 Qz4d Qz2e4 Qzda Qz152.
Import Qz83a Qz84d Qz1413 Qz2cd Qzef9 Qzfad.
Import Parameters.
Definition store_range_check (mem:repair_memory) (ev:word 64):bool:=
(w2n(load_table mem ev 32) mod 32 =? 0) && (w2n(load_table mem ev 64) <? 18446744073709551615).
Lemma funded_store_range {F}(s:state 64 F) ev:
len_aligned s ev ->w2n(load_table(memory s)ev 64)<=200000000 ->store_range_check(memory s)ev=true.
Proof.
intros(cur & L & A) Gas;unfold store_range_check;apply andb_true_iff;split;[apply N.eqb_eq|apply N.ltb_lt;lia].
unfold gas_cell in L;unfold load_table;rewrite L;exact A.
Qed.
Lemma store_range_from_potential {F}(s:state 64 F) ev d n:
active_child s ev ->len_aligned s ev ->reflected_potential d s=Some n ->n<=200000001 ->
store_range_check(memory s)ev=true.
Proof.
intros Ev Len Check Limit;apply(funded_store_range s ev Len).
assert(P:gas_potential s n)by(apply reflected_potential_exact;exists d;exact Check).
pose proof(active_gas_below_weight s ev n Ev P)as Below;rewrite measured_cell;lia.
Qed.
Lemma checked_store_fields {F}(s:state 64 F) ev rec:
frame_record ev ->startup_stack s ev rec ->placed_frame_buffer s ev ->store_range_check(memory s)ev=true ->
exists cur gas,gas_cell s ev 32=Word cur /\gas_cell s ev 64=Word gas /\w2n gas<18446744073709551615 /\
w2n cur mod 32=0 /\w2n cur<=scratchEnd.
Proof.
intros Fr (_ & _ & _ & b & h & c & f & top & _ & _ & _ & _ & _ & _ & _ & _ & Fp & _ & Ord & Below)
(fp & Fp' & Floor & Count & Fit) Test;rewrite Fp in Fp';injection Fp' as <-.
apply andb_true_iff in Test as(Al & Cap);apply N.eqb_eq in Al;apply N.ltb_lt in Cap.
exists(load_table(memory s)ev 32),(load_table(memory s)ev 64).
split;[apply load_cell_word|split;[apply load_cell_word|split;[exact Cap|split;[exact Al|]]]].
pose proof(proj1(proj2 Fr))as Bound;change(w2n ev+280<=scratchEnd)in Bound;lia.
Qed.
End Qz1414.

Module Qz1415.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz13c0 Qz2f3 Qz2f2 Qz2e0 Qz2cd Qz2c1 Qz1c6 Qzf43 Qz2c4 Qz1c5 Qz5 Qz7e Qz50 Qz1a3 Qz1d Qz17 Qz2ff Qz2a3 Qzd8a Qz2e3 Qz2d3 Qzf Qzdb Qz1bf Qz843 Qz46 Qz34e Qz1c2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13c1 Qz84d Qz13b7 Qzf44 Qz1414 Qzfad Qz19d Qz865 Qz869 Qz62f Qz60f.
Definition bounded_spill_transitions {F} root(start:state 64 F) credit:=
forall s t n,reached root start frame_loop s ->mapped s ->driver_active s ->clock s<>0 ->
gas_potential s n ->n<=credit ->evaluate(frame_iteration,dec_clock s)=(None,t) ->driver_active t ->
exists m,gas_potential t m /\m<n.
Lemma bounded_prefix_potential {F} root(start head pre:state 64 F) credit:
mapped start ->reached root start driver head ->(exists n,gas_potential head n /\n<=credit) ->
bounded_spill_transitions root start credit ->Qzf43.driver_prefix head pre ->driver_active pre ->
exists n,gas_potential pre n /\n<=credit.
Proof.
intros M H (n & Seed & Initial) Next Prefix;induction Prefix as[|x y Past IH On Step].
- intros _;exists n;split;[exact(potential_memory head (initial_frames head)n eq_refl eq_refl Seed)|exact Initial].
- intro Active;destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
destruct(IH(ex_intro _ w(conj G Pos)))as(m & P & Bound).
pose proof(reached_trans _ _ _ _ _ _ H (buffer_prefix_reached head x Past))as At.
destruct(Next x y m At (path_mapped _ _ _ _ M At)(ex_intro _ w(conj G Pos)) Tick P Bound Step Active)
as(last & End & Less);exists last;split;[exact End|lia].
Qed.
Theorem credit_bounded_driver {F}(start:state 64 F) credit:
mapped start ->timed_credit_bound start credit ->
unpaired_releases_from Qz1d.entry_call start 0 ->saved_pair_words Qz1d.entry_call start 0 ->
bounded_spill_transitions Qz1d.entry_call start credit ->
(forall s,reached Qz1d.entry_call start frame_loop s ->driver_active s ->
exists n,gas_potential s n /\n<=credit) /\spill_transitions Qz1d.entry_call start.
Proof.
intros M Roots U P Next.
assert(Heads:forall s,reached Qz1d.entry_call start frame_loop s ->driver_active s ->exists n,gas_potential s n /\n<=credit).
{ intros s At Active;destruct(reached_frame_prefix start s (proj1 M) At)as(head & Driver & Path).
destruct(Roots 0 U P head (N.le_0_l _) Driver)as(n & Read & Limit).
refine(bounded_prefix_potential _ start head s credit M Driver _ Next Path Active).
exists n;split;[apply reflected_potential_exact;exists 1%nat;exact Read|exact Limit]. }
split;[exact Heads|].
intros s t n At Ms Active Tick Pot Run End;destruct(Heads s At Active)as(m & Init & Bound).
rewrite(potential_determined s m n Init Pot)in Bound;exact(Next s t n At Ms Active Tick Pot Bound Run End).
Qed.
End Qz1415.

Module Qz1416.
Import Base Classical.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qz1d Qz82 Qz81 Qze8 Qz6de Qz451 Qz94a Qz8cd Qz831 Qze9 Qz93a.
Open Scope N_scope.
Import Qz2f0 Qz7e.
Import Qz984.
Import Qz3 Qz5 Qz986 Qz17 Qz81a Qz860 Qz823 Qz22 Qz437 Qz865 Qz869 Qz62f Qz5f Qz1c6 Qz91d Qz886 Qz8a1 Qz8bf Qz870 Qz8ab Qz8b5 Qz82a.
Import Qze59 Qze5e.
Import Qz949 Qz16a.

Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1029 Qz1031 Qz1032 Qz1026 Qz1d Qz7e Qz31f Qz100d Qz3 Qz5 Qz1 Qz50 Qz17 Qz437 Qz22 Qz865 Qz869 Qz60f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz102d Qz1035 Qz1036 Qz1037 Qz1039.
Import Qz103b Qz1050 Qz103c.
Import Base.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import Qz81a Qz3 Qz81 Qz437 Qz22 Qz2f3 Qz869 Qz17 Qz82 Qz7e Qze8 Qz861 Qz860 Qz5 Qze5e Qz8cd Qz1d Qze9 Qz82a Qz823.

Open Scope N_scope.

Import Qz103a.
Import Qz1031.
Import Qz1051 Qz1055.
Import Qz10d5 Qz10f9 Qz10fa Qz10d0 Qz10c2.

Import Qz10ff Qz1050 Qz89c Qz88b.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qz1d Qz82 Qz81 Qze8 Qz6de Qz451 Qz94a Qz8cd Qz831 Qze9 Qz93a.
Open Scope N_scope.

Import Qz984.
Import Qz986 Qz437 Qz865 Qz62f Qz5f Qz1c6 Qz91d Qz886 Qz8a1 Qz8bf Qz870 Qz8ab Qz8b5.

Import Qz1223 Qz1222 Qz1100 Qz84d Qz850 Qz60f Qz1a3 Qz2a3 Qz2f0.
Import Qz1224 Qz2e3 Qz251 Qz2cd.
Import Qz17 Qz1d Qz3 Qz5 Qz7e Qz22 Qz81 Qz82 Qze8 Qz869 Qz2f3 Qz8cd Qz10d5 Qz103b Qze5e Qz861 Qz93a Qz81a Qze9 Qz860 Qz82a Qz823.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz139e Qz12f3 Qz12f6 Qz12dd Qzcdb.

Local Opaque capped_header_block_score baselineSubmission with_budget.
Import Qz13b7 Qz13be Qz13bf.
Import Qz1415 Qz2d3 Qz10d0.
Import Qz10fa Qz10f9 Qz10c2.
(* What the certificate uses of the output arrays.  At the two calls that build
   the transaction and receipt tries, each of the first ntx descriptors holds a
   readable value of nonzero length.  Nothing is said about any table. *)
Definition array_slots_at_builders {F}(start:state 64 F):=
checked_live_saved_pairs start ->execution_array_values start.


Theorem slot_descriptor_memory_prices input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->witness_setters_owned start ->
array_slots_at_builders start ->withdrawal_prefix_frame start ->
state_root_disjoint_pools start ->separated_rollback_entry_rows start ->
let root:=Qz1d.entry_call in
reached_budget root start(function_body guestFn_mpt_set)running_set_price /\
reached_budget root start(function_body guestFn_mpt_root)unit_root_price /\
reached_budget root start(function_body guestFn_htab_truncate)(8+truncate_cost(2^64)) /\
(forall u,reached root start(function_body guestFn_decode_witness_to_mpt)u ->mapped u ->guest_arenas u).
Proof.
intros Initial start Sites Witness Arrays Withdrawals Pools Repair root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Initial)(declaration_domain guestAst _ s0 Initial)).
pose proof(declaration_base _ _ _ Initial)as B;change(base_addr start=n2w sourceBase)in B.
destruct(checked_pair_order start M B(live_saved_pairs_sound _ (proj1 M) Sites))as(P & S).
assert(Entries:execution_index_entries start).
{ apply(execution_entries_from_prefix input ctxt s0 k Initial Sites (Arrays Sites)).
exact Withdrawals. }
pose proof(initialized_setter_publication input ctxt s0 k Initial Sites Entries Witness)as Trees.
pose proof(published_trees_supply_rows start M B Sites Trees)as Rows.
pose proof(running_set_from_descent start M (produced_descent_layout start M B Sites (live_rows_supply_descent start M B Rows)))as U.
pose proof(measured_walk_unit_root start M B Sites(measured_walk_from_mixed_roots input ctxt s0 k Initial Sites (initialized_execution_index_rows input ctxt s0 k Initial)Entries Pools))as R.
pose proof(active_rollback_budget start(proj1 M)(separated_entry_rows_supply_rollback start M Repair))as Truncate.
refine(conj U(conj R(conj Truncate _))).
intros u At _;exact(consumer_arenas start u(function_body guestFn_decode_witness_to_mpt)0 M B P S eq_refl At (N.le_0_l _)).
Qed.
End Qz1416.

Module Qz1417.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import alist.
Import extra.
Import Qz3 Qz5 Qz7e.
Lemma retdata_arguments {F}(s:state 64 F) args b ls rt:code s=guest_table ->entry_call s(strlit "set_retdata")args b ls rt ->
exists p n,extra.OPT_MMAP(eval s)args=Some[ValWord p;ValWord n] /\b=function_body guestFn_set_retdata /\
FLOOKUP ls(strlit "n")=Some(ValWord n).
Proof.
intros C En.
assert(Ds:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One)))by(vm_compute;reflexivity).
pose proof En as(vs & Av & L & _).
unfold lookup_code in L;rewrite C,Ds in L;destruct(_ && _)%bool eqn:Good in L;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in Good as(_ & Shapes);apply bool_decide_spec in Shapes.
repeat match goal with Hs:list.LIST_REL _ (_::_) _ |- _=>inversion Hs;clear Hs;subst end.
match goal with Hs:list.LIST_REL _ [] _ |- _=>inversion Hs;clear Hs;subst end.
repeat match goal with Hs:snd _=shape_of ?v |- _=>cbn[snd]in Hs;destruct v as[[?w]|?fs|?nm ?fs];try discriminate Hs;clear Hs end.
do 2 eexists;split;[exact Av|split;[reflexivity|cbn[ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity]].
Qed.
End Qz1417.

Module Qz1418.
Import alist.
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
Import Qz3 Qz1 Qz159 Qz39b Qzd57 Qzdd6 Qzdd7 Qz191 Qz7e Qz50 Qz5 Qz49.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition delete_fields:list(N*exp 64):=[(0,Var Local(strlit "t"));(8,Var Local(strlit "kc"));(16,Const(n2w 1));(24,RField 1(Var Local(strlit "old")))].
Definition publish_delete:prog 64:=Seq(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]))
(Seq(Call(Some(None,None))(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")])(panLang.Return(Const(n2w 0)))).
Definition delete_record:=Dec(strlit "r")One journal_slot_exp(journal_store_list delete_fields publish_delete).
Theorem deleted_record_before_publish {F} root(start s t:state 64 F)log n table copy x y ret:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->
reached root start delete_record s ->evaluate(delete_record,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start publish_delete z /\evaluate(publish_delete,z)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\clock t=clock fin /\globals z=globals s /\memaddrs z=memaddrs s /\be z=be s /\
locals z=locals s |+(strlit "r",ValWord(journal_slot log n)) /\
writes_within(fun a=>w2n log<=w2n a<w2n log+journal_bytes)(memory s)(memory z).
Proof.
intros J N Room Fit T K O At Run;pose proof(journal_slot_eval s log n J N)as Addr.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(slot & last & Read & Shape & In & Ev);rewrite Addr in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & fin & E & Body & ->);rewrite Addr in E;injection E as <-;rewrite Ev in Body;injection Body as <-.
set(en:=set_var(strlit "r")(ValWord(journal_slot log n))s)in *.
destruct(journal_slot_range log n Room Fit)as(Pos & End).
assert(Sizes:forall off e,List.In(off,e)delete_fields ->off+8<=32)by(intros off e [Q|[Q|[Q|[Q|[]]]]];injection Q as <- <-;lia).
assert(Types:forall(u:state 64 F) off e,locals u=locals en ->List.In(off,e)delete_fields ->exists v,eval u e=Some(Val v)).
{ intros u off e L [Q|[Q|[Q|[Q|[]]]]];injection Q as <- <-;cbn [eval];try rewrite L;unfold en;cbn [set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;first[exists table;exact T|exists copy;exact K|exists(Word(n2w 1));reflexivity|rewrite O;exists y;reflexivity]. }
destruct(returning_journal_stores root start en last delete_fields publish_delete (journal_slot log n) ret Sizes ltac:(lia)
ltac:(apply bind_same) Types In Ev)as(z & Next & Final & L & G & D & B & W).
exists z,last;split;[exact Next|split;[exact Final|split;[reflexivity|split;[reflexivity|split;[exact G|split;[exact D|split;[exact B|split;[exact L|]]]]]]]].
intros a Away;apply(W a);unfold journal_record_cells;intro Inside;apply Away;lia.
Qed.
End Qz1418.

Module Qz1419.
Import alist.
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
Import Qz17 Qz7f Qz183 Qz161 Qz68b Qz19d Qz49 Qz63 Qz46 Qz51 Qz464 Qz123 Qz3 Qz5 Qz689 Qz159 Qz1 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7e Qz1d Qz1a3 Qz6aa Qz465 Qz461 Qz50 Qz3e Qz8c Qz9ff.
Import Qzd84 Qz684 Qz131 Qzdd5 Qz191 Qz9b4 Qz1a2 Qz2a0 Qz49 Qz4be.
Import Qz682 Qzd57 Qz39b Qz46 Qz4b Qz4d.
Import Qzdd6 Qz1418 Qzdd7.
Definition journal_payload {F}(s:state 64 F)slot table copy flag old:=
gas_cell s slot 0=table /\gas_cell s slot 8=copy /\gas_cell s slot 16=flag /\gas_cell s slot 24=old.
Definition record_fields(deleting:bool):=if deleting then delete_fields else journal_fields.
Definition record_flag(deleting:bool)(oldFlag:word_lab 64):=if deleting then Word(n2w 1) else oldFlag.
Lemma journal_append_payload {F} root(start s t:state 64 F)(deleting:bool)tail slot table copy flag old ret:
w2n slot+32<=dimword 64 ->has_word s(strlit "r")slot ->
FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->
reached root start(journal_store_list (record_fields deleting) tail)s ->evaluate(journal_store_list (record_fields deleting) tail,s)=(Some(panSem.Return ret),t) ->
exists z,reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),t) /\globals z=globals s /\journal_payload z slot table copy (record_flag deleting flag) old /\
writes_within(journal_record_cells slot)(memory s)(memory z).
Proof.
intros Room R T K O At Run.
set(fe:=if deleting then Const(n2w 1):exp 64 else RField 0(Var Local(strlit "old"))).
assert(Fields:record_fields deleting=[(0,Var Local(strlit "t"));(8,Var Local(strlit "kc"));(16,fe);(24,RField 1(Var Local(strlit "old")))])by(destruct deleting;reflexivity).
assert(Fe:forall st:state 64 F,locals st=locals s ->eval st fe=Some(Val(record_flag deleting flag))).
{ intros st L;unfold fe;destruct deleting;cbn[record_flag eval];[reflexivity|rewrite L,O;reflexivity]. }
rewrite Fields in At,Run;cbn[journal_store_list fold_right]in Run,At.
let step:=ltac:(fun st off exp val Run At =>
let u:=fresh "next" in let Write:=fresh "Write" in let Tail:=fresh "Tail" in
destruct(returning_sequence (Store(journal_address off)exp) _ st t ret eq_refl Run)as(u & Write & Tail);
let Next:=fresh "Visit" in pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Write))as Next;
let A:=fresh "Address" in assert(A:eval st(journal_address off)=Some(ValWord(slot+n2w off)%w))by
(apply journal_address_eval;unfold has_word in *;repeat match goal with Eq:locals ?q=locals ?p |- context[locals ?q]=>rewrite Eq end;exact R);
let V:=fresh "Value" in assert(V:eval st exp=Some(Val val))by(cbn[eval];repeat match goal with Eq:locals ?q=locals ?p |- context[locals ?q]=>rewrite Eq end;first[exact T|exact K|rewrite O;reflexivity|apply Fe;repeat match goal with Eq:locals ?q=locals ?p |- context[locals ?q]=>rewrite Eq end;reflexivity]);
let Hit:=fresh "Hit" in let Miss:=fresh "Miss" in destruct(stored_scalar _ _ _ _ _ _ A V Write)as(_ & Hit & Miss);
let Global:=fresh "G" in pose proof(proj2(store_keeps_bindings _ _ _ _ Write))as Global;let Eq:=fresh "Loc" in pose proof(proj1(store_keeps_bindings _ _ _ _ Write))as Eq;clear Run At Write A V)
in repeat lazymatch goal with Run:evaluate(Seq(Store(journal_address ?off)?e)?q,?st)=_, At:reached ?root ?start (Seq(Store(journal_address ?off)?e)?q)?st |- _ =>
lazymatch off with 0=>step st off e table Run At|8=>step st off e copy Run At|16=>step st off e (record_flag deleting flag) Run At|24=>step st off e old Run At end end.
lazymatch goal with At:reached root start tail ?z, Ev:evaluate(tail,?z)=_ |- _=>exists z;refine(conj At(conj Ev(conj _ (conj _ _))))end.
all:try solve[congruence].
all:try solve[unfold journal_payload,gas_cell;repeat split;repeat first[assumption|match goal with H:forall a,a<>?written ->memory ?v a=memory ?u a |- memory ?v ?addr=_ =>
rewrite H by(intro E;apply(f_equal (@w2n 64))in E;rewrite !frame_slot_offset in E by lia;lia) end]].
all:intros a Outside;unfold journal_record_cells in Outside;
repeat first[reflexivity|match goal with H:forall a,a<>?written ->memory ?v a=memory ?u a |- memory ?v ?addr=_ =>
rewrite H by(intros ->;apply Outside;rewrite frame_slot_offset by lia;lia) end].
Qed.


Definition journal_append_record deleting tail:=Dec(strlit "r")One journal_slot_exp(journal_store_list(record_fields deleting)tail).
Theorem published_journal_payload {F} root(start s t:state 64 F)deleting tail log n table copy flag old ret:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->
reached root start(journal_append_record deleting tail)s ->evaluate(journal_append_record deleting tail,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\
globals z=globals s /\journal_payload z(journal_slot log n)table copy(record_flag deleting flag)old /\
forall i off,w2n i<w2n n ->off+8<=32 ->gas_cell z(journal_slot log i)off=gas_cell s(journal_slot log i)off.
Proof.
intros J N Room Fit T K O At Run;pose proof(journal_slot_eval s log n J N)as Addr.
unfold journal_append_record in At,Run.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(slot & last & Read & Sh & In & Ev);rewrite Addr in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & fin & E & Body & ->);rewrite Addr in E;injection E as <-;rewrite Ev in Body;injection Body as <-.
set(en:=set_var(strlit "r")(ValWord(journal_slot log n))s)in *.
destruct(journal_slot_range log n Room Fit)as(Pos & End).
destruct(journal_append_payload root start en last deleting tail (journal_slot log n)table copy flag old ret ltac:(lia)
ltac:(apply bind_same) ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)
ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K)
ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O)In Ev)
as(z & Next & Final & Names & Payload & Away).
exists z,last;refine(conj Next(conj Final(conj eq_refl(conj Names(conj Payload _))))).
intros i off Earlier Size;destruct(journal_slot_range log i ltac:(lia)Fit)as(I & Ei).
unfold gas_cell;apply Away;unfold journal_record_cells;rewrite frame_slot_offset by lia;lia.
Qed.
End Qz1419.

Module Qz141a.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Theorem new_builder_list_layout {F}(s t:state 64 F)l width cap frame rv:
code s=guest_table ->heap_ptr_at s l ->w2n l<=w2n heap_limit ->
has_word s(strlit "esz")(n2w width) ->has_word s(strlit "cap")(n2w cap) ->
0<width ->0<cap ->width*cap<dimword 64 ->
(forall a,cells frame a ->w2n a+8<=w2n l) ->
evaluate(function_body guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->
exists data hp,rv=ValWord l /\w2n l+24<=w2n data /\heap_ptr_at t hp /\w2n data+cap*width<=w2n hp<=w2n heap_limit /\
builder_list_layout t l data hp 0 cap width frame.
Proof.
intros C Hp Limit Width Cap Wpos Cpos Fit Older Run.
destruct(heap_list_vector_storage s t l rv C Hp Limit Run)as(w & k & A & B & Stop & Room & -> & Header & Words).
unfold has_word in Width,Cap,A,B;rewrite Width in A;rewrite Cap in B;injection A as <-;injection B as <-.
set(data:=heap_next l(n2w 24)) in *;set(hp:=heap_next data((n2w width*n2w cap)%w))in *.
rewrite word_mul_n2w,w2n_n2w,N.mod_small in Room by exact Fit.
exists data,hp;split;[reflexivity|split;[exact(proj1 Header)|split;[exact Stop|split;[rewrite N.mul_comm;exact Room|]]]].
split;[exact Words|split;[lia|split;[exact Cpos|split;[exact Wpos|split;[nia|]]]]].
intros a A;specialize(Older a A);split;[lia|split;[left;lia|]].
intros off In Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq;destruct In as[<-|[<-|[<-|[]]]];pose proof(w2n_lt data);lia.
Qed.
End Qz141a.

Module Qz141b.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Definition separated_builder_list {F}(s:state 64 F)out l data used slots width:=
vector_words s l data used slots /\used<=slots /\0<slots /\0<width /\w2n l+24<=w2n data /\
separate_from_output out l 24 /\separate_from_output out data (slots*width).





Theorem builder_list_birth {F}(s t:state 64 F)l width cap rv:
code s=guest_table ->heap_ptr_at s l ->w2n l<=w2n heap_limit ->
has_word s(strlit "esz")(n2w width) ->has_word s(strlit "cap")(n2w cap) ->
0<width ->0<cap ->width*cap<dimword 64 ->
evaluate(function_body guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->
exists data stop,rv=ValWord l /\heap_ptr_at t stop /\w2n l+24<=w2n data /\w2n data+cap*width<=w2n stop<=w2n heap_limit /\
forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->separated_builder_list t out l data 0 cap width.
Proof.
intros C Hp Limit Width Cap Wpos Cpos Fit Run.
destruct(heap_list_vector_storage s t l rv C Hp Limit Run)as(w & k & A & B & Stop & Room & -> & Header & Words).
unfold has_word in Width,Cap,A,B;rewrite Width in A;rewrite Cap in B;injection A as <-;injection B as <-.
set(data:=heap_next l(n2w 24)) in *;set(stop:=heap_next data((n2w width*n2w cap)%w))in *.
rewrite word_mul_n2w,w2n_n2w,N.mod_small in Room by exact Fit.
exists data,stop;split;[reflexivity|split;[exact Stop|split;[exact(proj1 Header)|split;[rewrite N.mul_comm;exact Room|]]]].
intros out Order;split;[exact Words|split;[lia|split;[exact Cpos|split;[exact Wpos|split;[exact(proj1 Header)|]]]]].
unfold separate_from_output;rewrite N.mul_comm;intuition lia.
Qed.
End Qz141b.

Module Qz141c.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Definition builder_header(l data:word 64)(count cap:N):heap_assertion.
Proof.
refine {|cells:=fun a=>exists off,List.In off [0;8;16] /\a=(l+n2w off)%w;
holds:=fun m=>m(l+n2w 0)%w=panSem.Word data /\m(l+n2w 8)%w=panSem.Word(n2w count) /\m(l+n2w 16)%w=panSem.Word(n2w cap)|}.
intros m m' Same (D & Nn & K);split;[rewrite Same;[exact D|exists 0;cbn;auto]|split;rewrite Same;[exact Nn|exists 8;cbn;auto|exact K|exists 16;cbn;auto]].
Defined.
Definition published_builder_list(ad:word 64)off l data count cap:=
separating_conjunction(word_points_to(ad+n2w off)%w(panSem.Word l))(builder_header l data count cap).
Theorem publish_builder_list {F}(s t:state 64 F)out ad off l data count cap width:
has_word s(strlit "ad")ad ->has_word s(strlit "l")l ->off+8<=40 ->w2n ad+40<=w2n l ->
separated_builder_list s out l data count cap width ->
evaluate(Store(increment(strlit "ad")(n2w off))(Var Local(strlit "l")),s)=(None,t) ->
holds(published_builder_list ad off l data count cap)(memory t) /\separated_builder_list t out l data count cap width.
Proof.
intros A L Small Before Layout Put;pose proof Layout as(Words & Rest).
destruct(stored_word s t _ (Var Local(strlit "l")) _ l (increment_eval s _ _ (n2w off) A) L Put)as(_ & Field & Other).
assert(Away:forall i,List.In i[0;8;16] ->(l+n2w i)%w<>(ad+n2w off)%w).
{ intros i Member Eq;apply(f_equal w2n)in Eq;destruct Layout as(_ & _ & _ & _ & Below & _);
destruct Member as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt data);lia);lia. }
assert(Post:vector_words t l data count cap).
{ destruct Words as(D & Nn & K);unfold vector_words,gas_cell;rewrite !Other;auto;apply Away;cbn;auto. }
split;[|exact(conj Post Rest)].
split;[|exact(conj Field Post)].
intros x -> (i & Member & Eq);exact(Away i Member(eq_sym Eq)).
Qed.
Theorem carried_builder_list {F}(s t:state 64 F)out ad off l data count cap width:
holds(published_builder_list ad off l data count cap)(memory s) ->separated_builder_list s out l data count cap width ->
(forall a,cells(published_builder_list ad off l data count cap)a ->memory t a=memory s a) ->
gas_cell t ad off=panSem.Word l /\separated_builder_list t out l data count cap width.
Proof.
intros Owned (_ & Rest) Frame;destruct(holds_local _ _ _ Frame Owned)as(_ & Field & Words);exact(conj Field(conj Words Rest)).
Qed.
End Qz141c.

Module Qz141d.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Definition builder_table_store off:=Store(increment(strlit "ad")(n2w off))(Var Local(strlit "t")).
Lemma local_builder_table_store {F}(s t:state 64 F)ad tab stop off:
has_word s(strlit "ad")ad -> has_word s(strlit "t")tab ->off+8<=40 ->w2n ad+40<=w2n tab ->created_table s tab stop 32 32 ->
evaluate(builder_table_store off,s)=(None,t) ->
stored_record_table t ad tab stop(Build_record_table off 32 32 4) /\globals t=globals s /\locals t=locals s /\
forall a,a<>(ad+n2w off)%w ->memory t a=memory s a.
Proof.
intros A T Small Below (Hp & Al & Bounds & Layout) Run.
destruct(stored_word s t _ (Var Local(strlit "t")) _ tab (increment_eval s _ _ (n2w off) A) T Run)as(D & Field & Other).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom;pose proof(store_keeps_bindings _ _ _ _ Run)as Bind.
split;[split;[split;[rewrite Dom;exact D|exact Field]|split;[exact(proj1 Bounds)|]]|tauto].
apply(empty_header_transport s t stop stop tab 32 32 no_segments Layout (N.le_refl _) Dom).
intros i I;unfold gas_cell;apply Other;intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt stop);lia);lia.
Qed.
Definition builder_table_args:list(exp 64):=constructor_operands 32 4.
Lemma builder_table_call {F}(s t:state 64 F)tab b ls sh rv:
mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab ->w2n tab<=w2n heap_limit ->aligned 3 tab ->
Qz7e.entry_call s(strlit "htab_new")builder_table_args b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),t) ->
rv=ValWord tab /\exists stop,created_table t tab stop 32 32 /\forall a,w2n a+8<=w2n tab ->memory t a=memory s a.
Proof.
intros M H Low High Al (vs & A & Look & Tick) Run.
cbn [builder_table_args constructor_operands extra.OPT_MMAP eval]in A;injection A as <-.
assert(Decl:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(returned_record_constructor entry t tab 32 32 4 rv M H Low High Al ltac:(vm_compute;reflexivity) eq_refl eq_refl Run)as(-> & stop & New).
split;[reflexivity|exists stop;split;[exact New|intros a Bound;exact(fresh_table_keeps_cell entry t tab _ a M H High Bound Run)]].
Qed.
End Qz141d.

Module Qz141e.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630 Qzc2c.
Definition builder_table_stage {F}(s t:state 64 F)off ad tab stop:=
mapped t /\heap_ptr_at t stop /\aligned 3 stop /\has_word t(strlit "ad")ad /\w2n tab+88<=w2n stop<=w2n heap_limit /\
stored_record_table t ad tab stop(Build_record_table off 32 32 4) /\forall a,w2n a+8<=w2n tab ->a<>(ad+n2w off)%w ->memory t a=memory s a.
Lemma stored_builder_table_stage {F}(s writer t:state 64 F)off ad tab stop:
mapped writer ->has_word writer(strlit "ad")ad ->has_word writer(strlit "t")tab ->off+8<=40 ->w2n ad+40<=w2n tab ->
created_table writer tab stop 32 32 ->(forall a,w2n a+8<=w2n tab ->memory writer a=memory s a) ->
evaluate(builder_table_store off,writer)=(None,t) ->builder_table_stage s t off ad tab stop.
Proof.
intros M A T Small Old New Prior Put;pose proof New as(H & Al & Size & _).
destruct(local_builder_table_store writer t ad tab stop off A T Small Old New Put)as(Owned & G & L & Keep).
split;[exact(mapped_preserved _ writer _ _ Put M)|split;[unfold heap_ptr_at;rewrite G;exact H|split;[exact Al|split;[unfold has_word;rewrite L;exact A|split;[exact Size|split;[exact Owned|]]]]]].
intros a Low Away;rewrite Keep by exact Away;exact(Prior a Low).
Qed.
Definition bound_table_then off p:prog 64:=DecCall(strlit "t")One(strlit "htab_new")builder_table_args(Seq(builder_table_store off)p).
Definition assigned_table_then off p:prog 64:=Seq(local_table_constructor 32 4)(Seq(builder_table_store off)p).
Lemma table_stage_frame_tail {F}(s t:state 64 F)off p ad tab ret:
mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab ->w2n tab<=w2n heap_limit ->aligned 3 tab ->has_word s(strlit "ad")ad ->
off+8<=40 ->w2n ad+40<=w2n tab ->evaluate(bound_table_then off p,s)=(Some(panSem.Return ret),t) ->
exists u fin stop,reached(bound_table_then off p)s p u /\builder_table_stage s u off ad tab stop /\evaluate(p,u)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros M H Low High Al A Small Old Run;pose proof(returning_binding_consumes_clock _ _ _ _ _ s t ret Run)as Tick.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root (bound_table_then off p)s) Run)as(vs & b & ls & rt & val & z & fin & Args & Look & Enter & Get & At & Body & EndMem & _).
assert(Entry:Qz7e.entry_call s(strlit "htab_new")builder_table_args b ls rt)by(exists vs;repeat split;try assumption;lia).
destruct(builder_table_call s z tab b ls rt val M H Low High Al Entry Get)as(-> & stop & New & Prior).
destruct(returning_sequence (builder_table_store off)p _ _ _ eq_refl Body)as(u & Put & Tail).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(Aw:has_word writer(strlit "ad")ad)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
assert(T:has_word writer(strlit "t")tab)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
exists u,fin,stop;split;[exact(reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ Put))|split;[exact(stored_builder_table_stage s writer u off ad tab stop (mapped_preserved _ _ _ _ Get M) Aw T Small Old New Prior Put)|split;[exact Tail|exact EndMem]]].
Qed.


Lemma assigned_table_stage_tail {F}(s t:state 64 F)off p ad tab ret:
mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab ->w2n tab<=w2n heap_limit ->aligned 3 tab ->has_word s(strlit "ad")ad ->
off+8<=40 ->w2n ad+40<=w2n tab ->evaluate(assigned_table_then off p,s)=(Some(panSem.Return ret),t) ->
exists u stop,reached(assigned_table_then off p)s p u /\builder_table_stage s u off ad tab stop /\evaluate(p,u)=(Some(panSem.Return ret),t).
Proof.
intros M H Low High Al A Small Old Run.
destruct(returning_sequence (local_table_constructor 32 4)_ _ _ _ eq_refl Run)as(mid & Call & Rest).
destruct(returning_sequence (builder_table_store off)p _ _ _ eq_refl Rest)as(u & Put & Tail).
destruct(record_constructor_call s mid tab 32 32 4 M H Low High Al ltac:(vm_compute;reflexivity) Call)as(T & (stop & New) & Prior).
destruct(returning_local_call s mid (Some(strlit "t")) _ _ Call)as(b & ls & sh & v & fin & Entry & E & Frame & Loc).
assert(Am:has_word mid(strlit "ad")ad)by(unfold has_word;rewrite Loc;cbn [restored_bindings];rewrite FLOOKUP_UPDATE;exact A).
exists u,stop;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Call)]|exact(seq_right_run _ _ _ _ Put)]|split;[exact(stored_builder_table_stage s mid u off ad tab stop (mapped_preserved _ _ _ _ Call M) Am T Small Old New Prior Put)|exact Tail]].
Qed.
End Qz141e.

Module Qz141f.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Definition builder_list_args width cap:list(exp 64):=[Const(n2w width);Const(n2w cap)].
Lemma builder_list_call {F}(s t:state 64 F)width cap b ls sh l rv:
mapped s ->heap_ptr_at s l ->w2n l<=w2n heap_limit ->0<width ->0<cap ->width*cap<dimword 64 ->
Qz7e.entry_call s(strlit "lst_new")(builder_list_args width cap)b ls sh ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),t) ->
exists data stop,rv=ValWord l /\heap_ptr_at t stop /\w2n l+24<=w2n data /\w2n data+cap*width<=w2n stop<=w2n heap_limit /\
(forall a,w2n a+8<=w2n l ->memory t a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->separated_builder_list t out l data 0 cap width.
Proof.
intros M Hp Limit W K Fit (vs & A & Look & Tick) Run;pose proof(proj1 M)as C.
cbn [builder_list_args extra.OPT_MMAP eval]in A;injection A as <-.
assert(Decl:FLOOKUP guest_table(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(builder_list_birth entry t l width cap rv C Hp Limit eq_refl eq_refl W K Fit Run)as(data & stop & -> & End & Below & Span & New).
exists data,stop;split;[reflexivity|split;[exact End|split;[exact Below|split;[exact Span|split;[|exact New]]]]].
intros a Low;exact(fresh_list_keeps_cell entry t l _ a M Hp Limit Low Run).
Qed.
Definition builder_field_store off:=Store(increment(strlit "ad")(n2w off))(Var Local(strlit "l")).
Theorem assigned_builder_field {F}(s u t:state 64 F)width cap off l ad:
mapped s ->heap_ptr_at s l ->w2n l<=w2n heap_limit ->has_word s(strlit "ad")ad ->w2n ad+40<=w2n l ->
off+8<=40 ->0<width ->0<cap ->width*cap<dimword 64 ->
evaluate(Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")(builder_list_args width cap),s)=(None,u) ->
evaluate(builder_field_store off,u)=(None,t) ->
exists data stop,heap_ptr_at t stop /\has_word t(strlit "ad")ad /\w2n l+24<=w2n data /\w2n data+cap*width<=w2n stop<=w2n heap_limit /\
(forall a,w2n a+8<=w2n l ->a<>(ad+n2w off)%w ->memory t a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->
holds(published_builder_list ad off l data 0 cap)(memory t) /\separated_builder_list t out l data 0 cap width.
Proof.
intros C Hp Limit Ad Before Small W K Fit Make Put.
destruct(returning_local_call s u (Some(strlit "l")) _ _ Make)as(b & ls & sh & rv & z & Entry & Run & Same & Loc).
destruct(builder_list_call s z width cap b ls sh l rv C Hp Limit W K Fit Entry Run)as(data & stop & -> & End & Below & Span & Old & New).
assert(L:has_word u(strlit "l")l)by(unfold has_word;rewrite Loc;cbn [restored_bindings];rewrite FLOOKUP_UPDATE;reflexivity).
assert(A:has_word u(strlit "ad")ad)by(unfold has_word;rewrite Loc;cbn [restored_bindings];rewrite FLOOKUP_UPDATE;exact Ad).
destruct(store_keeps_bindings _ _ _ _ Put)as(LocT & GT).
assert(Ht:heap_ptr_at t stop).
{ unfold heap_ptr_at;rewrite GT;change(heap_ptr_at(state_frame u)stop);rewrite Same;exact End. }
assert(At:has_word t(strlit "ad")ad)by(unfold has_word;rewrite LocT;exact A).
exists data,stop;split;[exact Ht|split;[exact At|split;[exact Below|split;[exact Span|split]]]].
- intros a Low Away;destruct(stored_word u t _ (Var Local(strlit "l")) _ l (increment_eval u _ _ (n2w off) A) L Put)as(_ & _ & Cells).
rewrite Cells by exact Away;rewrite(f_equal(fun x=>memory x a)Same:memory u a=memory z a);exact(Old a Low).
- intros out Order.
refine(publish_builder_list u t out ad off l data 0 cap width A L Small Before _ Put).
change(separated_builder_list(state_frame u)out l data 0 cap width);rewrite Same;exact(New out Order).
Qed.
End Qz141f.

Module Qz1420.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import Qz141f Qz630 Qzc2c.
Definition builder_field_result {F}(s t:state 64 F)width cap off l ad data stop:=
mapped t /\heap_ptr_at t stop /\has_word t(strlit "ad")ad /\w2n l+24<=w2n data /\w2n data+cap*width<=w2n stop<=w2n heap_limit /\
(forall a,w2n a+8<=w2n l ->a<>(ad+n2w off)%w ->memory t a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->
holds(published_builder_list ad off l data 0 cap)(memory t) /\separated_builder_list t out l data 0 cap width.
Definition assigned_field_then width cap off p:prog 64:=Seq(Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")(builder_list_args width cap))(Seq(builder_field_store off)p).
Definition bound_field_then width cap off p:prog 64:=DecCall(strlit "l")One(strlit "lst_new")(builder_list_args width cap)(Seq(builder_field_store off)p).
Lemma assigned_field_tail {F}(s t:state 64 F)width cap off p l ad ret:
mapped s ->heap_ptr_at s l ->w2n l<=w2n heap_limit ->has_word s(strlit "ad")ad ->w2n ad+40<=w2n l ->
off+8<=40 ->0<width ->0<cap ->width*cap<dimword 64 ->
evaluate(assigned_field_then width cap off p,s)=(Some(panSem.Return ret),t) ->
exists u data stop,reached(assigned_field_then width cap off p)s p u /\builder_field_result s u width cap off l ad data stop /\evaluate(p,u)=(Some(panSem.Return ret),t).
Proof.
intros M H High A Old Small W K Fit Run.
destruct(returning_sequence (Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")(builder_list_args width cap)) _ _ _ _ eq_refl Run)as(mid & Call & Rest).
destruct(returning_sequence (builder_field_store off) p _ _ _ eq_refl Rest)as(u & Put & Tail).
destruct(assigned_builder_field s mid u width cap off l ad M H High A Old Small W K Fit Call Put)as(data & stop & Post).
exists u,data,stop;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Call)]|exact(seq_right_run _ _ _ _ Put)]|split;[split;[exact(mapped_preserved _ mid _ _ Put (mapped_preserved _ s _ _ Call M))|exact Post]|exact Tail]].
Qed.
Lemma fields_frame_tail {F}(s t:state 64 F)width cap off p l ad ret:
mapped s ->heap_ptr_at s l ->w2n l<=w2n heap_limit ->has_word s(strlit "ad")ad ->w2n ad+40<=w2n l ->
off+8<=40 ->0<width ->0<cap ->width*cap<dimword 64 ->
evaluate(bound_field_then width cap off p,s)=(Some(panSem.Return ret),t) ->
exists u fin data stop,reached(bound_field_then width cap off p)s p u /\builder_field_result s u width cap off l ad data stop /\evaluate(p,u)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros M H High A Old Small W K Fit Run.
pose proof(returning_binding_consumes_clock _ _ _ _ _ s t ret Run)as Tick.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root (bound_field_then width cap off p)s) Run)as(vs & b & ls & rt & val & z & fin & Args & Look & Enter & Get & At & Body & EndMem & _).
assert(Entry:Qz7e.entry_call s(strlit "lst_new")(builder_list_args width cap)b ls rt)by(exists vs;repeat split;try assumption;lia).
destruct(builder_list_call s z width cap b ls rt l val M H High W K Fit Entry Get)as(data & stop & -> & End & Below & Span & Older & New).
destruct(returning_sequence (builder_field_store off)p _ _ _ eq_refl Body)as(u & Put & Tail).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(Aw:has_word writer(strlit "ad")ad)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
assert(L:has_word writer(strlit "l")l)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(store_keeps_bindings _ _ _ _ Put)as(Loc & G).
assert(Hp:heap_ptr_at u stop)by(unfold heap_ptr_at;rewrite G;exact End).
assert(Au:has_word u(strlit "ad")ad)by(unfold has_word;rewrite Loc;exact Aw).
exists u,fin,data,stop;split;[exact(reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ Put))|split;[|split;[exact Tail|exact EndMem]]].
split;[exact(mapped_preserved _ writer _ _ Put (mapped_preserved _ _ _ _ Get M))|].
split;[exact Hp|split;[exact Au|split;[exact Below|split;[exact Span|split]]]].
- intros a Low Away;destruct(stored_word writer u _ (Var Local(strlit "l")) _ l (increment_eval writer _ _ (n2w off) Aw) L Put)as(_ & _ & Cells).
rewrite Cells by exact Away;exact(Older a Low).
- intros out Order;exact(publish_builder_list writer u out ad off l data 0 cap width Aw L Small Old (New out Order) Put).
Qed.
End Qz1420.

Module Qz1421.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import Qz141f Qz9ff.
Import Qz1a3 Qz19d Qz1420 Qz194.
Definition ensure_publish:prog 64:=Seq(Call(Some(None,None))(strlit "htab_set")[Var Global(strlit "bal_accounts");Var Local(strlit "addr");Var Local(strlit "ad")])(panLang.Return(Var Local(strlit "ad"))).
Definition ensure_new_lists:=bound_field_then 40 4 16 (assigned_field_then 16 4 24 (assigned_field_then 24 2 32 ensure_publish)).


Definition installed_builder_list {F}(s:state 64 F)out ad off l data cap width:=
holds(published_builder_list ad off l data 0 cap)(memory s) /\separated_builder_list s out l data 0 cap width.
Lemma keep_previous_builder_field {F}(s t:state 64 F)w k off l ad data stop oldoff oldlist olddata cap width out:
builder_field_result s t w k off l ad data stop ->off+8<=40 ->oldoff+8<=40 ->oldoff<>off ->
w2n ad+40<=w2n oldlist ->w2n oldlist+24<=w2n l ->
installed_builder_list s out ad oldoff oldlist olddata cap width ->installed_builder_list t out ad oldoff oldlist olddata cap width.
Proof.
intros(_ & _ & _ & Below & Span & Older & _) NewOff OldOff Diff Order Low (Owned & Layout).
assert(Frame:forall a,cells(published_builder_list ad oldoff oldlist olddata 0 cap)a ->memory t a=memory s a).
{ intros a [->|(j & In & ->)];apply Older.
- rewrite frame_slot_offset by(pose proof(w2n_lt l);lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt l);lia);lia.
- destruct In as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by(pose proof(w2n_lt l);lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;destruct In as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt l);lia);lia. }
split;[exact(holds_local _ _ _ Frame Owned)|exact(proj2(carried_builder_list s t out ad oldoff oldlist olddata 0 cap width Owned Layout Frame))].
Qed.
Theorem ensure_list_frame_publication {F}(s t:state 64 F)ad l ret:
mapped s ->heap_ptr_at s l ->w2n l<=w2n heap_limit ->has_word s(strlit "ad")ad ->w2n ad+40<=w2n l ->
evaluate(ensure_new_lists,s)=(Some(panSem.Return ret),t) ->
exists (caller fin:state 64 F) nonce code balance_data nonce_data code_data stop,
reached ensure_new_lists s ensure_publish caller /\evaluate(ensure_publish,caller)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\mapped caller /\has_word caller(strlit "ad")ad /\heap_ptr_at caller stop /\
w2n l+24<=w2n balance_data /\w2n balance_data+160<=w2n nonce /\
w2n nonce+24<=w2n nonce_data /\w2n nonce_data+64<=w2n code /\
w2n code+24<=w2n code_data /\w2n code_data+48<=w2n stop<=w2n heap_limit /\
(forall a,w2n a+8<=w2n l ->(forall off,List.In off[16;24;32] ->a<>(ad+n2w off)%w) ->memory caller a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->
installed_builder_list caller out ad 16 l balance_data 4 40 /\
installed_builder_list caller out ad 24 nonce nonce_data 4 16 /\installed_builder_list caller out ad 32 code code_data 2 24.
Proof.
intros M H High A Old Run.
destruct(fields_frame_tail s t 40 4 16 _ l ad ret M H High A Old ltac:(lia) ltac:(lia) ltac:(lia) ltac:(change(dimword 64)with 18446744073709551616;lia) Run)as(u & fin & bd & nonce & P1 & First & Rest & Mem).
pose proof First as(Mu & Hu & Au & Hd1 & Span1 & _);change(w2n bd+160<=w2n nonce<=w2n heap_limit)in Span1.
destruct(assigned_field_tail u fin 16 4 24 _ nonce ad ret Mu Hu (proj2 Span1) Au ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(change(dimword 64)with 18446744073709551616;lia) Rest)as(v & nd & code & P2 & Second & More).
pose proof Second as(Mv & Hv & Av & Hd2 & Span2 & _);change(w2n nd+64<=w2n code<=w2n heap_limit)in Span2.
destruct(assigned_field_tail v fin 24 2 32 ensure_publish code ad ret Mv Hv (proj2 Span2) Av ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(change(dimword 64)with 18446744073709551616;lia) More)as(caller & cd & stop & P3 & Third & Last).
pose proof Third as(Mc & Hc & Ac & Hd3 & Span3 & _);change(w2n cd+48<=w2n stop<=w2n heap_limit)in Span3.
exists caller,fin,nonce,code,bd,nd,cd,stop;split;[exact(reached_trans _ _ _ _ _ _ P1 (reached_trans _ _ _ _ _ _ P2 P3))|].
split;[exact Last|split;[exact Mem|split;[exact Mc|split;[exact Ac|split;[exact Hc|]]]]].
split;[exact Hd1|split;[exact(proj1 Span1)|split;[exact Hd2|split;[exact(proj1 Span2)|split;[exact Hd3|split;[exact Span3|]]]]]].
split.
{ intros a Low Away;destruct First as(_ & _ & _ & _ & _ & F1 & _);destruct Second as(_ & _ & _ & _ & _ & F2 & _);destruct Third as(_ & _ & _ & _ & _ & F3 & _).
rewrite F3,F2,F1;try reflexivity;first[lia|apply Away;cbn;auto]. }
intros out Order;pose proof First as(_ & _ & _ & _ & _ & _ & B);pose proof Second as(_ & _ & _ & _ & _ & _ & Nn);pose proof Third as(_ & _ & _ & _ & _ & _ & C).
pose proof(B out ltac:(intuition lia))as LB;pose proof(Nn out ltac:(intuition lia))as LN;pose proof(C out ltac:(intuition lia))as LC.
assert(Bv:installed_builder_list v out ad 16 l bd 4 40)by(eapply keep_previous_builder_field;[exact Second|lia|lia|discriminate|exact Old|lia|exact LB]).
split;[eapply keep_previous_builder_field;[exact Third|lia|lia|discriminate|exact Old|lia|exact Bv]|split;[|exact LC]].
eapply keep_previous_builder_field;[exact Third|lia|lia|discriminate|lia|lia|exact LN].
Qed.
End Qz1421.

Module Qz1422.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz3e Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz159 Qz162 Qz4c Qz63.
Import Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import Qz684 Qz1a3 Qz4d0 Qz130.
Definition record_factory f:=f=strlit "htab_new" \/f=strlit "lst_new".
Definition builder_record_function f:=record_factory f \/f=strlit "htab_set".


Definition first_record_value (p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition ensure_allocate:=match first_record_value(function_body guestFn_bal_ensure_account)with Seq _ p=>p|_=>Skip end.
Definition ensure_fields:=first_record_value ensure_allocate.
Section Fields.
Context {F:Type} (root:prog 64)(start:state 64 F)(ad a:word 64).
Hypothesis Code:code start=guest_table.
Hypothesis Low:w2n a+8<=w2n ad.
Hypothesis Cap:w2n ad+40<=dimword 64.
Hypothesis Writers:forall f (vs:list(panSem.v 64)) b ls rt en u val,builder_record_function f ->lookup_code guest_table f vs=Some(b,(ls,rt)) ->
reached root start b en ->evaluate(b,en)=(Some(panSem.Return val),u) ->memory u a=memory en a.














End Fields.
End Qz1422.

Module Qz1423.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz5c4 Qz681 Qz67a Qz69e Qz680 Qz67b Qz5c5 Qz17.
Definition builder_table_layout {F}(s:state 64 F)tab bound size stride:=empty_owned_table s bound tab size stride no_segments \/
owned_heap_table s bound tab size stride (fun _ _ _ _=>True).
End Qz1423.

Module Qz1424.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz1a3 Qz141e Qz1421 Qz1422.
Lemma carry_empty_builder_table {F}(s t:state 64 F)ad tab stop next off (writes:list N):
mapped s ->mapped t ->stored_record_table s ad tab stop(Build_record_table off 32 32 4) ->
off+8<=40 ->w2n ad+40<=w2n tab ->w2n stop<=w2n next ->~List.In off writes ->
(forall j,List.In j writes ->j+8<=40) ->
(forall a,w2n a+8<=w2n stop ->(forall j,List.In j writes ->a<>(ad+n2w j)%w) ->memory t a=memory s a) ->
stored_record_table t ad tab next(Build_record_table off 32 32 4).
Proof.
intros Ms Mt ((Domain & Field) & Bounds & Table) Small Above Grow Diff Which Stable.
assert(Dom:memaddrs t=memaddrs s)by(rewrite(proj2 Ms);exact(proj2 Mt)).
split;[split;[rewrite Dom;exact Domain|]|split;[lia|]].
- unfold gas_cell;cbn [record_offset];rewrite Stable;[exact Field|rewrite frame_slot_offset by(pose proof(w2n_lt tab);lia);lia|].
intros j J Eq;pose proof(Which j J)as Size;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt tab);lia).
assert(j=off)by lia;subst;contradiction.
- apply(empty_header_transport s t stop next tab 32 32 no_segments Table Grow Dom).
intros i I;unfold gas_cell;rewrite Stable;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt stop);lia);lia|].
intros j J Eq;pose proof(Which j J)as Size;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt stop);lia);lia.
Qed.
Example ensure_fields_schedule:ensure_fields=bound_table_then 0(assigned_table_then 8 ensure_new_lists).
Proof. reflexivity. Qed.
Definition fresh_builder_account {F}(s:state 64 F)out ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop:=
stored_record_table s ad tab1 stop(Build_record_table 0 32 32 4) /\stored_record_table s ad tab2 stop(Build_record_table 8 32 32 4) /\
installed_builder_list s out ad 16 l1 d1 4 40 /\installed_builder_list s out ad 24 l2 d2 4 16 /\installed_builder_list s out ad 32 l3 d3 2 24.
Theorem ensure_account_publish_frame {F}(s t:state 64 F)ad tab1 ret:
mapped s ->heap_ptr_at s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n heap_limit ->aligned 3 tab1 ->has_word s(strlit "ad")ad ->
w2n ad+40<=w2n tab1 ->evaluate(ensure_fields,s)=(Some(panSem.Return ret),t) ->
exists (caller fin:state 64 F) tab2 l1 l2 l3 d1 d2 d3 stop,reached ensure_fields s ensure_publish caller /\evaluate(ensure_publish,caller)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\mapped caller /\has_word caller(strlit "ad")ad /\heap_ptr_at caller stop /\w2n tab1+88<=w2n tab2 /\w2n tab2+88<=w2n l1 /\
w2n l1+24<=w2n d1 /\w2n d1+160<=w2n l2 /\w2n l2+24<=w2n d2 /\w2n d2+64<=w2n l3 /\w2n l3+24<=w2n d3 /\w2n d3+48<=w2n stop<=w2n heap_limit /\
(forall a,w2n a+8<=w2n ad ->memory caller a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l1 ->fresh_builder_account caller out ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop.
Proof.
intros M H Low High Al A Old Run;rewrite ensure_fields_schedule in Run.
destruct(table_stage_frame_tail s t 0 _ ad tab1 ret M H Low High Al A ltac:(lia) Old Run)as(u & fin1 & tab2 & P1 & (Mu & Hu & Au & AdU & Space1 & T1 & Keep1) & Tail1 & Mem).
destruct(assigned_table_stage_tail u fin1 8 _ ad tab2 ret Mu Hu ltac:(lia) (proj2 Space1) Au AdU ltac:(lia) ltac:(lia) Tail1)
as(v & l1 & P2 & (Mv & Hv & Av & AdV & Space2 & T2 & Keep2) & Tail2).
destruct(ensure_list_frame_publication v fin1 ad l1 ret Mv Hv (proj2 Space2) AdV ltac:(lia) Tail2)
as(caller & fin & l2 & l3 & d1 & d2 & d3 & stop & P3 & Publish & Exit & Mc & AdC & Hc & L1 & S1 & L2 & S2 & L3 & S3 & Keep3 & Lists).
assert(T1v:stored_record_table v ad tab1 l1(Build_record_table 0 32 32 4)).
{ apply(carry_empty_builder_table u v ad tab1 tab2 l1 0 [8] Mu Mv T1);try lia;try solve[cbn;intuition lia].
intros a Bound Off;apply Keep2;[exact Bound|apply Off;cbn;auto]. }
assert(Carry:forall off tab,(off=0 \/off=8) ->w2n ad+40<=w2n tab ->stored_record_table v ad tab l1(Build_record_table off 32 32 4) ->
stored_record_table caller ad tab stop(Build_record_table off 32 32 4)).
{ intros off tab Id Below T;apply(carry_empty_builder_table v caller ad tab l1 stop off [16;24;32] Mv Mc T);try lia;try solve[cbn;intuition lia];exact Keep3. }
exists caller,fin,tab2,l1,l2,l3,d1,d2,d3,stop;split;[rewrite ensure_fields_schedule;exact(reached_trans _ _ _ _ _ _ P1 (reached_trans _ _ _ _ _ _ P2 P3))|].
split;[exact Publish|split;[exact(eq_trans Mem Exit)|split;[exact Mc|split;[exact AdC|split;[exact Hc|]]]]].
split;[lia|split;[lia|split;[exact L1|split;[exact S1|split;[exact L2|split;[exact S2|split;[exact L3|split;[exact S3|]]]]]]]].
split.
{ intros a LowA;assert(Away:forall i,i<=32 ->a<>(ad+n2w i)%w).
{ intros i Bound Eq;rewrite Eq in LowA;rewrite frame_slot_offset in LowA by(pose proof(w2n_lt tab1);lia);lia. }
rewrite Keep3,Keep2,Keep1;try reflexivity;try lia;try(apply Away;lia).
intros i [<-|[<-|[<-|[]]]];apply Away;lia. }
intros out Order;split;[apply Carry;[now left|exact Old|exact T1v]|split;[apply Carry;[now right|lia|exact T2]|exact(Lists out Order)]].
Qed.
End Qz1424.

Module Qz1425.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz5c4 Qz681 Qz67a Qz69e Qz680 Qz67b Qz5c5 Qz17.
Definition builder_accounts_layout {F}(s:state 64 F)tab bound:=empty_owned_table s bound tab 20 24 no_segments \/
owned_heap_table s bound tab 20 24 (fun _ _ _ _=>True).


Lemma reached_byte_order {F} root(s:state 64 F)p t:reached root s p t ->be t=be s.
Proof.
intros R;induction R as[|q u b v Visit IH Edge];[reflexivity|rewrite <-IH].
destruct Edge;try reflexivity;
match goal with Run:evaluate(_,_)=_ |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))) end.
Qed.
End Qz1425.

Module Qz1426.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1424.


Lemma published_list_region {F}(s t:state 64 F)out ad off l data cap width (stop:word 64):
installed_builder_list s out ad off l data cap width ->off+8<=40 ->w2n ad+40<=w2n l ->w2n l+24<=w2n stop ->
(forall a,w2n ad<=w2n a ->w2n a+8<=w2n stop ->memory t a=memory s a) ->installed_builder_list t out ad off l data cap width.
Proof.
intros(Owned & Layout) Small Before End Frame.
assert(Keep:forall a,cells(published_builder_list ad off l data 0 cap)a ->memory t a=memory s a).
{ intros a [->|(j & In & ->)];[apply Frame;rewrite frame_slot_offset by(pose proof(w2n_lt l);lia);lia|].
destruct In as[<-|[<-|[<-|[]]]];apply Frame;rewrite frame_slot_offset by(pose proof(w2n_lt stop);lia);lia. }
split;[exact(holds_local _ _ _ Keep Owned)|exact(proj2(carried_builder_list s t out ad off l data 0 cap width Owned Layout Keep))].
Qed.
End Qz1426.

Module Qz1427.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e.

Import Qz5c4 Qz681 Qz67a Qz69e Qz680 Qz67b Qz5c5 Qz17.
Import Qz2ff Qz1a3 Qz19d Qz1424 Qz1421 Qz1425 Qz1426 Qz1422 Qz13e5 Qz2f5.
Import list.
Lemma publish_table_key {F}(s t:state 64 F)rv:
code s=guest_table ->evaluate(ensure_publish,s)=(Some(panSem.Return rv),t) ->
exists tab key,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\has_word s(strlit "addr")key.
Proof.
intros C Run;destruct(returning_sequence (Call(Some(None,None))_ _) _ _ _ _ eq_refl Run)as(mid & Call & Back).
destruct(returning_local_call s mid None _ _ Call)as(b & ls & sh & v & z & (vs & Args & Look & Tick) & E & Frame & Loc).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr");Var Local(strlit "ad")]=Some vs)in Args.
cbn [extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(globals s)(strlit "bal_accounts"))as[tab|]eqn:T in Args;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Args;[|discriminate Args];destruct(FLOOKUP(locals s)(strlit "ad"))as[ad|]in Args;[injection Args as <-|discriminate Args].
assert(Decl:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_ && _)%bool eqn:Shape in Look;[|discriminate Look].
apply Bool.andb_true_iff in Shape as(_ & Sh);apply bool_decide_spec in Sh;
inversion Sh as[|? ? ? ? Ty Rest];subst;inversion Rest as[|? ? ? ? Ky Rest2];subst.
destruct tab as[[w]| |];try discriminate Ty;destruct key as[[q]| |];try discriminate Ky;exists w,q;auto.
Qed.
Example accounts_key_preserved:forallb(Qz2f5.entry_ok(strlit "bal_accounts")after_builder_name)(functions guestAst)=true /\keeps_key(strlit "bal_accounts")after_builder_name ensure_fields=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qz1427.

Module Qz1428.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a Qz66d.
Import Qz185.
Import Qz683 Qz699 Qz681 Qz183 Qz68d.
Import Qz69a Qz69b Qz696 Qz68e.
Import Qz69c Qz141c.
Definition builder_segments_agree {F}(s t:state 64 F)(segments:word 64->N->Prop):=
forall b len a,segments b len ->contained_word b len a ->memory t a=memory s a.
Definition framed_builder_value {F}(s:state 64 F) segments (owns:state 64 F->word 64->Prop) value:=
forall t,builder_segments_agree s t segments ->owns t value.
Definition builder_index {F}(s:state 64 F) heap tab size stride segments owns:=
empty_owned_table s heap tab size stride segments \/
(owned_heap_table s heap tab size stride (separated_segments segments tab stride) /\
owned_terminal_table s tab (n2w size*n2w 8)%w (framed_builder_value s segments owns)).
Theorem publish_builder_index {F}(s t:state 64 F) tab heap key value ret size stride lanes segments owns:
builder_index s heap tab size stride segments owns ->framed_builder_value s segments owns value ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n heap) ->
(forall a,query_words key size a ->exists b len,segments b len /\contained_word b len a) ->
w2n key+size<=dimword 64 ->heap_ptr_at s heap ->aligned 3 heap ->w2n heap<=w2n heap_limit ->
sourceBase<=w2n tab ->table_key_width size ->stride=8*lanes ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n heap<=w2n stop<=w2n heap_limit /\
builder_index t stop tab size stride segments owns /\outer_values t tab (owns t).
Proof.
intros In New Bounds Query Fit Hp A Limit Base Width Str M T K V Run.
assert(Write:exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n heap<=w2n stop<=w2n heap_limit /\
owned_heap_table t stop tab size stride (separated_segments segments tab stride) /\
forall b len a,segments b len ->contained_word b len a ->memory t a=memory s a).
{ destruct In as[Empty|(Live & _)].
- destruct(first_owned_table_insert s t tab heap size stride segments key value ret Empty Bounds Hp Limit M T K V Run) as(H & Live & Frame).
exists heap;split;[exact H|split;[exact A|split;[lia|auto]]].
- destruct(insert_around_segments s t tab heap key value ret size stride lanes segments Live Bounds Query Fit Hp A Limit Base Width Str M T K V Run)
as((stop & Ptr & Al & End & Post) & Frame);exists stop;auto 7. }
destruct Write as(stop & Ptr & Al & End & Post & Frame).
assert(Move:forall v,framed_builder_value s segments owns v ->framed_builder_value t segments owns v).
{ intros v Old u Next;apply Old;intros b len a Segment Within;rewrite(Next b len a Segment Within);exact(Frame b len a Segment Within). }
assert(Rows:owned_terminal_table t tab (n2w size*n2w 8)%w (framed_builder_value t segments owns)).
{ apply(publish_terminal_pointer s t tab heap size stride segments key value ret _);try assumption;[|apply Move;exact New].
destruct In as[Empty|(Table & Old)];[now left|right;split;[exact Table|exact(terminal_table_mono s tab _ _ _ Move Old)]]. }
exists stop;split;[exact Ptr|split;[exact Al|split;[exact End|split;[right;auto|]]]].
apply(live_outer_values t tab stop size stride _ _ Post).
exact(terminal_table_mono t tab _ _ _ (fun v Known=>Known t (fun _ _ _ _ _=>eq_refl)) Rows).
Qed.
End Qz1428.

Module Qz1429.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz183 Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535 Qzdb.
Import Qz680 Qz681 Qz69c Qz69a Qz68e Qz696.
Lemma table_segments_fit {F}(s:state 64 F) tab ks ns ord pos size stride cap (heap:word 64):
insertion_table_layout s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->
forall b len,table_segment tab ks ns ord cap stride b len ->w2n b+len<=w2n heap.
Proof.
intros ((Nfloor & Nodes & _) & KeyFloor & Keys & _) End b len Cases;
destruct Cases as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.

Import Qz69e Qz1428 Qz6b0.
Definition with_builder_region (segments:word 64->N->Prop) (base stop b:word 64) len:=segments b len \/(b=base /\len=w2n stop-w2n base).
Theorem extend_builder_index_above {F}(s t:state 64 F) heap stop tab size stride lanes segments owns floor:
builder_index s heap tab size stride segments owns ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->stride=8*lanes ->table_key_width size ->
floor<=w2n tab ->(forall b len,segments b len ->floor<=w2n b /\w2n b+len<=w2n heap) ->
(forall a,floor<=w2n a ->w2n a+8<=w2n heap ->memory t a=memory s a) ->
builder_index t stop tab size stride (with_builder_region segments heap stop) owns.
Proof.
intros In Grows Dom Endian Step Width TabFloor Bounds Same.
set(more:=with_builder_region segments heap stop).
assert(Widen:forall ks ns ord pos cap,insertion_table_layout s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->
separated_segments segments tab stride ks ns ord cap ->separated_segments more tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Sep b len [Old|(-> & ->)];[exact(Sep b len Old)|].
destruct Layout as((LowN & NR & OR) & LowK & KR & _);unfold table_outside_segment;repeat split;right;lia. }
assert(Move:forall v,framed_builder_value s segments owns v ->framed_builder_value t more owns v).
{ intros v Owned future Next;apply Owned;intros b len a Old InCell.
rewrite(Next b len a (or_introl Old) InCell);apply Same;destruct InCell;specialize(Bounds b len Old);lia. }
destruct In as[Empty|(Pop & Rows)].
- left;apply(empty_header_transport s t heap stop tab size stride more);[|exact Grows|exact Dom|].
destruct Empty as(ks & ns & ord & half & Layout & Head & Root & Min & Ak & An & Ao & End & Sep).
exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|exact(Widen _ _ _ _ _ Layout End Sep)]]]].
intros off O;unfold gas_cell;apply Same;destruct Empty as(ks & ns & ord & half & ((Nf & Nr & _) & Kf & Kr & _) & _ & _ & _ & _ & _ & _ & End & _);rewrite frame_slot_offset by(pose proof(w2n_lt ns);lia);lia.
- right.
destruct Pop as(ks & ns & ord & half & pos & next & Sep & Ready & Nx & Twice & Min & Ak & An & Ao & End).
pose proof Ready as((Layout & H) & _).
pose proof Layout as((Floor & NR & OR) & _ & _ & _ & _ & _ & _ & _ & Nodes & _).
assert(Ready2:ready_routed_table t tab ks ns ord size stride (2*half) pos next).
{ apply(frame_routed_table s t tab ks ns ord size stride lanes (2*half) pos next Ready ltac:(lia) Ak Step Width Dom Endian).
intros b len a Seg [In1 In2];pose proof(table_segments_fit s _ _ _ _ _ _ _ _ heap Layout End b len Seg)as Bound.
pose proof Layout as((Tn & No & _) & Tk & Kn & _);destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];apply Same;lia. }
split.
+ exists ks,ns,ord,half,pos,next;split;[exact(Widen _ _ _ _ _ Layout End Sep)|split;[exact Ready2|]];repeat split;try assumption;lia.
+ pose proof Ready2 as(((_ & _ & _ & _ & _ & _ & _ & _ & N2 & _) & H2) & _).
exists ns,next;split;[exact N2|split;[apply H2;right;left;reflexivity|]].
pose proof(owned_table_records s tab ns next _ _ Nodes (H 64 next (or_intror(or_introl eq_refl))) Rows) as Records.
intros i v I Tag Val;apply Move.
assert(C:forall k,k<32 ->memory t(node_field_word ns i(n2w k))=memory s(node_field_word ns i(n2w k))).
{ intros k B;assert(O:w2n(n2w k:word 64)=k) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]).
apply Same;rewrite(bounded_node_field ns i (n2w k) (2*half) ltac:(pose proof(w2n_lt ord);lia) ltac:(lia) ltac:(lia)),O;lia. }
apply(Records i v I);unfold node_link in Tag,Val |- *;[rewrite <-(C 24 ltac:(lia));exact Tag|rewrite <-(C 8 ltac:(lia));exact Val].
Qed.

Theorem extend_builder_index {F}(s t:state 64 F) heap stop tab size stride lanes segments owns:
builder_index s heap tab size stride segments owns ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->stride=8*lanes ->table_key_width size ->
(forall b len,segments b len ->w2n b+len<=w2n heap) ->
(forall a,w2n a+8<=w2n heap ->memory t a=memory s a) ->
builder_index t stop tab size stride (with_builder_region segments heap stop) owns.
Proof.
intros In Grow Dom Byte Step Width Bounds Same.
apply(extend_builder_index_above s t heap stop tab size stride lanes segments owns 0 In Grow Dom Byte Step Width (N.le_0_l _)).
- intros b len Seg;exact(conj(N.le_0_l _)(Bounds b len Seg)).
- intros a _;apply Same.
Qed.
End Qz1429.

Module Qz142a.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import Qz5 Qz3 Qz7e Qz2b8 Qz2b7 Qz39b Qz2f4 Qz4c1 Qz5ed Qz19d Qz5f7 Qz9dc Qz659 Qz6b8.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz13db Qz1 Qzdb Qz53e Qzd81 Qzd7e Qz154 Qz50.
Definition removal_calls:=listed_builder_call (map strlit["htab_get";"bal_list_remove_idx";"htab_del"]).
Definition removal_helper p:=p=function_body guestFn_bal_remove_change \/p=function_body guestFn_remove_storage_write.
Lemma removal_helpers_checked p:removal_helper p ->cell_body(fun _ _=>false)removal_calls p=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Definition removal_list_layout {F}(s:state 64 F)(frame:heap_assertion):=exists l data n width,
has_word s(strlit "l")l /\has_word s(strlit "esz")(n2w width) /\gas_cell s l 0=panSem.Word data /\gas_cell s l 8=panSem.Word(n2w n) /\
0<width /\width+32<dimword 64 /\w2n data+n*width<=dimword 64 /\
forall a,cells frame a ->a<>(l+n2w 8)%w /\(w2n a+8<=w2n data \/w2n data+n*width<=w2n a).
Definition removal_table_layout {F}(en:state 64 F)(frame:heap_assertion):=exists tab nodes order root bytes current cap live tag,
has_word en(strlit "t")tab /\indexed_rollback_table en tab nodes order root bytes current cap live tag /\0<w2n current /\
disjoint_cells(cells frame)(journal_cell tab nodes order cap).
Theorem builder_removal_frames {F} root(s t:state 64 F) frame ret:
removal_helper root ->code s=guest_table ->
(forall u,reached root s(function_body guestFn_bal_list_remove_idx)u ->removal_list_layout u frame) ->
(forall u v,reached root s(function_body guestFn_htab_del)u ->
evaluate(function_body guestFn_htab_del,u)=(Some(panSem.Return(ValWord(n2w 1))),v) ->removal_table_layout u frame) ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros Helper C Rows Deletes Run a Owned.
refine(checked_normal_effect_body root s a C (fun _=>false)(fun _ _=>false) removal_calls _
ltac:(intros;discriminate) ltac:(intros;discriminate) _ (removal_helpers_checked root Helper) _ _ _ (reached_root _ _) Run I).
intros f vs body ls rt Allowed Lookup u v rv At E.
apply existsb_exists in Allowed as(g & Member & Eq);apply bool_decide_spec in Eq;subst f.
change(List.In g [strlit "htab_get";strlit "bal_list_remove_idx";strlit "htab_del"])in Member.
pose proof(path_code _ _ C _ _ At)as Cu.
destruct Member as[<-|[<-|[<-|[]]]].
- lookup_merge_table_body Lookup (function_body guestFn_htab_get).
exact(read_table_keeps_cell (function_body guestFn_htab_get) u v _ a Cu ltac:(vm_compute;reflexivity) (f_equal snd table_reader_effects) E).
- lookup_merge_table_body Lookup (function_body guestFn_bal_list_remove_idx).
destruct(Rows u At)as(l & data & n & width & L & W & D & Nn & Pos & Small & Fit & Apart).
destruct(Apart a Owned)as(H & A);exact(builder_remove_list_frame u v l data n width rv Cu L W D Nn Pos Small Fit E a H A).
- lookup_merge_table_body Lookup (function_body guestFn_htab_del).
destruct(classical_dec(rv=ValWord(n2w 1)))as[->|Miss].
+ destruct(Deletes u v At E)as(tab & ns & ord & root' & bytes & current & cap & live & tag & T & Index & Pos & Sep).
change(holds(word_points_to a(memory u a))(memory v)).
apply(indexed_guest_delete_frame u v tab ns ord root' bytes current cap live tag _ Index Pos Cu T E);[|reflexivity].
intros x -> Hit;exact(Sep a Owned Hit).
+ pose proof(unsuccessful_deletion_preserves_frame u v rv Cu E Miss)as Same;rewrite(f_equal (@memory 64 F)Same:memory v=memory u);reflexivity.
Qed.
End Qz142a.

Module Qz142b.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz3e Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz684 Qz1a3 Qz162 Qz4c Qz63.
Import Qz159 Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Definition code_entry_fields:prog 64:=Seq(Store(increment(strlit "e")(n2w 8))(loc "code"))
(Seq(Store(increment(strlit "e")(n2w 16))(loc "code_len"))(panLang.Return(Const(n2w 0)))).
Lemma write_code_entry {F}(s t:state 64 F)ptr codeval len ret:
has_word s(strlit "e")ptr ->has_word s(strlit "code")codeval ->has_word s(strlit "code_len")len ->
w2n ptr+24<=w2n heap_limit ->evaluate(code_entry_fields,s)=(Some(panSem.Return ret),t) ->
forall a,outside_bytes a ptr 24 ->memory t a=memory s a.
Proof.
intros P C L Fit E a Away.
destruct(returning_sequence (Store(increment(strlit "e")(n2w 8))(loc "code")) _ _ _ _ eq_refl E)as(u & Put & Tail).
destruct(return_after_store _ _ _ _ _ _ Tail)as(v & SetLen & End).
pose proof(return_state _ _ _ _ End)as ->.
destruct(stored_word s u _ (loc "code") _ _ (increment_eval s _ _ (n2w 8) P) C Put)as(_ & _ & W).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as Loc.
assert(Pu:has_word u(strlit "e")ptr)by(unfold has_word;rewrite Loc;exact P).
assert(Lu:has_word u(strlit "code_len")len)by(unfold has_word;rewrite Loc;exact L).
destruct(stored_word u v _ (loc "code_len") _ _ (increment_eval u _ _ (n2w 16) Pu) Lu SetLen)as(_ & _ & V).
change(memory v a=memory s a);rewrite V,W;try reflexivity;
intros Eq;subst a;unfold outside_bytes in Away;rewrite frame_slot_offset in Away by(pose proof(w2n_lt heap_limit);lia);lia.
Qed.
Definition upsert_cell_result {F}(s t:state 64 F) width (frame:heap_assertion) rv:=
exists ptr,rv=ValWord ptr /\w2n ptr+width<=w2n heap_limit /\forall a,cells frame a ->outside_bytes a ptr width /\memory t a=memory s a.
Definition indexed_record_change width listarg tail:=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"]
(DecCall(strlit "e")One(strlit "lst_upsert_idx")[listarg;Const(n2w width);loc "idx"]tail).
Theorem builder_change_record {F} root(start s t:state 64 F) frame width listarg tail ret:
code start=guest_table ->reached root start(indexed_record_change width listarg tail)s ->
(forall u v rv,reached root start(function_body guestFn_bal_ensure_account)u ->evaluate(function_body guestFn_bal_ensure_account,u)=(Some(panSem.Return rv),v) ->
forall a,cells frame a ->memory v a=memory u a) ->
(forall u v rv l idx,reached root start(function_body guestFn_lst_upsert_idx)u ->has_word u(strlit "l")l ->has_word u(strlit "idx")idx ->has_word u(strlit "esz")(n2w width) ->
evaluate(function_body guestFn_lst_upsert_idx,u)=(Some(panSem.Return rv),v) ->upsert_cell_result u v width frame rv) ->
(forall (writer fin:state 64 F) ptr,has_word writer(strlit "e")ptr ->
(forall k,k<>strlit "e" ->k<>strlit "ad" ->FLOOKUP(locals writer)k=FLOOKUP(locals s)k) ->
w2n ptr+width<=w2n heap_limit ->evaluate(tail,writer)=(Some(panSem.Return ret),fin) ->
forall a,outside_bytes a ptr width ->memory fin a=memory writer a) ->
evaluate(indexed_record_change width listarg tail,s)=(Some(panSem.Return ret),t) ->
forall a,cells frame a ->memory t a=memory s a.
Proof.
intros C At Ensure Upsert WriteRow Run a Own.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & ad & mid & last & A & Look & Enter & Get & Post & Tail & Exit & _).
assert(Fn:FLOOKUP guest_table(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(function_body guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ C _ _ At) Fn Look)as ->.
pose proof(Ensure _ _ ad Enter Get a Own)as Before.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Post Tail)as(vs2 & body2 & ls2 & rt2 & slot & z & fin & Args & Look2 & Enter2 & Push & Post2 & Write & End & _).
assert(Decl:FLOOKUP guest_table(strlit "lst_upsert_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(function_body guestFn_lst_upsert_idx,One)))by(vm_compute;reflexivity).
lazymatch type of Args with extra.OPT_MMAP(eval ?st)[?e;?w;?k]=_=>set(caller:=st)in *;change(extra.OPT_MMAP(eval caller)[listarg;Const(n2w width);loc "idx"]=Some vs2)in Args end.
cbn [extra.OPT_MMAP]in Args;destruct(eval caller listarg)as[listval|]in Args;[|discriminate Args];destruct(eval caller(loc "idx"))as[idx|]in Args;[|discriminate Args];injection Args as <-.
unfold lookup_code in Look2;rewrite(path_code _ _ C _ _ Post),Decl in Look2;destruct(_ && _)%bool eqn:Shape in Look2;[injection Look2 as <- <- <-|discriminate Look2].
apply Bool.andb_true_iff in Shape as(_ & Sh);apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Tl R1];subst;inversion R1 as[|? ? ? ? Tw R2];subst;inversion R2 as[|? ? ? ? Ti R3];subst.
destruct listval as[[l]| |];try discriminate Tl;destruct idx as[[iw]| |];try discriminate Ti.
destruct(Upsert _ _ _ l iw Enter2 eq_refl eq_refl eq_refl Push)as(ptr & -> & Fit & Keeps).
lazymatch type of Write with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(Same:forall k,k<>strlit "e" ->k<>strlit "ad" ->FLOOKUP(locals writer)k=FLOOKUP(locals s)k).
{ intros k Ekey Akey;unfold writer,caller;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
destruct(Keeps a Own)as(Away & Prior).
pose proof(WriteRow writer fin ptr (bind_same _ _ _) Same Fit Write a Away)as Last.
exact(eq_trans(f_equal(fun x=>memory x a)Exit)(eq_trans(f_equal(fun x=>memory x a)End)(eq_trans Last(eq_trans Prior Before)))).
Qed.
Theorem builder_change_code {F} root(start s t:state 64 F) frame codeval len ret:
code start=guest_table ->reached root start(function_body guestFn_add_code_change)s ->
has_word s(strlit "code")codeval ->has_word s(strlit "code_len")len ->
(forall u v rv,reached root start(function_body guestFn_bal_ensure_account)u ->evaluate(function_body guestFn_bal_ensure_account,u)=(Some(panSem.Return rv),v) ->
forall a,cells frame a ->memory v a=memory u a) ->
(forall u v rv l idx,reached root start(function_body guestFn_lst_upsert_idx)u ->has_word u(strlit "l")l ->has_word u(strlit "idx")idx ->has_word u(strlit "esz")(n2w 24) ->
evaluate(function_body guestFn_lst_upsert_idx,u)=(Some(panSem.Return rv),v) ->upsert_cell_result u v 24 frame rv) ->
evaluate(function_body guestFn_add_code_change,s)=(Some(panSem.Return ret),t) ->
forall a,cells frame a ->memory t a=memory s a.
Proof.
intros C At Value Len Ensure Upsert Run.
refine(builder_change_record root start s t frame 24 _ code_entry_fields ret C At Ensure Upsert _ Run).
intros writer fin ptr Slot Bind Fit Write;apply(write_code_entry writer fin ptr codeval len ret Slot);try assumption;
unfold has_word;rewrite Bind by discriminate;assumption.
Qed.
End Qz142b.

Module Qz142c.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz3e Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz684 Qz1a3 Qz162 Qz4c Qz63.
Import Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import list.
Import Qz142b Qz4eb Qzddd.
Definition balance_entry_fields:prog 64:=Seq(Store(increment(strlit "e")(n2w 8))(loc "post_balance"))(panLang.Return(Const(n2w 0))).
Lemma store_u256_entry {F}(s t:state 64 F)ptr key payload ret:
has_word s(strlit "e")ptr ->FLOOKUP(locals s)key=Some payload ->shape_of payload=Comb[One;One;One;One] ->
w2n ptr+40<=w2n heap_limit ->evaluate(Seq(Store(increment(strlit "e")(n2w 8))(Var Local key))(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t) ->
forall a,outside_bytes a ptr 40 ->memory t a=memory s a.
Proof.
intros P Value Shape Fit Run a Away.
destruct(return_after_store _ _ _ _ _ _ Run)as(u & Put & Exit);pose proof(return_state _ _ _ _ Exit)as ->.
assert(Width:forall v,eval s(Var Local key)=Some v ->8*N.of_nat(List.length(flatten v))<=32).
{ intros v E;change(FLOOKUP(locals s)key=Some v)in E;rewrite Value in E;injection E as <-.
pose proof(length_flatten_eq_size_of_shape payload ltac:(rewrite Shape;reflexivity))as Size.
assert(Len:forall(xs:list(word_lab 64)),N.of_nat(List.length xs)=list.LENGTH xs)by(induction xs;[reflexivity|cbn[List.length list.LENGTH];rewrite Nat2N.inj_succ,IHxs;reflexivity]).
rewrite Len,Size,Shape;reflexivity. }
assert(Off:w2n(ptr+n2w 8)%w=w2n ptr+8)by(apply frame_slot_offset;pose proof(w2n_lt heap_limit);lia).
destruct(bounded_store_effect _ (Var Local key) s u None _ 32 (increment_eval s _ _ (n2w 8) P) ltac:(rewrite Off;pose proof(w2n_lt heap_limit);lia) Width Put)as(_ & Writes).
apply Writes;unfold outside_interval,outside_bytes in *;rewrite Off;lia.
Qed.
Theorem builder_change_balance {F} root(start s t:state 64 F) frame payload ret:
code start=guest_table ->reached root start(function_body guestFn_add_balance_change)s ->
FLOOKUP(locals s)(strlit "post_balance")=Some payload ->shape_of payload=Comb[One;One;One;One] ->
(forall u v rv,reached root start(function_body guestFn_bal_ensure_account)u ->evaluate(function_body guestFn_bal_ensure_account,u)=(Some(panSem.Return rv),v) ->
forall a,cells frame a ->memory v a=memory u a) ->
(forall u v rv l idx,reached root start(function_body guestFn_lst_upsert_idx)u ->has_word u(strlit "l")l ->has_word u(strlit "idx")idx ->has_word u(strlit "esz")(n2w 40) ->
evaluate(function_body guestFn_lst_upsert_idx,u)=(Some(panSem.Return rv),v) ->upsert_cell_result u v 40 frame rv) ->
evaluate(function_body guestFn_add_balance_change,s)=(Some(panSem.Return ret),t) ->
forall a,cells frame a ->memory t a=memory s a.
Proof.
intros C At Value Shape Ensure Upsert Run.
refine(builder_change_record root start s t frame 40 _ balance_entry_fields ret C At Ensure Upsert _ Run).
intros writer fin ptr Slot Bind Fit Write;apply(store_u256_entry writer fin ptr (strlit "post_balance") payload ret Slot);try assumption.
rewrite Bind by discriminate;exact Value.
Qed.
End Qz142c.

Module Qz142d.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz13de.
Definition nonce_index:=Panop Mul[loc "i";Const(n2w 16)].
Definition nonce_field:=Op Add[loc "p";nonce_index;Const(n2w 8)].
Definition nonce_raise:=Cmp Lower(panLang.Load One nonce_field)(loc "new_nonce").
Definition nonce_put:=If nonce_raise(Store nonce_field(loc "new_nonce")) Skip.
Definition nonce_match:=Seq nonce_put(panLang.Return(Const(n2w 0))).
Definition nonce_matches:=Cmp Equal(panLang.Load One(Op Add[loc "p";nonce_index]))(loc "idx").
Definition nonce_step:=Seq(If nonce_matches nonce_match Skip)(Assign Local(strlit "i")(increment(strlit "i")(n2w 1))).
Lemma nonce_match_exit {F}(s t:state 64 F)r:evaluate(nonce_match,s)=(r,t) ->
match r with None|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
unfold nonce_match;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(nonce_put,s))as[[z|]u]eqn:A.
- intros [= <- <-];pose proof(falls_through_sound nonce_put eq_refl _ _ _ A)as E;destruct z;simpl in *;auto.
- rewrite evaluate_eqn;cbn [evaluate_body];intros[= <- <-];exact I.
Qed.
Lemma nonce_match_frame {F}(s t:state 64 F)data i n val ret:
has_word s(strlit "p")data ->has_word s(strlit "i")(n2w i) ->has_word s(strlit "new_nonce")val ->
i<n ->w2n data+n*16<=dimword 64 ->evaluate(nonce_match,s)=(Some(panSem.Return ret),t) ->
forall a,outside_bytes a data(n*16) ->memory t a=memory s a.
Proof.
intros P Id V Lt Fit Run a Away.
destruct(returning_sequence nonce_put _ s t ret eq_refl Run)as(u & Put & Exit).
pose proof(return_state _ _ _ _ Exit)as ->.
unfold nonce_put in Put;rewrite evaluate_eqn in Put;cbn [evaluate_body]in Put.
destruct(eval s nonce_raise)as[[[test]| | ]|]in Put;try discriminate Put.
destruct(negb _)in Put;[|rewrite(evaluate_eqn Skip)in Put;now injection Put as <-].
assert(Addr:eval s nonce_field=Some(ValWord(data+n2w(i*16+8))%w)).
{ unfold nonce_field,nonce_index;cbn [eval extra.OPT_MMAP loc];rewrite P,Id.
change(Some(ValWord(data+((n2w i*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord(data+n2w(i*16+8))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
destruct(stored_word s u _ (loc "new_nonce") _ _ Addr V Put)as(_ & _ & Cells).
apply Cells;intro Eq;subst a;unfold outside_bytes in Away;rewrite frame_slot_offset in Away by nia;lia.
Qed.
Lemma nonce_step_cases {F}(s t:state 64 F)i r:has_word s(strlit "i")(n2w i) ->evaluate(nonce_step,s)=(r,t) ->
match r with None=>t=set_var(strlit "i")(ValWord(n2w(i+1)))s
|Some(panSem.Return rv)=>evaluate(nonce_match,s)=(Some(panSem.Return rv),t)
|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
intros Id E;unfold nonce_step in E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn [evaluate_body]in E.
destruct(eval s nonce_matches)as[[[w]| | ]|]in E;try solve[injection E as <- <-;exact I].
destruct(negb _)in E.
- destruct(evaluate(nonce_match,s))as[[res|]u]eqn:R in E;[|contradiction(nonce_match_exit _ _ _ R)].
injection E as <- <-;pose proof(nonce_match_exit _ _ _ R)as X;destruct res;cbn in *;auto.
- rewrite(evaluate_eqn Skip)in E;cbn in E.
rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite(increment_eval _ _ _ _ Id)in E.
destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;[rewrite word_add_n2w;reflexivity|exact I].
Qed.

Theorem nonce_loop_frame {F}(data:word 64)n val a:
w2n data+n*16<=dimword 64 ->outside_bytes a data(n*16) ->
forall i(s t:state 64 F)r,i<=n ->has_word s(strlit "p")data ->has_word s(strlit "i")(n2w i) ->
has_word s(strlit "n")(n2w n) ->has_word s(strlit "new_nonce")val ->
evaluate(While remove_guard nonce_step,s)=(r,t) ->(r=None \/ exists rv,r=Some(panSem.Return rv)) ->memory t a=memory s a.
Proof.
intros Fit Away i s;remember(clock s)as fuel;revert i s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros i s -> t r Le P Id Nn V E G.
rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s remove_guard)as[[[test]| | ]|]eqn:Guard in E;try solve[injection E as <- <-;destruct G as[H|[rv H]];discriminate H].
destruct(negb _)eqn:On in E;[|injection E as <- <-;reflexivity].
assert(Lt:i<n).
{ destruct(N.eq_dec i n)as[->|Ne];[|lia];cbn [remove_guard loc eval]in Guard;rewrite Id,Nn in Guard.
cbn [ValWord word_cmp]in Guard;rewrite word_lt_Zs,Z.ltb_irrefl in Guard;injection Guard as <-;discriminate On. }
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;destruct G as[H|[rv H]];discriminate H|apply N.eqb_neq in Tick].
destruct(evaluate(nonce_step,dec_clock s))as[[res|]u]eqn:Row in E;
pose proof(nonce_step_cases (dec_clock s)u i _ Id Row)as Case.
- destruct res;try contradiction;try solve[injection E as <- <-;destruct G as[H|[rv H]];discriminate H].
injection E as <- <-;eapply(nonce_match_frame (dec_clock s)u data i n val);eassumption.
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s)) in Case.
specialize(IH (clock u) ltac:(lia) (i+1) u eq_refl t r ltac:(lia));rewrite Case in IH,E;apply IH;try exact E;try exact G;
unfold has_word in *;cbn [set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.
Import Qz50.
Lemma nonce_miss_frame {F} i(s t:state 64 F):
has_word s(strlit "i")(n2w i) ->evaluate(While remove_guard nonce_step,s)=(None,t) ->state_frame t=state_frame s.
Proof.
remember(clock s)as fuel;revert i s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros i s -> Id E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s remove_guard)as[[[test]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[|now injection E as <-].
destruct(clock s=?0)eqn:Tick in E;[discriminate E|apply N.eqb_neq in Tick].
destruct(evaluate(nonce_step,dec_clock s))as[[res|]u]eqn:Row in E;
pose proof(nonce_step_cases (dec_clock s)u i _ Id Row)as Case.
- destruct res;try contradiction;discriminate E.
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s))in Case.
specialize(IH (clock u) ltac:(lia) (i+1) u eq_refl);rewrite Case in IH,E;apply IH;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact E].
Qed.
End Qz142d.

Module Qz142e.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz3e Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz684 Qz1a3 Qz162 Qz4c Qz63.
Import Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import list.
Import Qz142b Qz4eb Qzddd.
Import Qz142c.
Import Qz159.
Definition nonce_append:=DecCall(strlit "e")One(strlit "lst_push")[loc "l";Const(n2w 16)]
(Seq(Store(loc "e")(loc "idx"))(Seq(Store(increment(strlit "e")(n2w 8))(loc "new_nonce"))(panLang.Return(Const(n2w 0))))).
Lemma nonce_append_frame {F}(s t:state 64 F)l data hp count cap frame idx val ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->
builder_list_layout s l data hp count cap 16 frame ->has_word s(strlit "idx")idx ->has_word s(strlit "new_nonce")val ->
evaluate(nonce_append,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros M H High L Layout Id Value Run a O.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root nonce_append s) Run)as(vs & b & ls & rt & slot & z & last & Args & Look & Enter & Get & Post & Tail & End & _).
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
cbn [extra.OPT_MMAP loc eval]in Args;rewrite L in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(pushed_builder_slot entry z l data hp count cap 16 frame slot M H High eq_refl eq_refl Layout Get)as(ptr & -> & Fit & Keeps).
destruct(returning_sequence (Store(loc "e")(loc "idx")) _ _ _ _ eq_refl Tail)as(u & Put & Next).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(S:has_word writer(strlit "e")ptr)by(apply bind_same).
assert(Ix:has_word writer(strlit "idx")idx)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Id).
assert(Nv:has_word writer(strlit "new_nonce")val)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Value).
destruct(stored_word writer u (loc "e")(loc "idx") ptr idx S Ix Put)as(_ & _ & Cells).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as LU.
assert(Su:has_word u(strlit "e")ptr)by(unfold has_word;rewrite LU;exact S).
assert(Vu:has_word u(strlit "new_nonce")val)by(unfold has_word;rewrite LU;exact Nv).
destruct(return_after_store _ _ _ _ _ _ Next)as(v & PutN & Exit);pose proof(return_state _ _ _ _ Exit)as ->.
destruct(stored_word u v _ (loc "new_nonce") _ _ (increment_eval u _ _ (n2w 8) Su) Vu PutN)as(_ & _ & CellsN).
destruct(Keeps a O)as(Away & Before).
rewrite(f_equal(fun x=>memory x a)End:memory t a=memory v a),CellsN,Cells;[exact Before| |];
intro Eq;subst a;unfold outside_bytes in Away;try rewrite frame_slot_offset in Away by(pose proof(w2n_lt heap_limit);lia);lia.
Qed.
End Qz142e.

Module Qz142f.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz3e Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz684 Qz1a3 Qz162 Qz4c Qz63.
Import Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import list.
Import Qz142b Qz4eb Qzddd.
Import Qz142c.
Import Qz159.
Import Qz142d Qz142e Qz2ff Qz47b Qz7f Qzdb Qz29e Qz29f Qz384 Qz3e Qz50.
Definition nonce_count_entry:=Dec(strlit "n")One(header_load(strlit "l")8)
(Dec(strlit "p")One(header_load(strlit "l")0)
(Dec(strlit "i")One(Const(n2w 0))(Seq(While remove_guard nonce_step)nonce_append))).
Definition nonce_scan_layout {F}(s:state 64 F)l hp frame:=exists data n cap,builder_list_layout s l data hp n cap 16 frame.
Ltac nonce_bind := unfold has_word in *;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;assumption.
Theorem builder_change_nonce {F} root(start s t:state 64 F)frame idx val ret:
mapped start ->reached root start(function_body guestFn_add_nonce_change)s ->
has_word s(strlit "idx")idx ->has_word s(strlit "new_nonce")val ->
(forall u v rv,reached root start(function_body guestFn_bal_ensure_account)u ->evaluate(function_body guestFn_bal_ensure_account,u)=(Some(panSem.Return rv),v) ->forall a,cells frame a ->memory v a=memory u a) ->
(forall u l,reached root start nonce_count_entry u ->has_word u(strlit "l")l ->exists hp,heap_ptr_at u hp /\w2n hp<=w2n heap_limit /\nonce_scan_layout u l hp frame) ->
evaluate(function_body guestFn_add_nonce_change,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros M At Id Value Ensure Layout Run a O;pose proof(proj1 M)as C.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & ad & mid & last & Args & Look & Enter & Get & Post & Tail & End & _).
assert(Fn:FLOOKUP guest_table(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(function_body guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ C _ _ At) Fn Look)as ->.
pose proof(Ensure _ _ _ Enter Get a O)as Account.
destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ Post Tail)as(x & u & Read & Here & After & Mem).
destruct(scalar_load_word _ _ _ Read)as(l & ->).

destruct(Layout _ l Here (bind_same _ _ _))as(hp & H & High & data & n & cap & Lay).
pose proof Lay as ((D & Nn & K) & Size & Pos & Width & Span & Apart).
assert(Fit:w2n data+n*16<=dimword 64)by(pose proof(w2n_lt heap_limit);lia).
destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ Here After)as(count & u2 & ReadN & Here2 & Tail2 & Mem2).
pose proof(returning_list_field _ l 8 (n2w n) count (bind_same _ _ _) Nn ReadN)as ->.
destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ Here2 Tail2)as(base & u3 & ReadP & Here3 & Tail3 & Mem3).
lazymatch type of ReadP with eval ?st _=_=>set(count_st:=st)in * end.
pose proof(returning_list_field count_st l 0 data base ltac:(unfold count_st,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity) D ReadP)as ->.
destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ Here3 Tail3)as(i & fin & ReadI & Here4 & Final & Mem4);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(scan:=st)in * end.
change(evaluate(Seq(While remove_guard nonce_step)nonce_append,scan)=(Some(panSem.Return ret),fin))in Final.
assert(Ps:has_word scan(strlit "p")data)by(unfold scan,count_st;nonce_bind).
assert(Is:has_word scan(strlit "i")(n2w 0))by(apply bind_same).
assert(Ns:has_word scan(strlit "n")(n2w n))by(unfold scan,count_st;nonce_bind).
assert(Vs:has_word scan(strlit "new_nonce")val)by(unfold scan,count_st;nonce_bind).
assert(Xs:has_word scan(strlit "idx")idx)by(unfold scan,count_st;nonce_bind).
rewrite(f_equal(fun x=>memory x a)End:memory t a=memory last a),Mem,Mem2,Mem3,Mem4.
transitivity(memory scan a);[|exact Account].
rewrite evaluate_eqn in Final;cbn [evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard nonce_step,scan))as[[res|]q]eqn:R in Final.
- injection Final as -> ->;exact(nonce_loop_frame data n val a Fit ltac:(destruct(Apart a O)as(_ & Away & _);unfold outside_bytes in *;lia) 0 scan fin _ ltac:(lia) Ps Is Ns Vs R (or_intror(ex_intro _ ret eq_refl))).
- pose proof(nonce_miss_frame 0 scan q Is R)as Same.
assert(Lq:has_word q(strlit "l")l).
{ unfold has_word;rewrite(framed_sound (strlit "l") (While remove_guard nonce_step) eq_refl _ _ _ R Logic.I);unfold scan,count_st;nonce_bind. }
assert(Mq:mapped q)by exact(path_mapped _ _ _ _ M (reached_child _ _ _ _ _ _ Here4 (seq_right_run _ _ _ _ R))).
assert(Hq:heap_ptr_at q hp)by(change(heap_ptr_at(state_frame q)hp);rewrite Same;exact H).
assert(Layq:builder_list_layout q l data hp n cap 16 frame)by(change(builder_list_layout(state_frame q)l data hp n cap 16 frame);rewrite Same;exact Lay).
rewrite <-(f_equal(fun st=>memory st a)Same:memory q a=memory scan a).
refine(nonce_append_frame q fin l data hp n cap frame idx val ret Mq Hq High Lq Layq _ _ Final a O).
all:unfold has_word;lazymatch goal with |- FLOOKUP _ ?key=_=>rewrite(framed_sound key (While remove_guard nonce_step) eq_refl _ _ _ R Logic.I);assumption end.
Qed.
End Qz142f.

Module Qz1430.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Definition covers_list_region (regions:word 64->N->Prop)(b:word 64)(len:N):=
exists base size,regions base size /\w2n base<=w2n b /\w2n b+len<=w2n base+size.
Definition resident_account_list {F}(s:state 64 F)regions ad off width:=
exists l data n cap,gas_cell s ad off=Word l /\vector_words s l data n cap /\n<=cap /\0<cap /\0<width /\
w2n ad+40<=w2n l /\w2n l+24<=w2n data /\w2n data+cap*width<=w2n heap_limit /\covers_list_region regions l 24 /\covers_list_region regions data(cap*width).
Definition resident_account_lists {F}(s:state 64 F)regions ad:=
resident_account_list s regions ad 16 40 /\resident_account_list s regions ad 24 16 /\resident_account_list s regions ad 32 24.
Lemma resident_list_at_use {F}(s:state 64 F)regions ad off width l hp frame:
resident_account_list s regions ad off width ->gas_cell s ad off=Word l ->owned_below frame hp ->
(forall x,cells frame x ->forall base size,regions base size ->Qz13de.outside_bytes x base size) ->
exists data n cap,w2n l+24<=w2n data /\builder_list_layout s l data hp n cap width frame.
Proof.
intros(l' & data & n & cap & Slot & Words & Used & Cap & Width & Order & Before & Span & (h & k & Head & Hl & Hh) & (b & len & Buf & Bl & Bh)) Local Bound Away.
rewrite Local in Slot;injection Slot as <-.
exists data,n,cap;split;[exact Before|split;[exact Words|split;[exact Used|split;[exact Cap|split;[exact Width|split;[exact Span|]]]]]].
intros x Own;split;[exact(Bound x Own)|split].
- destruct(Away x Own b len Buf);unfold Qz13de.outside_bytes;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset in Eq by(pose proof(w2n_lt data);lia);
destruct(Away x Own h k Head);lia.
Qed.
Lemma newly_resident_field {F}(s:state 64 F)out regions ad off l data cap width:
w2n ad+40<=w2n l ->installed_builder_list s out ad off l data cap width ->covers_list_region regions l 24 ->
covers_list_region regions data(cap*width) ->resident_account_list s regions ad off width.
Proof.
intros Order ((_ & Field & Header) & Words & Used & Cap & Width & Before & SepH & SepD) H D.
exists l,data,0,cap;exact(conj Field(conj Words(conj Used(conj Cap(conj Width(conj Order(conj Before(conj(proj2 SepD)(conj H D))))))))).
Qed.
Theorem account_region_owns_resident_lists {F}(s:state 64 F)out ad t1 t2 l1 l2 l3 d1 d2 d3 stop segments residents:
fresh_builder_account s out ad t1 t2 l1 l2 l3 d1 d2 d3 stop ->
w2n ad+40<=w2n l1 ->w2n l1+24<=w2n d1 ->w2n d1+160<=w2n l2 ->w2n l2+24<=w2n d2 ->
w2n d2+64<=w2n l3 ->w2n l3+24<=w2n d3 ->w2n d3+48<=w2n stop ->
framed_builder_value s (with_builder_region segments ad stop)(fun u=>resident_account_lists u(with_builder_region residents ad stop))ad.
Proof.
intros(_ & _ & Bal & Nonce & Code) Before L1 D1 L2 D2 L3 D3 u Same.
assert(Frame:forall a,w2n ad<=w2n a ->w2n a+8<=w2n stop ->memory u a=memory s a).
{ intros a Low High;apply(Same ad (w2n stop-w2n ad) a (or_intror(conj eq_refl eq_refl)));unfold contained_word;lia. }
assert(Cover:forall b len,w2n ad<=w2n b ->w2n b+len<=w2n stop ->covers_list_region(with_builder_region residents ad stop)b len).
{ intros;exists ad,(w2n stop-w2n ad);split;[right;auto|lia]. }
split;[|split].
- apply(newly_resident_field u out _ ad 16 l1 d1 4 40);[lia|exact(published_list_region s u out ad 16 l1 d1 4 40 stop Bal ltac:(lia) Before ltac:(lia) Frame)|apply Cover;lia|apply Cover;lia].
- apply(newly_resident_field u out _ ad 24 l2 d2 4 16);[lia|exact(published_list_region s u out ad 24 l2 d2 4 16 stop Nonce ltac:(lia) ltac:(lia) ltac:(lia) Frame)|apply Cover;lia|apply Cover;lia].
- apply(newly_resident_field u out _ ad 32 l3 d3 2 24);[lia|exact(published_list_region s u out ad 32 l3 d3 2 24 stop Code ltac:(lia) ltac:(lia) ltac:(lia) Frame)|apply Cover;lia|apply Cover;lia].
Qed.

Lemma resident_lists_extend {F}(s:state 64 F)regions ad lo hi:
resident_account_lists s regions ad ->resident_account_lists s(with_builder_region regions lo hi)ad.
Proof.
intros(B & N & C);assert(Extend:forall off width,resident_account_list s regions ad off width ->
resident_account_list s(with_builder_region regions lo hi)ad off width).
{ intros off width(l & d & n & cap & Slot & W & Used & Cap & Width & Order & Before & Span & (b & k & Head & L & R) & (b' & k' & Buf & L' & R')).
exists l,d,n,cap;split;[exact Slot|split;[exact W|split;[exact Used|split;[exact Cap|split;[exact Width|split;[exact Order|split;[exact Before|split;[exact Span|split]]]]]]]].
- exists b,k;split;[left;exact Head|auto].
- exists b',k';split;[left;exact Buf|auto]. }
split;[apply Extend;exact B|split;apply Extend;assumption].
Qed.
Lemma resident_builder_index_extend {F}(s:state 64 F)hp tab segments regions lo hi:
builder_index s hp tab 20 24 segments(fun u=>resident_account_lists u regions) ->
builder_index s hp tab 20 24 segments(fun u=>resident_account_lists u(with_builder_region regions lo hi)).
Proof.
intros[Empty|(Layout & Values)];[left;exact Empty|right;split;[exact Layout|]].
refine(terminal_table_mono s tab _ _ _ _ Values).
intros ptr Known u Same;apply resident_lists_extend;exact(Known u Same).
Qed.
End Qz1430.

Module Qz1431.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430.
Inductive account_list_kind := BalanceList | NonceList | CodeList.
Definition account_list_offset kind:N:=match kind with BalanceList=>16|NonceList=>24|CodeList=>32 end.
Definition account_list_width kind:N:=match kind with BalanceList=>40|NonceList=>16|CodeList=>24 end.
Definition account_list_segments (l data:word 64) bytes (b:word 64) len:=
(b=l /\len=24) \/(b=data /\len=bytes).
Definition initial_list_segments (l1 l2 l3 d1 d2 d3:word 64) kind:=match kind with
|BalanceList=>account_list_segments l1 d1 160|NonceList=>account_list_segments l2 d2 64|CodeList=>account_list_segments l3 d3 48 end.
Theorem installed_private_list {F}(s:state 64 F)out ad off l data cap width:
w2n ad+40<=w2n l ->installed_builder_list s out ad off l data cap width ->
resident_account_list s(account_list_segments l data(cap*width))ad off width.
Proof.
intros O L;apply(newly_resident_field s out _ ad off l data cap width O L).
- exists l,24;split;[left;auto|lia].
- exists data,(cap*width);split;[right;auto|lia].
Qed.
Theorem fresh_private_account_lists {F}(s:state 64 F)out ad t1 t2 l1 l2 l3 d1 d2 d3 stop:
fresh_builder_account s out ad t1 t2 l1 l2 l3 d1 d2 d3 stop ->
w2n ad+40<=w2n l1 ->w2n l1+24<=w2n d1 ->w2n d1+160<=w2n l2 ->w2n l2+24<=w2n d2 ->
w2n d2+64<=w2n l3 ->w2n l3+24<=w2n d3 ->w2n d3+48<=w2n stop ->
let regions:=initial_list_segments l1 l2 l3 d1 d2 d3 in
(forall k,resident_account_list s(regions k)ad(account_list_offset k)(account_list_width k)) /\
(forall k b len,regions k b len ->w2n ad+40<=w2n b /\w2n b+len<=w2n stop) /\
forall k j,k<>j ->forall b len q size,regions k b len ->regions j q size ->segment_apart b len q size.
Proof.
intros(_ & _ & Bal & Nonce & Code) Before L1 D1 L2 D2 L3 End regions;split.
- intros [];[apply(installed_private_list s out ad 16 l1 d1 4 40)|apply(installed_private_list s out ad 24 l2 d2 4 16)|apply(installed_private_list s out ad 32 l3 d3 2 24)];try lia;assumption.
- split.
+ intros [] b len [(-> & ->)|(-> & ->)];lia.
+ intros [] [] Distinct b len q size [(-> & ->)|(-> & ->)] [(-> & ->)|(-> & ->)];try contradiction;unfold segment_apart;lia.
Qed.
End Qz1431.

Module Qz1432.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430 Qz1431.
Definition account_list_reads (ad:word 64) k (zones:word 64->N->Prop) (a:word 64):=
a=(ad+n2w(account_list_offset k))%w \/ exists b len,zones b len /\contained_word b len a.
Lemma resident_list_reads_frame {F}(s t:state 64 F)zones ad k:
resident_account_list s zones ad(account_list_offset k)(account_list_width k) ->
(forall a,account_list_reads ad k zones a ->memory t a=memory s a) ->
resident_account_list t zones ad(account_list_offset k)(account_list_width k).
Proof.
intros(l & data & n & cap & Field & Words & Used & Cap & Width & Order & Before & Span & Head & Buf) Same.
assert(Pub:holds(published_builder_list ad(account_list_offset k)l data n cap)(memory s)).
{ split;[|exact(conj Field Words)].
intros x Own (i & Off & Eq);change(x=(ad+n2w(account_list_offset k))%w)in Own;subst x;apply(f_equal w2n)in Eq.
assert(Small:account_list_offset k<=32)by(destruct k;cbn;lia).
assert(B:i<=16)by(destruct Off as[<-|[<-|[<-|[]]]];lia).
rewrite(frame_slot_offset ad (account_list_offset k)),(frame_slot_offset l i) in Eq by(pose proof(w2n_lt data);lia);lia. }
assert(Post:holds(published_builder_list ad(account_list_offset k)l data n cap)(memory t)).
{ apply(holds_local _ (memory s)(memory t));[|exact Pub].
intros x [F0|(i & Off & ->)];apply Same;[left;exact F0|right].
destruct Head as(b & len & R & Low & High);exists b,len;split;[exact R|unfold contained_word].
assert(B:i<=16)by(destruct Off as[<-|[<-|[<-|[]]]];lia).
rewrite frame_slot_offset by(pose proof(w2n_lt data);lia);lia. }
destruct Post as(_ & Fld & Hdr);exists l,data,n,cap;exact(conj Fld(conj Hdr(conj Used(conj Cap(conj Width(conj Order(conj Before(conj Span(conj Head Buf))))))))).
Qed.
End Qz1432.

Module Qz1433.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qzd62.
Import Qzd63 Qzd64 Qzcff Qz9b5 Qz9f7 Qz6b3.
Import alignment.
Import Qzd61.
Import Qzd69 Qzd6a.
Import Qzd5f Qzcda.
Import Qz67b.
Definition buffer_block_regions bs pl rows n log bo arr (buf:word 64):=
withdrawal_block_regions bs pl rows n log bo arr buf (buf+n2w 64)%w.
Lemma buffer_region_contained bs pl rows n log bo arr builder hp buf:
w2n (builder:word 64)<=w2n buf ->w2n buf+64<=w2n hp ->
forall b len,buffer_block_regions bs pl rows n log bo arr buf b len ->
(exists base size,withdrawal_block_regions bs pl rows n log bo arr builder hp base size /\
w2n base<=w2n b /\ w2n b+len<=w2n base+size /\ 24<=len) \/
withdrawal_block_regions bs pl rows n log bo arr builder hp b len.
Proof.
intros Low End b len [B|[P|[R|[J|[(-> & ->)|Cell]]]]];try solve[right;unfold withdrawal_block_regions;tauto].
left;exists builder,(w2n hp-w2n builder);split;[unfold withdrawal_block_regions;cbn[builder_base builder_end];tauto|].
cbn[builder_base builder_end];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma compact_block_group {F}(s:state 64 F)bs pl rows n log bo arr builder hp buf members:
w2n builder<=w2n buf ->w2n buf+64<=w2n hp ->
instance_group s hp(withdrawal_block_regions bs pl rows n log bo arr builder hp)members ->
instance_group s hp(buffer_block_regions bs pl rows n log bo arr buf)members.
Proof.
intros Low End (Live & Peers);split;[|exact Peers].
intros r In;destruct(Live r In)as(Ready & Frame);split;[exact Ready|].
intros b len c k Own Seg;destruct(buffer_region_contained bs pl rows n log bo arr builder hp buf Low End b len Own)
as[(base & size & Cover & L & R & _)|Same];[|exact(Frame b len c k Same Seg)].
pose proof(Frame base size c k Cover Seg)as Away;unfold segment_apart in *;lia.
Qed.
End Qz1433.

Module Qz1434.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Qz9fd Qz9f7 Qz990 Qz67e Qzc2d Qz67b Qz46.
Open Scope N_scope.

Lemma group_member_source_view {F}(s:state 64 F)hp r:
instance_ready s hp r ->source_view (table_address r)(table_bytes r)(instance_segments r)s.
Proof.
intros R.
assert(Head:instance_segments r(table_address r)88)by(left;auto).
pose proof(proj2(instance_span s hp r _ _ R Head))as Room.
destruct R as(Base & Width & Wide & Min & Al & An & Ao & End & [E|P]).
- destruct E as(Layout & Header & Empty).
destruct Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Count & _).
apply(empty_source_view s (table_address r)(table_bytes r)(instance_segments r));[pose proof(w2n_lt hp);lia|exact Count|].
exists(table_address r),88;split;[exact Head|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- destruct P as(pos & next & Live & Range & Twice).
eapply(allocated_source_view s (table_address r) _ _ _ (table_bytes r) (table_stride r) (table_lanes r) _ pos next _ Live (proj2 Range) Al eq_refl).
intros b len a Seg In;exists b,len;exact(conj Seg In).
Qed.
End Qz1434.

Module Qz1435.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz1434 Qz9fd Qzd65 Qz67e Qz665 Qz65e Qz9f7 Qz67b Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz162 Qz3 Qz5.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Section Union.
Context {F:Type}(initial start:state 64 F)(hp:word 64)(owns:word 64->N->Prop)(pre:list table_instance)
(dst:table_instance)(post:list table_instance)(src:table_instance).
Hypothesis M:mapped initial.
Hypothesis Root:reached Qz1d.entry_call initial union_body start.
Hypothesis Src:has_word start(strlit "src")(table_address src).
Hypothesis Dst:has_word start(strlit "dst")(table_address dst).
Hypothesis Peer:List.In src(pre++post).
Hypothesis Width:table_bytes src=table_bytes dst.
Hypothesis Unique:List.NoDup(map table_address(pre++dst::post)).
Hypothesis Bounds:forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp.

Definition group_union_state (s:state 64 F):=exists h a,
heap_ptr_at s h /\aligned 3 h /\w2n hp<=w2n h<=w2n heap_limit /\
instance_group s h owns(pre++replace_arrays dst a::post) /\
forall b n x,other_segments owns(pre++post)b n ->contained_word b n x ->memory s x=memory start x.
Lemma group_union_setter s t rv:reached union_body start setter s ->
evaluate(setter,s)=(Some(panSem.Return rv),t) ->group_union_state(state_frame s) ->group_union_state(state_frame t).
Proof.
intros At Run (h & a & H & A & (Low & Hi) & Group & Same).
change(instance_group s h owns(pre++replace_arrays dst a::post))in Group.
assert(Inside:List.In src(pre++replace_arrays dst a::post)).
{ apply in_app_or in Peer as[L|R];apply in_or_app;[left;exact L|right;right;exact R]. }
pose proof(proj1(proj1 Group src Inside))as Ready.
pose proof(group_member_source_view s h src Ready s eq_refl ltac:(reflexivity))as Rows.
destruct(classified_union_operands initial start s (table_address src)(table_address dst) _ (proj1 M) Root Src Dst At Rows)
as(key & value & T & K & V & Fit & Query).
assert(ND:List.NoDup(map table_address(pre++replace_arrays dst a::post)))by(rewrite map_app in Unique|-*;exact Unique).
destruct(set_group_member s t h owns pre (replace_arrays dst a)post key value rv Group ND
ltac:(intros b n O;specialize(Bounds b n O);lia)
ltac:(change(table_bytes(replace_arrays dst a))with(table_bytes dst);rewrite <-Width;
intros x Q;destruct(Query x Q)as(b & n & Seg & Cell);exists b,n;split;[right;exists src;auto|exact Cell])
ltac:(change(table_bytes(replace_arrays dst a))with(table_bytes dst);rewrite <-Width;exact Fit)
H A Hi (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root At)) T K V Run)as(stop & new & P & Al & Span & Kept & Keep).
exists stop,new;split;[exact P|split;[exact Al|split;[lia|split;[exact Kept|]]]].
intros b n x O In;change(memory t x=memory start x);rewrite(Keep b n x O In);exact(Same b n x O In).
Qed.
Theorem group_union_returns t rv:
heap_ptr_at start hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->instance_group start hp owns(pre++dst::post) ->
evaluate(union_body,start)=(Some(panSem.Return rv),t) ->group_union_state t.
Proof.
intros H A Hi G Run;apply(union_iteration_return start group_union_state (path_code _ _ (proj1 M) _ _ Root) group_union_setter t rv Run).
exists hp,(table_arrays_at dst);split;[exact H|split;[exact A|split;[lia|split;[destruct dst;exact G|intros;reflexivity]]]].
Qed.
End Union.
End Qz1435.

Module Qz1436.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzde7 Qzd60.
Definition active_record_cells (bs tx:word 64)(members:list table_instance)(x:word 64):=
contained_word bs 80 x \/contained_word tx 72 x \/exists r b len,List.In r members /\instance_segments r b len /\contained_word b len x.
Lemma active_sparse_frame {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next:
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->heap_ptr_at en hp ->
heap_ptr_at last next ->aligned 3 next ->w2n hp<=w2n next<=w2n heap_limit ->
FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->
FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs last=memaddrs en ->be last=be en ->
(forall old fresh,List.Forall2(represents_block_row en bs) (block_rows++[account_index_table]) old -> List.Forall2(represents_block_row en tx) tx_rows fresh ->
instance_group en hp (plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
forall x,active_record_cells bs tx (old++fresh)x ->memory last x=memory en x) ->
active_block_transaction_tables last bs pl rows n bo arr tx log builder.
Proof.
intros (h & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds) Hp H Align Span G T Dom Byte Old.
unfold heap_ptr_at in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
specialize(Old old fresh Block Tx Gr).
exists next,old,fresh;split;[exact H|split;[exact Align|split;[lia|split;[exact BsFit|split;[lia|]]]]].
split;[rewrite G;exact Bs|split;[rewrite T;exact Ts|]].
split.
- apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x In;apply Old;left;exact In]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x In;apply Old;right;left;exact In]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split;[exact Unique|split;[|intros b len O;specialize(Bounds b len O);lia]].
apply(group_data_frame en last hp next _ _ Gr (proj1 Span) Dom Byte).
intros r b len a R Sg Cell;apply Old;right;right;exists r,b,len;auto.
Qed.
End Qz1436.

Module Qz1437.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz653 Qz4c1 Qz195 Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz65c Qz1 Qz1a3 Qzdb Qz431.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_merge_tx_into_block).
Import asm.
Import Qz13d9 Qz687 Qz183 Qzd74 Qz7f Qz4bf.
Definition withdrawal_empty_outer {F}(s:state 64 F):=exists ts tab,FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) /\
leaf_table_slot s ts 32 tab /\gas_cell s tab 24=Word(n2w 0).


Definition field_load name off:exp 64:=panLang.Load One(panLang.Op asm.Add[Var Global(strlit name);panLang.Const(n2w off)]).
Lemma field_load_value {F}(s:state 64 F)name base off tab:
FLOOKUP(globals s)(strlit name)=Some(ValWord base) ->leaf_table_slot s base off tab ->eval s(field_load name off)=Some(ValWord tab).
Proof. intros G(D & V);cbn[field_load eval extra.OPT_MMAP];rewrite G;change(mem_load One (base+(n2w off+n2w 0))%w (memaddrs s)(memory s)(structs s)=Some(ValWord tab));rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f];destruct(classical_dec _)as[Yes|No];[unfold gas_cell in V;now rewrite V|contradiction]. Qed.
Definition outer_stage:=Dec(strlit "outer")One(field_load "ts" 32)
(Dec(strlit "bouter")One(field_load "bs" 32) after_outer).
Definition outer_lookup_site(p:prog 64):=match p with
|DecCall _ _ f [Var Local k;_] _=>bool_decide(f=strlit "htab_get" /\k=strlit "bouter")
|panLang.Call _ f [Var Local k;_]=>bool_decide(f=strlit "htab_union_into" /\k=strlit "binner")
|_=>false end.


Section Selected.
Variable site:prog 64.
Hypothesis selected:outer_lookup_site site=true.






End Selected.
End Qz1437.

Module Qz1438.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz653 Qz4c1 Qz195 Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz65c Qz1 Qz1a3 Qzdb Qz431.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_merge_tx_into_block).
Import asm.
Import Qz13d9 Qz687 Qz183 Qzd74 Qz7f Qz4bf.
Import Qz1437 Qz659 Qz5f7 Qz8c Qz464 Qz9b4.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation setter:=(function_body guestFn_htab_set).




Import Qz49 Qz2a0 Qz46 Qz50.
Lemma empty_outer_tail_frame {F}(s t:state 64 F)rv:withdrawal_empty_outer s ->evaluate(outer_stage,s)=(Some(panSem.Return rv),t) ->state_frame t=state_frame s.
Proof.
intros(ts & tab & Ts & Slot & Count) Run;unfold outer_stage in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & A & ->);rewrite(field_load_value _ "ts" ts 32 tab Ts Slot)in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ A)as(b & u1 & _ & B & ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(cap & u2 & LoadedValue & D & ->).
lazymatch type of LoadedValue with eval ?st _=_=>assert(Outer:has_word st(strlit "outer")tab)by(unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)end.
cbn[eval extra.OPT_MMAP]in LoadedValue;rewrite Outer in LoadedValue.
lazymatch type of Outer with has_word ?st _ _=>change(mem_load One (tab+(n2w 24+n2w 0))%w (memaddrs st)(memory st)(structs st)=Some cap)in LoadedValue end.
rewrite(proj1 WORD_ADD_0)in LoadedValue;cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue].
unfold gas_cell in Count;cbn[set_var set_locals memory]in LoadedValue;rewrite Count in LoadedValue;injection LoadedValue as <-.
destruct(returned_decl _ _ _ _ _ _ _ D)as(ix & last & [= <-] & Loop & ->).
rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite fix_clock_evaluate in Loop.
rewrite(evaluate_eqn(While _ _))in Loop;cbn[evaluate_body eval set_var set_locals locals]in Loop;rewrite !FLOOKUP_UPDATE in Loop.
cbn [negb] in Loop;rewrite evaluate_eqn in Loop;injection Loop as _ <-;reflexivity.
Qed.
End Qz1438.

Module Qz1439.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qzddb Qzd75 Qzd74 Qzc2d Qz3 Qz1 Qz17 Qz1d Qz162 Qz4b Qzd60 Qz9fd Qz67b Qz39b Qz6b0.
Open Scope N_scope.
Theorem withdrawal_set_frames_owned {F}(s t:state 64 F)bo arr idx w dest key val ret hp a d e (owns:word 64->N->Prop):
mapped s ->withdrawal_tables s bo arr idx w ->heap_ptr_at s hp ->
instance_group s hp owns(withdrawal_table_list w a d e) ->
(forall b n,withdrawal_owned w bo arr b n ->owns b n) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop a' d' e',heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
instance_group t stop owns(withdrawal_table_list w a' d' e') /\
(forall b n cell,owns b n ->contained_word b n cell ->memory t cell=memory s cell).
Proof.
intros M State Hp Group RowIncluded Bounds Select Low Before T K V Run.
destruct State as(old & aa & dd & ee & P & Al & Fit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bgap & Bt & Lr & Lw & Ls & _).
unfold heap_ptr_at in P;rewrite Hp in P;injection P as <-.
pose proof(withdrawal_key_segment w bo arr key Low Before)as Query.
assert(Span:w2n key+20<=dimword 64)by(pose proof(w2n_lt(w_bs w));lia).
assert(Work:forall target others,target=address_table dest a \/target=address_table dest d \/target=address_table dest e ->
(forall q,List.In q others ->table_address target<>table_address q) ->
(forall q,List.In q(target::others) ->List.In q(withdrawal_table_list w a d e)) ->
exists stop new,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
instance_group t stop owns(replace_arrays target new::others) /\(forall b n cell,owns b n ->contained_word b n cell ->memory t cell=memory s cell)).
{ intros target others Which Diff Included.
assert(Group':instance_group s hp owns(target::others))by(exact(same_table_members _ _ _ _ _ Included Group)).
assert(Addr:table_address target=dest)by(destruct Which as[->|[->| ->]];reflexivity).
assert(Bytes:table_bytes target=20)by(destruct Which as[->|[->| ->]];reflexivity).
destruct(insert_in_table_group s t hp owns target others key val ret Group' Diff Bounds
ltac:(rewrite Bytes;intros cell Read;destruct(Query cell Read)as(b & n & O & C);exists b,n;split;[left;exact(RowIncluded _ _ O)|exact C])
ltac:(rewrite Bytes;exact Span) Hp Al Fit M ltac:(rewrite Addr;exact T) K V Run)
as(stop & new & H & A & R & Gr & Frame);exists stop,new;split;[exact H|split;[exact A|split;[exact R|split;[exact Gr|]]]].
intros b n cell Owned C;apply(Frame b n cell);[left;exact Owned|exact C]. }
Ltac withdrawal_suffix_diff:=intros q [<-|[<-|[]]] Eq;apply(f_equal w2n)in Eq;cbn[address_table table_address]in Eq;lia.
Ltac suffix_members:=intros q;cbn[withdrawal_table_list List.In];tauto.
destruct Select as[->|[->| ->]].
- destruct(Work (address_table(w_bt w)a)[address_table(w_rd w)d;address_table(w_wr w)e](or_introl eq_refl)ltac:(withdrawal_suffix_diff)ltac:(suffix_members))as(stop & new & H & A & Span' & G & W).
exists stop,new,d,e;auto 8.
- destruct(Work (address_table(w_rd w)d)[address_table(w_bt w)a;address_table(w_wr w)e](or_intror(or_introl eq_refl))ltac:(withdrawal_suffix_diff)ltac:(suffix_members))as(stop & new & H & A & Span' & G & W).
exists stop,a,new,e;split;[exact H|split;[exact A|split;[exact Span'|split;[|exact W]]]];eapply same_table_members;[|exact G];suffix_members.
- destruct(Work (address_table(w_wr w)e)[address_table(w_bt w)a;address_table(w_rd w)d](or_intror(or_intror eq_refl))ltac:(withdrawal_suffix_diff)ltac:(suffix_members))as(stop & new & H & A & Span' & G & W).
exists stop,a,d,new;split;[exact H|split;[exact A|split;[exact Span'|split;[|exact W]]]];eapply same_table_members;[|exact G];suffix_members.
Qed.
End Qz1439.

Module Qz143a.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Qzd6c Qz9fd Qz9f7 Qz9fa Qz186 Qz17c Qz183 Qzdb Qz46.
Open Scope N_scope.

Lemma contents_identify_arrays {F}(s:state 64 F) h1 h2 tab key1 key2 stride1 stride2 a1 a2:
reusable_table_contents s h1 tab key1 stride1 a1 ->reusable_table_contents s h2 tab key2 stride2 a2 ->a1=a2.
Proof.
destruct a1 as[k1 n1 o1 half1],a2 as[k2 n2 o2 half2].
intros(_ & _ & _ & _ & E1 & pos1 & next1 & live1 & slots1 & L1 & H1 & _)
(_ & _ & _ & _ & E2 & pos2 & next2 & live2 & slots2 & L2 & H2 & _).
cbn[array_capacity array_keys array_nodes array_order array_half] in *.
destruct L1 as(_ & _ & _ & _ & _ & _ & _ & (_ & K1) & (_ & N1) & _ & (_ & O1)).
destruct L2 as(_ & _ & _ & _ & _ & _ & _ & (_ & K2) & (_ & N2) & _ & (_ & O2)).
pose proof(proj2(H1 80 _ (or_intror(or_intror(or_introl eq_refl)))))as C1.
pose proof(proj2(H2 80 _ (or_intror(or_intror(or_introl eq_refl)))))as C2.
rewrite C1 in C2;injection C2 as Eq.
change ((2*half1) mod dimword 64=(2*half2) mod dimword 64)in Eq.
change(w2n o1+(2*half1+1)*8<=w2n h1)in E1;change(w2n o2+(2*half2+1)*8<=w2n h2)in E2.
rewrite !N.mod_small in Eq by(first [pose proof(w2n_lt h1);lia|pose proof(w2n_lt h2);lia]).
assert(half1=half2)by lia;congruence.
Qed.
End Qz143a.

Module Qz143b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzd73 Qz9f2 Qzd5c Qzd57 Qzd54 Qzcf3 Qz6b0 Qz889 Qz9b5 Qzc2d Qz6b1 Qz9ef Qz183 Qzdb Qz9f7 Qz9fd Qz9fa Qzd6c Qz143a Qz4b Qz39b Qz436.
Open Scope N_scope.
Lemma initial_withdrawal_suffix_group {F}(s:state 64 F)buf log bs bt bo arr ts hp:
owned_block_read_layout s ts bs bt(journal_output_regions buf log bo arr) ->
w2n buf+64<=w2n log ->w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n ts ->
w2n(heap_next ts(n2w 72))=w2n ts+72 ->records_in_order s ts(heap_next ts(n2w 72))hp tx_rows ->
exists rd wr storage a d e,leaf_table_slot s ts 8 rd /\leaf_table_slot s ts 16 wr /\leaf_table_slot s ts 32 storage /\
w2n ts+72<=w2n rd /\w2n rd+88<=w2n wr /\w2n wr+88<=w2n storage /\w2n storage+88<=w2n hp /\
exists suffix, w2n wr+88<=w2n suffix /\w2n suffix<=w2n storage /\
(forall row,List.In row(List.tl(List.tl tx_rows)) ->exists tab,leaf_table_slot s ts(record_offset row)tab /\w2n suffix<=w2n tab /\w2n tab+88<=w2n hp /\gas_cell s tab 24=Word(n2w 0)) /\
instance_group s hp(fun b n=>withdrawal_regions buf log bs bo arr ts storage b n \/ (b=suffix /\n=w2n hp-w2n suffix))[address_table bt a;address_table rd d;address_table wr e].
Proof.
intros Block Key Log Out Buf Step Rows.
destruct(initial_withdrawal_group s buf log bs bt bo arr ts hp Block Key Log Out Buf Step Rows)as(rd & wr & storage & a & d & e & Read & Write & Slot & Lr & Lw & Ls & End & (Items & Pairs)).
pose proof Block as(_ & _ & Floor & OldGap & OldEnd & _).
change(w2n sponge_frontier)with 2701132496 in Floor.
destruct Rows as(rd' & endr & Rlo & (Rslot & Rsize & Rt) & Rtop & wr' & endw & Wlo & (Wslot & Wsize & Wt) & Wtop & More).
destruct Read as(Rdom & Rword);destruct Write as(Wdom & Wword).
destruct Rslot as(_ & RA);destruct Wslot as(_ & WA).
change(gas_cell s ts 8=Word rd')in RA;change(gas_cell s ts 16=Word wr')in WA.
rewrite Rword in RA;injection RA as <-;rewrite Wword in WA;injection WA as <-.
assert(Span:forall tab h rr aa aa',instance_ready s h(address_table tab aa') ->instance_ready s hp(address_table tab aa) ->instance_segments(address_table tab aa)rr=instance_segments(address_table tab aa')rr).
{ intros tab h rr aa aa' (B1 & W1 & L1 & C1)(B2 & W2 & L2 & C2).
assert(Eq:aa=aa')by(eapply contents_identify_arrays;[apply fresh_contents_reusable;exact C2|apply fresh_contents_reusable;exact C1]).
now subst. }
destruct(block_address_instance _ _ _ _ _ Block)as(ab & BR & _).
destruct(initial_address_instance _ _ _ _ Rt ltac:(unfold sourceBase;lia))as(ar & RR & _).
destruct(initial_address_instance _ _ _ _ Wt ltac:(unfold sourceBase;lia))as(aw & WR & _).
assert(Later:forall row,List.In row(List.tl(List.tl tx_rows)) ->exists tab,leaf_table_slot s ts(record_offset row)tab /\w2n endw<=w2n tab /\w2n tab+88<=w2n hp /\gas_cell s tab 24=Word(n2w 0)).
{ intros row In;destruct(ordered_row_member _ _ _ _ _ row In More)as(tab & end_ & Lo & (Place & Size & ks & ns & ord & half & Layout & _) & Hi).
destruct Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Count) & _);exists tab;split;[exact Place|split;[exact Lo|split;[lia|exact Count]]]. }
assert(Suf:w2n endw<=w2n storage).
{ set(row:=Build_record_table 32 20 24 8).
destruct(Later row ltac:(unfold row;cbn[tx_rows List.tl List.In];tauto))as(x & (_ & X) & Le & _).
change(gas_cell s ts 32=Word x)in X;rewrite(proj2 Slot)in X;injection X as <-;exact Le. }
exists rd,wr,storage,a,d,e;split;[exact(conj Rdom Rword)|split;[exact(conj Wdom Wword)|split;[exact Slot|split;[exact Lr|split;[exact Lw|split;[exact Ls|split;[exact End|]]]]]]].
exists endw;split;[lia|split;[exact Suf|split;[exact Later|]]].
split;[|exact Pairs];intros q In;destruct(Items q In)as(Ready & Apart).
split;[exact Ready|intros b n c k [Owned|(-> & ->)] Seg;[exact(Apart _ _ _ _ Owned Seg)|right]].
destruct In as[<-|[<-|[<-|[]]]];
first[rewrite(Span _ _ _ _ _ BR Ready)in Seg;pose proof(instance_span _ _ _ _ _ BR Seg);lia
|rewrite(Span _ _ _ _ _ RR Ready)in Seg;pose proof(instance_span _ _ _ _ _ RR Seg);lia
|rewrite(Span _ _ _ _ _ WR Ready)in Seg;pose proof(instance_span _ _ _ _ _ WR Seg);lia].
Qed.
End Qz143b.

Module Qz143c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzd73 Qz9f2 Qzd5c Qzd57 Qzd54 Qzcf3 Qz6b0 Qz889 Qz9b5 Qzc2d Qz6b1 Qz9ef Qz183 Qzdb Qz9f7 Qz9fd Qz9fa Qzd6c Qz143a Qz4b Qz39b Qz436.
Open Scope N_scope.
Import Qz143b Qzd74 Qz996 Qz1d Qz17 Qz5 Qz7e Qz60f Qzd00 Qzd72 Qz162 Qz31c Qzcff Qz6b7.
Lemma initialized_withdrawal_suffix {F}(start s t:state 64 F)lower bo arr idx:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start Qz996.fresh_tx_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock s ->
evaluate(Qz996.fresh_tx_call,s)=(None,t) ->journal_output_state s bo arr idx ->
exists hp buf log bs bt ts,FLOOKUP(globals s)sk_key=Some(ValWord buf) /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\leaf_table_slot t bs 72 bt /\FLOOKUP(globals t)(strlit "ts")=Some(ValWord ts) /\heap_ptr_at t hp /\
exists rd wr storage a d e,leaf_table_slot t ts 8 rd /\leaf_table_slot t ts 16 wr /\leaf_table_slot t ts 32 storage /\
w2n ts+72<=w2n rd /\w2n rd+88<=w2n wr /\w2n wr+88<=w2n storage /\w2n storage+88<=w2n hp /\
exists suffix, w2n wr+88<=w2n suffix /\w2n suffix<=w2n storage /\
(forall row,List.In row(List.tl(List.tl tx_rows)) ->exists tab,leaf_table_slot t ts(record_offset row)tab /\w2n suffix<=w2n tab /\w2n tab+88<=w2n hp /\gas_cell t tab 24=Word(n2w 0)) /\
instance_group t hp(fun b n=>withdrawal_regions buf log bs bo arr ts storage b n \/ (b=suffix /\n=w2n hp-w2n suffix))[address_table bt a;address_table rd d;address_table wr e].
Proof.
intros M B At U P Cut Run S;destruct S as(hp & buf & log & bs & bt & H & Sk & J & Cap & Low & Key & Past & Gap & Fields & Rows).
destruct(fresh_call_block_frame start s t lower M B At U P Cut Run)as(base & Ptr & Ts & Frame).
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(fresh_record_geometry start s t M B At Run)as(owner & stop & Lo & Step & Tx & Q & Al & Span & New).
rewrite Ts in Tx;injection Tx as <-.
pose proof(prefix_keeps_owned_block s t hp hp bs bt _ Frame(N.le_refl _)Rows)as Old.
destruct Fields as(_ & _ & (h & Ph & Fit & Hi) & _);rewrite H in Ph;injection Ph as <-.
exists stop,buf,log,bs,bt,hp;split;[exact Sk|split;[exact J|split;[exact(proj1 Old)|split;[exact(proj1(proj2 Old))|split;[exact Ts|split;[exact Q|]]]]]].
exact(initial_withdrawal_suffix_group t buf log bs bt bo arr hp stop Old Key Past Gap Fit Step New).
Qed.
End Qz143c.

Module Qz143d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qzddb Qzd75 Qzd74 Qzc2d Qz3 Qz1 Qz17 Qz1d Qz162 Qz4b Qzd60 Qz9fd Qz67b Qz39b Qz6b0.
Open Scope N_scope.
Import Qz1439 Qz143c Qzd73 Qz889 Qzdb Qz183 Qz46.
Definition passive_withdrawal_rows {F}(s:state 64 F)tx (suffix stop:word 64):=forall row,List.In row(List.tl(List.tl tx_rows)) ->
exists tab,leaf_table_slot s tx(record_offset row)tab /\w2n suffix<=w2n tab /\w2n tab+88<=w2n(stop:word 64) /\gas_cell s tab 24=Word(n2w 0).
Definition passive_withdrawal_regions w bo arr (suffix stop:word 64) b n:=
withdrawal_owned w bo arr b n \/(b=suffix /\n=w2n stop-w2n suffix).
Definition passive_withdrawal_state {F}(s:state 64 F) w bo arr (suffix stop:word 64):=
w2n(w_ts w)+72<=w2n suffix /\88<=w2n suffix /\w2n suffix+88<=w2n stop /\passive_withdrawal_rows s(w_ts w)suffix stop /\
exists hp a d e,heap_ptr_at s hp /\w2n stop<=w2n hp /\
instance_group s hp(passive_withdrawal_regions w bo arr suffix stop)(withdrawal_table_list w a d e).
Lemma passive_rows_frame {F}(s t:state 64 F)w suffix stop:
passive_withdrawal_rows s(w_ts w)suffix stop ->w2n(w_ts w)+72<dimword 64 ->memaddrs t=memaddrs s ->
(forall b n cell,((b=w_ts w /\n=72) \/ (b=suffix /\n=w2n stop-w2n suffix)) ->contained_word b n cell ->memory t cell=memory s cell) ->
passive_withdrawal_rows t(w_ts w)suffix stop.
Proof.
intros Rows Fit Domain Frame row In;destruct(Rows row In)as(tab & (D & W) & Lo & Hi & Count).
assert(Off:record_offset row+8<=72)by(cbn[tx_rows List.tl List.In]in In;repeat destruct In as[<-|In];cbn[record_offset];lia).
assert(Ptr:gas_cell t(w_ts w)(record_offset row)=gas_cell s(w_ts w)(record_offset row)).
{ unfold gas_cell;apply(Frame(w_ts w)72);[left;auto|unfold contained_word;rewrite frame_slot_offset by lia;lia]. }
assert(C:gas_cell t tab 24=gas_cell s tab 24).
{ unfold gas_cell;apply(Frame suffix(w2n stop-w2n suffix));[right;auto|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt stop);lia);lia]. }
exists tab;split;[split;[rewrite Domain;exact D|now rewrite Ptr]|exact(conj Lo(conj Hi(eq_trans C Count)))].
Qed.
Theorem withdrawal_set_passive_rows {F}(s t:state 64 F)bo arr idx w suffix stop dest key val ret:
mapped s ->withdrawal_tables s bo arr idx w ->passive_withdrawal_state s w bo arr suffix stop ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->passive_withdrawal_state t w bo arr suffix stop.
Proof.
intros M State (Order & Low & Room & Rows & hp & a & d & e & H & Top & Group) Select L Bound T K V Run.
pose proof(withdrawal_set_bounds s bo arr idx w hp State H)as Size.
set(owns:=passive_withdrawal_regions w bo arr suffix stop)in *.
assert(Bounds:forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp)by(intros b n [Old|(-> & ->)];[exact(Size _ _ Old)|lia]).
destruct(withdrawal_set_frames_owned s t bo arr idx w dest key val ret hp a d e owns M State H Group ltac:(intros;left;assumption) Bounds Select L Bound T K V Run)
as(next & a' & d' & e' & N & Al & Span & G & Fm).
assert(End:w2n(w_ts w)+72<dimword 64).
{ destruct(Size (w_ts w) 72 ltac:(apply header_segment_owned;unfold header_segment;auto));pose proof(w2n_lt hp);lia. }
split;[exact Order|split;[exact Low|split;[exact Room|split;[|]]]].
- apply(passive_rows_frame s t w suffix stop Rows End (proj1(evaluate_invariants _ _ _ _ Run))).
intros b n x Sel C;apply(Fm b n x);[destruct Sel as[(-> & ->)|Suf];[left;apply header_segment_owned;unfold header_segment;auto|right;exact Suf]|exact C].
-
exists next,a',d',e';split;[exact N|split;[lia|exact G]].
Qed.
End Qz143d.

Module Qz143e.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz653 Qz4c1 Qz195 Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz65c Qz1 Qz1a3 Qzdb Qz431.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_merge_tx_into_block).
Import asm.
Import Qz13d9 Qz687 Qz183 Qzd74 Qz7f Qz4bf.
Import Qz1437 Qz659 Qz5f7 Qz8c Qz464 Qz9b4.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1438 Qz143d Qz6b0 Qz889 Qzd74 Qz67b Qz46 Qz2a0 Qz8c Qz2f5.
Definition union_field_call off:=panLang.Call(Some(None,None))(strlit "htab_union_into")[field_load "bs" off;field_load "ts" off].
End Qz143e.

Module Qz143f.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz653 Qz4c1 Qz195 Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz65c Qz1 Qz1a3 Qzdb Qz431.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_merge_tx_into_block).
Import asm.
Import Qz13d9 Qz687 Qz183 Qzd74 Qz7f Qz4bf.
Import Qz1437 Qz659 Qz5f7 Qz8c Qz464 Qz9b4.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1438 Qz143d Qz6b0 Qz889 Qz67b Qz46 Qz2a0 Qz8c Qz2f5.
Import Qz143e Qzd74.
Definition pinned_sources {F}(s:state 64 F)(ts:word 64)(pins:list(N*word 64)):=
forall off tab,List.In(off,tab)pins ->leaf_table_slot s ts off tab /\gas_cell s tab 24=Word(n2w 0).
Definition pinned_word (ts cell:word 64)(pins:list(N*word 64))(a:word 64):=
a=cell \/ a=(ts+n2w 16)%w \/ exists off tab,List.In(off,tab)pins /\(a=(ts+n2w off)%w \/a=(tab+n2w 24)%w).
Lemma pinned_sources_frame {F}(s t:state 64 F)ts cell pins:
pinned_sources s ts pins ->memaddrs t=memaddrs s ->
(forall a,pinned_word ts cell pins a ->memory t a=memory s a) ->pinned_sources t ts pins.
Proof.
intros Rows D Keep off tab In;destruct(Rows off tab In)as((Dom & Slot) & Zero).
assert(Ptr:pinned_word ts cell pins (ts+n2w off)%w)by(right;right;exists off,tab;auto).
assert(Count:pinned_word ts cell pins (tab+n2w 24)%w)by(right;right;exists off,tab;auto).
split;[split;[now rewrite D|unfold gas_cell in *;now rewrite Keep by exact Ptr]|unfold gas_cell in *;now rewrite Keep by exact Count].
Qed.
Definition withdrawal_code_read_pins {F}(s:state 64 F) w suffix stop:
passive_withdrawal_rows s(w_ts w)suffix stop ->exists pins,map fst pins=[24;32;48] /\pinned_sources s(w_ts w)pins.
Proof.
intros Rows.
destruct(Rows (Build_record_table 24 52 56 32) ltac:(cbn[tx_rows List.tl List.In];tauto))as(x & A & _ & _ & B).
destruct(Rows (Build_record_table 32 20 24 8) ltac:(cbn[tx_rows List.tl List.In];tauto))as(y & C & _ & _ & D).
destruct(Rows (Build_record_table 48 32 32 8) ltac:(cbn[tx_rows List.tl List.In];tauto))as(z & E & _ & _ & G).
exists[(24,x);(32,y);(48,z)];split;[reflexivity|intros off tab [[= <- <-]|[[= <- <-]|[[= <- <-]|[]]]];auto].
Qed.
End Qz143f.

Module Qz1440.
Import Qzd62.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd74 Qzd75 Qzd5c Qzd57 Qzdd9 Qzd6a Qzd60 Qzd66 Qz6b3 Qz6b5 Qz889 Qz4b Qz162 Qz46 Qzd63 Qzd64 Qz67b Qzdb Qz183.
Open Scope N_scope.
Import Qzc2d Qz6b0 Qz9fd Qz39b Qzc30 Qz9f7 Qz6af Qzd66.
Import lemmas.
Import Parameters.
Import Qz143f.
Definition pinned_transaction_rows(pins:list(N*word 64)):=
forall off tab,List.In(off,tab)pins ->List.In off(map record_offset tx_rows).

Lemma transaction_offset_room off:List.In off(map record_offset tx_rows) ->off+8<=72.
Proof.
cbn[tx_rows map record_offset List.In];intro H.
repeat(destruct H as[<-|H];[lia|]);contradiction.
Qed.

Lemma withdrawal_pinned_transaction_rows pins:
map fst pins=[24;32;48] ->pinned_transaction_rows pins.
Proof.
intros Off off tab In.
assert(H:List.In off [24;32;48])by(rewrite <-Off;exact(in_map fst pins (off,tab) In)).
destruct H as[<-|[<-|[<-|[]]]];vm_compute;tauto.
Qed.

Lemma pinned_heap_interval_for_rows {F}(en:state 64 F)bs pl rows n bo arr tx log builder hp cell pins:
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->heap_ptr_at en hp ->
88<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs<=w2n tx ->pinned_transaction_rows pins ->
(forall off tab,List.In(off,tab)pins ->gas_cell en tx off=Word tab) ->
forall a,pinned_word tx cell pins a ->w2n cell<=w2n a /\w2n a+8<=w2n hp.
Proof.
intros(h & old & fresh & H & A & Hi & BsFit & TxFit & Bs & Ts & B & T & Unique & Gr & Bounds)
Ptr Low High Order Offsets Slots a Pin.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
destruct Pin as[->|[->|(off & tab & Pin & Sel)]];[lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|].
pose proof(Offsets off tab Pin)as Row.
pose proof(transaction_offset_room off Row)as Off.
destruct Sel as[->| ->];[rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|].
apply in_map_iff in Row as(spec & <- & Member).
destruct(row_binding_member en tx _ _ spec T Member)as(pre & peer & post & Eq & (_ & Field) & _).
rewrite(Slots _ _ Pin)in Field;injection Field as Addr.
assert(I:List.In peer(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr peer I)as(Ready & Apart).
assert(Head:instance_segments peer(table_address peer)88)by(left;auto).
pose proof(proj2(instance_span en hp peer _ _ Ready Head))as Bound.
assert(Prefix:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx (n2w 88)(w2n bs+80-88))
by(left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
specialize(Apart _ _ _ _ Prefix Head);unfold segment_apart in Apart;change(w2n(n2w 88:word 64))with 88 in Apart.
pose proof(proj1 Ready)as Base;rewrite <-Addr in *;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia).
assert(88<=sourceBase)by(vm_compute;discriminate);lia.
Qed.
End Qz1440.

Module Qz1441.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1436 Qz143f Qzd66 Qz6af Qz889 Qzc30 Qz9fd Qzc2d Qz9f7 Qz46 Qz67b Qz1227 Qz6b0.
Import Qz1440.
Open Scope N_scope.
Definition builder_protected_segments (bs tx:word 64)(members:list table_instance) b len:=
(b=n2w 88 /\len=w2n bs+80-88) \/(b=tx /\len=72) \/
exists peer,List.In peer members /\instance_segments peer b len.
Lemma builder_snapshot_word_for_rows {F}(s:state 64 F)bs tx cell pins old fresh hp owns:
88<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n tx ->w2n tx+72<=w2n hp ->
pinned_transaction_rows pins ->pinned_sources s tx pins ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall a,active_record_cells bs tx(old++fresh)a \/pinned_word tx cell pins a ->
exists b len,builder_protected_segments bs tx(old++fresh)b len /\
88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\contained_word b len a.
Proof.
intros Low Prior Before Fit Off Pins Rows Group.
assert(Prefix:forall a,88<=w2n a ->w2n a+8<=w2n bs+80 ->
exists b len,builder_protected_segments bs tx(old++fresh)b len /\88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\contained_word b len a).
{ intros a L R;exists(n2w 88),(w2n bs+80-88);split;[left;auto|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia. }
assert(Tx:forall a,contained_word tx 72 a ->exists b len,builder_protected_segments bs tx(old++fresh)b len /\
88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\contained_word b len a).
{ intros a W;exists tx,72;split;[right;left;auto|split;[lia|split;[lia|exact(conj Fit W)]]]. }
assert(Peer:forall r b len a,List.In r(old++fresh) ->instance_segments r b len ->contained_word b len a ->
exists base size,builder_protected_segments bs tx(old++fresh)base size /\88<=w2n base /\24<=size /\w2n base+size<=w2n hp /\contained_word base size a).
{ intros r b len a In Seg W;destruct(proj1(proj1 Group r In))as(Base & Width & Wide & Content).
destruct(table_contents_segments s hp _ _ _ _ Content Base Wide b len Seg)as(L & Size & End).
exists b,len;split;[right;right;exists r;auto|auto]. }
intros a [[B|[T|(r & b & len & R & Seg & Cell)]]|[->|[->|(off & tab & Pin & Sel)]]].
- apply Prefix;unfold contained_word in B;lia.
- exact(Tx a T).
- exact(Peer r b len a R Seg Cell).
- apply Prefix;lia.
- apply Tx;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- pose proof(Off off tab Pin)as Row.
pose proof(transaction_offset_room off Row)as Room.
destruct Sel as[->| ->].
+ apply Tx;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+apply in_map_iff in Row as(spec & <- & Inside).
destruct(row_binding_member s tx _ _ spec Rows Inside)as(xs & r & ys & Seq & (_ & Field) & _).
rewrite(proj2(proj1(Pins _ _ Pin)))in Field;injection Field as Eq;subst tab.
assert(R:List.In r(old++fresh))by(apply in_or_app;right;rewrite Seq;apply in_elt).
assert(Seg:instance_segments r(table_address r)88)by(left;auto).
apply(Peer r (table_address r)88 _ R Seg);unfold contained_word.
pose proof(instance_span s hp r _ _ (proj1(proj1 Group r R))Seg);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.




Lemma separated_builder_snapshot_for_rows {F}(s:state 64 F)bs tx cell pins old fresh hp owns h r:
88<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n tx ->w2n tx+72<=w2n hp ->
pinned_transaction_rows pins ->pinned_sources s tx pins ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
w2n hp<=w2n h ->apart_from(builder_protected_segments bs tx(old++fresh))r ->
forall a,active_record_cells bs tx(old++fresh)a \/pinned_word tx cell pins a ->separated_row_word h r a.
Proof.
intros Low Prior Before Fit Off Pins Rows Group Grow Frame a Owned.
destruct(builder_snapshot_word_for_rows s bs tx cell pins old fresh hp owns Low Prior Before Fit Off Pins Rows Group a Owned)
as(b & len & Region & L & Size & End & Cell).
exists b,len;split;[exact L|split;[exact Size|split;[lia|split;[exact(proj1(apart_as_segments _ _) Frame b len Region)|exact Cell]]]].
Qed.
End Qz1441.

Module Qz1442.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1436 Qz143f Qzd66 Qz6af Qz889 Qzc30 Qz9fd Qzc2d Qz9f7 Qz46 Qz67b Qz1227 Qz6b0.
Open Scope N_scope.
Import Parameters.
Import Qzd62.
Import Qzd5f Qzcda Qzd6c Qz13e7 Qzd63 Qz1441 Qz9fa Qzd78 Qz5c4.
Theorem initialized_builder_index_row {F}(s:state 64 F)bs pl rows n log bo arr builder hp buf members:
sourceBase<=w2n bs ->w2n bs+80<=w2n builder ->w2n buf+64<=w2n hp ->
initialized_builder_tables s builder buf builder_rows ->
instance_group s hp(withdrawal_block_regions bs pl rows n log bo arr (BuilderArena builder) hp)members ->
exists r,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) /\
table_bytes r=28 /\w2n builder<=w2n(table_address r) /\instance_ready s hp r /\apart_from(builder_protected_segments bs hp members)r /\
apart_from(fun b len=>b=buf /\len=64)r.
Proof.
intros Low Before Fit Tables Group.
set(spec:=Build_builder_table(strlit "bal_idx_accts")28 32).
destruct(builder_table_at s builder buf builder_rows spec Tables ltac:(right;left;reflexivity))
as(tab & last & Name & Lo & Bounds & Empty).
destruct(empty_row_instance s tab last (Build_record_table 0 28 32 32) ltac:(lia)
ltac:(split;[change(table_key_width 28);unfold table_key_width;tauto|split;[vm_compute;discriminate|reflexivity]]) Empty)
as(r & Addr & Size & Stride & Ready).
pose proof Ready as(Base & Width & Wide & Content).
assert(Span:forall b len,instance_segments r b len ->w2n tab<=w2n b /\w2n b+len<=w2n last).
{ intros b len Seg;rewrite <-Addr;exact(instance_span s last r b len Ready Seg). }
exists r;split;[rewrite Addr;exact Name|split;[exact Size|split;[rewrite Addr;lia|split]]].
- split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(table_contents_frame s s last hp _ _ _ (table_lanes r) _ Content
ltac:(lia) Width eq_refl eq_refl eq_refl _);reflexivity.
- assert(Slab:withdrawal_block_regions bs pl rows n log bo arr (BuilderArena builder)hp builder(w2n hp-w2n builder))
by(unfold withdrawal_block_regions;cbn[builder_end builder_base];tauto).
split.
+ intros b len c k Own Seg;destruct(Span c k Seg)as(L & H).
destruct Own as[(-> & ->)|[(-> & ->)|(peer & In & PeerSeg)]].
* left;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
* right;lia.
* destruct(proj1 Group peer In)as(_ & Away).
pose proof(Away _ _ _ _ Slab PeerSeg);unfold segment_apart in *;lia.
+ intros b len c k (-> & ->) Seg;right;specialize(Span c k Seg);lia.
Qed.
End Qz1442.

Module Qz1443.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzd63.
Import Qz1433 Qz1442 Qz1441 Qzc2d Qz13e7.
Import alignment.
Definition indexed_block_tables {F}(s:state 64 F)bs pl rows n bo arr:=
exists hp log buf items r,heap_ptr_at s hp /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\aligned 3 buf /\w2n arr+128<=w2n buf /\w2n buf+64<=w2n hp /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items /\
instance_group s hp(buffer_block_regions bs pl rows n log bo arr buf)items /\List.NoDup(map table_address items) /\
(forall b len,buffer_block_regions bs pl rows n log bo arr buf b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) /\table_bytes r=28 /\w2n arr+128<=w2n(table_address r) /\
instance_ready s hp r /\apart_from(builder_protected_segments bs hp items)r /\apart_from(fun b len=>b=buf /\len=64)r.
Theorem prepared_indexed_block {F}(s:state 64 F)bs pl rows n bo arr:
sourceBase<=w2n bs ->w2n bs+80<=w2n arr ->installed_builder_regions s(w2n arr+128) ->
prepared_block_tables s bs pl rows n bo arr ->indexed_block_tables s bs pl rows n bo arr.
Proof.
intros Low Before (lo & key & stop & _ & _ & Align & _ & Name & _) (hp & log & builder & buf & items & H & J & Buf & Tables & Start & Fit & Bl & Gr & ND & Bounds).
rewrite Buf in Name;injection Name as <-.
destruct(initialized_builder_index_row s bs pl rows n log bo arr builder hp buf items Low ltac:(lia) Fit Tables Gr)
as(r & Index & Width & Order & Ready & Apart & Scratch).
pose proof(builder_extent s builder_rows buf builder Tables)as B.
exists hp,log,buf,items,r;split;[exact H|split;[exact J|split;[exact Buf|split;[exact Align|split;[lia|split;[exact Fit|split;[exact Bl|]]]]]]].
split;[exact(compact_block_group s bs pl rows n log bo arr builder hp buf items B Fit Gr)|split;[exact ND|split;[|exact(conj Index(conj Width(conj (N.le_trans _ _ _ Start Order)(conj Ready(conj Apart Scratch)))))]]].
intros b len Own;destruct(buffer_region_contained bs pl rows n log bo arr builder hp buf B Fit b len Own)
as[(base & size & Cover & L & R & Min)|Same];[specialize(Bounds _ _ Cover);lia|exact(Bounds _ _ Same)].
Qed.
End Qz1443.

Module Qz1444.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1436 Qz143f Qzd66 Qz6af Qz889 Qzc30 Qz9fd Qzc2d Qz9f7 Qz46 Qz67b Qz1227 Qz6b0.
Open Scope N_scope.
Import Parameters.
Import Qzd5f Qzcda Qzd6c Qz13e7 Qzd63 Qz1441 Qz9fa Qzd78 Qz5c4.
Import Qzefa.
Lemma fresh_instance_is_reusable {F}(s:state 64 F)hp r:
instance_ready s hp r ->reusable_instance_ready s hp r.
Proof.
intros(L & W & S & C);exact(conj L(conj W(conj S(fresh_contents_reusable _ _ _ _ _ _ C)))).
Qed.
Lemma bound_instance_list_unique {F}(s:state 64 F)hp top base specs xs ys:
List.Forall2(represents_block_row s base)specs xs ->List.Forall2(represents_block_row s base)specs ys ->
(forall r,List.In r xs ->instance_ready s hp r) ->(forall r,List.In r ys ->instance_ready s top r) ->xs=ys.
Proof.
intros X;revert ys;induction X as[|spec r rest xs Bound X IH];intros ys Y Rx Ry;inversion Y;subst;[reflexivity|].
match goal with Other:represents_block_row s base spec ?peer|-_=>
assert(E:r=peer)by(apply(reusable_address_unique s hp top r peer
(fresh_instance_is_reusable s hp r (Rx r (or_introl eq_refl)))
(fresh_instance_is_reusable s top peer (Ry peer (or_introl eq_refl))));
destruct Bound as((_ & A) & _);destruct Other as((_ & B) & _);congruence);subst peer end.
f_equal;apply IH;[assumption|intros q I;apply Rx;now right|intros q I;apply Ry;now right].
Qed.

Lemma record_groups_agree {F}(s:state 64 F)hp top bs tx bspec tspec old fresh xs ys owns frame:
List.Forall2(represents_block_row s bs)bspec old ->List.Forall2(represents_block_row s tx)tspec fresh ->
instance_group s hp owns(old++fresh) ->
List.Forall2(represents_block_row s bs)bspec xs ->List.Forall2(represents_block_row s tx)tspec ys ->
instance_group s top frame(xs++ys) ->old=xs /\fresh=ys.
Proof.
intros B T G B' T' G';split.
- refine(bound_instance_list_unique s hp top bs _ old xs B B' _ _);intros q In.
+ exact(proj1(proj1 G q (in_or_app _ _ _ (or_introl In)))).
+ exact(proj1(proj1 G' q (in_or_app _ _ _ (or_introl In)))).
- refine(bound_instance_list_unique s hp top tx _ fresh ys T T' _ _);intros q In.
+ exact(proj1(proj1 G q (in_or_app _ _ _ (or_intror In)))).
+ exact(proj1(proj1 G' q (in_or_app _ _ _ (or_intror In)))).
Qed.
End Qz1444.

Module Qz1445.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz183 Qzd6c Qz9fd Qz67b Qz9f7.
Open Scope N_scope.

Definition retained_read_row {F}(s:state 64 F) cap bo out bs r:=
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\leaf_table_slot s bs 72 (table_address r) /\
88<=w2n bs /\w2n bs+80<=w2n cap /\88<=w2n bo /\reusable_instance_ready s cap r /\Qz9fd.table_stride r=24 /\
(let ar:=table_arrays_at r in table_outside_segment bo 72 (table_address r)(array_keys ar)(array_nodes ar)(array_order ar)(array_capacity ar)(Qz9fd.table_stride r)) /\
(bs+n2w 72)%w<>(out+n2w 40)%w /\
forall b n a,instance_segments r b n ->contained_word b n a ->a<>(out+n2w 40)%w.
End Qz1445.

Module Qz1446.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz1445 Qzd6c Qz46 Qz9fd Qz67b Qz183 Qzdb Qz9f7 Qz680 Qz162.
Open Scope N_scope.

Theorem updated_retained_read_row {F}(s t:state 64 F) cap hp bs bo out r q:
retained_read_row s cap bo out bs r ->reusable_instance_ready t hp q ->
table_address q=table_address r ->table_stride q=table_stride r ->w2n cap<=w2n hp ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
leaf_table_slot t bs 72(table_address r) ->w2n bo+72<=w2n cap ->w2n out+48<=w2n cap ->
(q=r \/w2n cap<=w2n(array_keys(table_arrays_at q))) ->retained_read_row t hp bo out bs q.
Proof.
intros(Bs & _ & BL & BH & Lo & _ & Stride & Outside & Miss & Sep) New Address Width Grow Name Slot Bo Out Placement.
split;[now rewrite Name|split;[now rewrite Address|split;[exact BL|split;[lia|split;[exact Lo|split;[exact New|split;[congruence|]]]]]]].
destruct Placement as[->|Keys];[auto|].
pose proof New as(_ & _ & _ & _ & _ & _ & _ & End & pos & next & live & slots & Lay & _).
destruct Lay as((H & N & O) & Tk & Kn & _).
destruct Outside as(Header & _).
split.
- unfold table_outside_segment;split;[now rewrite Address|].
unfold segment_apart;repeat split;left;lia.
- split;[exact Miss|].
intros b n a [(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]] Cell.
+ eapply(Sep (table_address r) 88 a);[left;auto|now rewrite <-Address].
+ unfold contained_word in Cell;intro E;subst a;rewrite frame_slot_offset in Cell by(pose proof(w2n_lt cap);lia);lia.
+ unfold contained_word in Cell;intro E;subst a;rewrite frame_slot_offset in Cell by(pose proof(w2n_lt cap);lia);lia.
+ unfold contained_word in Cell;intro E;subst a;rewrite frame_slot_offset in Cell by(pose proof(w2n_lt cap);lia);lia.
Qed.
End Qz1446.

Module Qz1447.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz3 Qz5 Qz7e Qz19d Qz1d Qz17 Qz1a3 Qz46c Qz46b Qz320 Qz2f4 Qz3a5 Qz6ca Qz975 Qz4cb Qz63 Qz162 Qz4b Qz1 Qz5da Qz5f2 Qz99b Qz5f5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzd0e Qz634 Qz5db Qz5d9 Qz5f9.
Import Qz5f5 Qz10a1 Qz194.
Definition storage_hash_args:list(exp 64):=[Var Local(strlit "key");Const(n2w 32);Var Local(strlit "h")].
Definition storage_hash:=Call(Some(None,None))(strlit "keccak256")storage_hash_args.
Definition storage_hash_tail:=match find_binding(strlit "h")(function_body guestFn_ws_get_storage)with
|Some(DecCall _ _ _ _ (Seq _ q))=>q|_=>Skip end.
Definition storage_hash_site(p:prog 64):=match p with Call(Some(None,None)) f [Var Local k;Const n;Var Local h]=>
bool_decide(f=strlit "keccak256") &&bool_decide(k=strlit "key") &&bool_decide(n=n2w 32) &&bool_decide(h=strlit "h")|_=>false end.
Definition storage_hash_seq:=Seq storage_hash storage_hash_tail.
Definition storage_hash_seq_mark(p:prog 64):=match p with Seq a _=>storage_hash_site a|_=>false end.
Definition storage_hash_bind_mark(p:prog 64):=match p with DecCall _ _ _ _ b=>storage_hash_seq_mark b|_=>false end.
Example storage_hash_sources:sole_parent storage_hash_site storage_hash_seq /\sole_parent storage_hash_seq_mark(packet_alloc_bind(strlit "h")32 storage_hash_seq) /\
forallb(excluded_entry storage_hash_bind_mark Qz5da.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example merge_heap_track:output_tail_floor_check system_incorporate_call=true.
Proof. vm_compute;reflexivity. Qed.
End Qz1447.

Module Qz1448.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz5 Qz17 Qz1 Qz7e Qz19d Qz31f Qz31a Qz5db Qz5d9 Qz5dc Qz2f4 Qz5d6 Qz5dd Qz5f9 Qz5f8 Qz5fa Qz3a5 Qz4b8 Qz630 Qz631 Qz5f3 Qz632 Qz633 Qz349 Qz5f2 Qz60f Qz1d Qzdb Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import string.
Import Ast.
Import Qz5f5 Qz5da Qz31c Qz4b Qz1a3.
Import Qz634 Qz63d Qz3.
Import Qz5f4 Qz162 Qzfe1 Qz63b.
Import Qz5f Qz62f Qz441 Qz43c Qz9ff Qz8c Qz638 Qz39b.
Definition rlp_validator_head(p:prog 64):=match p with DecCall k _ f [] _=>bool_decide(k=strlit "mark") &&bool_decide(f=strlit "scratch_mark")|_=>false end.
End Qz1448.

Module Qz1449.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz5 Qz17 Qz1 Qz7e Qz19d Qz31f Qz31a Qz5db Qz5d9 Qz5dc Qz2f4 Qz5d6 Qz5dd Qz5f9 Qz5f8 Qz5fa Qz3a5 Qz4b8 Qz630 Qz631 Qz5f3 Qz632 Qz633 Qz349 Qz5f2 Qz60f Qz1d Qzdb Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import string.
Import Ast.
Import Qz5f5 Qz5da Qz31c Qz4b Qz1a3.
Import Qz634 Qz63d Qz3.
Import Qz5f4 Qz162 Qzfe1 Qz63b.
Import Qz5f Qz62f Qz441 Qz43c Qz9ff Qz8c Qz638 Qz39b.
Import Qz1447 Qz9ac Qz46.
Definition witness_decoder_head(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "is_empty") &&bool_decide(f=strlit "memeq")|_=>false end.
Example witness_decoder_observed:forallb(excluded_entry witness_decoder_head Qz5da.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz1449.

Module Qz144a.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz3 Qz5 Qz7e Qz19d Qz31f Qz46a Qz99a Qz442 Qz2f4 Qz320 Qz6c0 Qzd0f Qzaea Qz9e3 Qz162 Qz1d Qz46 Qz1a3 Qz17 Qz4b8 Qz3a5 Qz1 Qza4 Qz39b Qz638.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzfdb Qz109e Qzfe2 Qz3a5 Qzfe3 Qz890 Qz2f5 ProtectedGlobal Qz5db Qz5da Qz5d9 Qz5fa Qz1a2.
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Local Abbreviation nib:=(function_body guestFn_key_to_nibbles).
Import Qzfdf Qz65a Qz10a3 Qz8c Qz2a0 Qz2ff.
Definition walk_key_tail:prog 64:=Call None(strlit "trie_walk")[Var Local(strlit "root");Var Global nibble_key;Const(n2w 64)].
Example walk_keeps_cells:checked_frame_control writes_global(frame_call(fun _=>false)8)walk_key_tail=true.
Proof. vm_compute;reflexivity. Qed.
End Qz144a.

Module Qz144b.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz5 Qz17 Qz1 Qz7e Qz19d Qz31f Qz31a Qz5db Qz5d9 Qz5dc Qz2f4 Qz5d6 Qz5dd Qz5f9 Qz5f8 Qz5fa Qz3a5 Qz4b8 Qz630 Qz631 Qz5f3 Qz632 Qz633 Qz349 Qz5f2 Qz60f Qz1d Qzdb Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import string.
Import Ast.
Import Qz5f5 Qz5da Qz31c Qz4b Qz1a3.
Import Qz634 Qz63d Qz3.
Import Qz5f4 Qz162 Qzfe1 Qz63b.
Import Qz5f Qz62f Qz441 Qz43c Qz9ff Qz8c Qz638 Qz39b.
Import Qz1447 Qz9ac Qz46.
Import Qz1449 Qz13d7.
Example storage_suffix_tracks_floor:output_tail_floor_check after_storage_mark=true.
Proof. vm_compute;reflexivity. Qed.
Theorem storage_witness_decoder_word {F}(start suffix en t:state 64 F) cap a lower rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start after_storage_mark suffix ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
heap_ptr_at suffix cap ->w2n cap<=w2n heap_limit ->w2n a+8<=w2n cap ->88<=w2n a ->
reached after_storage_mark suffix(function_body guestFn_decode_witness_to_mpt)en ->
evaluate(function_body guestFn_decode_witness_to_mpt,en)=(Some(panSem.Return rv),t) ->lower<=clock en ->
memory t a=memory en a.
Proof.
intros M B Root U P H Hi Old Low Here Run Time.
destruct(observed_output_floor witness_decoder_head after_storage_mark suffix en _ (w2n cap)
witness_decoder_observed (path_code _ _ (proj1 M) _ _ Root) storage_suffix_tracks_floor
(ex_intro _ cap(conj H(conj(N.le_refl _) Hi))) Here eq_refl)as(hp & Ptr & Grow & Top).
pose proof(reached_trans _ _ _ _ _ _ Root Here)as At.
assert(A:guest_arenas en).
{ eapply(paired_source_arena witness_decoder_head start en (function_body guestFn_decode_witness_to_mpt) lower);try eassumption;try reflexivity;
try solve[intros;reflexivity|vm_compute;reflexivity]. }
destruct A as(h & frame & sp & Ps & Ord);pose proof(proj1 Ps)as L;rewrite Ptr in L;injection L as <-.
apply(public_decoder_old_heap en t hp frame sp rv a (path_mapped _ _ _ _ M At) Ps Ord Run);[lia|].
intro Eq;apply(f_equal w2n)in Eq;change(w2n a=24)in Eq;lia.
Qed.

Import Qz1448 Qz144a Qz10a3 Qz3e Qz159 Qza4 Qz63 Qzfdf Qz65a Qz191 Qz3a5 Qz39b Qz10a2.
Theorem storage_validator_word {F}(start en t:state 64 F) a lower rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn_rlp_validate_items)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n a+8<=w2n heap_limit ->lower<=clock en ->
evaluate(function_body guestFn_rlp_validate_items,en)=(Some(panSem.Return rv),t) ->memory t a=memory en a.
Proof.
intros M B At U P Low Cut Run.
assert(A:guest_arenas en).
{ eapply(paired_source_arena rlp_validator_head start en (function_body guestFn_rlp_validate_items)lower);try eassumption;try reflexivity;
try solve[intros;reflexivity|vm_compute;reflexivity]. }
destruct A as(h & frame & sp & Ptr & Ord).
destruct(validate_items_restores_frame en t h frame sp rv (path_mapped _ _ _ _ M At) Ptr Ord Run)as(_ & (_ & _ & Cells) & _).
apply Cells;change(w2n a+8<=scratchStart)in Low;destruct Ord as(_ & _ & Floor & _);lia.
Qed.
Import extra.
Import Qz464 Qz9e3 Qz46 Qz400 Qz3c Qz6c0 Qz2a0.
Lemma storage_trie_word {F}(s t:state 64 F)buf a rv:
code s=guest_table ->FLOOKUP(globals s)nibble_buffer=Some(ValWord buf) ->w2n buf+64<=w2n a ->
evaluate(function_body guestFn_trie_lookup,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros C K Low Run;pose proof(w2n_lt a)as Fit.
destruct(returning_sequence (Call(Some(None,None))(strlit "key_to_nibbles")trie_key_args) walk_key_tail s t rv eq_refl Run)as(u & Put & Walk).
pose proof(evaluate_code_invariant _ _ _ _ Put)as Cu.
assert(After:memory t a=memory u a).
{ exact(checked_returning_heap_frame walk_key_tail u (word_points_to a(memory u a)) (fun _=>false) 8 _ (eq_trans Cu C) ltac:(intros f vs b ls rt Bad;discriminate Bad) walk_keeps_cells u t rv (reached_root _ _) Walk eq_refl). }
rewrite After.
destruct(ordinary_call_exit _ _ _ _ _ Put Logic.I)as(vs & b & ls & rt & val & z & Args & Look & Done & _ & ->).
change(FLOOKUP(globals s)nibble_buffer=Some(ValWord buf))in K.
cbn [trie_key_args extra.OPT_MMAP eval]in Args;rewrite K in Args;destruct(FLOOKUP(locals s)(strlit "key_hash32"))as[x|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Done with evaluate(_,?st)=_=>destruct(nibble_output_range st z buf(n2w 32)val eq_refl eq_refl
ltac:(change(36<18446744073709551616);lia) ltac:(change(w2n buf+64<=dimword 64);lia) Done)as(_ & Keep)end.
apply Keep;right;change(w2n buf+64<=w2n a);exact Low.
Qed.
End Qz144b.

Module Qz144c.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz3 Qz5 Qz7e Qz19d Qz31f Qz46a Qz99a Qz442 Qz2f4 Qz320 Qz6c0 Qzd0f Qzaea Qz9e3 Qz162 Qz1d Qz46 Qz1a3 Qz17 Qz4b8 Qz3a5 Qz1 Qza4 Qz39b Qz638.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Import Qz4b Qzd10 Qz2f0 Qzd13 Qz975 Qz60f Qz5f2 Qz977 Qz97e Qz6c5.
Import Qzfd8 Qz10b4 Qz10a4 Qz10a1 Qzfe3 Qz2c8 Qz19b Qz5f Qzfe2 Qz191 Qz248 Qz62f Qz2ff Qz5d9 Qz5db Qz5f9 Qzfe5 Qz634.
Import Qz5f5 Qz1447 Qz10b5 Qz1448 Qz63b Qz5f6 Qzfe1.
Import Qz144b Qz13d7 Qzd0e.
Theorem storage_account_decoder_word {F}(start suffix u t:state 64 F) cap a lower rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start after_storage_mark suffix ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
(forall key,List.In key root_constants ->global_word start key) ->
heap_ptr_at suffix cap ->w2n cap<=w2n heap_limit ->w2n a+8<=w2n cap ->
reached after_storage_mark suffix decoder_body u ->evaluate(decoder_body,u)=(Some(panSem.Return rv),t) ->lower<=clock u ->
memory t a=memory u a.
Proof.
intros M B Root U P Constants Hp Hi Old At Run Cut.
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
assert(Floor:pointer_property(above_floor(w2n cap))suffix)by(exists cap;split;[exact Hp|lia]).
destruct checked_decoder_header as(Decl & Parents & Mark).
destruct(reached_incoming decoder_header (fun _=>false)decoder_name Decl Parents after_storage_mark suffix u decoder_body C eq_refl eq_refl At Mark)
as(site & v & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All.
assert(Mat:decode_site site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(marked_left_source _ _ _ _ _ _ (proj1 decode_sources) eq_refl (proj1 M) All Mat)as ->.
assert(Fresh:exists dst,has_word v(strlit "a")dst /\w2n cap<=w2n dst /\w2n dst+56<=w2n heap_limit).
{ apply(scoped_fresh_destination after_storage_mark suffix v (w2n cap) decode_call decode_tail (strlit "a")56 decode_site decode_seq_mark decode_bind_mark);
first[exact(proj1 decode_sources)|exact(proj2 decode_sources)|exact(proj2 decode_alloc_sources)|exact storage_suffix_tracks_floor|exact C|exact Floor|exact Visit|reflexivity|vm_compute;discriminate]. }
destruct Fresh as(dst & A & Low & End).
pose proof(receipt_decoder_output_args v args _ ls rt dst (path_code _ _ C _ _ Visit) A Here Enter)as Name.
pose proof Enter as(vs & Args & Look & Tick).
assert(Arenas:guest_arenas v).
{ refine(paired_source_arena decode_site start v decode_call lower decoder_call_writers decoder_call_setup eq_refl eq_refl _ _ _ M B U P eq_refl All _).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- change(lower<=clock v-1)in Cut;lia. }
destruct Arenas as(h & f & sc & Ps & O).
destruct(observed_output_floor decode_site after_storage_mark suffix v decode_call _ decoder_call_allocations C storage_suffix_tracks_floor Floor Visit eq_refl)as(hp & Heap & Above & Top).
pose proof(proj1 Ps)as Ph;rewrite Heap in Ph;injection Ph as <-.
refine(older_decoder_cell start v t decode_call args decoder_body ls rt rv a dst M B All Here Enter Constants Name ltac:(lia) ltac:(pose proof(w2n_lt heap_limit);lia) _ Run).
exists hp,f,sc;split;[exact Ps|split;[exact O|lia]].
Qed.
End Qz144c.

Module Qz144d.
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
Import Qz3 Qz5 Qz7e Qz19d Qz31f Qz2f4 Qz320 Qz6ca Qzd0f Qz4b Qz6c5 Qzfd9 Qzd0e Qz7 Qz6a2 Qz3fa Qz3fc Qz400 Qz436 Qz162 Qz1d Qz46 Qz46a Qz1a3 Qz17 Qz3a5 Qz1 Qz39b Qz638 Qz46b Qz46c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzfda Qz10a1 Qzfe3 Qz435 Qz2f5 Qz4b8 Qz5d9 Qz5db Qz5da.
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Import Qz1447 Qz13e6 Qz5f7 Qz10a2.
Definition reader_hash_member f:=existsb(fun k=>bool_decide(f=k))(map strlit["_decode_step";"_decode_witness_node_body";"_decode_witness_node_mpt";"_resolve_step";"compact_to_nibbles";"node_new_branch";"node_new_ext";"node_new_hashed";"node_new_leaf";"_decode_witness_node";"_rlp_validate_items_body";"alloc";"bswap64";"decode_account_from_leaf";"decode_witness_to_mpt";"get_pre_tx_account";"get_pre_tx_storage";"heap_mark";"heap_release";"htab_find_leaf";"htab_first_diff";"htab_get";"htab_grow";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"memcpy";"memeq";"memzero";"mpt_fail";"nodedb_lookup";"record_pre_state_read";"rlp_decode_fully";"rlp_fail";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";"rlp_list_count";"rlp_list_to_slices";"rlp_read_length";"rlp_validate_items";"scratch_alloc";"scratch_mark";"scratch_release";"stor_lookup";"trap_with";"trie_lookup";"trie_walk";"u256_from_be";"ws_account_leaf";"ws_get_account_optional";"ws_get_storage";"ws_storage_root_of";"ws_storage_trie"]).
Definition other_reader_hash(p:prog 64):=match p with Call _ f _ |DecCall _ _ f _ _=>
bool_decide(f=strlit "keccak256") && negb(hash_site p ||storage_hash_site p)|_=>false end.
Example reader_hash_entries:forallb(excluded_entry other_reader_hash reader_hash_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.


Lemma reader_hash_kind {F} root(en caller:state 64 F)site args:code en=guest_table ->
excludes_site other_reader_hash reader_hash_member root=true ->reached root en site caller ->
calls_here site(strlit "keccak256")args ->hash_site site=true \/storage_hash_site site=true.
Proof.
intros C Check At Here;pose proof(excluded_reach _ _ reader_hash_entries _ _ _ _ C Check At)as Good.
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];
lazymatch type of Good with other_reader_hash ?p=false =>change(negb(hash_site p ||storage_hash_site p)=false)in Good end;apply Bool.negb_false_iff in Good;apply Bool.orb_true_iff;exact Good.
Qed.
End Qz144d.

Module Qz144e.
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
Import Qz3 Qz5 Qz7e Qz19d Qz31f Qz2f4 Qz320 Qz6ca Qzd0f Qz4b Qz6c5 Qzfd9 Qzd0e Qz7 Qz6a2 Qz3fa Qz3fc Qz400 Qz436 Qz162 Qz1d Qz46 Qz46a Qz1a3 Qz17 Qz3a5 Qz1 Qz39b Qz638 Qz46b Qz46c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzfda Qz10a1 Qzfe3 Qz435 Qz2f5 Qz4b8 Qz5d9 Qz5db Qz5da.
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Import Qz1447 Qz10a2.
Definition reader_hash_args(key:mlstring)(n:N):list(exp 64):=[Var Local key;Const(n2w n);Var Local(strlit "h")].
End Qz144e.

Module Qz144f.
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
Import Qz3 Qz5 Qz7e Qz19d Qz31f Qz2f4 Qz320 Qz6ca Qzd0f Qz4b Qz6c5 Qzfd9 Qzd0e Qz7 Qz6a2 Qz3fa Qz3fc Qz400 Qz436 Qz162 Qz1d Qz46 Qz46a Qz1a3 Qz17 Qz3a5 Qz1 Qz39b Qz638 Qz46b Qz46c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzfda Qz10a1 Qzfe3 Qz435 Qz2f5 Qz4b8 Qz5d9 Qz5db Qz5da.
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Import Qz1447 Qz13e6 Qz5f7.
Import Qz31c Qz60f Qz5f2 Qz2c8 Qz19b Qz144d Qz144e Qz10a2 Qz5f5 Qzfe1.
Lemma exact_storage_hash p:storage_hash_site p=true ->p=storage_hash.
Proof.
destruct p;try discriminate 1;unfold storage_hash_site;repeat match goal with
| |- context[match ?x with _=>_ end]=>destruct x;try discriminate 1 end.
intro H;repeat rewrite Bool.andb_true_iff in H;destruct H as(((F & A) & N) & O);apply bool_decide_spec in F,A,N,O;subst;reflexivity.
Qed.
End Qz144f.

Module Qz1450.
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
Import Qz3 Qz5 Qz7e Qz19d Qz31f Qz2f4 Qz320 Qz6ca Qzd0f Qz4b Qz6c5 Qzfd9 Qzd0e Qz7 Qz6a2 Qz3fa Qz3fc Qz400 Qz436 Qz162 Qz1d Qz46 Qz46a Qz1a3 Qz17 Qz3a5 Qz1 Qz39b Qz638 Qz46b Qz46c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzfda Qz10a1 Qzfe3 Qz435 Qz2f5 Qz4b8 Qz5d9 Qz5db Qz5da.
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Import Qz1447 Qz10a2.
Import Qz144f Qz144d Qz144e Qz13d7 Qz144b Qz6ca Qz2f4 Qz431 Qz435 Qz400 Qz437 Qz0 Qz5e2 Qz434.
Example early_storage_hash_exclusion:forallb(excluded_entry storage_hash_site early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_storage_hash {F} a b (s dest:state 64 F) p:
code s=guest_table ->excludes_site storage_hash_site early_calls a=true ->storage_hash_site p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(reach_first _ _ _ _ Visit) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ early_storage_hash_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem source_storage_hash_workspace {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
storage_hash_site p=true ->reached Qz1d.entry_call s p u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(skip_before_storage_hash first_initializer _ entry u p C eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(skip_before_storage_hash sha_start _ a u p Ca eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(skip_before_storage_hash sponge_start _ b u p Cb eq_refl Mark T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge p u T3).
Qed.

Lemma reader_hash_older_word {F}(caller t:state 64 F)key n dst a ls rt ret:
code caller=guest_table ->n<2^64 ->has_word caller(strlit "h")dst ->w2n a+8<=w2n dst ->w2n dst+32<=w2n heap_limit ->
w2n sponge_frontier<=w2n a ->keccak_scratch_layout caller sponge_state_address sponge_pad_address sponge_frontier ->Qz7e.entry_call caller(strlit "keccak256")(reader_hash_args key n)hash_body ls rt ->
evaluate(hash_body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
memory t a=memory(set_locals ls(dec_clock caller))a.
Proof.
intros C Len Out Low End Floor (St & Pad & As_ & Ap & Rs & Rp)(vs & A & L & Tick) Run.
cbn [reader_hash_args extra.OPT_MMAP eval]in A;unfold has_word in Out;rewrite Out in A.
destruct(FLOOKUP(locals caller)key)as[val|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- _|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>apply(word_keccak256_preserves_frame entry t sponge_state_address sponge_pad_address dst n ret
C St Pad eq_refl eq_refl Len As_ Ap
ltac:(pose proof(w2n_lt sponge_frontier);lia) ltac:(pose proof(w2n_lt sponge_frontier);lia)
ltac:(pose proof(w2n_lt heap_limit);lia) Run (word_points_to a(memory entry a)))end.
- unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn [word_points_to cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
Theorem storage_witness_hash_word {F}(start suffix u t:state 64 F) cap a rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start after_storage_mark suffix ->
heap_ptr_at suffix cap ->w2n cap<=w2n heap_limit ->w2n a+8<=w2n cap ->w2n sponge_frontier<=w2n a ->
reached after_storage_mark suffix hash_body u ->evaluate(hash_body,u)=(Some(panSem.Return rv),t) ->memory t a=memory u a.
Proof.
intros M B Root H Hi Old Low At Run;pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
assert(Floor:pointer_property(above_floor(w2n cap))suffix)by(exists cap;split;[exact H|lia]).
destruct sponge_entry_checks as(Decl & Parents & Mark).
destruct(reached_incoming sponge_header (fun _=>false)sponge_name Decl Parents after_storage_mark suffix u hash_body C eq_refl eq_refl At Mark)
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All.
pose proof(path_code _ _ C _ _ Visit)as Cc.
destruct(reader_hash_kind after_storage_mark suffix caller site args C eq_refl Visit Here)as[Hsh|Hsh].
- apply exact_account_hash in Hsh;subst site;cbn[calls_here]in Here;destruct Here as[_ <-].
assert(Fresh:exists dst,has_word caller(strlit "h")dst /\w2n cap<=w2n dst /\w2n dst+32<=w2n heap_limit).
{ apply(scoped_fresh_destination after_storage_mark suffix caller (w2n cap) account_hash hash_tail (strlit "h")32 hash_site hash_seq_mark hash_bind_mark);
first[exact(proj1 hash_sources)|exact(proj2 hash_sources)|exact(proj1 hash_alloc_sources)|exact storage_suffix_tracks_floor|exact C|exact Floor|exact Visit|reflexivity|vm_compute;discriminate]. }
destruct Fresh as(dst & D & New & Top).
exact(reader_hash_older_word caller t (strlit "addr")20 dst a ls rt rv Cc ltac:(vm_compute;reflexivity) D ltac:(lia) Top Low (source_account_hash_workspace start caller account_hash M B eq_refl All) Enter Run).
- apply exact_storage_hash in Hsh;subst site;cbn[calls_here]in Here;destruct Here as[_ <-].
assert(Fresh:exists dst,has_word caller(strlit "h")dst /\w2n cap<=w2n dst /\w2n dst+32<=w2n heap_limit).
{ apply(scoped_fresh_destination after_storage_mark suffix caller (w2n cap) storage_hash storage_hash_tail (strlit "h")32 storage_hash_site storage_hash_seq_mark storage_hash_bind_mark);
first[exact(proj1 storage_hash_sources)|exact(proj1(proj2 storage_hash_sources))|exact(proj2(proj2 storage_hash_sources))|exact storage_suffix_tracks_floor|exact C|exact Floor|exact Visit|reflexivity|vm_compute;discriminate]. }
destruct Fresh as(dst & D & New & Top).
exact(reader_hash_older_word caller t (strlit "key")32 dst a ls rt rv Cc ltac:(vm_compute;reflexivity) D ltac:(lia) Top Low (source_storage_hash_workspace start caller storage_hash M B eq_refl All) Enter Run).
Qed.
End Qz1450.

Module Qz1451.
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
Import Qz3e.
Import Qz316.
Import asm.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz2e Qz3c Qzdb.
Import Qz34c Qz196 Qz1a2.
Import Qz34d Qz7f.
Import Qz2f4.
Import Qz4c1 Qz13d7.
Import Qz13d8 Qz65c Qz13d9 Qz320 Qz46c Qz654 Qz1 Qz1a3 Qz431.
Import extra.
Definition cache_helpers:=Eval vm_compute in grow_preparation 18 [strlit "htab_get";strlit "decode_witness_to_mpt";strlit "htab_set"].
Definition cache_helper f:=existsb(fun k=>bool_decide(f=k))cache_helpers.
Definition cache_writer (p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>named_setter f|_=>false end.
Definition cache_operand (args:list(exp 64)):=match args with Var Local k::_=>bool_decide(k=strlit "t")|_=>false end.
Definition bad_operand (p:prog 64):=match p with panLang.Call _ f args|DecCall _ _ f args _=>named_setter f &&negb(cache_operand args)|_=>false end.
Definition cache_tail:=match function_body guestFn_ws_storage_trie with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition cache_source:=(panLang.Load One(Op Add[Var Global(strlit "ws");panLang.Const(n2w 32)]):exp 64).
Example cache_operands_checked:
forallb(excluded_entry cache_writer cache_helper)(functions guestAst)=true /\
forallb(excluded_entry bad_operand cache_helper)(functions guestAst)=true /\
excludes_site bad_operand cache_helper cache_body=true /\local_path_check(strlit "t")cache_helper cache_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem scoped_storage_cache_setter_source {F}(cache en:state 64 F):
code cache=guest_table ->reached cache_body cache (function_body guestFn_htab_set)en ->
exists tab key value,eval cache cache_source=Some(ValWord tab) /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\has_word en(strlit "value")value.
Proof.
intros Code Path.
destruct setter_incoming_checked as [Decl Parent].
destruct(reached_incoming setter_header (fun _=>false) named_setter Decl Parent cache_body cache en (function_body guestFn_htab_set)
Code eq_refl eq_refl Path eq_refl)
as(site & caller & Site & _ & [Bad|(fn & args & ls & rt & Name & Here & (vals & Args & Lookup & Tick) & ->)]);[discriminate|].
unfold named_setter in Name;apply bool_decide_spec in Name;subst fn.
destruct cache_operands_checked as(NoWriter & Safe & Root & Locals).
pose proof(excluded_reach _ _ Safe _ _ _ _ Code Root Site)as Ok.
assert(Mark:cache_writer site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
assert(Arg:cache_operand args=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
cbn[bad_operand named_setter]in Ok;apply Bool.negb_false_iff;exact Ok. }
rewrite(path_code _ _ Code _ _ Site)in Lookup.
destruct(setter_lookup_words _ _ _ Lookup)as(tab & key & value & -> & T & K & V).
assert(Bound:has_word caller(strlit "t")tab).
{ destruct args as[|e es];[discriminate Arg|];destruct e;try discriminate Arg;destruct v;try discriminate Arg.
cbn[cache_operand]in Arg;apply bool_decide_spec in Arg;subst.
cbn[extra.OPT_MMAP]in Args;destruct(eval caller _)eqn:E;[|discriminate Args];destruct(extra.OPT_MMAP _ _)in Args;[injection Args as -> _|discriminate Args];exact E. }
exists tab,key,value;split;[|auto].
destruct(reach_first _ _ _ _ Site)as[(<- & _)|(part & st & Step & Rest)];[discriminate Mark|].
change(child_run (Dec(strlit "t")One cache_source cache_tail)cache part st)in Step;inversion Step;subst.
pose proof(checked_local_at_site cache_writer cache_helper (strlit "t") cache_tail (set_var (strlit "t") val cache) NoWriter Code Locals site caller Rest Mark)as Same.
unfold has_word in Bound;rewrite Same in Bound;cbn[set_var set_locals locals]in Bound;rewrite FLOOKUP_UPDATE in Bound;injection Bound as <-;assumption.
Qed.

Theorem storage_cache_setter_source {F}(s t:state 64 F):
code s=guest_table ->reached after_storage_mark s (function_body guestFn_htab_set)t ->
exists cache tab key value,reached after_storage_mark s cache_body cache /\
eval cache cache_source=Some(ValWord tab) /\has_word t(strlit "t")tab /\has_word t(strlit "key")key /\has_word t(strlit "value")value.
Proof.
intros C At.
destruct(storage_cache_dominates_setter s t C At)as(cache & EnterCache & Path).
destruct(scoped_storage_cache_setter_source cache t (path_code _ _ C _ _ EnterCache) Path)
as(tab & key & value & Read & T & K & V).
exists cache,tab,key,value;exact(conj EnterCache(conj Read(conj T(conj K V)))).
Qed.
End Qz1451.

Module Qz1452.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz1a3 Qz162 Qz4c Qz63.
Import Qz159 Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import Qz70 Qz13e2 Qz3e Qza8 Qzef3.
Import Qz13e3 Qz459 Qz684 Qz2ff.
Import Qzfdf Qz65a Qz13e6 Qz5f7 Qz5ed Qz2b8.
Definition index_query_leaf(f:funname):=existsb(fun k=>bool_decide(f=k))
(map strlit["htab_set";"decode_account_from_leaf";"trie_lookup";"keccak256";"decode_witness_to_mpt";"rlp_validate_items"]).
End Qz1452.

Module Qz1453.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qz1445 Qz39b Qz9fd Qz67b Qz46 Qzd78 Qz17 Qz40a Qz5f5 Qzd6c ProtectedGlobal Qzcf7 Qzdea Qz183 Qzdb Qz3 Qz2f5.
Import Ast.
Local Abbreviation merge_body:=(function_body guestFn_merge_tx_into_block).
Open Scope N_scope.


Import Qz7e Qz1 Qz162.
Definition retained_read_regions bs r b n:Prop:=(b=bs /\n=80) \/instance_segments r b n.
End Qz1453.

Module Qz1454.
Import Qzd63 Qzdfd Qzd6b Qz67b.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qzde7.
Import Qzd77.
Import Qzdea Qzd6c Qz9e5.
Import Qz1445 Qze55 Qze1d Qze58 Qz1446.
Import Qz144c Qz144b Qz1450 Qz13d7 Qz1451 Qz13d8 Qz1452 Qz1453 Qzfdf Qz65a Qz5f7 Qz654 Qz17 Qzefd Qz5f9 Qz5db Qz5d9 Qz634 Qz0 Qz1d Qz50 Qz196 Qz39b Qz63d Qz63b Qz2f0 Qz97e.
Local Abbreviation body:=after_storage_mark.
Local Abbreviation setter:=(function_body guestFn_htab_set).

Definition storage_cache_sites {F}(suffix:state 64 F) regions:=
forall origin en tab,reached body suffix cache_body origin ->eval origin cache_source=Some(ValWord tab) ->
reached body suffix setter en ->has_word en(strlit "t")tab ->
exists hp cache,heap_ptr_at en hp /\table_address cache=tab /\reusable_instance_ready en hp cache /\apart_from regions cache.

Theorem storage_suffix_word input ctxt s0 k sys s t rv bs cap a lower regions:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
heap_ptr_at s cap ->w2n cap<=w2n heap_limit ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n a ->
(exists b n,regions b n /\contained_word b n a /\88<=w2n b /\24<=n /\w2n b+n<=w2n cap) ->
storage_cache_sites s regions ->evaluate(body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
memory t a=memory s a.
Proof.
intros D start Sys At U P H Hi Bs Floor Low (b & n & Region & Cell & BL & Size & Top) Sites Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_code _ _ (proj1 M) _ _ Root)as C;pose proof Cell as [Lo End].
refine(checked_returning_heap_frame body s (word_points_to a(memory s a)) index_query_leaf 14 body C _ ltac:(vm_compute;reflexivity) s t rv (reached_root _ _) Run eq_refl).
intros f args p ls rt Q Look en z val Here Done Earlier;change(memory z a=memory s a);change(memory en a=memory s a)in Earlier;rewrite <-Earlier.
pose proof(reached_trans _ _ _ _ _ _ Root Here)as All.
pose proof(reached_exit_clock _ _ _ _ Here)as Time;rewrite Run in Time;change(clock t<=clock en)in Time.
unfold index_query_leaf in Q;apply existsb_exists in Q;destruct Q as(fn & In & Same);apply bool_decide_spec in Same;subst fn.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- lookup_merge_table_body Look (function_body guestFn_htab_set).
destruct(storage_cache_setter_source s en C Here)as(cache & tab & key & value & Origin & Read & T & K & V).
destruct(Sites cache en tab Origin Read Here T)as(hp & row & Ptr & <- & Ready & Sep).
destruct(observed_output_floor table_set_entry_observer body s en setter (w2n cap) setter_floor_checked C storage_suffix_tracks_floor
(ex_intro _ cap(conj H(conj(N.le_refl _)Hi))) Here eq_refl)as(h & Bound & Grow & Limit).
rewrite Ptr in Bound;injection Bound as <-.
exact(reusable_set_segment en z hp row key value val Ready Ptr Limit (path_mapped _ _ _ _ M All) T K V Done b n a BL Size ltac:(lia) (proj1(apart_as_segments _ _)Sep b n Region) Cell).
- lookup_merge_table_body Look (function_body guestFn_decode_account_from_leaf).
exact(storage_account_decoder_word start s en z cap a lower val M Base Root U P (installed_root_constants _ _ _ k D) H Hi ltac:(lia) Here Done ltac:(lia)).
- lookup_merge_table_body Look (function_body guestFn_trie_lookup).
destruct(initialized_system_nibble_order input ctxt s0 k sys _ en D Sys (reached_trans _ _ _ _ _ _ At Here))as(owner & nib & B & N & Order).
rewrite(proj2(reached_keeps_key _ _ (proj1 Qz9e5.block_pointer_after_init) body s _ en C eq_refl Here)),Bs in B;injection B as <-.
exact(storage_trie_word en z nib a val (path_code _ _ C _ _ Here) N ltac:(lia) Done).
- lookup_merge_table_body Look (function_body guestFn_keccak256).
exact(storage_witness_hash_word start s en z cap a val M Base Root H Hi ltac:(lia) ltac:(lia) Here Done).
- lookup_merge_table_body Look (function_body guestFn_decode_witness_to_mpt).
exact(storage_witness_decoder_word start s en z cap a lower val M Base Root U P H Hi ltac:(lia) ltac:(lia) Here Done ltac:(lia)).
- lookup_merge_table_body Look (function_body guestFn_rlp_validate_items).
exact(storage_validator_word start en z a lower val M Base All U P ltac:(lia) ltac:(lia) Done).
Qed.
End Qz1454.

Module Qz1455.
Import Qzd63 Qzdfd Qzd6b Qz67b.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qzde7.
Import Qzd77.
Import Qzdea Qzd6c Qz9e5.
Import Qz1445 Qze55 Qze1d Qze58 Qz1446.
Import Qz1454 Qz13d7 Qz1453.
Theorem storage_witness_retains_read_index input ctxt s0 k sys en last lower bs bo out hp r rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
retained_read_row en hp bo out bs r ->truncate_row en hp r ->
heap_ptr_at en hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n(table_address r) ->
storage_cache_sites en (retained_read_regions bs r) ->
evaluate(after_storage_mark,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
exists next,heap_ptr_at last next /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
truncate_row last next r /\retained_read_row last next bo out bs r.
Proof.
intros D start Sys Here U P Row Link Hp Al Hi Floor Before Sites Run Time;pose proof(reached_trans _ _ _ _ _ _ Sys Here)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof Row as(Bs & (SlotD & SlotV) & BL & BH & Lo & Ready & Stride & Outside & Miss & Sep).
assert(Old:forall b n a,retained_read_regions bs r b n ->contained_word b n a ->w2n bs<=w2n a ->memory last a=memory en a).
{ intros b n a Region Cell Low;apply(storage_suffix_word input ctxt s0 k sys en last rv bs hp a lower (retained_read_regions bs r) D Sys Here U P Hp Hi Bs Floor Low);[|exact Sites|exact Run|exact Time].
exists b,n;split;[exact Region|split;[exact Cell|]];destruct Region as[(-> & ->)|Seg];[lia|].
destruct Ready as(L & Width & Wide & Content);exact(reusable_table_contents_segments en hp _ _ _ _ Content L Wide b n Seg). }
destruct(returning_marked_heap_floor after_storage_mark en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Range:heap_in_range en).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post Qz1d.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_storage_mark,en)At eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(New:truncate_row last next r).
{ apply(widen_truncate_row last hp next r (proj1 Span));apply(truncate_row_segments en last hp r Link Dom Byte).
intros b n a Seg [Low End];destruct Ready as(L & Width & Wide & Content).
destruct(reusable_table_contents_segments en hp _ _ _ _ Content L Wide b n Seg)as(_ & _ & Fit).
apply(Old b n a (or_intror Seg)(conj Low End)). destruct Content as(_ & _ & _ & _ & _ & pos & nx & live & slots & ((Header & Nodes & Order) & Keys & Ends & _) & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia. }
exists next;split;[exact H|split;[exact Align|split;[exact Span|split;[exact New|]]]].
split;[rewrite(run_keeps_key _ _ (proj1 Qz9e5.block_pointer_after_init) (after_storage_mark,en) C eq_refl _ _ Run);exact Bs|].
split;[split;[now rewrite Dom|unfold gas_cell in *;rewrite(Old bs 80 _ (or_introl(conj eq_refl eq_refl)));[exact SlotV|unfold contained_word|];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]|].
split;[exact BL|split;[lia|split;[exact Lo|split;[exact(proj1 New)|auto]]]].
Qed.
End Qz1455.

Module Qz1456.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz183 Qzd6c Qz9fd Qz67b Qz9f7.
Open Scope N_scope.

Import Qz1445.
Import Qz50 Qzd78 Qzdb.
Lemma retained_read_row_frame {F}(s t:state 64 F) cap bo out bs r:
state_frame t=state_frame s ->retained_read_row s cap bo out bs r ->retained_read_row t cap bo out bs r.
Proof.
intros Frame (Bs & (D & W) & BL & BH & Lo & (Base & Width & Wide & Content) & Stride & Outside & Miss & Sep).
pose proof(f_equal (@memory 64 F) Frame)as Mem;change(memory t=memory s)in Mem.
pose proof(f_equal (@globals 64 F) Frame)as Gl;change(globals t=globals s)in Gl.
pose proof(f_equal (@memaddrs 64 F) Frame)as Dom;change(memaddrs t=memaddrs s)in Dom.
pose proof(f_equal (@be 64 F) Frame)as Byte;change(be t=be s)in Byte.
split;[now rewrite Gl|split;[split;[now rewrite Dom|unfold gas_cell in *;now rewrite Mem]|]].
split;[exact BL|split;[exact BH|split;[exact Lo|split;[|auto]]]].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame s t cap cap _ _ _ (table_lanes r) _ Content (N.le_refl _) Width eq_refl Dom Byte).
intros;now rewrite Mem.
Qed.
End Qz1456.

Module Qz1457.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz1a3 Qz162 Qz4c Qz63.
Import Qz159 Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import Qz70 Qz13e2 Qz3e Qza8 Qz2b8 Qzef3.
Import Qz13e3 Qz459 Qz684 Qz2ff.
Import Qz13e4.
Lemma index_norm_apart_key {F} root(start:state 64 F)a buf rec p:
mapped start ->w2n buf+64<=dimword 64 ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->
index_key_piece p ->index_norm root start a buf rec p.
Proof.
intros M Fit Away Piece s t At K R Run.
destruct(builder_key_piece_frame s t buf p Piece (path_code _ _ (proj1 M) _ _ At) K Fit Run)as(_ & Words).
apply Words;exact Away.
Qed.
Theorem fill_index_record_apart {F}(storage:bool)root(start:state 64 F)a buf rec:
mapped start ->w2n buf+64<=dimword 64 ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->w2n a+8<=w2n rec ->w2n rec+index_width storage<=dimword 64 ->
(forall (vs:list(panSem.v 64)) body ls rt en u val,
lookup_code guest_table(strlit "htab_set")vs=Some(body,(ls,rt)) ->reached root start body en ->
evaluate(body,en)=(Some(panSem.Return val),u) ->memory u a=memory en a) ->
index_ret root start a buf rec(index_fields storage).
Proof.
intros M Buffer Key Old Fit Setter;destruct storage;cbn [index_width] in Fit;
cbn [index_fields allocated_index_fields function_body guestFn_idx_start_account guestFn_idx_start_storage body].
all:repeat first[apply index_ret_seq;[reflexivity|reflexivity|reflexivity| |]|apply index_norm_seq;[reflexivity|reflexivity| |]|
apply index_norm_if|apply index_return|
solve[apply(index_norm_apart_key root start a buf rec _ M Buffer Key);unfold index_key_piece;auto 6]|
solve[apply(index_norm_set root start a buf rec M Setter)]|
solve[eapply(index_norm_store root start a buf rec _ M Old Fit 0);lia]|
solve[eapply(index_norm_store root start a buf rec _ M Old Fit 8);lia]|
solve[eapply(index_norm_store root start a buf rec _ M Old Fit 16);lia]|
solve[eapply index_norm_copy;first[exact M|exact Old|exact Fit|lia];lia]|
solve[eapply index_norm_zero;first[exact M|exact Key|exact Old|exact Fit|lia]]].
all:intros st t At K R Run.
all:first[exact(index_record_zero st t rec a (path_code _ _ (proj1 M) _ _ At) R Fit Old Run)|
eapply(index_record_copy st t rec _ a (path_code _ _ (proj1 M) _ _ At) R Fit Old);exact Run].
Qed.
End Qz1457.

Module Qz1458.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz1a3 Qz162 Qz4c Qz63.
Import Qz159 Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import Qz70 Qz13e2 Qz3e Qza8 Qz2b8 Qzef3.
Import Qz13e3 Qz459 Qz684 Qz2ff.
Import Qz13e4 Qz13e5 Qz5f7 Qz47b.
Definition index_pre_reader f:=List.In f [strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Import Qz1457 Qz13e6.
Import Qz1456.
Definition builder_read_name(storage:bool):=if storage then strlit "get_pre_tx_storage" else strlit "get_pre_tx_account".
Definition builder_read_body(storage:bool):=function_body(if storage then guestFn_get_pre_tx_storage else guestFn_get_pre_tx_account).
Definition builder_read_bind(storage:bool):=
DecCall(if storage then strlit "v" else strlit "pre")(if storage then Comb[One;One;One;One] else One)(builder_read_name storage)
(if storage then [Var Local(strlit "addr");Var Local(strlit "key")] else [Var Local(strlit "addr")])(index_record_alloc storage).
Theorem builder_after_getter {F}(storage:bool)root(start s t:state 64 F) addr buf rv:
code start=guest_table ->reached root start(builder_read_bind storage)s ->
has_word s(strlit "addr")addr ->has_word s(strlit "kb")buf ->
evaluate(builder_read_bind storage,s)=(Some(panSem.Return rv),t) ->
exists getter mid pre last val,reached root start(builder_read_body storage)getter /\
state_frame getter=state_frame s /\has_word getter(strlit "addr")addr /\
evaluate(builder_read_body storage,getter)=(Some(panSem.Return val),mid) /\
reached root start(index_record_alloc storage)pre /\state_frame pre=state_frame mid /\
has_word pre(strlit "kb")buf /\evaluate(index_record_alloc storage,pre)=(Some(panSem.Return rv),last) /\
state_frame t=state_frame last /\clock t=clock last /\clock last<=clock mid.
Proof.
intros C At Addr Buf Run;unfold builder_read_bind in At,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & val & mid & last & Args & Look & Enter & Get & Post & Tail & Exit & Cl).
assert(Time:clock last<=clock mid)by(exact(evaluate_clock _ _ _ _ Tail)).
rewrite(path_code _ _ C _ _ At)in Look.
destruct storage;cbn[builder_read_name]in Look;cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args.
- destruct(FLOOKUP(locals s)(strlit "key"))as[key|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "get_pre_tx_storage")=Some([(strlit "addr",One);(strlit "key",One)],(builder_read_body true,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
do 5 eexists;split;[exact Enter|split;[reflexivity|split;[reflexivity|split;[exact Get|split;[exact Post|split;[reflexivity|split;[|exact(conj Tail(conj Exit(conj Cl Time)))]]]]]]].
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf.
- injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_pre_tx_account")=Some([(strlit "addr",One)],(builder_read_body false,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
do 5 eexists;split;[exact Enter|split;[reflexivity|split;[reflexivity|split;[exact Get|split;[exact Post|split;[reflexivity|split;[|exact(conj Tail(conj Exit(conj Cl Time)))]]]]]]].
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf.
Qed.
End Qz1458.

Module Qz1459.
Import Qzd63 Qzdfd Qzd6b Qz67b.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qzde7.
Import Qzd77.
Import Qzdea Qzd6c Qz9e5.
Import Qz1445 Qze55 Qze1d Qze58 Qz1446.
Import Qzcfa Qz63b Qz1456 Qzf80.
Local Lemma reached_return_clock {F} root (s:state 64 F) p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply child_exit_clock;eassumption]]. Qed.
End Qz1459.

Module Qz145a.
Import Qzd63 Qzdfd Qzd6b Qz67b.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qzde7.
Import Qzd77.
Import Qzdea Qzd6c Qz9e5.
Import Qz1445 Qze55 Qze1d Qze58 Qz1446.
Import Qz1455 Qz1454 Qz1453 Qz13d7 Qzcfa Qz63b Qz1456 Qzf80.
Local Lemma reached_return_clock {F} root (s:state 64 F) p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply child_exit_clock;eassumption]]. Qed.
End Qz145a.

Module Qz145b.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz1445 Qz1446 Qzd6c Qz46 Qz9fd Qz67b Qz183 Qzdb Qz9f7 Qz162 Qzefd Qzf80 Qz657 Qz2f5 Qzcf7 Qze58 Qze20 Qze1d Qz3 Qz17 Qz1 Qz4b.
Open Scope N_scope.

Import Qze57.
Import Qz13e2 Qz39b ProtectedGlobal Qz1453 Qz70 Qzdea Qze55.
Theorem key_piece_read_index {F}(s t:state 64 F) p buf hp bs bo out r:
index_key_piece p ->mapped s ->has_word s(strlit "kb")buf ->w2n buf+64<=dimword 64 ->
retained_read_row s hp bo out bs r ->truncate_row s hp r ->heap_ptr_at s hp ->
(forall b n,retained_read_regions bs r b n ->segment_apart b n buf 64) ->
evaluate(p,s)=(None,t) ->
locals t=locals s /\heap_ptr_at t hp /\truncate_row t hp r /\retained_read_row t hp bo out bs r.
Proof.
intros Piece M K Fit Row Link H Apart Run.
destruct(builder_key_piece_frame s t buf p Piece (proj1 M) K Fit Run)as(Loc & Around).
assert(Same:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _ (routine_keeps_global_sound k 5) p _ s t _ (proj1 M) Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keep:forall b n a,retained_read_regions bs r b n ->contained_word b n a ->memory t a=memory s a).
{ intros b n a Region [Low End];specialize(Apart b n Region);unfold segment_apart in Apart;apply Around;lia. }
assert(Linked:truncate_row t hp r).
{ apply(truncate_row_segments s t hp r Link Dom Byte);intros b n a Seg Cell;exact(Keep b n a (or_intror Seg) Cell). }
split;[exact Loc|split;[unfold heap_ptr_at;now rewrite Same|split;[exact Linked|]]].
destruct Row as(Bs & (D & Old) & BL & BH & Lo & Ready & Stride & Outside & Miss & Dis).
split;[now rewrite Same|split;[split;[now rewrite Dom|unfold gas_cell in *;rewrite(Keep bs 80 _ (or_introl(conj eq_refl eq_refl)));[exact Old|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[exact BL|split;[exact BH|split;[exact Lo|split;[exact(proj1 Linked)|auto]]]].
Qed.
End Qz145b.

Module Qz145c.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz1a3 Qz162 Qz4c Qz63.
Import Qz159 Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import Qz70 Qz13e2 Qz3e Qza8 Qz2b8 Qzef3.
Import Qz13e3 Qz459 Qz684 Qz2ff.
Import Qz13e4 Qz13e5 Qz5f7 Qz47b.
Definition index_pre_reader f:=List.In f [strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Import Qz1457 Qz13e6.
Import Qz145b Qz1458 Qz1445 Qz1456 Qze1d Qz1453 Qz68d Qzdd5 Qz50 Qz67b Qz191.
Lemma index_skipped_or_returned {F} root(start s t:state 64 F)g e p ret:
reached root start(Seq(If g(panLang.Return e)Skip)p)s ->
evaluate(Seq(If g(panLang.Return e)Skip)p,s)=(Some(panSem.Return ret),t) ->
state_frame t=state_frame s \/(reached root start p s /\evaluate(p,s)=(Some(panSem.Return ret),t)).
Proof.
intros At Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(If g(panLang.Return e)Skip,s))as[[z|]u]eqn:E in Run.
- injection Run as -> ->;left;rewrite evaluate_eqn in E;cbn [evaluate_body]in E.
destruct(eval s g)as[[[test]| | ]|]in E;try discriminate E;destruct(negb _)in E;
[pose proof(return_state _ _ _ _ E)as ->;reflexivity|rewrite(evaluate_eqn Skip)in E;discriminate E].
- assert(Eq:u=s).
{ rewrite evaluate_eqn in E;cbn [evaluate_body]in E;destruct(eval s g)as[[[test]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[rewrite(evaluate_eqn(panLang.Return _))in E;cbn [evaluate_body]in E;destruct(eval s e)in E;[destruct(_<=?_)in E|];discriminate E|rewrite(evaluate_eqn Skip)in E;now injection E]. }
subst u;right;split;[exact(reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ E))|exact Run].
Qed.
Section Prefix.
Context {F:Type}(storage:bool)(root:prog 64)(start:state 64 F)(hp bs bo out:word 64)(r:Qz9fd.table_instance)(buf addr:word 64).
Definition in_index (s:state 64 F):=heap_ptr_at s hp /\truncate_row s hp r /\retained_read_row s hp bo out bs r.
Lemma in_index_frame s t:state_frame t=state_frame s ->in_index s ->in_index t.
Proof.
intros Frame(H & L & R);split;[change(heap_ptr_at(state_frame t)hp);now rewrite Frame|split;[exact(truncate_row_frame s t hp r Frame L)|exact(retained_read_row_frame s t hp bo out bs r Frame R)]].
Qed.






Context (M:mapped start)(Fit:w2n buf+64<=dimword 64)(Apart:forall b n,retained_read_regions bs r b n ->segment_apart b n buf 64).




End Prefix.
End Qz145c.

Module Qz145d.
Import Qzd63 Qzdfd Qzd6b Qz67b.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qzde7.
Import Qzd77.
Import Qzdea Qzd6c Qz9e5.
Import Qz1445 Qze55 Qze1d Qze58 Qz1446.
Import Qz1455 Qz1454 Qz1453 Qz13d7 Qzcfa Qz63b Qz1456 Qzf80.
Import Qz1458 Qz1459 Qz145a Qz13e6 Qz13e7.
Import Qz145c Qz13e5.
Definition builder_index_body(storage:bool):=function_body(if storage then guestFn_idx_start_storage else guestFn_idx_start_account).
End Qz145d.

Module Qz145e.
Import Qzd63 Qzdfd Qzd6b Qz67b.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qzde7.
Import Qzd77.
Import Qzdea Qzd6c Qz9e5.
Import Qz1445 Qze55 Qze1d Qze58 Qz1446.
Import Qz1455 Qz1454 Qz1453 Qz13d7 Qzcfa Qz1456 Qzf80.
Import Qz1458 Qz1459 Qz145a Qz13e6 Qz13e7.
Import Qz145c Qz13e5.
Import Qz145d.
Import Qz9dc Qz65a Qz5f6 Qz5f7 Qz9ff Qz63b Qz154.
Definition builder_read_layout {F}(s:state 64 F)bs bo out tab:=
exists hp r,heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\table_address r=tab /\
truncate_row s hp r /\retained_read_row s hp bo out bs r /\w2n bo+72<=w2n hp /\w2n out+48<=w2n hp.


Definition builder_change_names:=map strlit["get_code";"add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"].
End Qz145e.

Module Qz145f.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import Qz5 Qz3 Qz7e Qz2b8 Qz2b7 Qz39b Qz2f4 Qz4c1 Qz5ed Qz19d Qz5f7 Qz9dc Qz659 Qz6b8.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz654 Qz320 Qz972 Qz973 Qz31f Qz1.
Local Abbreviation getcode := (function_body guestFn_get_code).
Local Abbreviation setter := (function_body guestFn_htab_set).
Definition foreign_code_set (p:prog 64) :=
match p with Call _ f args | DecCall _ _ f args _ =>
named_setter f && negb(matches_table transaction_code args)
| _ => false end.
Definition code_lookup_family := Eval vm_compute in grow_preparation 14 [strlit "get_code"].
Definition code_lookup_member f := existsb(fun g=>bool_decide(f=g))code_lookup_family.
Example code_set_sites_checked:
forallb(excluded_entry foreign_code_set code_lookup_member)(functions guestAst)=true /\
excludes_site foreign_code_set code_lookup_member getcode=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qz145f.

Module Qz1460.
Import Qzd63 Qzdfd Qzd6b Qz67b.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qzde7.
Import Qzd77.
Import Qzdea Qzd6c.
Import Qz1445 Qze1d Qze58 Qz1446.
Import Qz1455 Qz1454 Qz1453 Qz13d7 Qzcfa Qz1456 Qzf80.
Import Qz1458 Qz1459 Qz145a Qz13e6 Qz13e7.
Import Qz145c Qz13e5.
Import Qz145d.
Import Qz9dc Qz65a Qz5f6 Qz5f7 Qz9ff Qz63b Qz154.
Import Qz145e Qz145f Qz973 Qz972 Qze55 Qzefd Qz634 Qz63d Qz5f9 Qz9e5.
Local Abbreviation body:=(function_body guestFn_get_code).





Definition builder_vector_changes := List.tl builder_change_names.
End Qz1460.

Module Qz1461.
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
Import Qz320 Qz2f4 Qz5 Qz7e Qz5f6 Qz3 Qz19d Qz1.
Import alignment.
Import list.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition balance_change_entry(p:prog 64):=match p with
|DecCall _ _ first _ (DecCall _ _ second [_;Const width;_] _)=>
bool_decide(first=strlit "bal_ensure_account") &&bool_decide(second=strlit "lst_upsert_idx") &&(w2n width=?40)
|_=>false end.
Definition calls_balance_change(f:funname):=bool_decide(f=strlit "add_balance_change").
Example balance_change_entry_checked:
forallb(declaration_origin balance_change_entry calls_balance_change)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent balance_change_entry(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem reached_balance_change_values {F}(s en:state 64 F):
code s=guest_table ->reached builder_incorporation_call s (function_body guestFn_add_balance_change)en ->
exists val,FLOOKUP(locals en)(strlit "post_balance")=Some val /\shape_of val=Comb[One;One;One;One].
Proof.
intros C At;destruct balance_change_entry_checked as(Decl & Parents).
destruct(reached_incoming balance_change_entry (fun _=>false) calls_balance_change Decl Parents builder_incorporation_call s en _ C eq_refl eq_refl At eq_refl)
as(site & caller & Visit & Edge & [Bad|(fn & args & ls & rt & Name & Here & (vals & A & Look & Tick) & ->)]);[discriminate|].
unfold calls_balance_change in Name;apply bool_decide_spec in Name;subst fn.
assert(Fn:FLOOKUP guest_table(strlit "add_balance_change")=Some([(strlit "addr",One);(strlit "idx",One);(strlit "post_balance",Comb[One;One;One;One])],(function_body guestFn_add_balance_change,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Visit),Fn in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- _|discriminate Look].
apply Bool.andb_true_iff in Shape as(_ & Sh);apply bool_decide_spec in Sh;
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;subst;clear H end.
match goal with H:list.LIST_REL _ [] _ |- _=>inversion H;subst;clear H end.
repeat match goal with H:One=shape_of ?v |- _=>destruct v as[[?]| |];try discriminate H;clear H end.
cbn in *;repeat match goal with H:One=shape_of ?v |- _=>destruct v as[[?]| |];try discriminate H;clear H end.
eexists;split;[reflexivity|symmetry;assumption].
Qed.
End Qz1461.

Module Qz1462.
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
Import Qz320 Qz2f4 Qz5 Qz7e Qz5f6 Qz3 Qz19d Qz1.
Import alignment.
Import list.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition nonce_change_entry(p:prog 64):=match p with
|DecCall _ _ first _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (While _ _) (DecCall _ _ second [_;Const width] _))))))=>
bool_decide(first=strlit "bal_ensure_account") &&bool_decide(second=strlit "lst_push") &&(w2n width=?16)
|_=>false end.
Definition calls_nonce_change(f:funname):=bool_decide(f=strlit "add_nonce_change").
Example nonce_change_entry_checked:
forallb(declaration_origin nonce_change_entry calls_nonce_change)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent nonce_change_entry(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem reached_nonce_change_values {F}(s en:state 64 F):
code s=guest_table ->reached builder_incorporation_call s (function_body guestFn_add_nonce_change)en ->
exists idx val,has_word en(strlit "idx")idx /\ has_word en(strlit "new_nonce")val.
Proof.
intros C At;destruct nonce_change_entry_checked as(Decl & Parents).
destruct(reached_incoming nonce_change_entry (fun _=>false) calls_nonce_change Decl Parents builder_incorporation_call s en _ C eq_refl eq_refl At eq_refl)
as(site & caller & Visit & Edge & [Bad|(fn & args & ls & rt & Name & Here & (vals & A & Look & Tick) & ->)]);[discriminate|].
unfold calls_nonce_change in Name;apply bool_decide_spec in Name;subst fn.
assert(Fn:FLOOKUP guest_table(strlit "add_nonce_change")=Some([(strlit "addr",One);(strlit "idx",One);(strlit "new_nonce",One)],(function_body guestFn_add_nonce_change,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Visit),Fn in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- _|discriminate Look].
apply Bool.andb_true_iff in Shape as(_ & Sh);apply bool_decide_spec in Sh;
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;subst;clear H end.
match goal with H:list.LIST_REL _ [] _ |- _=>inversion H;subst;clear H end.
repeat match goal with H:One=shape_of ?v |- _=>destruct v as[[?]| |];try discriminate H;clear H end.
cbn in *;repeat match goal with H:One=shape_of ?v |- _=>destruct v as[[?]| |];try discriminate H;clear H end.
do 2 eexists;split;reflexivity.
Qed.
End Qz1462.

Module Qz1463.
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
Import Qz320 Qz2f4 Qz5 Qz7e Qz5f6 Qz3 Qz1 Qz19d.
Import alignment.
Import list.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition code_change_entry(p:prog 64):=match p with
|DecCall _ _ first _ (DecCall _ _ second [_;Const width;_] _)=>
bool_decide(first=strlit "bal_ensure_account") &&bool_decide(second=strlit "lst_upsert_idx") &&(w2n width=?24)
|_=>false end.
Definition calls_code_change(f:funname):=bool_decide(f=strlit "add_code_change").
Example code_change_entry_checked:
forallb(declaration_origin code_change_entry calls_code_change)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent code_change_entry(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem reached_code_change_values {F}(s en:state 64 F):
code s=guest_table ->reached builder_incorporation_call s (function_body guestFn_add_code_change)en ->
exists c n,has_word en(strlit "code")c /\has_word en(strlit "code_len")n.
Proof.
intros C At;destruct code_change_entry_checked as(Decl & Parents).
destruct(reached_incoming code_change_entry (fun _=>false) calls_code_change Decl Parents builder_incorporation_call s en _ C eq_refl eq_refl At eq_refl)
as(site & caller & Visit & Edge & [Bad|(fn & args & ls & rt & Name & Here & (vals & A & Look & Tick) & ->)]);[discriminate|].
unfold calls_code_change in Name;apply bool_decide_spec in Name;subst fn.
assert(Fn:FLOOKUP guest_table(strlit "add_code_change")=Some([(strlit "addr",One);(strlit "idx",One);(strlit "code",One);(strlit "code_len",One)],(function_body guestFn_add_code_change,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Visit),Fn in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- _|discriminate Look].
apply Bool.andb_true_iff in Shape as(_ & Sh);apply bool_decide_spec in Sh;
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;subst;clear H end.
match goal with H:list.LIST_REL _ [] _ |- _=>inversion H;subst;clear H end.
repeat match goal with H:One=shape_of ?v |- _=>destruct v as[[?]| |];try discriminate H;clear H end.
cbn in *;repeat match goal with H:One=shape_of ?v |- _=>destruct v as[[?]| |];try discriminate H;clear H end.
do 2 eexists;split;reflexivity.
Qed.
End Qz1463.

Module Qz1464.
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
Import Qz320 Qz2f4 Qz5 Qz7e Qz5f6 Qz3 Qz19d Qz1.
Import alignment.
Import list.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition storage_write_entry(p:prog 64):=match p with
|DecCall _ _ first _ (Dec _ _ _ (DecCall _ _ second _ (Dec _ _ _ (Seq _ (DecCall _ _ third [_;Const width;_] _)))))=>
bool_decide(first=strlit "bal_ensure_account") &&bool_decide(second=strlit "htab_get") &&bool_decide(third=strlit "lst_upsert_idx") &&(w2n width=?40)
|_=>false end.
End Qz1464.

Module Qz1465.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz3e Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz684 Qz1a3 Qz162 Qz4c Qz63.
Import Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import list.
Import Qz142b Qz4eb Qzddd.
Import Qz142c Qz159.
Definition storage_value_fields:prog 64:=Seq(Store(increment(strlit "e")(n2w 8))(loc "new_value"))(panLang.Return(Const(n2w 0))).
Definition storage_upsert:=DecCall(strlit "e")One(strlit "lst_upsert_idx")[loc "l";Const(n2w 40);loc "idx"]storage_value_fields.
End Qz1465.

Module Qz1466.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz3e Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz684 Qz1a3 Qz162 Qz4c Qz63.
Import Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import list.
Import Qz142b Qz4eb Qzddd.
Import Qz142c.
Import Qz1465 Qz5f7 Qz684 Qz459 Qz47b Qz5ed Qz2b8.
Section Storage.
Context {F:Type}(root:prog 64)(start:state 64 F)(frame:heap_assertion)(payload:panSem.v 64).
Hypothesis Code:code start=guest_table.
Hypothesis Shape:shape_of payload=Comb[One;One;One;One].
Definition storage_prefix_function f:=List.In f [strlit "bal_ensure_account";strlit "htab_get";strlit "lst_new";strlit "htab_set"].
Hypothesis Writers:forall f (vs:list(panSem.v 64)) b ls rt en u val,storage_prefix_function f ->lookup_code guest_table f vs=Some(b,(ls,rt)) ->
reached root start b en ->evaluate(b,en)=(Some(panSem.Return val),u) ->forall a,cells frame a ->memory u a=memory en a.
Hypothesis Push:forall u v rv l idx,reached root start(function_body guestFn_lst_upsert_idx)u ->has_word u(strlit "l")l ->has_word u(strlit "idx")idx ->has_word u(strlit "esz")(n2w 40) ->
evaluate(function_body guestFn_lst_upsert_idx,u)=(Some(panSem.Return rv),v) ->upsert_cell_result u v 40 frame rv.
Definition storage_returns p:=forall(s t:state 64 F)ret,reached root start p s ->
FLOOKUP(locals s)(strlit "new_value")=Some payload ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
forall a,cells frame a ->memory t a=memory s a.




Definition storage_normal p:=forall(s t:state 64 F),reached root start p s ->evaluate(p,s)=(None,t) ->
forall a,cells frame a ->memory t a=memory s a.
Lemma storage_call dst f args:storage_prefix_function f ->storage_normal(Call(Some(local_destination dst,None))f args).
Proof.
intros Member s t At Run a O;destruct(returning_local_call s t dst f args Run)as(b & ls & rt & val & u & Entry & E & End & Loc).
assert(Enter:reached root start b(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|eapply called_run;exact Entry]).
destruct Entry as(vs & Args & Look & Tick);rewrite(path_code _ _ Code _ _ At)in Look.
exact(eq_trans(f_equal(fun x=>memory x a)End)(Writers _ _ _ _ _ _ _ _ Member Look Enter E a O)).
Qed.
Lemma storage_seq p q:storage_normal p ->storage_normal q ->storage_normal(Seq p q).
Proof.
intros P Q s t At Run a O;destruct(seq_done _ _ _ _ Run)as(u & L & R).
rewrite(Q u t (reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ L)) R a O).
exact(P s u (reached_child _ _ _ _ _ _ At (seq_left_run _ _ _)) L a O).
Qed.


Lemma storage_before p q:falls_through p=true ->framed(strlit "new_value")p=true ->storage_normal p ->storage_returns q ->storage_returns(Seq p q).
Proof.
intros Fall Fr P Q s t ret At V Run a O;destruct(returning_sequence _ _ _ _ _ Fall Run)as(u & One & Two).
rewrite(Q u t ret (reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ One)) (eq_trans(framed_sound _ _ Fr _ _ _ One Logic.I)V) Two a O).
exact(P s u (reached_child _ _ _ _ _ _ At (seq_left_run _ _ _)) One a O).
Qed.


End Storage.
End Qz1466.

Module Qz1467.
Import Qzd63 Qzdfd Qzd6b Qz67b.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qzde7.
Import Qzd77.
Import Qzdea Qzd6c.
Import Qz1445 Qze1d Qze58 Qz1446.
Import Qz1455 Qz1454 Qz1453 Qz13d7 Qzcfa Qz1456 Qzf80.
Import Qz1458 Qz1459 Qz145a Qz13e6 Qz13e7.
Import Qz145c Qz13e5.
Import Qz145d.
Import Qz9dc Qz65a Qz5f6 Qz5f7 Qz9ff Qz63b Qz154.
Import Qz145e Qz145f Qz973 Qz972 Qze55 Qzefd Qz634 Qz63d Qz5f9 Qz9e5.
Import Qz1460 Qz5dd Qz78e Qz316.
Import Qz142b Qz142c Qz142f Qz1461 Qz1462 Qz1463 Qz1464 Qz1466 Qz142a Qzfe4 Qz39b.
Local Abbreviation root:=builder_incorporation_call.





Definition builder_retained_snapshot (bs:word 64)(r:table_instance) (old:word_heap):heap_assertion.
Proof.
set(read:=fun a=>exists base n,retained_read_regions bs r base n /\contained_word base n a).
refine {|cells:=read;holds:=fun m=>forall a,read a ->m a=old a|}.
intros m m' Same H a R;exact(eq_trans(Same a R)(H a R)).
Defined.
End Qz1467.

Module Qz1468.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qzb Qz1 Qz2 Qz31 Qz6 Qz33 Qz8e Qz7b Qz17 Qz7d Qz10 Qzc Qz7c.
Open Scope N_scope.

Import Qz7e Qzbe.
Import finite_map.
Definition table_guard i upper:exp 64:=Cmp Less (Var Local i) (Var Local upper).
Lemma table_guard_order {F} (s:state 64 F) i upper x limit v :
has_word s i x -> has_word s upper limit -> eval s (table_guard i upper)=Some(ValWord v) -> v<>n2w 0 ->
signed_index x<signed_index limit.
Proof.
intros X U;unfold table_guard;cbn [eval];unfold has_word in X,U;rewrite X,U;cbn [ValWord word_cmp].
rewrite word_lt_Zs;destruct(Z.ltb_spec (Zs x) (Zs limit));intros [= <-] NZ;[|congruence].
pose proof(signed_index_Z x);pose proof(signed_index_Z limit);lia.
Qed.
Lemma signed_scan_distance_zero limit :
signed_index limit-signed_index (n2w 0)<=w2n limit.
Proof.
pose proof(signed_index_Z limit) as L;change (signed_index (n2w 0)) with (INT_MIN 64).
unfold Zs in L;destruct (N.leb_spec (INT_MIN 64) (w2n limit));lia.
Qed.
Section Scan.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variable i upper:panLang.varname.
Variable body:prog 64.
Let g:=table_guard i upper.
Let loop:=While g body.
Variable price:N.
Variable ready:state 64 F->Prop.
Hypothesis tick_ready:forall st,ready st -> ready(dec_clock st).
Hypothesis repeat_ready:forall st u,mapped st -> ready st -> evaluate(body,dec_clock st)=(None,u) -> ready u.
Hypothesis advance:nested_stride i body=Some 1.
Hypothesis preserve:nested_stride upper body=Some 0.
Lemma scan_from_header (s t:state 64 F) x bound r k :
reached root start loop s -> mapped s -> ready s -> has_word s i x -> has_word s upper bound ->
(forall st v, reached root start body st -> mapped st -> ready st -> has_word st i v -> has_word st upper bound ->
signed_index v<signed_index bound -> forall result finish j,evaluate(body,st)=(result,finish) ->
result<>Some TimeOut -> source_work statement_steps body st=Some j -> j<=price) ->
evaluate(loop,s)=(r,t) -> r<>Some TimeOut -> source_work statement_steps loop s=Some k ->
k<=statement_steps loop+(statement_steps loop+price)*(signed_index bound-signed_index x).
Proof.
intros Reach M Initial Index Upper Pay E Good W.
set (inv:=fun st:state 64 F=>fun n:N=>exists v,has_word st i v /\ has_word st upper bound /\
reached root start loop st /\ mapped st /\ ready st /\ n=signed_index bound-signed_index v).
eapply (ranked_fine_work statement_steps g body inv price);[|exists x;exact (conj Index (conj Upper (conj Reach (conj M (conj Initial eq_refl)))))|exact E|exact Good|exact W].
intros st n v res u (idx & Idx & Up & Here & Map & Ready & ->) Test NZ Fuel Run OK.
pose proof(table_guard_order _ _ _ _ _ _ Idx Up Test NZ) as Lt.
pose proof (nested_stride_sound _ _ _ advance (dec_clock st) idx Idx) as Next.
pose proof (nested_stride_sound _ _ _ preserve (dec_clock st) bound Up) as Held.
rewrite Run in Next,Held;rewrite (proj1 WORD_ADD_0) in Held.
assert (Step:signed_index (idx+n2w 1)%w=signed_index idx+1).
{ apply (signed_index_step _ 1 (signed_index bound));[exact Lt|].
assert (signed_index bound<dimword 64) by (apply N.mod_lt;discriminate);lia. }
split.
- intros j J;exact (Pay (dec_clock st) idx (reached_child _ _ _ _ _ _ Here (while_body_run _ _ _ _ Test NZ ltac:(lia))) Map (tick_ready _ Ready) Idx Up Lt res u j Run OK J).
- destruct res as [res|];[destruct res|];try solve [lia|contradiction].
all:exists (signed_index bound-signed_index(idx+n2w 1)%w);split;[rewrite Step;lia|].
all:exists (idx+n2w 1)%w;split;[exact Next|];split;[exact Held|];split;
[eapply reached_child;[exact Here|eapply while_next_run;[exact Test|exact NZ|lia|exact Run|auto]]|
split;[exact(mapped_preserved _ _ _ _ Run Map)|split;[exact(repeat_ready _ _ Map Ready Run)|reflexivity]]].
Qed.
End Scan.
End Qz1468.

Module Qz1469.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz10 Qz11 Qzc Qzb Qz3 Qz5 Qz17 Qz7b Qz7c.
Open Scope N_scope.

Import Qz5f Qzd2 Qz7d.
Import Qzd3.
Import Ast.
Import Qzd4 Qz72 Qzcf Qzce.
Import Qz1ab Qz5d Qzbc.
Local Opaque guest_table.
Import Qz1ac Qz1b1.
Import Qz1b2.
Import Qz1b3.
Import Qz28f Qz291 Qz1468 Qz289 Qz290 Qz28e Qzbe Qz31 Qz191 Qz1 Qz195 Qz186 Qz183 Qz4c Qz49 Qzdb.
Fixpoint declarations_for key (p:prog 64) : list (prog 64) :=
match p with Dec k _ _ b=>if decide(k=key) then p::declarations_for key b else declarations_for key b
| DecCall _ _ _ _ b|While _ b|Call (Some(_,Some(_,(_,b)))) _ _=>declarations_for key b
| Seq a b|If _ a b=>declarations_for key a++declarations_for key b
| _=>[] end.
Definition builder_storage_scan:=List.hd Skip (declarations_for (strlit "icap") (function_body guestFn_update_builder_from_tx)).
Definition storage_scan_body:=match builder_storage_scan with Dec _ _ _ (Dec _ _ _ (While _ b))=>b|_=>Skip end.
Definition storage_scan_guard:=table_guard (strlit "j") (strlit "icap").
Definition storage_scan_loop:=While storage_scan_guard storage_scan_body.
Example storage_scan_shape:builder_storage_scan=
Dec (strlit "icap") One (panLang.Load One (increment (strlit "inner") (n2w 24)))
(Dec (strlit "j") One (panLang.Const(n2w 0)) storage_scan_loop).
Proof. reflexivity. Qed.
Definition storage_row_quote:=counted_quote builder_calls 0 storage_scan_body.
Import Qz285 Qz7e.
Example storage_scan_checks:
(nested_stride (strlit "j") storage_scan_body,nested_stride (strlit "icap") storage_scan_body,
arena_check incorporation_effects storage_scan_body)=(Some 1,Some 0,true).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table normal_lookup builder_table incorporation_effects storage_scan_body.




Definition storage_scan_cost n count:=
statement_steps builder_storage_scan+2+(statement_steps storage_scan_loop+(statement_steps storage_scan_loop+n)*count).
Lemma read_table_count {F} (s:state 64 F) name tab pos v:
has_word s name tab -> leaf_table_slot s tab 24 pos ->
eval s (panLang.Load One (increment name (n2w 24)))=Some v -> v=ValWord pos.
Proof.
intros Tab [_ Cell] E;cbn [eval] in E;rewrite (increment_eval _ _ _ (n2w 24) Tab) in E.
cbn [ValWord mem_load mem_load_f] in E;destruct(is_wf_shape _ _) in E;try discriminate E.
destruct(classical_dec _) in E;try discriminate E;unfold gas_cell in Cell;rewrite Cell in E;injection E;auto.
Qed.
Definition bounded_count_at {F} (s:state 64 F) key limit :=
exists tab pos,has_word s key tab /\ leaf_table_slot s tab 24 pos /\ w2n pos<=limit.
End Qz1469.

Module Qz146a.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz10 Qz11 Qzc Qzb Qz3 Qz5 Qz17 Qz7b Qz7c.
Open Scope N_scope.

Import Qz5f Qzd2 Qz7d.
Import Qzd3.
Import Ast.
Import Qzd4 Qz72 Qzcf Qzce.
Import Qz1ab Qz5d Qzbc.
Local Opaque guest_table.
Import Qz1ac Qz1b1.
Import Qz1b2.
Import Qz1b3.
Import Qz28f Qz291 Qz1468 Qz289 Qz290 Qz28e Qzbe Qz31 Qz191 Qz1 Qz195 Qz186 Qz183 Qz4c Qz49.
Import Qz1469 Qz1cd Qz7e Qz285 Qz28d.
Definition inner_storage_row:=39574808182400116173612634423837770635795690903279918597762178438791.
Definition inner_storage_work := storage_scan_cost inner_storage_row (layout_capacity 32).
Definition inner_region (p:prog 64) := match p with
| Dec key _ _ _=>if decide(key=strlit "icap") then Some inner_storage_work else None
| _=>None end.
Definition account_scan_region:=List.hd Skip (declarations_for (strlit "cap") (function_body guestFn_update_builder_from_tx)).
Definition account_scan_body:=match account_scan_region with Dec _ _ _ (Dec _ _ _ (Seq (While _ b) _))=>b|_=>Skip end.
Definition storage_outer_tail:=match account_scan_region with Dec _ _ _ (Dec _ _ _ (Seq _ q))=>q|_=>Skip end.
Definition prep_storage_scan:=match storage_outer_tail with Dec _ _ _ p=>p|_=>Skip end.
Definition storage_outer_body:=match prep_storage_scan with Seq _ (Seq _ (Seq (While _ b) _))=>b|_=>Skip end.
Definition outer_guard:=table_guard (strlit "i") (strlit "cap").
Definition layout_row_quote:=region_quote inner_region (fun _ _=>None) builder_calls.
Definition scan_control b:= (nested_stride (strlit "i") b,nested_stride (strlit "cap") b,arena_check incorporation_effects b).
Example builder_outer_controls : (scan_control account_scan_body,scan_control storage_outer_body) =
((Some 1,Some 0,true),(Some 1,Some 0,true)).
Proof. vm_compute;reflexivity. Qed.
Definition table_layout_at {F} (s:state 64 F) key size stride :=
exists tab keys nodes order pos cap,has_word s key tab /\ insertion_table_layout s tab keys nodes order pos size stride cap.
Definition layout_at_site {F} root (start:state 64 F) p key size stride :=
forall st,reached root start p st -> mapped st -> guest_arenas st -> table_layout_at st key size stride.
Record builder_tables {F} root (start:state 64 F) : Prop := {
account_rows_layout:layout_at_site root start account_scan_region (strlit "aw") 20 24;
outer_rows_layout:layout_at_site root start prep_storage_scan (strlit "outer") 20 24;
inner_rows_layout:layout_at_site root start builder_storage_scan (strlit "inner") 32 32 }.

Definition count_at_site {F} root (start:state 64 F) p key limit :=
forall st,reached root start p st -> mapped st -> guest_arenas st -> bounded_count_at st key limit.
Record builder_counts {F} root (start:state 64 F) : Prop := {
account_count_bound:count_at_site root start account_scan_region (strlit "aw") (layout_capacity 24);
outer_count_bound:count_at_site root start prep_storage_scan (strlit "outer") (layout_capacity 24);
inner_count_bound:count_at_site root start builder_storage_scan (strlit "inner") (layout_capacity 32) }.









Local Opaque account_scan_body storage_outer_body region_quote inner_region inner_storage_work.







Definition account_row_work:=4971464577897956904444706464591755261817862782776706785066877.
Definition outer_row_work:=138323887874342188455935734082553391652535524425380038758746851950376662625.
End Qz146a.

Module Qz146b.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz10 Qz11 Qzc Qzb Qz3 Qz5 Qz17 Qz7b Qz7c.
Open Scope N_scope.

Import Qz5f Qzd2 Qz7d.
Import Qzd3.
Import Ast.
Import Qzd4 Qz72 Qzcf Qzce.
Import Qz1ab Qz5d Qzbc.
Local Opaque guest_table.
Import Qz1ac Qz1b1.
Import Qz1b2.
Import Qz1b3.
Import Qz28f Qz291 Qz1468 Qz289 Qz290 Qz28e Qzbe Qz31 Qz191 Qz1 Qz195 Qz186 Qz183 Qz4c Qz49.
Import Qz1469 Qz1cd Qz7e Qz285 Qz28d.
Import Qz146a Qz7a8.
Definition outer_scan_cost row limit b :=statement_steps (While outer_guard b)+(statement_steps (While outer_guard b)+row)*limit.
Lemma scan_then_tail {F} root (start s:state 64 F) b q pos row last limit :
scan_control b=(Some 1,Some 0,true) ->
contextual_budget (reached_ordered root start) b row -> contextual_budget (reached_ordered root start) q last ->
reached root start (Seq (While outer_guard b) q) s -> mapped s -> guest_arenas s ->
has_word s (strlit "i") (n2w 0) -> has_word s (strlit "cap") pos -> w2n pos<=limit ->
work_at s (Seq (While outer_guard b) q) (1+(outer_scan_cost row limit b+last)).
Proof.
intros Check Body Tail R M A Zero Upper Fit.
set (loop:=While outer_guard b).
assert (S:arena_check incorporation_effects b=true) by exact (f_equal snd Check).
pose proof (arena_check_sound _ (@incorporation_effects_sound F) b S) as Effect.
apply seq_work_after.
- intros r t k Run Good W;unfold outer_scan_cost.
eapply N.le_trans;[|apply N.add_le_mono_l,N.mul_le_mono_l;exact (N.le_trans _ _ _ (signed_scan_distance_zero pos) Fit)].
eapply (@scan_from_header F root start (strlit "i") (strlit "cap") b row (@guest_arenas F)).
+ intros;assumption.
+ intros st u Map Ordered B;exact (Effect (dec_clock st) u None Map Ordered B I).
+ exact (f_equal (fun x=>fst(fst x)) Check).
+ exact (f_equal (fun x=>snd(fst x)) Check).
+ exact (reached_child _ _ _ _ _ _ R (seq_left_run _ _ _)).
+ exact M.
+ exact A.
+ exact Zero.
+ exact Upper.
+ intros st v Rc Map Ordered _ _ _ r' t' j;exact (Body st r' t' j (conj Rc Ordered) Map).
+ exact Run.
+ exact Good.
+ exact W.
- intros u Run r t k;apply (Tail u r t k);[split|exact(mapped_preserved _ _ _ _ Run M)].
+ exact(reached_child _ _ _ _ _ _ R (seq_right_run _ _ _ _ Run)).
+ exact(while_arenas _ _ Effect s u None M A Run I).
Qed.
Definition builder_exit:prog 64:=panLang.Return (panLang.Const(n2w 0)).
Definition table_length_arg key:exp 64:=panLang.Load One (increment key (n2w 24)).
Definition set_outer_count:prog 64:=Assign Local (strlit "cap") (table_length_arg (strlit "outer")).
Definition reset_outer_index:prog 64:=Assign Local (strlit "i") (panLang.Const(n2w 0)).
Definition outer_scan_end:=Seq (While outer_guard storage_outer_body) builder_exit.
Example prep_shape:prep_storage_scan=Seq set_outer_count (Seq reset_outer_index outer_scan_end).
Proof. reflexivity. Qed.
Definition storage_prep_work:=1+(statement_steps set_outer_count+
(1+(statement_steps reset_outer_index+(1+(outer_scan_cost outer_row_work (layout_capacity 24) storage_outer_body+statement_steps builder_exit))))).
Local Opaque guest_table incorporation_effects storage_outer_body account_scan_body.
Local Opaque storage_row_quote layout_row_quote inner_storage_row outer_row_work account_row_work.
Lemma builder_exit_bound {F} root (start:state 64 F):
contextual_budget (reached_ordered root start) builder_exit (statement_steps builder_exit).
Proof. intros s r t k _ _ _ _ W;rewrite source_work_unfold in W;cbn [builder_exit work_layer] in W;injection W as <-;reflexivity. Qed.
End Qz146b.

Module Qz146c.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz10 Qz11 Qzc Qzb Qz3 Qz5 Qz17 Qz7b Qz7c.
Open Scope N_scope.

Import Qz5f Qzd2 Qz7d.
Import Qzd3.
Import Ast.
Import Qzd4 Qz72 Qzcf Qzce.
Import Qz1ab Qz5d Qzbc.
Local Opaque guest_table.
Import Qz1ac Qz1b1.
Import Qz1b2.
Import Qz1b3.
Import Qz28f Qz291 Qz1468 Qz289 Qz290 Qz28e Qzbe Qz31 Qz191 Qz1 Qz195 Qz186 Qz183 Qz4c Qz49.
Import Qz1469 Qz1cd Qz7e Qz285 Qz28d.
Import Qz146a Qz7a8.
Import Qz146b Qz292.
Definition outer_table_arg:exp 64:=panLang.Load One (Op asm.Add [Var Global(strlit "ts");panLang.Const(n2w 32)]).
Example storage_tail_shape: storage_outer_tail=Dec (strlit "outer") One outer_table_arg prep_storage_scan.
Proof. reflexivity. Qed.
Definition storage_tail_cost:=statement_steps storage_outer_tail+storage_prep_work.


Definition after_account_count := Dec (strlit "i") One (panLang.Const(n2w 0)) (Seq (While outer_guard account_scan_body) storage_outer_tail).
Example account_scan_shape:account_scan_region=Dec (strlit "cap") One (table_length_arg (strlit "aw")) after_account_count.
Proof. reflexivity. Qed.


Local Opaque layout_row_quote account_scan_body account_row_work region_quote storage_tail_cost.


Definition account_table_arg:exp 64:=panLang.Load One (Op asm.Add [Var Global(strlit "ts");panLang.Const(n2w 16)]).
Definition builder_after_index:=Dec (strlit "aw") One account_table_arg account_scan_region.
Definition builder_program:=function_body guestFn_update_builder_from_tx.
Example builder_entry_shape:builder_program=Dec (strlit "idx") One (Var Global(strlit "bal_index")) builder_after_index.
Proof. reflexivity. Qed.
End Qz146c.

Module Qz146d.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz653 Qz4c1 Qz195 Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz65c Qz1 Qz1a3 Qzdb Qz431.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_merge_tx_into_block).
Import asm.
Import Qz13d9 Qz687 Qz183 Qzd74 Qz7f Qz4bf.
Import Qz1437 Qz659 Qz5f7 Qz8c Qz464 Qz9b4.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1438 Qz143d Qz6b0 Qz889 Qzd74 Qz67b Qz46 Qz2a0 Qz8c Qz2f5.
Import Qz146a Qz146b Qz146c Qz49 Qz191 Qz3d Qz1469 Qz9dc Qz65c.
Import Qz50.
Lemma empty_builder_storage_frame {F}(s t:state 64 F)tx tab rv:
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->leaf_table_slot s tx 32 tab ->
gas_cell s tab 24=Word(n2w 0) ->evaluate(storage_outer_tail,s)=(Some(panSem.Return rv),t) ->
state_frame t=state_frame s.
Proof.
intros Ts Slot Count Run;rewrite storage_tail_shape in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & Prep & ->).
change(eval s(field_load "ts" 32)=Some v)in Read;rewrite(field_load_value s "ts" tx 32 tab Ts Slot)in Read;injection Read as <-.
rewrite prep_shape in Prep.
destruct(returning_sequence set_outer_count _ _ _ _ eq_refl Prep)as(mid & AssignCap & Tail).
rewrite evaluate_eqn in AssignCap;cbn [set_outer_count evaluate_body]in AssignCap.
lazymatch type of AssignCap with context[eval ?st ?exp]=>destruct(eval st exp)as[c|]eqn:LoadedValue;[|discriminate AssignCap];
assert(O:has_word st(strlit "outer")tab)by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)end.
unfold table_length_arg in LoadedValue;cbn[eval]in LoadedValue;rewrite(increment_eval _ _ _ (n2w 24) O)in LoadedValue.
change(mem_load One (tab+n2w 24)%w (memaddrs s)(memory s)(structs s)=Some c)in LoadedValue.
cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue].
unfold gas_cell in Count;cbn[set_var set_locals memory]in LoadedValue;rewrite Count in LoadedValue;injection LoadedValue as <-.
destruct(is_valid_value _ _ _ _)in AssignCap;[injection AssignCap as <-|discriminate AssignCap].
destruct(returning_sequence reset_outer_index _ _ _ _ eq_refl Tail)as(last & Reset & Finish).
rewrite evaluate_eqn in Reset;cbn[reset_outer_index evaluate_body eval]in Reset;destruct(is_valid_value _ _ _ _)in Reset;[injection Reset as <-|discriminate Reset].
unfold outer_scan_end in Finish;rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish;rewrite fix_clock_evaluate in Finish.
rewrite(evaluate_eqn(While _ _))in Finish;cbn[evaluate_body outer_guard Qz1468.table_guard eval set_var set_locals locals]in Finish;rewrite !FLOOKUP_UPDATE in Finish;cbn[negb]in Finish.
rewrite evaluate_eqn in Finish;injection Finish as _ <-;reflexivity.
Qed.
End Qz146d.

Module Qz146e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qzde0 Qzde2 Qz8c Qz7f Qzdb.
Import Qzde3 Qz684 Qz7.
Import Qzde4 Qzd70 Qzde1 Qz464 Qz51 Qz60 Qza12.
Import Qzde5 Qzcfa Qz9b7 Qz9ff Qz1a3 Qz995.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation keyexp:=(Var Local(strlit "addr"):exp 64).
Local Abbreviation one:=(Const(n2w 1):exp 64).
Lemma withdraw_record_read {F}(s t:state 64 F)bo arr idx w addr rv:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M W Lo Hi A Run;destruct(returning_sequence(withdrawal_write_call BlockRead keyexp one)_ s t rv eq_refl Run)as(u & SetIt & End).
apply(tables_at_frame u t _ _ _ _ (direct_return_frame _ _ _ _ End));exact(withdraw_write_return s u bo arr idx w BlockRead keyexp one addr(n2w 1) M W Lo Hi A eq_refl SetIt).
Qed.
Theorem withdraw_optional_tables {F}(s t:state 64 F)bo arr idx w addr rv:
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->withdrawal_tables en bo arr idx w ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->withdrawal_tables last bo arr idx w) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M W Lo Hi A Witness Run.
destruct(returning_sequence(mark_read_call 8 "addr") _ s t rv eq_refl Run)as(u & Mark & Tail).
pose proof(withdraw_write_return s u bo arr idx w TransactionRead keyexp one addr(n2w 1) M W Lo Hi A eq_refl Mark)as U.
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Mark);exact A).
assert(Here:reached opt s (after_account_mark opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(mapped_preserved _ _ _ _ Mark M)as Mu.
destruct(optional_tail_reached_or_mark _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact(tables_at_frame u t _ _ _ _ Frame U).
- assert(Mm:mapped m)by(change(mapped(state_frame m));rewrite Frame;exact Mu).
pose proof(withdraw_write_return m z bo arr idx w TransactionRead keyexp one addr(n2w 1) Mm (tables_at_frame u m _ _ _ _ Frame U)Lo Hi Key eq_refl Again)as Zt.
assert(Az:has_word z(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Again);exact Key).
pose proof(mapped_preserved _ _ _ _ Again Mm)as Mz.
destruct(block_lookup_frame_reached_read _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ exact(tables_at_frame z t _ _ _ _(eq_trans Final Same)Zt).
+ assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mz).
pose proof(withdraw_record_read en f bo arr idx w addr r Me (tables_at_frame z en _ _ _ _ Entry Zt) Lo Hi Ae Record)as Ft.
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact(tables_at_frame last t _ _ _ _(eq_trans Final Last)(Witness before last v Visit(tables_at_frame f before _ _ _ _ Exit Ft)End Time)).
Qed.
End Qz146e.

Module Qz146f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz436 Qz9e5.
Import Qz9ed Qzca7 Qz5eb Qz5ea Qz9e6 Qz46b Qz9e2 Qz46c Qz2a0.
Import Qzcea Qzce9 Qz9be Qz9bc Qz5d6 Qz9bf Qz99b Qzc97.
Local Opaque functions keeps_key Qz2f5.entry_ok after_fork_routine forallb.
Import Qzcec Qz9e3 Qz890 Qzaea.
Import Qzd18 Qzd56 Qzd27 Qz29d.
Theorem output_nibble_order input ctxt s0 k out p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out p u ->allocated_before_block u nibble_key 64.
Proof.
intros D start At Later;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct output_init_after_tail as(Closed & Good & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Good Bad At)as(q & st & K & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_nibble input ctxt s0 k st D Reach)as(bs & ptr & B & P & Fit).
pose proof(reached_trans _ _ _ _ _ _ Sub Later)as Full;pose proof(path_code _ _ C _ _ Reach)as Cs.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Full));exact B|split;[rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ Cs Stable Full));exact P|exact Fit]].
Qed.
End Qz146f.

Module Qz1470.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qzde0 Qzde2 Qz8c Qz7f Qzdb.
Import Qzde3 Qz684 Qz7.
Import Qzde4 Qzd70 Qzde1 Qz464 Qz51 Qz60 Qza12.
Import Qzde5 Qzcfa Qz9b7 Qz9ff Qz1a3 Qz995.
Import Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qzd52.
Import SourceSemantics.
Import Qz9e3.
Import Qzde6 Qz146e Qz146f Qz29d Qz22.
Local Opaque guestAst guest_table.
Theorem output_withdrawal_optional input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account_optional)s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->withdrawal_tables t bo arr idx w.
Proof.
intros D start Out Site St Order Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
apply(withdraw_optional_tables s t bo arr idx w addr rv (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) St Lo Hi A);[|exact Run].
intros en last v Here W End Ct;pose proof(reached_trans _ _ _ _ _ _ Site Here)as Visit.
destruct(output_nibble_order input ctxt s0 k out _ en D Out Visit)as(bs & nib & B & Nib & Above).
pose proof W as(hp & a & d & e & H & Al & Top & Sk & J & Cap & Bs & _);rewrite Bs in B;injection B as <-.
exact(withdrawal_witness_tables input ctxt s0 k en last bo arr idx w nib lower v D (reached_trans _ _ _ _ _ _ Out Visit)W Order Nib Above U P End ltac:(lia)).
Qed.
End Qz1470.

Module Qz1471.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qzde0 Qzde2 Qz8c Qz7f Qzdb.
Import Qzde3 Qz684 Qz7.
Import Qzde4 Qzd70 Qzde1 Qz464 Qz51 Qz60 Qza12.
Import Qzde5 Qzcfa Qz9b7 Qz9ff Qz1a3 Qz995.
Import Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qzd52.
Import SourceSemantics.
Import Qz9e3.
Import Qzae9 Qz510.
Definition empty_account_family (f:mlstring):=existsb(fun g=>bool_decide(f=strlit g))["acct_empty";"acct_new";"alloc";"trap_with"].
Example empty_withdrawal_globals:forallb(fun k=>forallb(Qz2f5.entry_ok k empty_account_family)(functions guestAst)&&keeps_key k empty_account_family empty_sender_call)withdrawal_globals=true.
Proof. vm_compute;reflexivity. Qed.
Theorem withdrawal_empty_account {F}(start s t:state 64 F)bo arr idx w:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start empty_sender_call s ->
withdrawal_tables s bo arr idx w ->evaluate(empty_sender_call,s)=(None,t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M Base Site St Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp & a & d & e & Hp & Al & Hi & Sk & J & Cap & Bs & Ts & Low & Key & Past & Gap & Fit & Floor & Bgap & Btend & Lr & Lw & Ls & End & _).
assert(Range:heap_in_range s).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post Qz1d.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(empty_sender_call,s)Site eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(next & Pt & _ & Top & Align).
destruct(returning_local_call s t (Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc & ls & rt & rv & z & (vs & Args & Look & Nz) & Body & Frame & L).
rewrite(proj1 Ms)in Look;destruct(tx_heap_env_sound(w2n hp)(strlit "acct_empty") eq_refl vs pc ls rt Look (dec_clock s) z _ Ms ltac:(exists hp;split;[exact Hp|lia]) Body)as(other & Pn & Size & Bound).
assert(Pt':heap_ptr_at t other)by(change(heap_ptr_at(state_frame t)other);rewrite Frame;exact Pn).
unfold heap_ptr_at in Pt';rewrite Pt in Pt';injection Pt' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(tables_across_journal_frame s t bo arr idx w hp next St Hp Pt Align (conj Size Bound));try assumption.
- intros key In;pose proof empty_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All key In);apply andb_true_iff in All as(OK & Check);exact(run_keeps_key _ _ OK (_,s)(proj1 Ms) Check _ _ Run).
- intros x Old _;apply(empty_sender_call_frame s t hp Ms Hp Hi Run);lia.
Qed.
End Qz1471.

Module Qz1472.
Import alist.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qza18 Qza19 Qza1c Qz4b Qz162 Qz3c Qz1b.
Import Qzd4c Qzb24 Qz2a0 Qz46 Qzd01 Qz9f3 Qzcf6 Qz1.
Import Qz1a2 Qzd4d Qz183 Qzd50 Qzd1e Qzd23 Qz9bd Qzd09 Qz9f2 Qzcf3 Qzcf4 Qz1d Qz7e Qz19d Qz8c Qz9b4 Qz2ff Qzd53.
Import Qzd54 Qzd55 Qzd24 Qz9f6.
Lemma request_output_same {F}(s t:state 64 F) bo arr idx:
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
request_output_state s bo arr idx ->request_output_state t bo arr idx.
Proof.
intros W G D B (hp & buf & bs & tab & H & Sk & Lo & Gap & Fields & Rows).
exists hp,buf,bs,tab;split;[unfold heap_ptr_at;rewrite G;exact H|split;[rewrite G;exact Sk|split;[exact Lo|split;[exact Gap|split]]]].
- exact(output_fields_same s t bo _ _ G W D Fields).
- apply(block_middle_frame s t hp bs tab _ Rows);try assumption;intros;now rewrite ?G,?W.
Qed.


Lemma request_output_append {F}(s t:state 64 F)bo arr idx rv:
mapped s ->request_output_state s bo arr idx ->w2n idx<8 ->
evaluate(function_body guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
request_output_state t bo arr (idx+n2w 1)%w.
Proof.
intros M (hp & buf & bs & tab & H & Sk & Lo & Gap & (B & BoEnd & (old & Ptr & Fit & Hi) & Fields) & Rows) Count Run.
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(Fields 56 arr (or_introl eq_refl))as(_ & A).
destruct(Fields 64 idx (or_intror(or_introl eq_refl)))as(_ & I).
destruct(append_returns_scalar_length s t rv Run)as(len & Len).
destruct(returning_append_owned s t hp bo arr idx bs tab (request_output_regions buf bo arr) len rv M H Hi Len B A I ltac:(lia) Fit Count
(or_intror(or_introl(conj eq_refl eq_refl))) (or_intror(or_intror(conj eq_refl eq_refl))) Rows Run)as(next & Hp & Size & G & Inc & Addr & Kept).
exists next,buf,bs,tab;split;[exact Hp|split;[rewrite G,FLOOKUP_UPDATE;exact Sk|split;[exact Lo|split;[exact Gap|split;[|exact Kept]]]]].
split;[rewrite G,FLOOKUP_UPDATE;exact B|split;[exact BoEnd|split;[exists next;split;[exact Hp|lia]|]]].
intros j v [E|[E|[]]];inversion E;subst;split;first [lia|assumption].
Qed.
End Qz1472.

Module Qz1473.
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
Import Qz14f Qza4 Qzc Qz10 Qz91 Qzd2 Qz14b Qz15b Qz153 Qz15c Qz7f Qzdb.
Import Qz15f Qz684 Qz191 Qz2a0 Qz17 Qz51 Qz2f5.
Definition deposit_offset k (off:N):exp 64:=if off=?0 then Var Local(strlit k) else Op Add[Var Local(strlit k);Const(n2w off)].
Definition deposit_chunks:list(N*N*N):=[(0,192,48);(48,288,32);(80,352,8);(88,416,96);(184,544,8)].
Definition copy_deposit_chunk (chunk:N*N*N):prog 64:=let '(dst,src,len):=chunk in
copy_call (deposit_offset "out" dst)(deposit_offset "data" src)(Const(n2w len)).
Definition deposit_copies chunks:prog 64:=List.fold_right (fun c q=>Seq(copy_deposit_chunk c)q)(panLang.Return(Const(n2w 0)))chunks.
Lemma eval_deposit_offset {F}(s:state 64 F)k off base:
has_word s(strlit k)base ->eval s(deposit_offset k off)=Some(ValWord(base+n2w off)%w).
Proof.
intros V;unfold deposit_offset;destruct(off=?0)eqn:E.
- apply N.eqb_eq in E;subst;rewrite(proj1 WORD_ADD_0);exact V.
- cbn[eval extra.OPT_MMAP];unfold has_word in V;rewrite V;change(Some(ValWord(base+(n2w off+n2w 0))%w)=Some(ValWord(base+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem deposit_copies_frame {F} chunks (s t:state 64 F)out rv:
Forall(fun c:N*N*N=>fst(fst c)<192 /\fst(fst c)+snd c<=192)chunks ->
code s=guest_table ->has_word s(strlit "out")out ->w2n out+192<=dimword 64 ->
evaluate(deposit_copies chunks,s)=(Some(panSem.Return rv),t) ->unchanged_around_bytes s t (w2n out)192.
Proof.
intros Valid;revert s;induction Valid as[|[[dst src] len] more Fits All IH];intros s C Out Room Run.
- change(evaluate(panLang.Return(Const(n2w 0)),s)=(Some(panSem.Return rv),t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;injection Run as _ <-;unfold unchanged_around_bytes;intros;reflexivity.
- cbn[fst snd]in Fits.
destruct(returning_sequence (copy_deposit_chunk(dst,src,len))(deposit_copies more) s t rv eq_refl Run)as(u & Copy & Tail).
assert(Off:w2n(out+n2w dst)%w=w2n out+dst).
{ apply frame_slot_offset;lia. }
destruct(Qz15f.copy_call_range s u (deposit_offset "out" dst)(deposit_offset "data" src)(Const(n2w len)) _ len C (eval_deposit_offset s "out" dst out Out) eq_refl
ltac:(change(dimword 64)with 18446744073709551616;lia) ltac:(rewrite Off;lia) Copy)as(L & Write).
pose proof(IH u (eq_trans(evaluate_code_invariant _ _ _ _ Copy)C) ltac:(unfold has_word;rewrite L;exact Out) Room Tail)as Rest.
intros a Away;rewrite Rest by exact Away;apply Write;rewrite Off;destruct Away;[left|right];lia.
Qed.
End Qz1473.

Module Qz1474.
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
Import Qz14f Qza4 Qzc Qz10 Qz91 Qzd2 Qz14b Qz15b Qz153 Qz15c Qzdb.
Import Qz1473 Qz17e Qz93 Qz464 Qz51 Qz3e Qz7f Qzdd5 Qz7e Qz19d Qza12 Qz63 Qz159 Qz162 Qz4b Qz2a0 Qz50.
Definition deposit_effect {F}(s t:state 64 F)(out:word 64):=globals t=globals s /\unchanged_around_bytes s t(w2n out)192.
Definition deposit_phase (p:prog 64):=forall F(s t:state 64 F)hp out rv,code s=guest_table ->heap_ptr_at s hp ->
has_word s(strlit "mark")hp ->has_word s(strlit "out")out ->w2n out+192<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return rv),t) ->deposit_effect s t out.
Lemma deposit_effect_transport {F}(s t u z:state 64 F)out:
memory_globals u=memory_globals s ->memory_globals t=memory_globals z ->deposit_effect u z out ->deposit_effect s t out.
Proof. intros A B(G & W);injection A as Mu Gu;injection B as Mt Gt;split;[congruence|intros a L;rewrite Mt,<-Mu;exact(W a L)]. Qed.
Lemma deposit_phase_seq p q:arithmetic_read_only(arithmetic_reader 8)p=true ->
framed(strlit "mark")p=true ->framed(strlit "out")p=true ->deposit_phase q ->deposit_phase(Seq p q).
Proof.
intros Read Mark Output Tail F s t hp out rv C H K O Room Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,s))as[[r|]u]eqn:Left;pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8)p Read s u _ C Left)as Data.
- injection Run as -> <-;injection Data as Mu Gu;split;[exact Gu|intros a _;rewrite Mu;reflexivity].
- apply(deposit_effect_transport s t u t out Data eq_refl);apply(Tail F u t hp out rv (eq_trans(evaluate_code_invariant _ _ _ _ Left)C)).
+ unfold heap_ptr_at;rewrite(f_equal snd Data:globals u=globals s);exact H.
+ unfold has_word;rewrite(framed_sound _ _ Mark _ _ _ Left Logic.I);exact K.
+ unfold has_word;rewrite(framed_sound _ _ Output _ _ _ Left Logic.I);exact O.
+ exact Room.
+ exact Run.
Qed.
Lemma deposit_phase_dec key sh e q:key<>strlit "mark" ->key<>strlit "out" ->deposit_phase q ->deposit_phase(Dec key sh e q).
Proof.
intros X Y Tail F s t hp out rv C H K O Room Run.
destruct(returning_declaration_frame _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(v & last & At & Body & Close).
apply(deposit_effect_transport s t (set_var key v s) last out eq_refl (f_equal (@memory_globals F) Close)).
apply(Tail F (set_var key v s) last hp out rv C H);try assumption;unfold has_word,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma deposit_phase_bind key sh f args q:key<>strlit "mark" ->key<>strlit "out" ->arithmetic_reader 8 f=true ->
deposit_phase q ->deposit_phase(DecCall key sh f args q).
Proof.
intros X Y Allowed Tail F s t hp out rv C H K O Room Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & v & z & last & Args & Look & Call & Body & ->).
rewrite C in Look;pose proof(arithmetic_reader_sound 8 f Allowed vs pc ls rt Look (set_locals ls(dec_clock s)) z _ C Call)as Data.
set(mid:=set_var key v(set_locals(locals s)z))in *.
assert(M:memory_globals mid=memory_globals s)by exact Data.
apply(deposit_effect_transport s _ mid last out M eq_refl).
apply(Tail F mid last hp out rv (eq_trans(evaluate_code_invariant _ _ _ _ Call)C)).
- unfold heap_ptr_at;rewrite(f_equal snd M:globals mid=globals s);exact H.
- unfold mid,has_word,set_var;cbn[ set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold mid,has_word,set_var;cbn[ set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- exact Room.
- exact Body.
Qed.
End Qz1474.

Module Qz1475.
Import alist.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qza19 Qza1c Qz4b Qz162 Qz1b.
Import Qzd4c Qzb24 Qzd01 Qz9f3 Qz1.
Import Qz1a2 Qzd4d Qz183 Qzd50 Qzd1e Qzd23 Qz9bd Qzd09 Qz9f2 Qzcf3 Qzcf4 Qz1d Qz7e Qz19d Qz8c Qz9b4 Qz2ff Qzd53.
Import Qzd54 Qzd55 Qz9f6.
Import Qzd6d Qz46 Qzdb Qzd24 Qzcf6.
Import Qzddc Qza18 Qz15f Qz159 Qz3c Qz2a0 Qz93 Qz14f Qz684.

Import Qz1474.
Import Qz6aa Qz3e Qza12 Qza18 Qz3c Qzddc Qz159 Qz19d Qz1a3.
Import Qz50 Qz1d Qz465 Qz8c Qz9ff Qz461 Qz464 Qz51 Qz1472 Qzd55.
Section ReturningOutput.
Context {F}(start:state 64 F) (lower:N)(bo arr idx:word 64).
Local Abbreviation root:=Qz1d.entry_call.
Local Abbreviation output s:=(request_output_state s bo arr idx).














End ReturningOutput.
End Qz1475.

Module Qz1476.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qzde0 Qzde2 Qz8c Qz7f Qzdb.
Import Qzde3 Qz684 Qz7.
Import Qzde4 Qzd70 Qzde1 Qz464 Qz51 Qz60 Qza12.
Import Qzde5 Qzcfa Qz9b7 Qz9ff Qz1a3 Qz995.
Import Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qzd52.
Import SourceSemantics.
Import Qz9e3.
Import Qzde6 Qz146e Qz146f Qz29d Qz22.
Local Opaque guestAst guest_table.
Import Qz1470 Qz1471 Qzae9 Qzc2c.
Theorem output_withdrawal_account input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account)s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->withdrawal_tables t bo arr idx w.
Proof.
intros D start Out Site W Order Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite get_account_shape in Run,Site.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Z:withdrawal_tables z bo arr idx w).
{ apply(output_withdrawal_optional input ctxt s0 k out en z bo arr idx w addr lower v D Out Here (tables_at_frame s en _ _ _ _ eq_refl W) Order Lo Hi eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(tables_at_frame z b _ _ _ _ eq_refl Z)as B.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
apply(tables_at_frame mid t _ _ _ _(eq_trans Exit(direct_return_frame _ _ _ _ End))).
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact B].
assert(E:reached output_init out empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
exact(withdrawal_empty_account start b mid bo arr idx w M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Out E)B Call).
Qed.
End Qz1476.

Module Qz1477.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qzde0 Qzde2 Qz8c Qz7f Qzdb.
Import Qzde3 Qz684 Qz7.
Import Qzde4 Qzd70 Qzde1 Qz464 Qz51 Qz60 Qza12.
Lemma withdraw_empty_destroy {F}(s t:state 64 F)bo arr idx w ret:mapped s ->withdrawal_tables s bo arr idx w ->
evaluate(function_body guestFn_destroy_storage,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M S Run;pose proof(destroy_storage_empty_frame s t ret M(withdrawal_tables_empty _ _ _ _ _ S)Run)as Data;injection Data as Mem Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);exact(withdrawal_tables_same bo arr idx w s t Mem Gl D B S).
Qed.
Lemma withdrawal_destroy_account {F}(s t:state 64 F)bo arr idx w addr ret:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M S Lo Hi A Run.
destruct(returning_sequence(withdraw_call(strlit "destroy_storage")[Var Local(strlit "addr")]) _ s t ret eq_refl Run)as(u & Clear & Rest).
destruct(withdraw_unary s u (strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(function_body guestFn_destroy_storage) addr (proj1 M)ltac:(vm_compute;reflexivity) A Clear)as(en & fin & v & E & Key & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
pose proof(tables_at_frame fin u _ _ _ _ Exit(withdraw_empty_destroy en fin bo arr idx w v Me(tables_at_frame s en _ _ _ _ Entry S)E))as U.
assert(Ku:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Clear);exact A).
destruct(returning_sequence(withdraw_call(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)]) _ u t ret eq_refl Rest)as(z & SetIt & End).
apply(tables_at_frame z t _ _ _ _(direct_return_frame _ _ _ _ End));exact(set_account_call_tables u z bo arr idx w addr(n2w 1)(Var Local(strlit "addr"))(Const(n2w 1)) (mapped_preserved _ _ _ _ Clear M)U Lo Hi Ku eq_refl SetIt).
Qed.
Theorem withdrawal_commit_tables {F}(s t:state 64 F)bo arr idx w addr val ret:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M S Lo Hi A V Run;destruct(returning_sequence(withdraw_call(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")]) _ s t ret eq_refl Run)as(u & Write & Rest).
pose proof(set_account_call_tables s u bo arr idx w addr val (Var Local(strlit "addr"))(Var Local(strlit "a")) M S Lo Hi A V Write)as U.
pose proof(mapped_preserved _ _ _ _ Write M)as Mu.
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Write);exact A).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Rest)as(vs & pc & ls & sh & v & mid & last & Args & L & Call & Tail & ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Up:withdrawal_tables b bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w u b Mem G D B U)).
assert(Ab:has_word b(strlit "addr")addr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q b last ret eq_refl Tail)as(z & Test & End)end.
change(withdrawal_tables last bo arr idx w);apply(tables_at_frame z last _ _ _ _(direct_return_frame _ _ _ _ End)).
destruct(if_or_skip _ _ _ _ Test)as[(bit & _ & _ & Destroy)| ->];[|exact Up].
destruct(withdraw_unary b z (strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(function_body guestFn_destroy_account)addr (proj1 Mb)ltac:(vm_compute;reflexivity) Ab Destroy)as(en & fin & v0 & E & Addr & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mb).
exact(tables_at_frame fin z _ _ _ _ Exit(withdrawal_destroy_account en fin bo arr idx w addr v0 Me(tables_at_frame b en _ _ _ _ Entry Up)Lo Hi Addr E)).
Qed.
End Qz1477.

Module Qz1478.
Import alist.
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
Import Qz7f Qz5 Qz3 Qz1 Qz2a0 Qz17 Qz63 Qz46 Qz162 Qz4b Qz3c Qz2ff Qzddc Qz684 Qz109a Qzc2c Qz50 Qz464 Qzddd Qzd55 Qz1472 Qz1475 Qz7e Qz19d Qz1d Qz1a2.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz109b.
Lemma copied_account_call {F}(s t:state 64 F)hp:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(account_copy_call,s)=(None,t) ->
has_word t(strlit "a")hp /\w2n hp+56<=w2n(heap_next hp(n2w 56))<=w2n heap_limit /\deposit_heap_frame s t hp(heap_next hp(n2w 56)).
Proof. exact(fresh_account_copy_call s t hp). Qed.
End Qz1478.

Module Qz1479.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qzde0 Qzde2 Qz8c Qz7f Qzdb.
Import Qzde3 Qz684 Qz7.
Import Qzde4 Qzd70 Qzde1 Qz464 Qz51 Qz60 Qza12.
Import Qzde5 Qzcfa Qz9b7 Qz9ff Qz1a3 Qz995.
Import Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qzd52.
Import SourceSemantics.
Import Qz9e3.
Import Qzde6 Qz146e Qz146f Qz29d Qz22.
Local Opaque guestAst guest_table.
Import Qz1470 Qz1471 Qzae9 Qzc2c.
Import Qzddc Qza18 Qz15f Qz159 Qz3c Qz2a0 Qz17e Qz93 Qz14f Qz684.

Import Qz2a0 Qz15f Qz4b.
Import Qz109a Qza12 Qzc2c Qz50 Qz464 Qzddd Qzd55 Qz1472 Qz1475 Qz63 Qz7e Qz4be Qzd24.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz1476 Qz1477 Qz1478 Qz4d.
Theorem output_withdrawal_credit input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out credit_body s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->withdrawal_tables t bo arr idx w.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & ret & z & fin & A & L & Enter & Look & Next & Rest & End & Cfin).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold has_word in Akey;rewrite Akey in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
change(evaluate(after_account_lookup,b)=(Some(panSem.Return rv),fin))in Rest.
change(reached output_init out after_account_lookup b)in Next.

assert(Zs:withdrawal_tables z bo arr idx w).
{ apply(output_withdrawal_account input ctxt s0 k out _ z bo arr idx w addr lower ret D Out Enter (tables_at_frame s _ _ _ _ _ eq_refl Input) Order Lo HiKey eq_refl U P Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
pose proof(tables_at_frame z b _ _ _ _ eq_refl Zs)as State.
pose proof State as(hp & block_arrays & read_arrays & write_arrays & H & Al & Hi & _).
destruct(returning_sequence account_copy_call after_account_copy b fin rv eq_refl Rest)as(u & Copy & Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(copied_account_call b u hp Mb H Hi Copy)as(Ac & Range & Fr).
assert(AtU:reached output_init out after_account_copy u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ AtU Add)as(args & add & l & sh & nb & sum & post & Args & Lk & SumAt & Plus & St & Rem & Finish & Cpost).
pose proof(return_bind_width _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ Mo AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "u256_add") ltac:(vm_compute;reflexivity) args add l sh Lk en sum _ (proj1 Mu) Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in * end.
assert(Word:has_word st(strlit "a")hp)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returning_sequence (Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))commit_balance st post rv eq_refl Rem)as(mid & StoreRun & After).
assert(AtMid:reached output_init out commit_balance mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(copied_balance_store st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(heap_next hp(n2w 56)));lia) StoreRun)as(Gm & Keep).
assert(Fm:deposit_heap_frame b mid hp(heap_next hp(n2w 56))).
{ destruct Fr as(G & W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du & _ & Bu & _);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds & _ & Bs & _);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm & _ & Bm & _).
assert(Sm:withdrawal_tables mid bo arr idx w).
{ destruct Fm as(G & Old);apply(tables_across_journal_frame b mid bo arr idx w hp(heap_next hp(n2w 56)) State H).
- unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity.
- unfold heap_next;apply aligned_align.
- lia.
- intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[withdrawal_globals List.map List.In]in In;intuition discriminate|reflexivity].
- rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du.
- rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu.
- intros x Before _;exact(Old x Before). }
assert(Kb:has_word b(strlit "addr")addr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(returning_local_call b u (Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0 & ls0 & rt0 & val0 & f0 & _ & _ & _ & Loc).
assert(Ku:has_word u(strlit "addr")addr)by(unfold has_word;rewrite Loc;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:has_word st(strlit "addr")addr)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(store_keeps_bindings _ _ _ _ StoreRun))as Lmid.
destruct(returning_sequence(withdraw_call(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")]) _ mid post rv eq_refl After)as(n & Commit & R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(withdraw_binary mid n (strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a")) commit_body addr hp (proj1 Mm)ltac:(vm_compute;reflexivity) ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en & f & v & Ev & K & Val & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mm).
exact(tables_at_frame f t _ _ _ _(eq_trans End(eq_trans Finish(eq_trans(direct_return_frame _ _ _ _ R)Exit)))(withdrawal_commit_tables en f bo arr idx w addr hp v Me(tables_at_frame mid en _ _ _ _ Entry Sm)Lo HiKey K Val Ev)).
Qed.
End Qz1479.

Module Qz147a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qzde0 Qzde2 Qz8c Qz7f Qzdb.
Import Qzde3 Qz684 Qz7.
Import Qzde4 Qzd70 Qzde1 Qz464 Qz51 Qz60 Qza12.
Import Qz8cb Qz359 Qz1b.
Lemma withdraw_reset_count {F}(s t:state 64 F)bo arr idx w:
withdrawal_tables s bo arr idx w ->evaluate(Assign Global(strlit "journal_n")(Const(n2w 0)),s)=(None,t) ->withdrawal_tables t bo arr idx w.
Proof.
intros S Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as <-|discriminate Run].
pose proof S as(hp & a & d & e & H & Al & Hi & _).
apply(tables_across_journal_frame s _ bo arr idx w hp hp S H);try solve[exact Al|lia|reflexivity|intros;reflexivity].
- unfold heap_ptr_at;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact H.
- intros k In;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst k;cbv[withdrawal_globals List.map List.In]in In;intuition discriminate|reflexivity].
- intros x Old Away;reflexivity.
Qed.
Lemma normal_arithmetic_bind {F} root(start s t:state 64 F)key sh f args q:
code s=guest_table ->arithmetic_reader 8 f=true ->reached root start (DecCall key sh f args q)s ->
evaluate(DecCall key sh f args q,s)=(None,t) ->exists v en last,reached root start q en /\locals en=locals(set_var key v s) /\
evaluate(q,en)=(None,last) /\memory en=memory s /\globals en=globals s /\memaddrs en=memaddrs s /\be en=be s /\state_frame t=state_frame last /\clock t=clock last.
Proof.
intros C Read Site Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run];destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0)eqn:Nz;[discriminate Run|apply N.eqb_neq in Nz];rewrite fix_clock_evaluate in Run.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]mid]eqn:Get;[destruct r|];try discriminate Run.
destruct(_ && _)%bool eqn:Sh;[apply andb_true_iff in Sh as[Sh Rt];apply bool_decide_spec in Sh,Rt|discriminate Run].
set(en:=set_var key v(set_locals(locals s)mid))in *;destruct(evaluate(q,en))as[r last]eqn:Tail;injection Run as -> <-.
exists v,en,last;split;[eapply reached_child;[exact Site|eapply continuation_run;[exists vs;exact(conj A(conj L Nz))|exact Get|exact Sh|exact Rt]]|].
split;[reflexivity|split;[exact Tail|]].
rewrite C in L;pose proof(arithmetic_reader_sound 8 f Read vs pc ls rt L (set_locals ls(dec_clock s))mid _ C Get)as Data.
destruct(evaluate_invariants _ _ _ _ Get)as(D & _ & B & _).
injection Data as Mem G;exact(conj Mem(conj G(conj D(conj B(conj eq_refl eq_refl))))).
Qed.
End Qz147a.

Module Qz147b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qzde0 Qzde2 Qz8c Qz7f Qzdb.
Import Qzde3 Qz684 Qz7.
Import Qzde4 Qzd70 Qzde1 Qz464 Qz51 Qz60 Qza12.
Import Qzde5 Qzcfa Qz9b7 Qz9ff Qz1a3 Qz995.
Import Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qzd52.
Import SourceSemantics.
Import Qz9e3.
Import Qzde6 Qz146e Qz146f Qz29d Qz22.
Local Opaque guestAst guest_table.
Import Qz1470 Qz1471 Qzae9 Qzc2c.
Import Qzddc Qza18 Qz15f Qz159 Qz3c Qz2a0 Qz17e Qz93 Qz14f Qz684.

Import Qz2a0 Qz15f Qz4b.
Import Qz109a Qza12 Qzc2c Qz50 Qz464 Qzddd Qzd55 Qz1472 Qz1475 Qz63 Qz7e Qz4be Qzd24.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz1476 Qz1477 Qz1478 Qz4d.
Import Qz9b4 Qz1479 Qz3d Qz7f9 Qz7f Qz191.
Import alist.
Definition withdrawal_row_address rows j:=(indexed_word rows(n2w j)44+n2w 16)%w.
Lemma withdrawal_row_in_input (rows bs:word 64) j count:
sourceBase<=w2n rows ->w2n rows+44*count<=w2n bs ->j<count ->
sourceBase<=w2n(withdrawal_row_address rows j) /\w2n(withdrawal_row_address rows j)+27<=w2n bs.
Proof.
intros Start Span Active;pose proof(w2n_lt bs)as Max.
assert(J:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w,N.mod_small;lia).
assert(Product:w2n(n2w j*n2w 44:word 64)%w=j*44)by(unfold word_mul;rewrite w2n_n2w,J;change(w2n(n2w 44:word 64))with 44;rewrite N.mod_small;lia).
unfold withdrawal_row_address,indexed_word;rewrite frame_slot_offset by(unfold word_add;rewrite w2n_n2w,Product,N.mod_small;lia).
unfold word_add;rewrite w2n_n2w,Product,N.mod_small;lia.
Qed.
Definition withdraw_credit_call:=withdraw_call(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")].
Theorem actual_row_credit input ctxt s0 k out s t bo arr idx w rows j count lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out withdraw_credit_call s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->
has_word s(strlit "w")(indexed_word rows(n2w j)44) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(withdraw_credit_call,s)=(None,t) ->lower<=clock t ->withdrawal_tables t bo arr idx w.
Proof.
intros D start Out Site State Order Lo Size Active Row U P Run Time.
assert(Code:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=guest_table)by(exact(path_code _ _ Code _ _(reached_trans _ _ _ _ _ _ Out Site))).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & v & z & Args & L & Body & _ & ->).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(increment_eval s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Path:reached output_init out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,withdraw_call;apply called_run with(rt:=One);exists [ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(returned_discard_has_clock _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin & End).
change(withdrawal_tables z bo arr idx w);exact(output_withdrawal_credit input ctxt s0 k out en z bo arr idx w addr lower v D Out Path(tables_at_frame s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P Body Time).
Qed.
End Qz147b.

Module Qz147c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qzde0 Qzde2 Qz8c Qz7f Qzdb.
Import Qzde3 Qz684 Qz7.
Import Qzde4 Qzd70 Qzde1 Qz464 Qz51 Qz60 Qza12.
Import Qzde5 Qzcfa Qz9b7 Qz9ff Qz1a3 Qz995.
Import Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qzd52.
Import SourceSemantics.
Import Qz9e3.
Import Qzde6 Qz146e Qz146f Qz29d Qz22.
Local Opaque guestAst guest_table.
Import Qz1470 Qz1471 Qzae9 Qzc2c.
Import Qzddc Qza18 Qz15f Qz159 Qz3c Qz2a0 Qz17e Qz93 Qz14f Qz684.

Import Qz2a0 Qz15f Qz4b.
Import Qz109a Qza12 Qzc2c Qz50 Qz464 Qzddd Qzd55 Qz1472 Qz1475 Qz63 Qz7e Qz4be Qzd24.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz1476 Qz1477 Qz1478 Qz4d.
Import Qz9b4 Qz1479 Qz3d Qz7f9 Qz7f Qz191.
Import alist.
Import Qz147a Qz147b Qz359 Qz1b Qz31.
Definition withdrawal_iteration:=match function_body guestFn_process_withdrawals with Seq _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ p)_))))=>p|_=>Skip end.
Definition withdrawal_guard:=Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "nwd")):exp 64.
Theorem withdrawal_iteration_tables input ctxt s0 k out s t bo arr idx w rows j n lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out withdrawal_iteration s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->
has_word s(strlit "wd")rows ->has_word s(strlit "i")(n2w j) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(withdrawal_iteration,s)=(None,t) ->lower<=clock t ->withdrawal_tables t bo arr idx w.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(normal_reached_decl _ _ _ _ _ _ _ _ Site Run)as(raw & u & V & A1 & B1 & ->).
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(indexed_eval s _ _ _ _ 44 Rows Iw)in V;injection V as <-.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ A1 B1)as(amt & z & _ & A2 & B2 & ->).
lazymatch type of B2 with evaluate(_,?entry_state)=_=>set(b:=entry_state)in * end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out A2))).
destruct(normal_arithmetic_bind _ _ _ _ _ _ (strlit "u256_mul") _ _ (proj1 Mb) ltac:(vm_compute;reflexivity) A2 B2)
as(v & en & last & A3 & L & B3 & Mem & G & Dom & Byte & Exit & Clock).
destruct(seq_done _ _ _ _ B3)as(mid & Credit & Rest).
assert(R:has_word en(strlit "w")(indexed_word rows(n2w j)44)).
{ unfold has_word;rewrite L;unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(We:withdrawal_tables en bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w b en Mem G Dom Byte (tables_at_frame s b _ _ _ _ eq_refl W))).
assert(Cut:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);change(lower<=clock z)in Time;lia).
assert(At:reached output_init out withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(actual_row_credit input ctxt s0 k out en mid bo arr idx w rows j n lower D Out At We Order Lo Span Live R U P Credit Cut)as Mid.
destruct(seq_done _ _ _ _ Rest)as(after & Clear & Inc).
pose proof(withdraw_reset_count mid after bo arr idx w Mid Clear)as Cl.
assert(F:state_frame last=state_frame after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as <-;reflexivity|discriminate Inc]. }
apply(tables_at_frame last _ _ _ _ _ Exit);exact(tables_at_frame after last _ _ _ _ F Cl).
Qed.
End Qz147c.

Module Qz147d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz436 Qz9e5.
Import Qz9ed Qzca7 Qz5eb Qz5ea Qz9e6 Qz46b Qz9e2 Qz46c Qz2a0.
Import Qzcea Qzce9 Qz9be Qz9bc Qz5d6 Qz9bf Qz99b Qzc97.
Local Opaque functions keeps_key Qz2f5.entry_ok after_fork_routine forallb.
Import Qzcec Qz9e3 Qz890 Qzaea.
Import Qzd18 Qzd56 Qzd27 Qz29d.
Import Qzd06 Qzd74 Qzd57 Qzd5c.
Theorem initialized_output_storage_order input ctxt s0 k out p s bs buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out p s ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)sk_key=Some(ValWord buf) ->w2n bs+168<=w2n buf.
Proof.
intros D start At Later B K;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct output_init_after_tail as(Closed & Good & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Good Bad At)as(q & st & Mark & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ C Reach Mark)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_storage_key_table input ctxt s0 k st D Reach)as(key & Sk & owner & tab & Bs & Slot & Low & Gap & Fit & Empty).
pose proof(reached_trans _ _ _ _ _ _ Sub Later)as Full;pose proof(path_code _ _ C _ _ Reach)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & All & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Full)),Bs in B;injection B as <-.
rewrite(proj2(reached_keeps_key _ _ All _ _ _ _ Cs Stable Full)),Sk in K;injection K as <-;lia.
Qed.
Corollary withdrawal_block_before_output input ctxt s0 k out p s bo arr idx w:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out p s ->withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo.
Proof.
intros D start At Later(hp & a & d & e & H & Al & Hi & Sk & J & Cap & Bs & Ts & Low & Key & Past & _).
pose proof(initialized_output_storage_order input ctxt s0 k out p s _ _ D At Later Bs Sk);lia.
Qed.
End Qz147d.

Module Qz147e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437 Qz684.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qzdb Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzddb.
Theorem withdrawal_set_owned_word {F}(s t:state 64 F)bo arr idx w dest key val ret b n cell:
mapped s ->withdrawal_tables s bo arr idx w ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
withdrawal_owned w bo arr b n ->contained_word b n cell ->memory t cell=memory s cell.
Proof.
intros M State Select Low High T K V Run Owned Inside.
pose proof State as(hp & a & d & e & Hp & Al & Fit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gr).
assert(Sel:exists arrays,List.In (address_table dest arrays)(withdrawal_table_list w a d e)).
{ destruct Select as[->|[->| ->]];[exists a|exists d|exists e];cbn[withdrawal_table_list List.In];auto. }
destruct Sel as(arrays & In);set(tab:=address_table dest arrays)in *.
assert(G:instance_group s hp(withdrawal_owned w bo arr)[tab])by(eapply same_table_members;[intros q [<-|[]];exact In|exact Gr]).
pose proof(withdrawal_set_bounds s bo arr idx w hp State Hp)as Bounds.
destruct(insert_in_table_group s t hp (withdrawal_owned w bo arr) tab [] key val ret G ltac:(intros q []) Bounds
ltac:(intros x Read;destruct(withdrawal_key_segment w bo arr key Low High x Read)as(ptr & len & O & C);exists ptr,len;split;[left;exact O|exact C])
ltac:(change(w2n key+20<=dimword 64);pose proof(w2n_lt(w_bs w));lia) Hp Al Fit M T K V Run)
as(stop & new & H & A & Range & Group & Frame).
exact(Frame b n cell (or_introl Owned) Inside).
Qed.
Corollary withdrawal_set_before_block {F}(s t:state 64 F)bo arr idx w dest key val ret cell:
mapped s ->withdrawal_tables s bo arr idx w ->(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->memory t cell=memory s cell.
Proof.
intros M W Dest Low High T K V Run Base End.
apply(withdrawal_set_owned_word s t bo arr idx w dest key val ret (n2w sourceBase)(w2n(w_bs w)-sourceBase)cell M W Dest Low High T K V Run).
- unfold withdrawal_owned,withdrawal_regions;auto 8.
- unfold contained_word;change(w2n(n2w sourceBase:word 64))with 2701131776;change sourceBase with 2701131776 in *;lia.
Qed.
Import Qzde3 Qz8c.
Lemma withdrawal_read_mark_older_word {F}(s t:state 64 F)bo arr idx w f key v addr val cell:
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(withdrawal_write_call f key v,s)=(None,t) ->
f<>TransactionWrite ->sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->memory t cell=memory s cell.
Proof.
intros M W Lo End K V Run IsRead Base Before;pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(writer_field f)=Some(ValWord(writer_table w f)))by(destruct f;first[eapply withdrawal_field_value;[exact Bs|exact Bslot]|eapply withdrawal_field_value;[exact Ts|exact Rd]|eapply withdrawal_field_value;[exact Ts|exact Wr]]).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:writer_table w f=w_bt w \/writer_table w f=w_rd w \/writer_table w f=w_wr w)by(destruct f;cbn;auto).
change(memory z cell=memory en cell);destruct f;[| |contradiction];
exact(withdrawal_set_before_block en z bo arr idx w _ addr val rv cell M S D Lo End eq_refl eq_refl eq_refl Body Base Before).
Qed.
End Qz147e.

Module Qz147f.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz66d Qz17 Qz5 Qz3 Qz1 Qz162 Qzc2d Qz4b Qz9fd Qz67b Qz9f7 Qz39b.
Open Scope N_scope.
Theorem set_before_instance {F}(s t:state 64 F)hp r key value ret:
instance_ready s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
112<=w2n key ->w2n key+table_bytes r+7<=w2n(table_address r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall cell,88<=w2n cell ->w2n cell+8<=w2n(table_address r) ->memory t cell=memory s cell.
Proof.
intros Ready H Al Lim Low High M T K V Run.
set(tab:=table_address r)in *.
set(prefix:=fun(b:word 64)(n:N)=>b=n2w 88 /\n=w2n tab-88).
assert(Base:w2n(n2w 88:word 64)=88)by reflexivity.
assert(End:w2n tab+88<=w2n hp)by(exact(proj2(instance_span s hp r tab 88 Ready (or_introl(conj eq_refl eq_refl))))).
assert(G:instance_group s hp prefix[r]).
{ split;[intros q[<-|[]];split;[exact Ready|]|intros p q[<-|[]][<-|[]] Ne;contradiction].
intros b n c k(-> & ->) Seg;left;destruct(instance_span s hp r c k Ready Seg);unfold tab in *;lia. }
destruct(insert_in_table_group s t hp prefix r [] key value ret G ltac:(intros q [])
ltac:(intros b n (-> & ->);lia)
ltac:(intros cell(j & Bound & ->);exists(n2w 88),(w2n tab-88);split;[left;split;reflexivity|];
unfold contained_word;rewrite(query_cell_address key (table_bytes r) j)by(pose proof(w2n_lt tab);lia);lia)
ltac:(pose proof(w2n_lt tab);lia) H Al Lim M T K V Run)as(stop & updated & _ & _ & _ & _ & Keep).
intros cell L R;apply(Keep (n2w 88)(w2n tab-88) cell);[left;split;reflexivity|unfold contained_word;lia].
Qed.
End Qz147f.
