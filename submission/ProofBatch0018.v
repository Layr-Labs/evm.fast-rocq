From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0007 ProofBatch0006 ProofBatch0008 ProofBatch0010 ProofBatch0014 ProofBatch0011 ProofBatch0005 ProofBatch0001 ProofBatch0002 ProofBatch0017 ProofBatch0004 ProofBatch0013 ProofBatch0012 ProofBatch0009.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast GasLimit.
From Galette.HOL.src.list.src.list Require extra.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.

Module Qz240.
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
Import Qz7 Qz1 Qz3 Qz7d Qzfe Qzd2 Qzc Qz17 Qz5 Qzb Qzce Qz107 Qz14b Qzd4 Qz7b Qz9 Qza Qz14d Qz2 Qz7c Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz1cb Qz1cc Qz1ca Qzd3 Qz173 Qz14c Qz170 Qzbc.
Import Qz1ce.
Import Qz1d8 Qz1f Qzcf Qz23 Qz1e.
Import list.

Import Qz1d9 Qz30 Qz58 Qz1ce Qz7e.
Import Qz236 Qz23b Qzbe.
Import Qz23c Qz8d Qz34 Qz72.
Import Qz23e Qz23d Qz235 Qz23f.
Definition block_deps:=List.map strlit ["lst_new";"htab_new";"bal_init";"state_fresh_tx";"track_ancestor_access";"add_to_bloom";"logs_bloom";"validate_block_access_list_gas_limit";"max"].
Definition block_prices:=fold_left add_with_ticks block_deps validation_prices.
Definition outside_price f:=match normal_lookup block_prices f with Some n=>Some n|None=>payload_fixed f end.
Import Qz1c7.
Definition block_calls:=List.map strlit ["process_unchecked_system_transaction";"process_withdrawals";"process_general_purpose_requests";"build_block_access_list_rlp";"validate_block_access_list_gas_limit";"compute_state_root";"build_mpt_indexed"].
Definition loop_name:=strlit "$transaction_loop".
Definition block_sites:=List.map strlit ["process_unchecked_system_transaction";"process_unchecked_system_transaction";"$transaction_loop";"process_withdrawals";"process_general_purpose_requests";"build_block_access_list_rlp";"validate_block_access_list_gas_limit";"compute_state_root";"build_mpt_indexed";"build_mpt_indexed";"build_mpt_indexed"].
Definition block_fixed:=370039900350725829049161433898367866962774903232904086765344000339461.
Definition outside_symbol f:=if existsb (fun k=>bool_decide(f=k)) block_calls then Some(0,[f]) else option_map static_cost(outside_price f).
Definition outside_env (cost:mlstring->N) f:=if existsb (fun k=>bool_decide(f=k)) block_calls then Some(cost f) else outside_price f.
Definition block_work_quote cost:=normal_quote_using (fun _ _=>Some(cost loop_name)) (outside_env cost) block_body.
Definition block_work_total cost:=open_value cost (block_fixed,block_sites).
Lemma block_structure:symbolic_loop_quote (fun _ _=>Some(0,[loop_name])) outside_symbol block_body=Some(block_fixed,block_sites).
Proof. vm_compute;reflexivity. Qed.
Lemma named_quote cost f:quoted_by cost (Some(0,[f])) (Some(cost f)).
Proof. intros t [= <-];unfold open_value;cbn [fst snd map fold_right];rewrite N.add_0_r;reflexivity. Qed.
Theorem block_calculation cost:block_work_quote cost=Some(block_work_total cost).
Proof.
refine(symbolic_loop_correct _ _ _ _ _ _ _ _ _ block_structure).
- intros;apply named_quote.
- intro f;unfold outside_symbol,outside_env;destruct(existsb _ _);[apply named_quote|apply static_quoted].
Qed.
Lemma outside_price_sound {F}:@normal_env F outside_price.
Proof.
assert(Env:@normal_env F (normal_lookup block_prices)).
{ exact(fold_selected add_with_ticks (fun m=>@normal_env F (normal_lookup m)) block_deps
(fun a b H _=>add_with_ticks_sound a b H) block_deps validation_prices (fun b H=>H) validation_prices_sound). }
intros f args p sh n D;unfold outside_price;destruct(normal_lookup block_prices f) eqn:P;[intros [= <-];exact(Env _ _ _ _ _ D P)|exact(payload_fixed_sound _ _ _ _ _ D)].
Qed.
Local Opaque outside_price.
Definition block_callees {F} root (start:state 64 F) cost:=forall f args p sh,List.In f block_calls ->
FLOOKUP guest_table f=Some(args,(p,sh)) ->reached_budget root start p (cost f).
Theorem reached_block_work {F} root (start:state 64 F) cost:
block_callees root start cost -> reached_budget root start tx_loop (4+cost loop_name) ->
reached_budget root start block_body (block_work_total cost).
Proof.
intros Calls Loop;refine(reached_quote_with_loops root start (fun _ _=>Some(cost loop_name)) (outside_env cost) _ block_body _ _ (block_calculation cost)).
- intros f ps p sh n D;unfold outside_env;destruct(existsb (fun k=>bool_decide(f=k)) block_calls) eqn:H.
+ intros [= <-];apply existsb_exists in H as (k & Mem & Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+ intro Q;apply everywhere_reached;exact(outside_price_sound _ _ _ _ _ D Q).
- unfold block_body,function_body;cbn [guestFn_execute_block body reached_loops].
repeat apply conj;try exact I;intros extra H;apply (f_equal (fun o:option N=>match o with Some n=>n|None=>0 end)) in H;cbn beta iota in H;subst extra;exact Loop.
Qed.
End Qz240.

Module Qz241.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qz1a2 Qz195 Qz191 Qz49 Qze6 Qz1 Qz7e Qz3 Qz48 Qz58 Qzd7.
Open Scope N_scope.
Definition intrinsic_body:=function_body guestFn_calculate_intrinsic_cost.











(** The block meter only consumes the floor of a successful calculation. *)
End Qz241.

Module Qz242.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1a2 Qz19b Qz195 Qz191 Qz7e Qz1 Qz49 Qza5 Qz3 Qz5 Qzdb Qz194.
Open Scope N_scope.

Definition returned_gas off : exp 64 := panLang.Load One (increment (strlit "out") (n2w off)).
Definition gross_used := sub (sub (loc "gas") (returned_gas 0)) (returned_gas 56).
Definition gross_tail := match declaration_named (strlit "used_before_refund") tx_body with
| Some(Dec _ _ _ tail)=>tail | _=>Skip end.
Definition gross_decl := Dec (strlit "used_before_refund") One gross_used gross_tail.









Import Qz192 Qz193 Qz63.






(** A returning transaction supplies the gas-row operands. A caller threading
    the two block counters need only identify their previous values here. *)
End Qz242.

Module Qz243.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz241 Qze6 Qz1a2 Qz195 Qz191 Qz19b Qz7e Qz1a3 Qz3 Qz5 Qzd7 Qz194.
Open Scope N_scope.
Definition validate_body:=function_body guestFn_validate_transaction.
Definition validate_tail:=match validate_body with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition return_mark (p:prog 64):=match p with panLang.Return _=>true|_=>false end.








Import Qz242 Qz193 Qz192 Qz49 Qz63 Qz1 Qza5.
Import extra.
Import Qzdb.
End Qz243.

Module Qz244.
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
Definition funded_site_prices (update digest cap:N) (other:mlstring->N) f:=
if bool_decide(f=loop_name) then row_fixed*16667+cap
else if bool_decide(f=strlit "build_mpt_indexed") then trie_fine_work update digest else other f.
End Qz244.

Module Qz245.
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
Import Qz7 Qz1 Qz3 Qz7d Qzfe Qzd2 Qzc Qz17 Qz5 Qzb Qzce Qz107 Qz14b Qzd4 Qz7b Qz9 Qza Qz14d Qz2 Qz7c Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz1cb Qz1cc Qz1ca Qzd3 Qz173 Qz14c Qz170 Qzbc.
Import Qz1ce.
Import Qz1d8 Qz1f Qzcf Qz23 Qz1e.
Import list.

Import Qz1d9 Qz30 Qz58 Qz1ce Qz7e.
Import Qz236 Qz23b Qzbe.
Import Qz23c Qz8d Qz34 Qz72.
Import Qz23e Qz23d Qz235 Qz23f.
Import Qz1bc.
Definition system_helpers:=List.map strlit ["htab_new";"state_fresh_tx";"te_new";"msg_new";"is_zero_bytes";"ld_be64";"extract_deposit_data";"requests_append";"scratch_release";"frame_mem_release"].
Definition system_table:=fold_left add_with_ticks system_helpers Qz1bc.access_leaf_table.
Definition system_lookup:=normal_lookup system_table.
Definition request_extra:=counted_loop_extra system_lookup 2.
Definition named_system (allowed:list mlstring) f:=if existsb(fun k=>bool_decide(f=k)) allowed then Some(0,[f])
else option_map static_cost(system_lookup f).
Definition priced_system (allowed:list mlstring) cost f:=if existsb(fun k=>bool_decide(f=k)) allowed then Some(cost f) else system_lookup f.
Definition request_shape allowed fn:=open_loop_quote request_extra (named_system allowed) (function_body fn).
Definition raw_sites:=List.map strlit ["process_message_call";"incorporate_tx_into_block"].
Definition check_sites:=[strlit "process_unchecked_system_transaction"].
Definition general_sites:=[strlit "process_checked_system_transaction"].
Definition raw_fixed:=4971464577897956904325267353802505861108327783672033485668820.
Definition check_fixed:=4971464577897956904325267353802505861108327783663026656286374.
Definition general_fixed:=1242866154889606434550655056883688600822341367964948145268068.
Lemma raw_quote:request_shape raw_sites guestFn_process_unchecked_system_transaction=Some(raw_fixed,raw_sites).
Proof. vm_compute;reflexivity. Qed.
Lemma checked_quote:request_shape check_sites guestFn_process_checked_system_transaction=Some(check_fixed,check_sites).
Proof. vm_compute;reflexivity. Qed.
Lemma general_quote:request_shape general_sites guestFn_process_general_purpose_requests=
Some(general_fixed,List.repeat (strlit "process_checked_system_transaction") 4).
Proof. vm_compute;reflexivity. Qed.
Lemma system_lookup_sound {F}:@normal_env F system_lookup.
Proof.
exact(fold_selected add_with_ticks (fun m=>@normal_env F (normal_lookup m)) system_helpers
(fun a b H _=>add_with_ticks_sound a b H) system_helpers Qz1bc.access_leaf_table (fun b H=>H) Qz1bc.access_leaf_table_sound).
Qed.
Lemma request_checks {F} p:@loop_obligations request_extra F p.
Proof.
revert p;fix IH 1;intro p;destruct p;cbn [loop_obligations];try exact I;try solve[split;apply IH|apply IH].
- intros extra Q;unfold request_extra in Q;cbn [counted_loop_extra] in Q.
destruct(normal_quote_using _ system_lookup p) as [n|] eqn:B;[|discriminate].
exact(terminating_iteration_price _ _ _ _ Q (counted_quote_sound _ 1 system_lookup_sound _ _ B)).
- destruct o as [[dst [[tag [v handler]]|]]|];try exact I;apply IH.
Qed.
Local Opaque system_lookup.
Definition system_callees {F} root (start:state 64 F) allowed cost:=forall f args p sh,
List.In f allowed ->FLOOKUP guest_table f=Some(args,(p,sh)) ->reached_budget root start p (cost f).
Theorem priced_system_work {F} root (start:state 64 F) allowed cost fn profile:
system_callees root start allowed cost -> request_shape allowed fn=Some profile ->
reached_budget root start (function_body fn) (open_value cost profile).
Proof.
intros Calls Q;refine(reached_quote_sound root start request_extra (priced_system allowed cost) _ _ _ (request_checks _) _).
- intros f args p sh n D;unfold priced_system;destruct(existsb _ allowed) eqn:E.
+ intros [= <-];apply existsb_exists in E as (k & Mem & Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+ intro V;apply everywhere_reached;exact(system_lookup_sound _ _ _ _ _ D V).
- refine(open_loop_correct _ _ _ _ _ _ _ Q);intro f;unfold named_system,priced_system.
destruct(existsb _ allowed);[|apply static_quoted].
intros x [= <-];unfold open_value;cbn [fst snd map fold_right];rewrite N.add_0_r;reflexivity.
Qed.
Definition raw_work message merge:=raw_fixed+message+merge.
Definition checked_work message merge:=check_fixed+raw_work message merge.
Definition general_work message merge:=general_fixed+4*checked_work message merge.
Ltac use_decl D fn body args result H:=
let L:=fresh in assert(L:FLOOKUP guest_table (strlit fn)=Some(args,(function_body body,result))) by(vm_compute;reflexivity);
rewrite L in D;injection D as _ <- _;exact H.
Lemma raw_system_work {F} root (start:state 64 F) message merge:
reached_budget root start (function_body guestFn_process_message_call) message ->
reached_budget root start (function_body guestFn_incorporate_tx_into_block) merge ->
reached_budget root start (function_body guestFn_process_unchecked_system_transaction) (raw_work message merge).
Proof.
intros M B;set(cost:=fun f=>if bool_decide(f=strlit "process_message_call") then message else merge).
assert(Env:system_callees root start raw_sites cost).
{ intros f ps p sh Mem D;change (strlit "process_message_call"=f \/strlit "incorporate_tx_into_block"=f \/ False) in Mem.
destruct Mem as [<-|[<-|[]]].
- change (reached_budget root start p message);use_decl D "process_message_call" guestFn_process_message_call [(strlit "msg",One)] One M.
- change (reached_budget root start p merge);use_decl D "incorporate_tx_into_block" guestFn_incorporate_tx_into_block (@nil (mlstring*shape)) One B. }
pose proof(priced_system_work _ _ _ _ _ _ Env raw_quote) as W.
change (reached_budget root start (function_body guestFn_process_unchecked_system_transaction) (raw_fixed+(message+(merge+0)))) in W.
unfold raw_work;replace(raw_fixed+message+merge) with (raw_fixed+(message+(merge+0))) by lia;exact W.
Qed.
Lemma checked_system_work {F} root (start:state 64 F) message merge:
reached_budget root start (function_body guestFn_process_unchecked_system_transaction) (raw_work message merge) ->
reached_budget root start (function_body guestFn_process_checked_system_transaction) (checked_work message merge).
Proof.
intro U;set(cost:=fun _:mlstring=>raw_work message merge).
assert(Env:system_callees root start check_sites cost).
{ intros f ps p sh [<-|[]] D;use_decl D "process_unchecked_system_transaction" guestFn_process_unchecked_system_transaction
[(strlit "target",One);(strlit "data",One);(strlit "data_n",One)] One U. }
pose proof(priced_system_work _ _ _ _ _ _ Env checked_quote) as W.
change (reached_budget root start (function_body guestFn_process_checked_system_transaction) (check_fixed+(raw_work message merge+0))) in W.
rewrite N.add_0_r in W;exact W.
Qed.
Theorem general_request_work {F} root (start:state 64 F) message merge:
reached_budget root start (function_body guestFn_process_message_call) message ->
reached_budget root start (function_body guestFn_incorporate_tx_into_block) merge ->
reached_budget root start (function_body guestFn_process_general_purpose_requests) (general_work message merge).
Proof.
intros M B;pose proof(checked_system_work _ _ _ _ (raw_system_work _ _ _ _ M B)) as C.
set(cost:=fun _:mlstring=>checked_work message merge).
assert(Env:system_callees root start general_sites cost).
{ intros f ps p sh [<-|[]] D;use_decl D "process_checked_system_transaction" guestFn_process_checked_system_transaction [(strlit "target",One)] One C. }
pose proof(priced_system_work _ _ _ _ _ _ Env general_quote) as W.
set(v:=checked_work message merge) in *.
change (reached_budget root start (function_body guestFn_process_general_purpose_requests) (general_fixed+(v+(v+(v+(v+0)))))) in W.
unfold general_work;fold v;replace(general_fixed+4*v) with (general_fixed+(v+(v+(v+(v+0))))) by lia;exact W.
Qed.
End Qz245.

Module Qz246.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd7 Qz8c.
Local Opaque evaluate.
Import Qz51 Qz11f Qz11d Qz11e Qza8 Qz126.
Import Qz127.



Definition value_premium value : N:=if bool_decide(value=zero_value) then 0 else 9000.
End Qz246.

Module Qz247.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd7 Qz8c.
Local Opaque evaluate.
Import Qz51 Qz11f Qz11d Qz11e Qza8 Qz126.
Import Qz127 Qz43.
Import Qz196 Qz246.
Lemma regular_slot_defined {F} (s t:state 64 F) rv :
evaluate(function_body guestFn_charge_gas,s)=(Some(panSem.Return rv),t) ->
exists ev before,FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) /\
memory s (ev+n2w 64)%w=panSem.Word before /\ eval s (gas_load (strlit "ev") 64)=Some(ValWord before).
Proof.
intro Run;destruct (returned_decl _ _ _ _ _ _ _ Run) as (gl & u & Read & _).
change (eval s (gas_load (strlit "ev") 64)=Some gl) in Read.
destruct (FLOOKUP (globals s) (strlit "ev")) as [[[ev]|fs|tag fs]|] eqn:E;
try solve [unfold gas_load,gas_addr in Read;cbn [eval extra.OPT_MMAP] in Read;rewrite E in Read;discriminate Read].
exists ev;destruct (memory s (ev+n2w 64)%w) as [before] eqn:B;exists before;split;[reflexivity|split;[reflexivity|]].
unfold gas_load in *;cbn [eval] in *;rewrite (gas_address_eval s _ ev 64 E) in *;cbn [ValWord] in *.
destruct (is_wf_shape _ _) in *;try discriminate Read;unfold mem_load in *;cbn [mem_load_f] in *.
destruct (classical_dec _) in *;try discriminate Read;rewrite B;reflexivity.
Qed.





Import Qz90 Qz125.
End Qz247.

Module Qz248.
Import Base Classical.
Import panLang.
Import panSem.
Import Qz191 Qz7e Qzc Qz10 Qz11.
Open Scope N_scope.

Fixpoint before_mark (mark:prog 64->bool) (p:prog 64):prog 64:=
if mark p then Skip else match p with
| Dec k sh e b=>Dec k sh e (before_mark mark b)
| Seq a b=>Seq a (before_mark mark b)
| DecCall k sh f args b=>DecCall k sh f args (before_mark mark b)
| _=>p end.

Lemma before_target mark p:mark p=true -> before_mark mark p=Skip.
Proof. destruct p;intro H;cbn [before_mark];rewrite H;reflexivity. Qed.
Local Opaque evaluate source_work.
(** Cutting at a reached statement replaces its entire dynamic cost with
    the cost of Skip. Calls and completed commands in the prefix keep their
    actual evaluation states and grades. *)
Theorem prefix_work_split {F} mark target (u:state 64 F) p s :
caller_path mark target u p s ->
forall total suffix, source_work statement_steps p s=Some total ->
source_work statement_steps target u=Some suffix ->
exists t prefix,evaluate(before_mark mark p,s)=(None,t) /\
source_work statement_steps (before_mark mark p) s=Some prefix /\ total+1=prefix+suffix.
Proof.
intro Path;induction Path as [On|k sh e b s v Off V Sh P IH|a b s mid Off A P IH|
k sh f args q s pc ls rt v mid Off Entry Call Sh Rt P IH];intros total suffix W S.
- rewrite (before_target _ _ On);exists u,1;split;[rewrite evaluate_eqn;reflexivity|].
split;[rewrite source_work_unfold;reflexivity|rewrite W in S;injection S as <-;lia].
- cbn [before_mark];rewrite Off.
assert (Test:bool_decide(sh=shape_of v)=true) by (apply bool_decide_spec;exact Sh).
destruct(source_work_total statement_steps b (set_var k v s)) as (j & J).
destruct(IH j suffix J S) as (t & h & Run & H & Eq).
rewrite source_work_unfold in W;cbn [work_layer] in W;rewrite V,Test,<-source_work_unfold in W.
change (prefix_grade (statement_steps(Dec k sh e b)) (source_work statement_steps b (set_var k v s))=Some total) in W.
rewrite J in W;injection W as <-.
eexists _,(statement_steps(Dec k sh e b)+h);split.
+ rewrite evaluate_eqn;cbn [evaluate_body];rewrite V,Test;unfold set_var in Run;rewrite Run;reflexivity.
+ split;[rewrite source_work_unfold;cbn [work_layer];rewrite V,Test,<-source_work_unfold;
change (prefix_grade (statement_steps(Dec k sh e b)) (source_work statement_steps (before_mark mark b) (set_var k v s))=Some(statement_steps(Dec k sh e b)+h));rewrite H;reflexivity|lia].
- cbn [before_mark];rewrite Off.
destruct(source_work_total statement_steps a s) as (i & I).
destruct(source_work_total statement_steps b mid) as (j & J).
destruct(IH j suffix J S) as (t & h & Run & H & Eq).
exists t,(1+(i+h));split.
+ rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,A;exact Run.
+ rewrite source_work_unfold in W|-*;cbn [work_layer] in W|-*;rewrite A,<-!source_work_unfold,I in W|-*.
rewrite J in W;rewrite H;injection W as <-;change (Some (1+(i+h))=Some (1+(i+h)) /\ 1+(i+j)+1=1+(i+h)+suffix);split;[reflexivity|lia].
- cbn [before_mark];rewrite Off.
destruct Entry as (vs & Args & Look & Clock);apply N.eqb_neq in Clock.
assert (Shapes:bool_decide(shape_of v=sh) && bool_decide(shape_of v=rt)=true) by (apply Bool.andb_true_iff;split;apply bool_decide_spec;assumption).
set (entry:=set_locals ls (dec_clock s)) in *;set (cont:=set_var k v (set_locals(locals s) mid)) in *.
destruct(source_work_total statement_steps pc entry) as (i & I).
destruct(source_work_total statement_steps q cont) as (j & J).
destruct(IH j suffix J S) as (t & h & Run & H & Eq).
set (local:=statement_steps(DecCall k sh f args q)).
eexists _,(local+(i+h));split.
+ rewrite evaluate_eqn;cbn [evaluate_body];rewrite Args,Look,Clock,fix_clock_evaluate;fold entry;rewrite Call,Shapes;fold cont;rewrite Run;reflexivity.
+ rewrite source_work_unfold in W|-*;cbn [work_layer] in W|-*;unfold call_work in W|-*;
rewrite Args,Look,Clock in W|-*;fold entry in W|-*;rewrite Call,Shapes,I in W|-*;fold cont in W|-*;rewrite J in W;rewrite H;injection W as <-.
change (Some(local+(i+h))=Some(local+(i+h)) /\ local+(i+j)+1=local+(i+h)+suffix);split;[reflexivity|lia].
Qed.
End Qz248.

Module Qz249.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz248 Qz191 Qz19b Qz7e Qz1a2 Qz242 Qz195 Qz1 Qz3 Qz5 Qz49 Qzdb Qza5 Qz160 Qzc Qz10.
Open Scope N_scope.
Definition transaction_prefix:=before_mark process_message_binding tx_body.
Example transaction_message_path:prefix_target process_message_binding [] tx_body=Some invoke_message.
Proof. reflexivity. Qed.
Example message_settlement_site:message_continuation=gross_decl.
Proof. reflexivity. Qed.




Lemma returned_bind_has_clock {F} key sh f args q (s t:state 64 F) ret :
evaluate(DecCall key sh f args q,s)=(Some(panSem.Return ret),t) -> clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _) as [[pc [ls rt]]|];[|discriminate].
rewrite Z in E;discriminate.
Qed.
Lemma returned_continuation_reached {F} key sh f args q root (start s t:state 64 F) out vs body ls rt v z :
reached root start (DecCall key sh f args q) s ->
evaluate(DecCall key sh f args q,s)=(Some(panSem.Return out),t) ->
extra.OPT_MMAP (eval s) args=Some vs -> lookup_code(code s) f vs=Some(body,(ls,rt)) ->
evaluate(body,set_locals ls (dec_clock s))=(Some(panSem.Return v),z) ->
reached root start q (set_var key v (set_locals(locals s) z)).
Proof.
intros R E Args Look Call;destruct(returning_binding _ _ _ _ _ _ _ _ _ _ R E) as
(vs' & b & l & r & val & mid & last & A & L & _ & Run & Cont & _).
rewrite Args in A;injection A as <-;rewrite Look in L;injection L as <- <- <-.
rewrite Call in Run;injection Run as <- <-;exact Cont.
Qed.
(** One evaluation fixes both the exact message grade and the two balances
    read from that message's returned record. *)
End Qz249.

Module Qz24a.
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
Import Qz3 Qz5 Qz1 Qz11e Qz7f Qz126 Qz50 Qz51 Qz191 Qz7e Qz1a3 Qz19b Qz196 Qz247 Qzdb Qz194 Qz49 Qz127.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz63 Qza8 Qz249.
Import asm.
Import Qz58 Qzd7 Qz8c.
Definition access_need tail:=DecCall (strlit "need") One (strlit "add_sat") [fee_local "access_cost";RField 0 (fee_local "x")]
(Seq (panLang.Call(Some(None,None))(strlit "charge_gas")[fee_local "need"]) tail).
Definition switch_access:=If (Cmp Equal (fee_local "warm") (panLang.Const(n2w 0)))
(panLang.Assign Local (strlit "access_cost") (panLang.Const(n2w 3000))) panLang.Skip.
Definition access_region tail:=Dec (strlit "access_cost") One (panLang.Const(n2w 100)) (Seq switch_access (access_need tail)).
Definition access_mark (p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "access_cost")|_=>false end.
Definition after_access p:=match find_binding (strlit "need") p with Some(DecCall _ _ _ _ (Seq _ tail))=>tail|_=>panLang.Skip end.











Definition access_debit {F} (p:prog 64) (origin paid next:state 64 F) out before after fee:Prop :=
exists (entry last:state 64 F) ev rv,
reached p origin (function_body guestFn_charge_gas) entry /\ FLOOKUP(globals entry)(strlit "ev")=Some(ValWord ev) /\ gas_cell entry ev 64=panSem.Word before /\
has_word entry (strlit "amount") fee /\ evaluate(function_body guestFn_charge_gas,entry)=(Some(panSem.Return rv),paid) /\
gas_cell paid ev 64=panSem.Word after /\ w2n after+w2n fee=w2n before /\ 100<=w2n fee /\
memory_globals next=memory_globals paid /\ evaluate(after_access p,next)=(Some(panSem.Return out),last).
End Qz24a.

Module Qz24b.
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
Import Qz3 Qz5 Qz1 Qz11e Qz7f Qz123 Qz51 Qz50 Qz191 Qz195 Qz194.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition zero_value_expr : exp 64:=panLang.RStruct (repeat (Const(n2w 0)) 4).
Definition reserve_args:list(exp 64):=[zero_value_expr;loc "gw";gas_load(strlit "ev") 64;Const(n2w 0);Const(n2w 0)].
Definition charge_reserved:=Call (Some(None,None)) (strlit "charge_gas") [RField 0 (loc "mcg")].
Definition reserve_site tail:=DecCall (strlit "mcg") (Comb [One;One]) (strlit "calculate_message_call_gas")
reserve_args (Seq charge_reserved tail).
Definition request_site tail:=DecCall (strlit "gw") One (strlit "sat_word") [loc "gasv"] (reserve_site tail).
Definition request_mark (p:prog 64):=match p with DecCall k _ _ _ _=>bool_decide(k=strlit "gw")|_=>false end.
Definition reserve_tail (p:prog 64):=match find_binding (strlit "mcg") p with Some(DecCall _ _ _ _ (Seq _ tail))=>tail|_=>Skip end.
Definition reserve_path f:=let p:=function_body f in prefix_target request_mark [] p=Some(request_site(reserve_tail p)).
Example checked_reserve_paths : reserve_path guestFn_op_staticcall /\ reserve_path guestFn_op_delegatecall.
Proof. split;reflexivity. Qed.

Definition reserve_locals request left:=FEMPTY |++ List.combine
(map strlit ["value";"gas";"gas_left";"memory_cost";"extra_gas"])
[zero_value;ValWord request;ValWord left;ValWord(n2w 0);ValWord(n2w 0)].
Lemma reserve_lookup request left :
lookup_code guest_table (strlit "calculate_message_call_gas")
[zero_value;ValWord request;ValWord left;ValWord(n2w 0);ValWord(n2w 0)] =
Some(function_body guestFn_calculate_message_call_gas,(reserve_locals request left,Comb[One;One])).
Proof.
unfold lookup_code;assert(D:FLOOKUP guest_table (strlit "calculate_message_call_gas")=
Some([(strlit "value",Comb[One;One;One;One]);(strlit "gas",One);(strlit "gas_left",One);(strlit "memory_cost",One);(strlit "extra_gas",One)],
(function_body guestFn_calculate_message_call_gas,Comb[One;One]))) by (vm_compute;reflexivity).
rewrite D;match goal with |- context [bool_decide ?P]=>assert (B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.

Example reserve_pure : arithmetic_body (arithmetic_function 2) (function_body guestFn_calculate_message_call_gas)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma reserve_amount {F} (s t:state 64 F) request left out :
code s=guest_table -> evaluate(function_body guestFn_calculate_message_call_gas,
set_locals (reserve_locals request left) s)=(Some(panSem.Return out),t) ->
exists child,out=panSem.RStruct[ValWord child;ValWord child] /\
w2n child=N.min (w2n request) (w2n left-w2n left/64) /\ memory_globals t=memory_globals s.
Proof.
intros C E;set (st:=set_locals (reserve_locals request left) s) in *.
destruct(calculate_message_gas_stipend st t left request out C eq_refl eq_refl eq_refl eq_refl E) as
(stipend & _ & Zero & child & -> & Clamp).
rewrite (Zero eq_refl),(proj1 WORD_ADD_0).
exists child;split;[reflexivity|split;[exact Clamp|]].
exact(arithmetic_body_sound _ (@arithmetic_functions_sound F 2) _ reserve_pure st t _ C E).
Qed.
End Qz24b.

Module Qz24c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qz3 Qz1 Qz7f Qz4c Qz4d Qz58 Qz49 Qz64 Qzdb.
Open Scope N_scope.
Local Opaque evaluate.
Theorem charge_spent_counter {F} (s t:state 64 F) ev before amount ret :
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) -> has_word s (strlit "amount") amount ->
eval s (gas_load (strlit "ev") 64)=Some(ValWord before) ->
evaluate(function_body guestFn_charge_gas,s)=(Some(panSem.Return ret),t) ->
exists prior,gas_cell s ev 184=panSem.Word prior /\ gas_cell t ev 184=panSem.Word(prior+amount)%w /\ globals t=globals s.
Proof.
intros Ev Amt Gas E;unfold function_body in E;cbn [guestFn_charge_gas body] in E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (gl & u & Loaded & Body & ->).
change (eval s (gas_load (strlit "ev") 64)=Some gl) in Loaded;rewrite Gas in Loaded;injection Loaded as <-.
set (entry:=set_var (strlit "gl") (ValWord before) s) in *.
destruct (after_raise_guard _ _ _ _ _ _ _ Body) as (_ & Stores).
assert (G:has_word entry (strlit "gl") before /\ has_word entry (strlit "amount") amount).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct G as [Bal Cost].
destruct (return_after_store _ _ _ _ _ _ Stores) as (x & Debit & Next).
assert (Diff:eval entry (Op Sub [Var Local (strlit "gl");Var Local (strlit "amount")])=Some(ValWord(before-amount)%w))
by (cbn [eval extra.OPT_MMAP];rewrite Bal,Cost;reflexivity).
pose proof (gas_address_eval entry _ ev 64 Ev) as Slot.
destruct (stored_word _ _ _ _ _ _ Slot Diff Debit) as (_ & _ & FirstOther).
destruct (store_keeps_bindings _ _ _ _ Debit) as (Loc & Globals).
destruct (return_after_store _ _ _ _ _ _ Next) as (y & Charge & Run).
destruct (stored_value _ _ _ _ Charge) as (val & Sum).
destruct (addition_inputs _ _ _ _ Sum) as (left & right & ReadOld & Amount & ->).
assert (EvX:FLOOKUP (globals x) (strlit "ev")=Some(ValWord ev)) by (rewrite Globals;exact Ev).
destruct (stored_word _ _ _ _ _ _ (gas_address_eval x _ ev 184 EvX) Sum Charge) as (_ & New & _).
assert (ReadAmount:has_word x (strlit "amount") right) by exact Amount.
unfold has_word in ReadAmount;rewrite Loc,Cost in ReadAmount;injection ReadAmount as <-.
pose proof (read_cell_word _ _ _ _ (gas_address_eval x _ ev 184 EvX) ReadOld) as Old.
pose proof (proj2(store_keeps_bindings _ _ _ _ Charge)) as Gy.
rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;destruct (_<=?_);[injection Run as <- <-|discriminate Run].
exists left;split;[|split].
- unfold gas_cell;rewrite <-Old,FirstOther;[reflexivity|].
intro Eq;apply (proj1 (offset_equal ev 184 64 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity))) in Eq;discriminate.
- exact New.
- change (globals y=globals s);rewrite Gy,Globals;reflexivity.
Qed.
End Qz24c.

Module Qz24d.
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
Import Qz3 Qz5 Qz1 Qz11e Qz7f Qz126 Qz123 Qz50 Qz51 Qz191 Qz7e Qz19b Qz196 Qz247 Qz195 Qz4c Qzdb Qz180 Qz194 Qz49 Qz43 Qz127 Qz64 Qz4d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz24c Qz63 Qz24b Qza8 Qz90 Qz125.






Import asm.
Definition cancel_reservation :=
panLang.Store (gas_addr (strlit "ev") 184) (Op Sub [gas_load(strlit "ev") 184;RField 1 (loc "mcg")]).
Definition after_reserve p := match reserve_tail p with Seq _ q=>q|_=>panLang.Skip end.



Lemma subtraction_value {F} (s:state 64 F) x y v : eval s (Op Sub [x;y])=Some v ->
exists a b,eval s x=Some(ValWord a) /\ eval s y=Some(ValWord b) /\ v=ValWord(a-b)%w.
Proof.
cbn [eval OPT_MMAP];destruct (eval s x) as [[[a]|xs|nm xs]|],(eval s y) as [[[b]|ys|nm' ys]|];try discriminate.
intros [= <-];exists a,b;auto.
Qed.
End Qz24d.

Module Qz24e.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz24a Qz24b Qz24d Qz248 Qz191 Qzc Qz10 Qz7e Qz3 Qz5 Qz17 Qzce Qz7d Qzd6 Qzfd.
Open Scope N_scope.

Definition after_fee_mark (p:prog 64):=match p with
| Seq (If _ (Call _ f _) Skip) _=>bool_decide(f=strlit "warm_address")
| _=>false end.
Definition priced_access_prefix f:=before_mark after_fee_mark (function_body f).
Definition prefix_price f:=normal_quote (normal_lookup hash_precompile_table) (priced_access_prefix f).
Definition access_cut f:=let p:=function_body f in prefix_target after_fee_mark [] p=Some(after_access p).






Definition access_prefix_cap:=793210000270723822281.
End Qz24e.

Module Qz24f.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz90 Qz125 Qz126 Qzc Qz10 Qz11 Qz1 Qz3 Qz5 Qz8c Qze5.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qz24e Qz247 Qz24a Qz24d Qz191 Qz248 Qz17.





Definition call_event_rate:=(access_prefix_cap-1+83+4+48+99)/100.



(** The event includes instruction selection, the dispatch route and the
    nullary wrapper. The residual is exactly the work of the opcode suffix
    following its access charge. *)
End Qz24f.

Module Qz250.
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
Import Qz50 Qz60.
Import Qz1c2 Qz1c4 Qz1b.
Import Qz1c5 Qz6f Qzf.
Import Qz1c6 Qz1c1 Qz1c3.
Definition cleanup_step {F} (s t:state 64 F) k:=
exists mid u j,evaluate(frame_step_select,before_selection s)=(None,mid) /\ has_word mid (strlit "done")(n2w 1) /\ state_frame mid=state_frame s /\
evaluate(frame_finish_select,mid)=(None,u) /\ source_work statement_steps frame_finish_select mid=Some j /\
state_frame t=state_frame u /\ (k=12+j \/ k=19+j \/ k=31+j).
Lemma frame_stopped_transfer {F} (s t:state 64 F):
state_frame t=state_frame s -> frame_stopped s -> frame_stopped t.
Proof.
intros Same Mark;change (frame_stopped (state_frame t));rewrite Same;exact Mark.
Qed.
Theorem stopped_iteration_work {F} (s t:state 64 F) k:
frame_stopped s -> evaluate(frame_iteration,s)=(None,t) -> source_work statement_steps frame_iteration s=Some k ->
exists mid u j,evaluate(frame_step_select,before_selection s)=(None,mid) /\ has_word mid (strlit "done")(n2w 1) /\ state_frame mid=state_frame s /\
evaluate(frame_finish_select,mid)=(None,u) /\ source_work statement_steps frame_finish_select mid=Some j /\
state_frame t=state_frame u /\ k=12+j.
Proof.
intros Stop E W;destruct (scoped_step_work _ _ _ _ _ _ _ E W) as (v & u & n & [= <-] & Body & N & -> & K).
destruct (normal_sequence_work _ _ _ _ _ Body N) as (mid & j & h & Sel & J & Fin & H & ->).
destruct (stopped_frame_select (before_selection s) mid j Stop Sel J) as (-> & ->).
exists (set_var(strlit "done")(ValWord(n2w 1))(before_selection s)),u,h.
split;[exact Sel|];split;[apply bind_same|split;[reflexivity|split;[exact Fin|split;[exact H|split;[reflexivity|change (k=2+(1+9+h)) in K;lia]]]]].
Qed.
Theorem iteration_dispatch_work {F} (s t:state 64 F) k:
code s=guest_table -> evaluate(frame_iteration,s)=(None,t) -> source_work statement_steps frame_iteration s=Some k ->
cleanup_step s t k \/
exists pc (b:word 8) z j,let at_call:=frame_call_state (before_selection s) pc in let entry:=dispatch_entry at_call (w2w b) in
eval s (gas_load(strlit "ev")0)=Some pc /\ eval at_call frame_opcode_fetch=Some(ValWord(w2w b)) /\
source_work statement_steps dispatcher entry=Some j /\
((exists rv,evaluate(dispatcher,entry)=(Some(panSem.Return rv),z) /\ state_frame t=state_frame z /\ k=44+j) \/
(exists exn h,evaluate(dispatcher,entry)=(Some(Exception(strlit "EvmErr")exn),z) /\
frame_stopped t /\ h<=95 /\ k=44+j+h)).
Proof.
intros C E W;destruct (frame_iteration_split _ _ _ C E W) as [Done|(pc & u & b & n & Pc & Byte & Call & N & End & ->)];[left;exact Done|right].
set (at_call:=frame_call_state (before_selection s) pc) in *.
destruct(frame_call_execution at_call u _ n C Byte Call N) as (z & j & J & [(rv & Run & -> & ->)|(exn & h & Run & Handler & H & ->)]).
- exists pc,b,z,j;split;[exact Pc|split;[exact Byte|split;[exact J|left;exists rv;split;[exact Run|split;[exact End|lia]]]]].
- exists pc,b,z,j;split;[exact Pc|split;[exact Byte|split;[exact J|right;exists exn,h;split;[exact Run|]]]].
assert (Cz:code z=guest_table) by (rewrite (evaluate_code_invariant _ _ _ _ Run);exact C).
lazymatch type of Handler with evaluate(_,?st)=_=>set (caught:=st) in * end.
split;[apply (frame_stopped_transfer u t End);exact(frame_error_call_stops caught u Cz Handler)|].
split;[exact(Qz8f.guest_quote_sound statement_steps 3 _ _ frame_handler_quote caught h Cz H)|lia].
Qed.
End Qz250.

Module Qz251.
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
Import Qz50 Qz60.
Import Qz1c2 Qz1c4 Qz1b.
Import Qz1c5 Qz6f Qzf.
Import Qz1c6 Qz1c1 Qz1c3.
Import Qz250.
Inductive frame_event:Type:=
| frame_cleanup (work:N)
| opcode_returned (op:word 8) (dispatch:N)
| opcode_failed (op:word 8) (dispatch handler:N).
Definition event_work e:=match e with
|frame_cleanup j=>4+j | opcode_returned _ j=>48+j |opcode_failed _ j h=>48+j+h end.
Fixpoint events_work es:=match es with []=>0 | e::tl=>event_work e+events_work tl end.




Definition event_step {F} (s t:state 64 F) e:Prop:=match e with
| frame_cleanup j=>cleanup_step s t j
| opcode_returned b j=>exists pc z rv,let at_call:=frame_call_state (before_selection s) pc in
let entry:=dispatch_entry at_call (w2w b) in eval s (gas_load(strlit "ev")0)=Some pc /\
eval at_call frame_opcode_fetch=Some(ValWord(w2w b)) /\ source_work statement_steps dispatcher entry=Some j /\
evaluate(dispatcher,entry)=(Some(panSem.Return rv),z) /\ state_frame t=state_frame z
| opcode_failed b j h=>exists pc z exn,let at_call:=frame_call_state (before_selection s) pc in
let entry:=dispatch_entry at_call (w2w b) in eval s (gas_load(strlit "ev")0)=Some pc /\
eval at_call frame_opcode_fetch=Some(ValWord(w2w b)) /\ source_work statement_steps dispatcher entry=Some j /\
evaluate(dispatcher,entry)=(Some(Exception(strlit "EvmErr")exn),z) /\ frame_stopped t /\ h<=95
end.
Inductive frame_events {F}:state 64 F->state 64 F->list frame_event->Prop:=
| events_end s:eval s frame_guard=Some(ValWord(n2w 0)) -> frame_events s s []
| events_next s u t e es:enters_loop frame_guard s=true -> event_step (dec_clock s) u e ->
evaluate(frame_iteration,dec_clock s)=(None,u) ->
(exists j,source_work statement_steps frame_iteration (dec_clock s)=Some j /\ 4+j=event_work e) ->
frame_events u t es -> frame_events s t (e::es).
Lemma frame_iteration_event {F} (s t:state 64 F) k:
code s=guest_table -> evaluate(frame_iteration,s)=(None,t) -> source_work statement_steps frame_iteration s=Some k ->
exists e,event_step s t e /\ 4+k=event_work e /\ (frame_stopped s -> exists j,e=frame_cleanup j).
Proof.
intros C E W;destruct (classical_dec(frame_stopped s)) as [Stop|Live].
- destruct (stopped_iteration_work _ _ _ Stop E W) as (mid & u & j & Select & D & Same & End & J & Final & K).
exists (frame_cleanup k);split;[exists mid,u,j;repeat split;try assumption;auto|split;[reflexivity|eauto]].
- destruct (iteration_dispatch_work _ _ _ C E W) as [Cleanup|(pc & b & z & j & Pc & Byte & J & [(rv & Run & Final & ->)|(exn & h & Run & Stop & H & ->)])].
+ exists (frame_cleanup k);split;[exact Cleanup|split;[reflexivity|eauto]].
+ exists (opcode_returned b j);split;[exists pc,z,rv;auto|split;[cbn [event_work];lia|contradiction]].
+ exists (opcode_failed b j h);split;[exists pc,z,exn;auto 8|split;[cbn [event_work];lia|contradiction]].
Qed.
End Qz251.

Module Qz252.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import Qz24f Qz24a Qz24e Qz24d Qz251 Qz1c5 Qz1c2 Qz1bf Qz250 Qz1c6 Qz17 Qzc Qz10 Qz3 Qz7f Qz90 Qz125 Qz1 Qz50 Qz248 Qz191.
Open Scope N_scope.

Definition access_opcode (b:word 8):=(w2n b=?244) || (w2n b=?250).
Definition priced_event e:=match e with opcode_returned b _=>access_opcode b | _=>false end.





(** Each billed row identifies the dispatched function and its charge_gas
    evaluation in the opcode's entry state. Other events keep their entire
    measured work in the residual. *)
Inductive access_row {F} (s t:state 64 F) : frame_event -> N -> N -> N -> Prop :=
| other_access_row e : priced_event e=false -> event_step s t e -> access_row s t e 0 0 (event_work e)
| paid_access_row b j pc z rv f paid next inner before after fee prefix remainder (suffix:state 64 F) :
access_opcode b=true ->
let at_call:=frame_call_state (before_selection s) pc in let entry:=dispatch_entry at_call (w2w b) in
eval s (gas_load(strlit "ev")0)=Some pc -> eval at_call frame_opcode_fetch=Some(ValWord(w2w b)) ->
evaluate(dispatcher,entry)=(Some(panSem.Return rv),z) -> state_frame t=state_frame z ->
source_work statement_steps dispatcher entry=Some j ->
(f=guestFn_op_staticcall \/ f=guestFn_op_delegatecall) ->
access_debit (function_body f) (set_locals FEMPTY (dec_clock entry)) paid next inner before after fee ->
caller_path after_fee_mark (after_access(function_body f)) suffix (function_body f) (set_locals FEMPTY (dec_clock entry)) ->
source_work statement_steps (after_access(function_body f)) suffix=Some remainder ->
48+j=prefix+remainder -> prefix<=call_event_rate*w2n fee ->
access_row s t (opcode_returned b j) (w2n fee) prefix remainder.



Inductive access_trace {F}:state 64 F -> state 64 F -> list frame_event -> list N -> list N -> list N -> Prop :=
| access_end s:access_trace s s [] [] [] []
| access_next s u t e es fee prefix rest fees prefixes rests:
access_row (dec_clock s) u e fee prefix rest -> evaluate(frame_iteration,dec_clock s)=(None,u) ->
access_trace u t es fees prefixes rests -> access_trace s t (e::es) (fee::fees) (prefix::prefixes) (rest::rests).
End Qz252.

Module Qz253.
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
Import asm.
Import Qz191 Qz7e Qze6 Qz7f Qzdb Qz4c Qzd8 Qz4d Qz64 Qz58 Qz3 Qz1.
Open Scope N_scope.
Local Opaque evaluate.
Definition depth_cut (p:prog 64):=match p with Seq (If _ _ _) _=>true|_=>false end.
Definition depth_keys:=List.map strlit ["gas";"reservoir"].
Definition depth_target:=match prefix_target depth_cut depth_keys (function_body guestFn_generic_call) with
| Some p=>p | None=>panLang.Skip end.
Definition refund_slot off key:=panLang.Store (gas_addr(strlit "ev")off)
(Op Add [gas_load(strlit "ev")off; Var Local(strlit key)]).
Definition depth_parts:=match depth_target with Seq (If g (Seq _ (Seq _ tail)) panLang.Skip) q=>(g,tail,q)
| _=>(panLang.Const(n2w 0),panLang.Skip,panLang.Skip) end.
Definition depth_refund tail:=Seq (refund_slot 64 "gas") (Seq (refund_slot 72 "reservoir") tail).



Definition literal_one (e:exp 64):=match e with panLang.Const w=>bool_decide(w=n2w 1)|_=>false end.
Lemma launch_returns_one {F} (s t:state 64 F) v :
evaluate(snd depth_parts,s)=(Some(panSem.Return v),t) -> v=ValWord(n2w 1).
Proof.
apply (all_returns_sound literal_one (fun v=>v=ValWord(n2w 1))).
- intros e T st x E;destruct e;try discriminate T;apply bool_decide_spec in T;subst;injection E;auto.
- reflexivity.
Qed.




Lemma refund_effect {F} (s t:state 64 F) off key :
evaluate(refund_slot off key,s)=(None,t) ->
exists ev a b,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ has_word s (strlit key) b /\
gas_cell s ev off=panSem.Word a /\ gas_cell t ev off=panSem.Word(a+b)%w /\
(forall x,x<>(ev+n2w off)%w -> memory t x=memory s x).
Proof.
intro E;destruct(stored_value _ _ _ _ E) as (v & V).
destruct(addition_inputs _ _ _ _ V) as (a & b & A & B & ->).
destruct(FLOOKUP(globals s)(strlit "ev")) as [[[ev]|fs|tag fs]|] eqn:P;
try solve [unfold gas_load,gas_addr in A;cbn [eval extra.OPT_MMAP] in A;rewrite P in A;discriminate].
exists ev,a,b;split;[reflexivity|split;[exact B|]].
pose proof(gas_address_eval s _ ev off P) as Addr.
split;[exact(read_cell_word _ _ _ _ Addr A)|exact(proj2(stored_word _ _ _ _ _ _ Addr V E))].
Qed.

(** A zero result from generic_call executes both repayment stores. The
    resulting state is the entry to the remaining refund and stack updates. *)
End Qz253.

Module Qz254.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz253 Qz248 Qz191 Qzc Qz10 Qz11 Qz3 Qz7e Qz17 Qzce Qz7d Qzd6 Qzfd.
Open Scope N_scope.


Definition reject_branch:=depth_refund(snd(fst depth_parts)).


Import Qz19b Qz1c8.


Local Opaque statement_steps evaluate source_work function_body.
End Qz254.

Module Qz255.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz254 Qz24e Qz24b Qz24d Qz24a Qz248 Qz3 Qz191 Qzc Qz10 Qz11 Qz17 Qzce Qz7d Qzd6 Qzfd.
Open Scope N_scope.
Definition started_mark (p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "generic_call")|_=>false end.
Definition started_prefix p:=before_mark started_mark p.
Definition started_parts p:=match prefix_target started_mark [] p with Some(DecCall _ _ _ args q)=>(args,q)|_=>([],Skip) end.
Import extra.
Import finite_map.
Import Qz7e Qz19b Qz1c8.
Definition started_site p:=let '(args,q):=started_parts p in DecCall(strlit "started") One (strlit "generic_call") args q.




Definition before_generic_cap:=9942929155795913808849599892253760723394554302685421378526551.





Local Opaque evaluate source_work.
End Qz255.

Module Qz256.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz254 Qz24e Qz24b Qz24d Qz24a Qz248 Qz3 Qz191 Qzc Qz10 Qz11 Qz17 Qzce Qz7d Qzd6 Qzfd.
Open Scope N_scope.
Import finite_map.
Import Qz5 Qz255 Qz7e Qz19b Qz1c8.
Local Opaque evaluate source_work guest_table function_body.
Lemma generic_body_lookup (vs:list(panSem.v 64)) b ls rt :
lookup_code guest_table (strlit "generic_call") vs=Some(b,(ls,rt)) -> b=function_body guestFn_generic_call.
Proof.
unfold lookup_code.
assert(D:exists ps,FLOOKUP guest_table (strlit "generic_call")=Some(ps,(function_body guestFn_generic_call,One))).
{ eexists;vm_compute;reflexivity. }
destruct D as (ps & D);rewrite D;destruct (_ && _)%bool;[congruence|discriminate].
Qed.

Definition launch_overhead:=before_generic_cap+51.
End Qz256.

Module MessageFields.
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
Definition local_arg name : exp 64:=Var Local(strlit name).
Definition parent_load off:exp 64:=panLang.Load One (Qz1.increment (strlit "pm") (n2w off)).
Definition first_fields:list (N*exp 64):=[(0,parent_load 0);(8,parent_load 8);(16,local_arg "caller");(24,local_arg "target");(32,local_arg "current_target")].
Definition payload_fields:list (N*exp 64):=[(88,local_arg "data");(96,local_arg "data_n");(104,local_arg "code_address");(112,local_arg "code");(120,local_arg "code_n")].
Fixpoint write_fields (fields:list(N*exp 64)) (tail:prog 64):=
match fields with []=>tail|(k,e)::rest=>Seq (Store (message_slot k) e) (write_fields rest tail) end.
Definition scalar_args:=List.map strlit ["caller";"target";"current_target";"data";"data_n";"code_address";"code";"code_n"].
Definition scalar_inputs {F} (s:state 64 F):=forall key,List.In key scalar_args -> exists w,has_word s key w.
Definition narrow_arg (e:exp 64):Prop:=match e with
|panLang.Load One _=>True |Var Local key=>List.In key scalar_args|_=>False end.
Lemma narrow_store_frame {F} (s t:state 64 F) m off rhs :
has_word s (strlit "m") m -> scalar_inputs s -> narrow_arg rhs ->
evaluate(Store (message_slot off) rhs,s)=(None,t) ->
forall a,a<>(m+n2w off)%w -> memory t a=memory s a.
Proof.
intros M Scalar Narrow E;destruct rhs;cbn [narrow_arg] in Narrow;try contradiction.
- destruct v;try contradiction;destruct (Scalar _ Narrow) as (val & V);exact (proj2(proj2(local_store_frame s t m _ val off M V E))).
- destruct s0;try contradiction;exact (copy_slot_other _ _ _ _ _ (increment_eval s _ _ _ M) E).
Qed.
Lemma written_fields_return {F} fields tail (s t:state 64 F) m ret :
has_word s (strlit "m") m -> scalar_inputs s -> List.Forall (fun f=>narrow_arg (snd f)) fields ->
evaluate(write_fields fields tail,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s /\
(forall a,protected_field m a (List.map fst fields) -> memory u a=memory s a) /\
evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
revert s;induction fields as [|[off rhs] rest IH];intros s M Scalar Types Run.
- exists s;auto.
- inversion Types as [|? ? Head Tail];subst.
destruct (return_after_store _ _ _ _ _ _ Run) as (v & Step & Next).
destruct (store_keeps_bindings _ _ _ _ Step) as (Loc & _).
assert (Mv:has_word v (strlit "m") m) by (unfold has_word;rewrite Loc;exact M).
assert (Sv:scalar_inputs v) by (intros key K;destruct (Scalar key K) as (w & Val);exists w;unfold has_word;rewrite Loc;exact Val).
destruct (IH v Mv Sv Tail Next) as (u & Lu & Frame & End).
exists u;split;[congruence|split;[|exact End]];intros a Out;rewrite Frame.
+ exact (narrow_store_frame _ _ _ _ _ M Scalar Head Step a (Out off (or_introl eq_refl))).
+ intros k In;apply Out;right;exact In.
Qed.
Definition message_middle tail:prog 64:=
Seq (Store (message_slot 40) (local_arg "gas")) (Seq (Store (message_slot 48) (local_arg "reservoir"))
(Seq (Store (message_slot 56) (local_arg "value")) (write_fields payload_fields tail))).
Example checked_message_program : message_program=write_fields first_fields (message_middle depth_program).
Proof. reflexivity. Qed.
Lemma payload_types : List.Forall (fun f=>narrow_arg (snd f)) payload_fields.
Proof. repeat apply List.Forall_cons;try apply List.Forall_nil;cbn;auto 12. Qed.
Lemma first_types : List.Forall (fun f=>narrow_arg (snd f)) first_fields.
Proof. repeat apply List.Forall_cons;try apply List.Forall_nil;cbn;auto 12. Qed.
Lemma message_quad_frame {F} (s t:state 64 F) m a b c d :
has_word s (strlit "m") m -> FLOOKUP(locals s)(strlit "value")=Some(quad a b c d) ->
evaluate(Store (message_slot 56) (local_arg "value"),s)=(None,t) ->
forall x,protected_field m x [56;64;72;80] -> memory t x=memory s x.
Proof.
intros M V E x Out;rewrite (store_coefficient_effect s t (message_slot 56) (local_arg "value") m 56 a b c d (increment_eval s _ _ _ M) V E x).
assert (D0:=Out 56 ltac:(cbn;auto));assert (D1:=Out 64 ltac:(cbn;auto));assert (D2:=Out 72 ltac:(cbn;auto));assert (D3:=Out 80 ltac:(cbn;auto)).
cbn [limb_writes written_value];repeat match goal with |- context [if decide ?P then _ else _]=>destruct (decide P) ;[contradiction|] end;reflexivity.
Qed.

Definition message_arguments {F} (s:state 64 F) gas bank :=
scalar_inputs s /\ has_word s (strlit "gas") gas /\ has_word s (strlit "reservoir") bank /\
(exists a b c d,FLOOKUP (locals s) (strlit "value")=Some(quad a b c d)) /\
exists transfer static disable,has_word s (strlit "transfer") transfer /\
has_word s (strlit "is_static") static /\ has_word s (strlit "disable_pre") disable.
End MessageFields.

Module Qz258.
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
Lemma new_message_block {F} (s t:state 64 F) fp sp ret :
code s=guest_table -> FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) -> w2n fp<=w2n sp ->
evaluate(function_body guestFn_msg_new_scratch,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m /\ w2n fp<=w2n m /\ w2n m+176<=w2n sp /\
forall a,outside_allocation m 176 a -> memory t a=memory s a.
Proof.
intros C Sp Fp Ordered E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & sh & value & u & v & A & L & Alloc & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,scratch_lookup_sized in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cu.
apply (scratch_sized_return (n2w 176) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as (p & low & S & F0 & Above & Room & -> & Mem & _).
change (FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord p)) in S;rewrite Sp in S;injection S as <-.
change (FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord low)) in F0;rewrite Fp in F0;injection F0 as <-.
set (m:=scratch_base (n2w 176) sp) in *;specialize (Room Ordered);change (w2n m+176<=w2n sp) in Room.
assert (Al:aligned 3 m=true) by (unfold m,scratch_base;change (n2w 0-n2w 8:word 64)%w with ((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align).
lazymatch type of Body with evaluate(_,?st)=_=>set (entry:=st) in Body end.
assert (M:has_word entry (strlit "m") m) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct (call_then_return _ _ _ _ _ _ Body) as (vs & p & lc & rt & rv & z & Args & Look & Clear & End).
cbn [extra.OPT_MMAP eval] in Args;rewrite M in Args;injection Args as <-.
destruct (clear_branch_call entry z m _ _ _ _ (eq_trans Cu C) Look Al ltac:(pose proof (w2n_lt sp);lia) Clear) as (_ & Clean).
pose proof (returned_expression _ _ _ _ End) as V;change (FLOOKUP (locals entry) (strlit "m")=Some ret) in V;rewrite M in V;injection V as <-.
apply return_local_state in End;subst v;exists m;repeat split;try assumption;try reflexivity.
intros a Out;change (memory z a=memory s a);rewrite Clean by exact Out;change (memory u a=memory s a);rewrite Mem;reflexivity.
Qed.
Lemma constructor_arguments {F} (s z:state 64 F) parent m gas bank :
message_arguments s gas bank ->
let next:=set_var (strlit "m") (ValWord m) (set_locals (locals (set_var (strlit "pm") (ValWord parent) s)) z) in
message_arguments next gas bank.
Proof.
intros (Sc & G & B & Q & tr & static & dis & T & S & D) next.
split.
- intros key In;destruct (Sc key In) as (w & Val);exists w.
unfold next,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
cbn [scalar_args List.map List.In] in In;repeat destruct In as [<-|In];try contradiction;exact Val.
- destruct Q as (a & b & c & d & V);split;[|split;[|split;[exists a,b,c,d|exists tr,static,dis;repeat split]]];
unfold next,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption.
Qed.
End Qz258.

Module Qz259.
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

Fixpoint ordinary_launch (p:prog 64):prog 64 :=
match p with
| Seq (Call _ f _) q => if bool_decide (f=strlit "start_child") then p else ordinary_launch q
| Seq _ q | Dec _ _ _ q | DecCall _ _ _ _ q => ordinary_launch q
| _ => Skip end.
Definition launch_tail:prog 64:=Seq (Call (Some(None,None)) (strlit "start_child")
[local_arg "cm";panLang.Const(n2w 1);local_arg "child_mark";local_arg "child_mem_mark";
local_arg "new_account_charged";local_arg "out_start";local_arg "out_size";panLang.Const(n2w 0)])
(panLang.Return (panLang.Const(n2w 1))).





Fixpoint child_binding (p:prog 64):prog 64 :=
match p with
| DecCall _ _ f _ q => if bool_decide(f=strlit "child_message") then p else child_binding q
| Seq _ q | Dec _ _ _ q => child_binding q
| _ => Skip end.
Definition binding_actuals:=List.map local_arg ["caller";"to";"to";"gas";"reservoir";"value";"call_data";"in_size";"code_address";"code";"code_n";"transfer";"is_static";"disable_pre"].
Lemma actual_child_binding : child_binding (function_body guestFn_generic_call)=
DecCall (strlit "cm") One (strlit "child_message") binding_actuals launch_tail.
Proof. reflexivity. Qed.
End Qz259.

Module Qz25a.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import Qz24f Qz24a Qz24e Qz24d Qz251 Qz1c5 Qz1c2 Qz1bf Qz250 Qz1c6 Qz17 Qzc Qz10 Qz3 Qz7f Qz90 Qz125 Qz1 Qz50 Qz248 Qz191.
Open Scope N_scope.

Import Qz252 Qz256 Qz126 Qz5 Qz7e Qze6 Qz254 Qz255.
Import Qz253 Qz259 Qz248 Qz7d Qzfd Qzd6 Qzce Qz11.




Definition depth_test:=panLang.If (fst(fst depth_parts)) reject_branch panLang.Skip.


Import panLang.
Import panProps.
Import extra.
Import Qza8 Qz8c Qze5 Qz19b Qz1c8.
Definition launch_args:=match launch_tail with Seq (Call _ _ args) _=>args|_=>[] end.
Local Opaque evaluate source_work guest_table.






(** Sequences ending in a return cannot fall through, even when an earlier
    statement throws or returns first. *)
Fixpoint ends_in_return (p:prog 64):bool:=match p with
| Seq _ q=>ends_in_return q|panLang.Return _=>true|_=>false end.
Lemma no_fallthrough {F} p:ends_in_return p=true -> forall (s t:state 64 F),evaluate(p,s)<>(None,t).
Proof.
induction p;try discriminate.
- intros Q s t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,s)) as [[r|] mid];[discriminate|exact (IHp2 Q mid t E)].
- intros _ s t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e);[destruct (_<=?_)|];discriminate.
Qed.
Lemma success_depth_test {F} (s u:state 64 F) :
evaluate(depth_test,s)=(None,u) -> u=s /\ source_work statement_steps depth_test s=Some 10.
Proof.
unfold depth_test;intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s (fst(fst depth_parts))) as [[[w]| | ]|] eqn:G;try discriminate.
destruct(negb(bool_decide(w=n2w 0))) eqn:Taken.
- exfalso;exact(no_fallthrough reject_branch eq_refl _ _ E).
- rewrite evaluate_eqn in E;injection E as <-;split;[reflexivity|].
rewrite source_work_unfold;cbn [work_layer];rewrite G,Taken;reflexivity.
Qed.
Lemma depth_test_returns_zero {F} (s t:state 64 F) rv :
evaluate(depth_test,s)=(Some(panSem.Return rv),t) -> rv=ValWord(n2w 0).
Proof.
apply(all_returns_sound (fun e=>match e with panLang.Const w=>bool_decide(w=n2w 0)|_=>false end) (fun rv=>rv=ValWord(n2w 0))).
- intros e Test st v E;destruct e;try discriminate Test;apply bool_decide_spec in Test;subst;injection E;auto.
- reflexivity.
Qed.



Import Qz1a3.
End Qz25a.

Module Qz25b.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import Qz24f Qz24a Qz24e Qz24d Qz251 Qz1c5 Qz1c2 Qz1bf Qz250 Qz1c6 Qz17 Qzc Qz10 Qz3 Qz7f Qz90 Qz125 Qz1 Qz50 Qz248 Qz191.
Open Scope N_scope.

Import Qz252 Qz256 Qz126 Qz5 Qz7e Qze6 Qz254 Qz255.
Import Qz253 Qz259 Qz248 Qz7d Qzfd Qzd6 Qzce Qz11.
Definition frame_start_mark (p:panLang.prog 64):=match p with panLang.Seq(panLang.Call _ f _) _=>bool_decide(f=strlit "frame_start")|_=>false end.




Import Qz1bb.


Import Qz49 Qz198 Qz19b Qz1c8 Qz126.
Import panLang.
Import panProps.
Import extra.

Definition frame_start_leaf:=nullary_leaf(strlit "frame_start").


Definition ordinary_entry {F} (s:state 64 F):=set_var (strlit "csnap")(ValWord(n2w 0))s.
Local Opaque evaluate source_work guest_table function_body.
Lemma skip_create_prelude {F} (s:state 64 F):has_word s (strlit "kind") (n2w 1) ->
evaluate(child_prelude,ordinary_entry s)=(None,ordinary_entry s) /\
source_work statement_steps child_prelude (ordinary_entry s)=Some 5.
Proof.
intro K;assert(V:eval (ordinary_entry s)(Var Local(strlit "kind"))=Some(ValWord(n2w 1))) by
(change (FLOOKUP((locals s) |+ (strlit "csnap",ValWord(n2w 0)))(strlit "kind")=Some(ValWord(n2w 1)));rewrite FLOOKUP_UPDATE;exact K).
set(g:=match child_prelude with If g _ _=>g|_=>Const(n2w 0) end).
assert(G:eval (ordinary_entry s) g=Some(ValWord(n2w 0))).
{ change (eval (ordinary_entry s)(Cmp asm.Equal (Var Local(strlit "kind"))(Const(n2w 2)))=Some(ValWord(n2w 0))).
cbn [eval];change (FLOOKUP(locals(ordinary_entry s))(strlit "kind")=Some(ValWord(n2w 1))) in V;rewrite V;reflexivity. }
set(b:=match child_prelude with If _ b _=>b|_=>Skip end).
change (evaluate(If g b Skip,ordinary_entry s)=(None,ordinary_entry s) /\ source_work statement_steps (If g b Skip)(ordinary_entry s)=Some 5).
split;[rewrite evaluate_eqn;cbn [evaluate_body];rewrite G;rewrite evaluate_eqn;reflexivity|
rewrite source_work_unfold;cbn [work_layer];rewrite G;reflexivity].
Qed.




Import Qza8 Qz25a Qz1a3.
Lemma frame_start_lookup:lookup_code guest_table (strlit "frame_start") (@nil(panSem.v 64))=
Some(function_body guestFn_frame_start,(FEMPTY,One)).
Proof. unfold lookup_code;assert(D:FLOOKUP guest_table (strlit "frame_start")=Some([],(function_body guestFn_frame_start,One))) by (vm_compute;reflexivity).
rewrite D;match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
End Qz25b.

Module Qz25c.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import Qz24f Qz24a Qz24e Qz24d Qz251 Qz1c5 Qz1c2 Qz1bf Qz250 Qz1c6 Qz17 Qzc Qz10 Qz3 Qz7f Qz90 Qz125 Qz1 Qz50 Qz248 Qz191.
Open Scope N_scope.

Import Qz252 Qz256 Qz126 Qz5 Qz7e Qze6 Qz254 Qz255.
Definition launch_event_cap:=launch_overhead+7651819651708+135.



Definition remaining_launch (flag:panSem.v 64) j:=if bool_decide(flag=ValWord(n2w 1)) then j else 0.
Definition launch_receipt {F} (s:state 64 F) op j residual:=
exists f (entry mid:state 64 F) flag work,
(op=244 /\ f=guestFn_op_delegatecall \/ op=250 /\ f=guestFn_op_staticcall) /\
reached (function_body f) (set_locals FEMPTY(dec_clock s)) (function_body guestFn_generic_call) entry /\
evaluate(function_body guestFn_generic_call,entry)=(Some(panSem.Return flag),mid) /\
source_work statement_steps (function_body guestFn_generic_call) entry=Some work /\
residual=remaining_launch flag work /\ 48+j<=launch_event_cap+residual.




Definition launch_row {F} (s t:state 64 F) e residual :=
match e with opcode_returned b j=>if access_opcode b then
exists pc z rv,let at_call:=frame_call_state(before_selection s)pc in let entry:=dispatch_entry at_call (w2w b) in
eval s (gas_load(strlit "ev")0)=Some pc /\ eval at_call frame_opcode_fetch=Some(ValWord(w2w b)) /\
evaluate(dispatcher,entry)=(Some(panSem.Return rv),z) /\ state_frame t=state_frame z /\
launch_receipt entry (w2n b) j residual else residual=event_work e
| _=>residual=event_work e end.
Inductive launch_trace {F}:state 64 F->state 64 F->list frame_event->list N->Prop:=
| launch_end s:launch_trace s s [] []
| launch_next s u t e es r rs:launch_row (dec_clock s) u e r ->
evaluate(frame_iteration,dec_clock s)=(None,u) -> launch_trace u t es rs ->
launch_trace s t (e::es) (r::rs).
End Qz25c.

Module Qz25d.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import Qz24f Qz24a Qz24e Qz24d Qz251 Qz1c5 Qz1c2 Qz1bf Qz250 Qz1c6 Qz17 Qzc Qz10 Qz3 Qz7f Qz90 Qz125 Qz1 Qz50 Qz248 Qz191.
Open Scope N_scope.

Import Qz252 Qz256 Qz126 Qz5 Qz7e Qze6 Qz254 Qz255.
Import Qz253 Qz259 Qz248 Qz7d Qzfd Qzd6 Qzce Qz11.
Import Qz25b Qz25a Qz25c Qz1a3 Qz19b Qz1c8.
Definition child_setup_cap:=6416369603881+5856480364930.
Definition measured_start {F} f (s:state 64 F) k:=exists entry mid out,
reached (function_body f) s (function_body guestFn_frame_start) entry /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),mid) /\
source_work statement_steps (function_body guestFn_frame_start) entry=Some k.


Definition start_residual {F} (s:state 64 F) e r :=
match e with opcode_returned b _=>if access_opcode b then
r=0 \/ exists pc f, eval s (gas_load(strlit "ev")0)=Some pc /\
(w2n b=244 /\ f=guestFn_op_delegatecall \/ w2n b=250 /\ f=guestFn_op_staticcall) /\
let at_call:=frame_call_state(before_selection s)pc in
eval at_call frame_opcode_fetch=Some(ValWord(w2w b)) /\
measured_start f (set_locals FEMPTY(dec_clock(dispatch_entry at_call (w2w b)))) r
else r=event_work e | _=>r=event_work e end.
Inductive start_trace {F}:state 64 F->state 64 F->list frame_event->list N->Prop:=
| start_end s:start_trace s s [] []
| start_next s u t e es r rs:start_residual (dec_clock s) e r ->evaluate(frame_iteration,dec_clock s)=(None,u) ->
start_trace u t es rs ->start_trace s t (e::es) (r::rs).
End Qz25d.

Module ProtectedGlobal.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz1 Qz4a.
Open Scope N_scope.
Import Qz51 Qz52 Qz3.
Import Ast.
Import Qz50.
Section ProtectedGlobal.
Variable key:mlstring.
Definition global_call {F} f := forall (vs:list (panSem.v 64)) pc ls sh,lookup_code guest_table f vs=Some(pc,(ls,sh)) ->
forall (s t:state 64 F) r, code s=guest_table -> evaluate(pc,s)=(r,t) -> FLOOKUP(globals t) key=FLOOKUP(globals s) key.
Definition global_env {F} allow := forall f,allow f=true -> @global_call F f.
Definition elementary_global_frame (p:prog 64) := match p with
| Assign Global dst _=>bool_decide(dst<>key)
| panLang.Break|panLang.Continue|ShMemStore _ _ _|ExtCall _ _ _ _ _|Skip|Assign Local _ _|Store _ _|Store32 _ _|StoreByte _ _|panLang.Return _|Raise _ _ =>true | _=>false end.
Fixpoint globals_check (allow:mlstring->bool) (p:prog 64) := match p with
| Seq a b|If _ a b=>globals_check allow a && globals_check allow b
| While _ b|Dec _ _ _ b=>globals_check allow b
| DecCall _ _ f _ b=>allow f && globals_check allow b
| panLang.Call (Some(None,None)) f _=>allow f
| _=>elementary_global_frame p end.
Definition global_frame {F} p := forall (s t:state 64 F) r,code s=guest_table ->
evaluate(p,s)=(r,t) -> FLOOKUP(globals t) key=FLOOKUP(globals s) key.
Local Opaque guest_table evaluate.
Lemma elementary_globals {F} p : elementary_global_frame p=true -> @global_frame F p.
Proof.
destruct p;intro Check;cbn [elementary_global_frame] in Check;try discriminate Check;
try match type of Check with (match ?k with Local=>_ | Global=>_ end)=_=>destruct k end;
intros st t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
unfold sh_mem_store in E;
repeat first [solve [injection E as <- <-;reflexivity]|
solve [injection E as <- <-;cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;apply bool_decide_spec in Check;destruct (decide _);congruence]|
match type of E with context [match ?x with _=>_ end]=>destruct x end].
Qed.
Lemma while_keeps_global {F} g b:@global_frame F b -> @global_frame F (While g b).
Proof. exact (@while_preserves_observation F _ (fun s=>FLOOKUP(globals s)key) g b). Qed.
Lemma globals_check_sound {F} allow : @global_env F allow -> forall p,globals_check allow p=true -> @global_frame F p.
Proof.
intros Env p;induction p;cbn [globals_check];try apply elementary_globals;try (intro Q;apply while_keeps_global,IHp,Q).
all:intros Check st t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct (eval st e);[|injection E as <- <-;reflexivity];destruct (bool_decide _);[|injection E as <- <-;reflexivity].
destruct (evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;match type of B with evaluate(_,?x)=_=>exact (IHp Check x _ _ C B) end.
- apply Bool.andb_true_iff in Check as [L R];destruct (evaluate(p1,st)) as [[res|] u] eqn:B;
[injection E as <- <-;exact (IHp1 L _ _ _ C B)|].
rewrite (IHp2 R _ _ _ (eq_trans (evaluate_code_invariant _ _ _ _ B) C) E);exact (IHp1 L _ _ _ C B).
- apply Bool.andb_true_iff in Check as [L R];destruct (eval st e) as [[[w]| | ]|];try solve [injection E as <- <-;reflexivity].
destruct (negb _);[exact (IHp1 L _ _ _ C E)|exact (IHp2 R _ _ _ C E)].
- destruct o as [[[dst|][handler|]]|];try (cbn [elementary_global_frame] in Check;discriminate Check).
destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;reflexivity];rewrite C in E;
destruct (lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct (clock st=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];
pose proof (Env _ Check _ _ _ _ L (set_locals ls (dec_clock st)) _ _ C B) as G;
try destruct (negb _);injection E as <- <-;exact G.
- apply Bool.andb_true_iff in Check as [Cf Cp];destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;reflexivity];rewrite C in E;
destruct (lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct (clock st=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];pose proof (Env _ Cf _ _ _ _ L (set_locals ls (dec_clock st)) _ _ C B) as G;
try solve [injection E as <- <-;exact G].
destruct (_ && _)%bool;[|injection E as <- <-;exact G];destruct (evaluate(p,_)) as [o z] eqn:T;injection E as <- <-.
match type of T with evaluate(_,?x)=_=>exact (eq_trans (IHp Cp x _ _ (eq_trans (evaluate_code_invariant _ _ _ _ B) C) T) G) end.
Qed.

End ProtectedGlobal.
Fixpoint routine_keeps_global key (depth:nat) (f:mlstring):bool:=
match depth with O=>false | S d=>match FLOOKUP guest_table f with
|Some(_,(p,_))=>globals_check key (routine_keeps_global key d) p |None=>false end end.
Local Opaque guest_table evaluate.
Lemma routine_keeps_global_sound {F} key depth:@global_env key F (routine_keeps_global key depth).
Proof.
induction depth;intros f H;[discriminate H|].
cbn [routine_keeps_global] in H;destruct (FLOOKUP guest_table f) as [[args [b sh]]|] eqn:Fn;[|discriminate H].
intros vs pc ls rt L;unfold lookup_code in L;rewrite Fn in L;destruct (_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
exact (globals_check_sound key _ IHdepth b H).
Qed.
End ProtectedGlobal.

Module Qz25f.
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
Import Qz50 Qz60.
Import Qz1c2 Qz1c4 Qz1b.
Import Qz1c5 Qz6f Qzf.
Import Qz1c6 Qz1c1 Qz1c3.

Import Qz250 Qz7d Qz8f.
Definition epilogue_call:prog 64:=Call(Some(None,None))(strlit "frame_epilogue") [].
Lemma clean_epilogue {F} (s t:state 64 F) rv j:
eval s (gas_load(strlit "ev")160)=Some(ValWord(n2w 0)) ->
evaluate(function_body guestFn_frame_epilogue,s)=(Some(panSem.Return rv),t) ->
source_work statement_steps (function_body guestFn_frame_epilogue) s=Some j ->
state_frame t=state_frame s /\ j=11.
Proof.
intros Err E W.
cbv [function_body guestFn_frame_epilogue body] in E,W.
lazymatch type of E with evaluate(Seq ?p _,_)=_=>destruct (returned_seq_grade p _ _ _ _ _ (fun a b v H=>falls_through_sound p eq_refl a b _ H) E W)
as (mid & g & h & Choose & G & End & H & ->) end.
lazymatch type of Choose with evaluate(If ?test _ _,_)=_=>assert (Off:eval s test=Some(ValWord(n2w 0))) by
(change (eval s (Cmp NotEqual (gas_load(strlit "ev")160) (Const(n2w 0)))=Some(ValWord(n2w 0)));
cbn [eval] in *;rewrite Err;reflexivity) end.
rewrite evaluate_eqn in Choose;cbn [evaluate_body] in Choose;rewrite Off in Choose.
change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in Choose.
rewrite evaluate_eqn in Choose;injection Choose as <-.
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_);try discriminate End;injection End as _ <-.
rewrite source_work_unfold in G,H;cbn [work_layer] in G;rewrite Off in G;injection G as <-;injection H as <-;split;reflexivity.
Qed.

Definition root_finish:prog 64:=match frame_finish_select with If _ (Seq _ (Seq _ (If _ p _))) _=>p|_=>panLang.Skip end.
Example root_finish_quote:guest_quote statement_steps 0 root_finish=Some 14.
Proof. vm_compute;reflexivity. Qed.
Lemma take_true_grade {F} g a b (s t:state 64 F) k:
eval s g=Some(ValWord(n2w 1)) -> evaluate(If g a b,s)=(None,t) ->
source_work statement_steps (If g a b) s=Some k ->
exists j,evaluate(a,s)=(None,t) /\ source_work statement_steps a s=Some j /\ k=1+operand_steps g+j.
Proof.
intros G E W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite G in E.
rewrite source_work_unfold in W;cbn [work_layer] in W;rewrite G in W.
change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in E,W;rewrite <-source_work_unfold in W.
destruct(source_work_total statement_steps a s) as (j & J);rewrite J in W;injection W as <-;exists j;auto.
Qed.
Lemma root_finish_price {F} (s t:state 64 F) k:
code s=guest_table -> has_word s (strlit "done")(n2w 1) ->
eval s (gas_load(strlit "ev")160)=Some(ValWord(n2w 0)) ->
eval s (gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0)) ->
evaluate(frame_finish_select,s)=(None,t) -> source_work statement_steps frame_finish_select s=Some k ->
k<=40 /\ has_word t (strlit "go")(n2w 0).
Proof.
intros C D Err Root E W.
assert (On:eval s (Cmp NotEqual (Var Local(strlit "done")) (Const(n2w 0)))=Some(ValWord(n2w 1))) by (cbn [eval];rewrite D;reflexivity).
destruct (take_true_grade _ _ _ _ _ _ On E W) as (j & Selected & J & K).
destruct (normal_sequence_work _ _ _ _ _ Selected J) as (u & a & b & Skip & A & Remaining & B & ->).
rewrite evaluate_eqn in Skip;injection Skip as <-;rewrite source_work_unfold in A;injection A as <-.
destruct (normal_sequence_work _ _ _ _ _ Remaining B) as (z & c & d & Epi & Cost & Branch & U & ->).
destruct (discard_returned_grade _ _ _ _ _ Epi Cost) as (vs & p & ls & sh & rv & fin & g & Args & L & Run & G & -> & ->).
assert (Fn:FLOOKUP guest_table(strlit "frame_epilogue")=Some([],(function_body guestFn_frame_epilogue,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
destruct (clean_epilogue (set_locals ls (dec_clock s)) fin rv g Err Run G) as (Data & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set (start:=st) in * end.
assert (R:eval start (gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0))).
{ change (eval (state_frame fin) (gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0)));rewrite Data;exact Root. }
assert (Ctl:eval start (Cmp Equal (gas_load(strlit "cur_cont")16) (Const(n2w 0)))=Some(ValWord(n2w 1))) by (cbn [eval] in *;rewrite R;reflexivity).
destruct(take_true_grade _ _ _ _ _ _ Ctl Branch U) as (h & Finish & H & ->).
assert (Cz:code start=guest_table) by (change (code fin=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Run);exact C).
pose proof(guest_quote_sound statement_steps 0 root_finish 14 root_finish_quote start h Cz H) as Cheap.
split.
- change (k=4+(1+1+(1+(1+11)+(7+h)))) in K;lia.
- destruct(seq_done _ _ _ _ Finish) as (x & _ & More);destruct(seq_done _ _ _ _ More) as (y & _ & Put).
destruct(assignment_state _ _ _ _ Put) as (v & [= <-] & ->);apply bind_same.
Qed.

Lemma cleanup_root_budget {F} (s t:state 64 F) k:
code s=guest_table -> eval s (gas_load(strlit "ev")160)=Some(ValWord(n2w 0)) ->
eval s (gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0)) -> cleanup_step s t k -> 4+k<=75.
Proof.
intros C Err Root (mid & u & j & _ & D & Same & Run & J & End & Which).
assert (Cm:code mid=guest_table) by (change (code (state_frame mid)=guest_table);rewrite Same;exact C).
assert (Em:eval mid (gas_load(strlit "ev")160)=Some(ValWord(n2w 0))) by
(change (eval (state_frame mid) (gas_load(strlit "ev")160)=Some(ValWord(n2w 0)));rewrite Same;exact Err).
assert (Rm:eval mid (gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0))) by
(change (eval (state_frame mid) (gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0)));rewrite Same;exact Root).
destruct(root_finish_price mid u j Cm D Em Rm Run J);lia.
Qed.
End Qz25f.
