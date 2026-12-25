From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0007 ProofBatch0022 ProofBatch0002 ProofBatch0012 ProofBatch0023 ProofBatch0024 ProofBatch0025 ProofBatch0001 ProofBatch0006 ProofBatch0031 ProofBatch0011 ProofBatch0030 ProofBatch0035 ProofBatch0010 ProofBatch0034 ProofBatch0013 ProofBatch0003 ProofBatch0029 ProofBatch0021 ProofBatch0014 ProofBatch0005 ProofBatch0008 ProofBatch0009 ProofBatch0027 ProofBatch0028 ProofBatch0016 ProofBatch0017 ProofBatch0032.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.semantics Require ast.
From Stdlib Require Logic.Classical_Pred_Type.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module Qz480.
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
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import list.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2.
Import Qz463 Qz465.
Import Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz3e1.
Import Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz55 Qz54 Qz40.

Import Qz473.
Import Qz3e4 Qz17c Qz17b Qz16f Qz17a Qz466.
Import Qz474 Qz469 Qz1b3 Qz2c Qz1a9.
Import Qz475 Qz476.

Import Qz477.
Import Qz478.
Import Qz47c.
Import Qz47d.
Import Qz47e Qz47f.
Definition generic_decls:=[guestFn_generic_call;guestFn_generic_create].
Definition handler_decls:=[guestFn_op_create;guestFn_op_call;guestFn_op_callcode;guestFn_op_delegatecall;guestFn_op_create2;guestFn_op_staticcall].


Definition fn_params(d:decl 64):=match d with Function fd=>params fd|_=>[] end.


Definition opcode_decl(op:N):decl 64:=match op with
|240=>guestFn_op_create|241=>guestFn_op_call|242=>guestFn_op_callcode|244=>guestFn_op_delegatecall|245=>guestFn_op_create2|_=>guestFn_op_staticcall end.
Lemma opcode_installed op:activation_opcode op=true ->List.In(opcode_decl op)handler_decls /\
FLOOKUP guest_table(activation_name op)=Some([],(function_body(opcode_decl op),One)).
Proof.
unfold activation_opcode;rewrite existsb_exists;intros(x & In & Eq);apply N.eqb_eq in Eq;subst op.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
all:split;[unfold opcode_decl,handler_decls;cbn [List.In];tauto|vm_compute;reflexivity].
Qed.
Local Opaque guest_table guestAst opcode_decl generic_decls handler_decls.
End Qz480.

Module Qz481.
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
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import list.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2.
Import Qz463 Qz465.
Import Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz3e1.
Import Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz55 Qz54 Qz40.

Import Qz473.
Import Qz3e4 Qz17c Qz17b Qz16f Qz17a Qz466.
Import Qz474 Qz469 Qz1b3 Qz2c Qz1a9.
Import Qz475 Qz476.

Import Qz47a Qz2df.
Definition evm_quiet {F}(p:prog 64):=forall(s t:state 64 F) v,code s=guest_table ->evaluate(p,s)<>(Some(Exception(strlit "EvmErr")v),t).
Definition quiet_environment {F}(allow:mlstring->bool):=forall f vs p ls rt,allow f=true ->
lookup_code (a:=64) guest_table f vs=Some(p,(ls,rt)) ->@evm_quiet F p.
Fixpoint check_quiet (allow:mlstring->bool)(p:prog 64):bool:=match p with
| Seq a b|If _ a b=>check_quiet allow a &&check_quiet allow b|Dec _ _ _ k=>check_quiet allow k
| DecCall _ _ f _ k=>allow f &&check_quiet allow k
| panLang.Call(Some(_,Some(tag,(_,h)))) _ _=>bool_decide(tag=strlit "EvmErr") &&check_quiet allow h
| panLang.Call(Some(_,None)) f _=>allow f
| panLang.Store _ _|Assign _ _ _|panLang.Skip|panLang.Return _=>true|_=>false end.
Local Opaque evaluate guest_table.
Theorem check_quiet_sound {F} allow (env: @quiet_environment F allow) p:check_quiet allow p=true ->@evm_quiet F p.
Proof.
revert p;fix IH 1;intro p;destruct p;cbn [check_quiet];intro Q;try discriminate Q;intros st t val Cs E.
all:try solve[lazymatch type of E with evaluate(?q,_)=_=>exact(Qz2df.no_throw_checked q eq_refl st t _ val E) end|exact(store_no_exception _ _ st t _ val E)].
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e) as [v|];[|discriminate E];destruct(bool_decide _);[|discriminate E];destruct(evaluate(p,_)) as [r u] eqn:B;injection E as -> _;match type of B with evaluate(_,?en)=_=>exact(IH p Q en _ _ Cs B) end.
- apply andb_true_iff in Q as(A & B);destruct(evaluate(p1,st)) as [[x|] u] eqn:R;[injection E as -> _;exact(IH p1 A _ _ _ Cs R)|exact(IH p2 B _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ R) Cs) E)].
- apply andb_true_iff in Q as(A & B);destruct(eval st e) as [[[w]| | ]|];try discriminate E;destruct(negb _);[exact(IH p1 A _ _ _ Cs E)|exact(IH p2 B _ _ _ Cs E)].
- destruct o as [[dst h]|];[|discriminate Q];destruct(extra.OPT_MMAP _ _) as [vs|];[|discriminate E].
rewrite Cs in E;destruct(lookup_code _ _ _) as [[body [ls rt]]|] eqn:L;[|discriminate E];destruct(clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_)) as [[x|] u] eqn:R;[destruct x as [| | | |ret|tag exn|evt]|];try discriminate E.
+ destruct(negb _) in E;[discriminate E|];destruct dst as [[vk k]|];[destruct(is_valid_value _ _ _ _) in E|];discriminate E.
+ destruct h as [[label [key handler]]|].
* apply andb_true_iff in Q as(Tag & H);apply bool_decide_spec in Tag;subst label.
destruct(bool_decide _) eqn:Match in E;[|injection E as Eq _ _;subst tag;discriminate Match].
destruct(FLOOKUP _ _) in E;[|discriminate E];destruct(_ && _)%bool in E;[|discriminate E].
match type of E with evaluate(_,?en)=_=>exact(IH handler H en _ _ (eq_trans(evaluate_code_invariant _ _ _ _ R) Cs) E) end.
* injection E as -> -> _;match type of R with evaluate(_,?en)=_=>exact(env _ _ _ _ _ Q L en _ _ Cs R) end.
- apply andb_true_iff in Q as(A & K);destruct(extra.OPT_MMAP _ _) as [vs|];[|discriminate E];rewrite Cs in E.
destruct(lookup_code _ _ _) as [[body [ls rt]]|] eqn:L;[|discriminate E];destruct(clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_)) as [[x|] u] eqn:R;[destruct x as [| | | |ret|tag exn|evt]|];try discriminate E.
+ destruct(_ && _)%bool in E;[|discriminate E];destruct(evaluate(p,_)) as [r z] eqn:B;injection E as -> _;match type of B with evaluate(_,?en)=_=>exact(IH p K en _ _ (eq_trans(evaluate_code_invariant _ _ _ _ R) Cs) B) end.
+ injection E as -> -> _;match type of R with evaluate(_,?en)=_=>exact(env _ _ _ _ _ A L en _ _ Cs R) end.
Qed.
End Qz481.

Module Qz482.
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
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import list.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2.
Import Qz463 Qz465.
Import Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz3e1.
Import Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz55 Qz54 Qz40.

Import Qz473.
Import Qz3e4 Qz17c Qz17b Qz16f Qz17a Qz466.
Import Qz474 Qz469 Qz1b3 Qz2c Qz1a9.
Import Qz475 Qz476.

Import Qz47a Qz2df.
Import Qz481.
Definition current_key:=strlit "cur_cont".
End Qz482.

Module Qz483.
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

Import Qzd4.
Lemma merge_call_cut {F} tail (s t:state 64 F) child ret :
code s=guest_table -> has_word s (strlit "child") child ->
evaluate(Seq child_merge_call tail,s)=(Some(panSem.Return ret),t) ->
exists (start last u:state 64 F) value,
evaluate(function_body guestFn_incorporate_child_on_error,start)=(Some(panSem.Return value),last) /\
globals start=globals s /\ memory start=memory s /\ has_word start (strlit "child") child /\
globals u=globals last /\ memory u=memory last /\ locals u=locals s /\
evaluate(tail,u)=(Some(panSem.Return ret),t) /\evaluate(child_merge_call,s)=(None,u).
Proof.
intros Code Child E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn child_merge_call) in E.
cbn [child_merge_call evaluate_body extra.OPT_MMAP eval] in E;rewrite Child in E.
assert (Fn:FLOOKUP guest_table (strlit "incorporate_child_on_error")=
Some ([(strlit "child",One)],(function_body guestFn_incorporate_child_on_error,One))) by (vm_compute;reflexivity).
cbn [option.OPTION_BIND Basics.compose] in E;unfold lookup_code in E;rewrite Code,Fn in E.
destruct (_ && _)%bool eqn:Shape in E;[|discriminate E].
destruct (clock s=?0) eqn:Tick in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct (evaluate (function_body guestFn_incorporate_child_on_error,_)) as [[r|] last] eqn:Body;try discriminate E.
destruct r;try discriminate E;destruct (negb _) eqn:Valid in E;[discriminate E|].
lazymatch type of Body with evaluate(_,?st)=_=>exists st,last,(set_locals (locals s) last),v end.
split;[exact Body|];repeat split;try exact E;try reflexivity.
rewrite evaluate_eqn;cbn [child_merge_call evaluate_body extra.OPT_MMAP eval];rewrite Child;cbn [option.OPTION_BIND Basics.compose];unfold lookup_code;rewrite Code,Fn,Shape,Tick,fix_clock_evaluate,Body,Valid;reflexivity.
Qed.
End Qz483.

Module Qz484.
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


Import Qz81 Qzd3.
Lemma repay_stores_cut {F} tail (s t:state 64 F) ev reg reservoir spill rep ret :
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) ->
has_word s repay_key rep -> eval s (frame_slot 64)=Some(ValWord reg) ->
eval s (frame_slot 72)=Some(ValWord reservoir) -> eval s (frame_slot 192)=Some(ValWord spill) ->
evaluate(repay_stores tail,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(tail,u)=(Some(panSem.Return ret),t) /\
memory u (ev+n2w 64)%w=panSem.Word(reg+rep)%w /\
memory u (ev+n2w 72)%w=panSem.Word(reservoir-rep)%w /\
memory u (ev+n2w 192)%w=panSem.Word(spill-rep)%w /\reached(repay_stores tail)s tail u /\
(forall a,(forall i,List.In i [64;72;192] ->a<>(ev+n2w i)%w) ->memory u a=memory s a).
Proof.
intros Ev Rep R B S Run.
destruct (return_after_store _ _ _ _ _ _ Run) as (u & Credit & Tail).
destruct (return_after_store _ _ _ _ _ _ Tail) as (v & Debit & Tail').
destruct (return_after_store _ _ _ _ _ _ Tail') as (z & Clear & End).
assert (K:eval s repay_value=Some(ValWord rep)) by exact Rep.
pose proof (sum_of_loads s _ _ _ _ R K) as A.
pose proof (gas_address_eval s _ ev 64 Ev) as P.
destruct (stored_word _ _ _ _ _ _ P A Credit) as (_ & C & First).
destruct (store_keeps_bindings _ _ _ _ Credit) as (Lu & Gu).
assert (Eu:FLOOKUP (globals u) (strlit "ev")=Some(ValWord ev)) by (rewrite Gu;exact Ev).
assert (Ku:eval u repay_value=Some(ValWord rep)) by (change (FLOOKUP (locals u) repay_key=Some(ValWord rep));rewrite Lu;exact Rep).
assert (Bu:eval u (frame_slot 72)=Some(ValWord reservoir)) by
(eapply other_slot_load;[exact Ev|exact P|exact B|exact Credit|frame_offsets|eauto]).
assert (Su:eval u (frame_slot 192)=Some(ValWord spill)) by
(eapply other_slot_load;[exact Ev|exact P|exact S|exact Credit|frame_offsets|eauto]).
assert (D:eval u (Op Sub [frame_slot 72;repay_value])=Some(ValWord(reservoir-rep)%w))
by (cbn [eval extra.OPT_MMAP];rewrite Bu,Ku;reflexivity).
pose proof (gas_address_eval u _ ev 72 Eu) as Q.
destruct (stored_word _ _ _ _ _ _ Q D Debit) as (_ & B' & Other).
destruct (store_keeps_bindings _ _ _ _ Debit) as (Lv & Gv).
assert (Ev':FLOOKUP (globals v) (strlit "ev")=Some(ValWord ev)) by (rewrite Gv;exact Eu).
assert (Kv:eval v repay_value=Some(ValWord rep)) by (change (FLOOKUP (locals v) repay_key=Some(ValWord rep));rewrite Lv;exact Ku).
assert (Sv:eval v (frame_slot 192)=Some(ValWord spill)) by
(eapply other_slot_load;[exact Eu|exact Q|exact Su|exact Debit|frame_offsets|eauto]).
assert (D':eval v (Op Sub [frame_slot 192;repay_value])=Some(ValWord(spill-rep)%w))
by (cbn [eval extra.OPT_MMAP];rewrite Sv,Kv;reflexivity).
destruct (stored_word _ _ _ _ _ _ (gas_address_eval v _ ev 192 Ev') D' Clear) as (_ & S' & Other').
exists z;split;[exact End|];split;[rewrite Other',Other by frame_offsets;exact C|].
split;[rewrite Other' by frame_offsets;exact B'|split;[exact S'|]].
split;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Credit)]|exact(seq_right_run _ _ _ _ Debit)]|exact(seq_right_run _ _ _ _ Clear)]|].
intros a Out;rewrite Other',Other,First;[reflexivity|apply Out;cbn;auto|apply Out;cbn;auto|apply Out;cbn;auto].
Qed.
End Qz484.

Module Qz485.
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


Import Qzd3 Qz3c3.
Import Qz484 Qz81 Qze3.
Theorem repayment_execution_cut {F} tail (s t:state 64 F) ev reg reservoir spill ret :
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) ->
eval s (frame_slot 64)=Some(ValWord reg) ->
eval s (frame_slot 72)=Some(ValWord reservoir) -> eval s (frame_slot 192)=Some(ValWord spill) ->
evaluate(repay_region tail,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F) regular' reservoir' spill',
evaluate(tail,u)=(Some(panSem.Return ret),last) /\ memory last=memory t /\ code u=code t /\
memory u (ev+n2w 64)%w=panSem.Word regular' /\
memory u (ev+n2w 72)%w=panSem.Word reservoir' /\
memory u (ev+n2w 192)%w=panSem.Word spill' /\
w2n regular'<=w2n reg+N.min (w2n reservoir) (w2n spill) /\
w2n regular'+w2n reservoir'<=w2n reg+w2n reservoir /\
w2n regular'+w2n spill'<=w2n reg+w2n spill /\reached(repay_region tail)s tail u /\
(forall a,(forall i,List.In i [64;72;192] ->a<>(ev+n2w i)%w) ->memory u a=memory s a).
Proof.
intros Ev R B S Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (x & last & Init & Body & ->).
change (eval s (frame_slot 72)=Some x) in Init;rewrite B in Init;injection Init as <-.
set (entry:=set_var repay_key (ValWord reservoir) s) in *.
assert (Rep:has_word entry repay_key reservoir) by
(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert (Cond:eval entry (Cmp Lower (frame_slot 192) repay_value)=
Some(ValWord(if w2n spill <? w2n reservoir then n2w 1 else n2w 0))).
{ assert (Sp:eval entry (frame_slot 192)=Some(ValWord spill)) by exact S.
cbn [eval];rewrite Sp;change (eval entry repay_value) with (FLOOKUP (locals entry) repay_key);rewrite Rep.
cbn [ValWord word_cmp];rewrite word_lo_w2n;reflexivity. }
set(test:=If (Cmp Lower (frame_slot 192) repay_value) (Assign Local repay_key (frame_slot 192)) panLang.Skip).
assert(At:reached(repay_region tail)s (Seq test (repay_stores tail)) entry) by(eapply reached_child;[apply reached_root|apply dec_run with (val:=ValWord reservoir);[exact B|reflexivity]]).
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body;cbn [evaluate_body] in Body;rewrite Cond in Body.
match goal with |- ?conclusion=>assert (Post:forall (st:state 64 F) v,
FLOOKUP (globals st) (strlit "ev")=Some(ValWord ev) ->
has_word st repay_key v -> w2n v=N.min (w2n reservoir) (w2n spill) ->
eval st (frame_slot 64)=Some(ValWord reg) -> eval st (frame_slot 72)=Some(ValWord reservoir) ->
eval st (frame_slot 192)=Some(ValWord spill) ->
evaluate(repay_stores tail,st)=(Some(panSem.Return ret),last) -> evaluate(test,entry)=(None,st) ->memory st=memory s ->conclusion) end.
{ intros st v G K Min R' B' S' E Test Same.
destruct (repay_stores_cut _ _ _ _ _ _ _ _ _ G K R' B' S' E) as (u & Tail & C & D & Z & Cut & Keep).
exists u,last,(reg+v)%w,(reservoir-v)%w,(spill-v)%w.
split;[exact Tail|];split;[reflexivity|];split;[symmetry;exact(evaluate_code_invariant _ _ _ _ Tail)|];split;[exact C|];split;[exact D|];split;[exact Z|].
assert(Path:reached(repay_region tail)s tail u) by(eapply reached_trans;[eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Test)]|exact Cut]).
assert(Mem:forall a,(forall i,List.In i [64;72;192] ->a<>(ev+n2w i)%w) ->memory u a=memory s a) by(intros a Outside;rewrite(Keep a Outside),Same;reflexivity).
split;[|split;[|split;[|auto]]];pose proof(word_add_no_gain reg v).
all:try rewrite !word_sub_w2n by (apply WORD_LS;lia);lia. }
destruct (w2n spill <? w2n reservoir) eqn:L in Body.
- apply N.ltb_lt in L;change (negb (bool_decide(n2w 1=n2w 0:>word 64))) with true in Body;cbn iota in Body.
rewrite (evaluate_eqn (Assign _ _ _)) in Body;cbn [evaluate_body] in Body.
assert (Sp:eval entry (frame_slot 192)=Some(ValWord spill)) by exact S;rewrite Sp in Body.
destruct (is_valid_value _ _ _ _) eqn:Valid in Body;[|discriminate Body].
eapply (Post (set_var repay_key (ValWord spill) entry) spill);try eassumption;try lia.
+ unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ unfold test;rewrite evaluate_eqn;cbn [evaluate_body];rewrite Cond,(proj2(N.ltb_lt _ _) L).
change(evaluate(Assign Local repay_key (frame_slot 192),entry)=(None,set_var repay_key (ValWord spill) entry));rewrite evaluate_eqn;cbn [evaluate_body];rewrite Sp,Valid;reflexivity.
+ reflexivity.
- apply N.ltb_ge in L;change (negb (bool_decide(n2w 0=n2w 0:>word 64))) with false in Body;cbn iota in Body.
rewrite (evaluate_eqn panLang.Skip) in Body;eapply (Post entry reservoir);try eassumption;try lia.
+ unfold test;rewrite evaluate_eqn;cbn [evaluate_body];rewrite Cond;rewrite (proj2(N.ltb_ge _ _) L);change(evaluate(panLang.Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity.
+ reflexivity.
Qed.
End Qz485.

Module Qz486.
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

Import Qzd4.

Import Qz149 Qz3b9 Qz3c3 Qz50.
Import Qz483 Qz485 Qz81 Qze3.
Definition outside_refund (parent a:word 64):=forall i,List.In i [64;72;184;192] ->a<>(parent+n2w i)%w.
Theorem success_merge_cut {F} (s t:state 64 F) parent child ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
has_word s(strlit "child")child ->separate_child parent child ->
(forall i,List.In i merge_offsets ->(child+n2w 192)%w<>(parent+n2w i)%w) ->
(forall i,List.In i [64;72;192] ->memaddrs s(parent+n2w i)%w) ->
evaluate(function_body guestFn_incorporate_child_on_success,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F),evaluate(after_repayment,u)=(Some(panSem.Return ret),last) /\memory t=memory last /\code u=guest_table /\
spendable u parent<=spendable s parent+spendable s child /\
reached(function_body guestFn_incorporate_child_on_success)s after_repayment u /\
(forall a,outside_refund parent a ->memory u a=memory s a).
Proof.
intros Code Ev Child Sep ChildSp Dom Run.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run) Code) as Ct.
pose proof(proj1(evaluate_invariants _ _ _ _ Run)) as Dt.
rewrite success_merge_site in Run;destruct(merge_call_cut _ _ _ _ _ Code Child Run) as(en & post & mid & value & Merge & Gen & Men & Kid & Gmid & Mmid & Lmid & Tail & First).
assert(G:FLOOKUP(globals en)(strlit "ev")=Some(ValWord parent)) by(rewrite Gen;exact Ev).
destruct(child_return_cells _ _ _ _ _ G Kid Sep Merge) as(Gl & Merged & Outside).
assert(Parent:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord parent)) by(rewrite Gmid,Gl;exact G).
assert(KidMid:has_word mid(strlit "child")child) by(unfold has_word;rewrite Lmid;exact Child).
destruct(Merged 64 ltac:(cbn;auto)) as(pr & cr & P & Ch & Reg);destruct(Merged 72 ltac:(cbn;auto)) as(pb & cb & _ & _ & Bank).
destruct(return_after_store _ _ _ _ _ _ Tail) as(w & Add & Repay).
destruct(merge_slot_effect _ _ _ _ 192 Parent KidMid Add) as(ps & cs & PS & CS & Debt & Other).
destruct(store_keeps_bindings _ _ _ _ Add) as(_ & Gw).
assert(Ew:FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent)) by(rewrite Gw;exact Parent).
assert(Dw:memaddrs w=memaddrs s) by(rewrite <-Dt;symmetry;exact(proj1(evaluate_invariants _ _ _ _ Repay))).
destruct(repayment_execution_cut after_repayment w t parent (pr+cr)%w (pb+cb)%w (ps+cs)%w ret Ew)
as(u & last & rr & rb & rs & R & Mem & Cu & Rr & _ & Rs & _ & _ & Credit & Reach & Prefix).
- apply(frame_slot_read _ parent);[exact Ew|rewrite Dw;apply Dom;cbn;auto|unfold gas_cell;rewrite Other by frame_offsets;rewrite Mmid;exact Reg].
- apply(frame_slot_read _ parent);[exact Ew|rewrite Dw;apply Dom;cbn;auto|unfold gas_cell;rewrite Other by frame_offsets;rewrite Mmid;exact Bank].
- apply(frame_slot_read _ parent);[exact Ew|rewrite Dw;apply Dom;cbn;auto|exact Debt].
- exact Repay.
- unfold gas_cell in P,Ch,PS,CS;rewrite Men in P,Ch;rewrite Mmid in PS,CS.
rewrite Outside in PS by(intros i In;destruct In as[<-|[<-|[<-|[]]]];frame_offsets).
rewrite Outside in CS by exact ChildSp;rewrite Men in PS,CS.
exists u,last;split;[exact R|split;[symmetry;exact Mem|split;[congruence|]]].
split;[|split].
+ unfold spendable,cell_nat,gas_cell;rewrite Rr,Rs,P,Ch,PS,CS.
pose proof(word_add_no_gain pr cr);pose proof(word_add_no_gain ps cs);lia.
+ rewrite success_merge_site;eapply reached_trans;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ First)]|exact(seq_right_run _ _ _ _ Add)]|exact Reach].
+ intros a Dist;rewrite Prefix,Other,Mmid,Outside,Men;try reflexivity.
* intros i In;apply Dist;destruct In as[<-|[<-|[<-|[]]]];cbn;auto.
* apply Dist;cbn;auto.
* intros i In;apply Dist;destruct In as[<-|[<-|[<-|[]]]];cbn;auto.
Qed.
End Qz486.

Module Qz487.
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

Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Local Opaque guest_table.

Import Qzde.

Import Qzf2.
Import Qz148 Qz3e4.
Import Qz462 Qz467 Qz2dd Qz2dc Qz17b Qz17a Qz16f Qz81 Qz8f.
Import Qz325 Qz2b2.
Import Qz54.
Lemma decl_result_reached_frame {F} root (start:state 64 F) key sh e q (s t:state 64 F) r:
r<>Error ->reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some r,t) ->
exists x u,eval s e=Some x /\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some r,u) /\state_frame t=state_frame u.
Proof.
intros OK At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[x|]eqn:X in E;[|congruence].
destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|congruence].
destruct(evaluate(q,_))as[a u]eqn:B in E;injection E as -> <-.
exists x,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.
Lemma seq_assignment_result {F} where_ key e q (s t:state 64 F) r:
r<>Error -> evaluate(Seq(Assign where_ key e)q,s)=(Some r,t) ->
exists u,evaluate(Assign where_ key e,s)=(None,u) /\ evaluate(q,u)=(Some r,t).
Proof.
intros OK E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Assign where_ key e,s))as[[v|]u]eqn:A in E;[|eauto].
injection E as -> <-;rewrite evaluate_eqn in A;cbn[evaluate_body]in A;
destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];congruence.
Qed.
Definition switch_parent {F}(s:state 64 F)(parent previous:word 64):=set_global(strlit "cur_cont")(ValWord previous)(set_global(strlit "ev")(ValWord parent)s).
Theorem message_parent_switch {F} (s t:state 64 F) child rec parent previous kind msg result :
result<>Error ->
FLOOKUP (globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP (globals s) (strlit "ev")=Some(ValWord child) ->
frame_link s rec parent previous kind msg -> kind<>n2w 2 ->
evaluate(function_body guestFn_finish_child,s)=(Some result,t) ->
exists (u last:state 64 F),reached finish_body s finish_dispatch u /\FLOOKUP (globals u) (strlit "ev")=Some(ValWord parent) /\
FLOOKUP (globals u) (strlit "cur_cont")=Some(ValWord previous) /\
has_word u (strlit "child") child /\ has_word u (strlit "kind") kind /\
has_word u (strlit "msg") msg /\ state_frame u=state_frame(switch_parent s parent previous) /\
evaluate(finish_dispatch,u)=(Some result,last) /\ state_frame last=state_frame t /\
code u=code s /\ memaddrs u=memaddrs s /\
(forall flag,gas_cell s rec 64=panSem.Word flag -> has_word u (strlit "new_account_charged") flag).
Proof.
intros OK Rec Child (Parent & Prev & Kind & Msg) NotCreate E.
pose proof(reached_root finish_body s) as Path.
destruct (decl_result_reached_frame _ _ _ _ _ _ _ _ _ OK Path E) as (r & z & R & Step & Body & M0);clear Path;rename Step into Path;change (FLOOKUP (globals s) (strlit "cur_cont")=Some r) in R;rewrite Rec in R;injection R as <-.
destruct (decl_result_reached_frame _ _ _ _ _ _ _ _ _ OK Path Body) as (c & z' & C & Step & Body' & M1);clear Path;rename Step into Path;change (FLOOKUP (globals s) (strlit "ev")=Some c) in C;rewrite Child in C;injection C as <-.
assert (P0:gas_cell s rec 0=panSem.Word parent) by (unfold gas_cell;rewrite (proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell site ok :=
let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct (decl_result_reached_frame _ _ _ _ _ _ _ _ _ ok site E) as (val & z & V & Step & T & Mem);clear site;rename Step into site;
lazymatch type of V with eval ?st _=Some _=>
let H:=fresh "record" in assert (H:has_word st (strlit "rec") rec) by
(unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof (record_value st rec i _ val H cell V) as Eq;subst val;clear H V
end;clear E;rename T into E.
restore_binding rec Body' 0 P0 Path OK. restore_binding rec Body' 16 Kind Path OK. restore_binding rec Body' 40 Msg Path OK.
destruct (decl_result_reached_frame _ _ _ _ _ _ _ _ _ OK Path Body') as (refund & rz & ReadRefund & Step & RefundBody & RM);clear Path;rename Step into Path.
assert (Refund:forall flag,gas_cell s rec 64=panSem.Word flag -> refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>
apply (record_value st rec 64 flag refund);[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund] end. }
clear Body';rename RefundBody into Body'.
do 5 (let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct (decl_result_reached_frame _ _ _ _ _ _ _ _ _ OK Path Body') as (val & z & _ & Step & T & Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set (entry:=st) in Body' end.
assert (Words:has_word entry (strlit "rec") rec /\ has_word entry (strlit "child") child /\
has_word entry (strlit "kind") kind /\ has_word entry (strlit "msg") msg /\ has_word entry (strlit "parent") parent)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as (Re & Ch & K & M & P).
assert (Skip:eval entry (Cmp Equal (Var Local(strlit "kind")) (Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn [eval];rewrite K;cbn [ValWord word_cmp];unfold bool_decide;destruct (decide _);congruence || reflexivity. }
assert(Pre:evaluate(creation_finish_prefix,entry)=(None,entry)).
{ unfold creation_finish_prefix;cbn[drop_declarations function_body guestFn_finish_child body];rewrite evaluate_eqn;cbn[evaluate_body];rewrite Skip;change(evaluate(panLang.Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity. }
lazymatch type of Body' with evaluate(Seq ?q ?rest,_) = _ =>
change q with creation_finish_prefix in Body';
pose proof(reached_child _ _ _ _ _ _ Path (seq_right_run creation_finish_prefix rest entry entry Pre))as Visit end.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,Pre in Body';rename Body' into After.
lazymatch type of After with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_assignment_result _ _ _ rest entry _ _ OK After) as (u & SetEv & Next);pose proof(reached_child _ _ _ _ _ _ Visit (seq_right_run _ _ _ _ SetEv)) as V1 end.
rewrite evaluate_eqn in SetEv;cbn [evaluate_body eval] in SetEv;rewrite P in SetEv;destruct(is_valid_value _ _ _ _) in SetEv;[injection SetEv as <-|discriminate SetEv].
lazymatch type of Next with evaluate(Seq ?q ?rest,?ps)=_=>destruct(seq_assignment_result _ _ _ rest ps _ _ OK Next) as (d & SetRec & Dispatch);
pose proof(reached_child _ _ _ _ _ _ V1 (seq_right_run _ _ _ _ SetRec)) as V2 end.
rewrite evaluate_eqn in SetRec;cbn [evaluate_body] in SetRec.
lazymatch type of SetRec with context[eval ?st ?e]=>destruct(eval st e) as [v|] eqn:Read in SetRec end;[|discriminate SetRec].
pose proof(record_value _ rec 8 previous v Re Prev Read) as ->.
destruct(is_valid_value _ _ _ _) in SetRec;[injection SetRec as <-|discriminate SetRec].
lazymatch type of Dispatch with evaluate(_,?ds)=(_,?z)=>exists ds,z end.
split;[exact V2|];cbn [set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;try congruence.
intros flag W;unfold has_word;cbn [set_kvar set_global set_globals locals];unfold entry;cbn [set_global set_globals set_var set_locals locals];rewrite !FLOOKUP_UPDATE;rewrite (Refund flag W);reflexivity.
Qed.
End Qz487.

Module Qz488.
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

Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Local Opaque guest_table.

Import Qzde.

Import Qzf2.
Import Qz148 Qz3e4.
Import Qz462 Qz467 Qz2dd Qz2dc Qz17b Qz17a Qz16f Qz81 Qz8f.
Import Qz325 Qz2b2.
Import Qz487 Qz54.
Lemma decl_return_reached_mem {F} root (start:state 64 F) key sh e q (s t:state 64 F) v:
reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(panSem.Return v),t) ->
exists x u,eval s e=Some x /\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some(panSem.Return v),u) /\memory t=memory u.
Proof.
intros At E;destruct(decl_return_memory _ _ _ _ _ _ _ E) as(x & u & X & B & End).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite X in E;destruct(bool_decide _) eqn:Sh in E;[apply bool_decide_spec in Sh|discriminate E].
exists x,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.
End Qz488.

Module Qz489.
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

Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Local Opaque guest_table.

Import Qzde.

Import Qzf2.
Import Qz148 Qz149.
Import Qz2b2 Qz2b3 Qz17a.

Import Qz2b4 Qz81 Qze3 Qz17b.




Lemma false_branch_reached {F} root(start s:state 64 F) g p q:
reached root start(If g p q)s ->eval s g=Some(ValWord(n2w 0)) ->reached root start q s.
Proof. intros Site Test;exact(reached_child _ _ _ _ _ _ Site (branch_run g p q s _ Test)). Qed.
Lemma success_call_entered {F} root(start s t:state 64 F) child r:code s=guest_table ->has_word s(strlit "child")child ->
reached root start incorporate_success_call s ->evaluate(incorporate_success_call,s)=(r,t) ->completed r ->
reached root start(function_body guestFn_incorporate_child_on_success)(success_entry s child).
Proof.
intros C Ch At Run Done.
assert(Tick:clock s<>0).
{ intro Z;rewrite evaluate_eqn in Run;cbn [incorporate_success_call evaluate_body] in Run.
destruct(extra.OPT_MMAP _ _) in Run;[destruct(lookup_code _ _ _) as [[pc [ls rt]]|] in Run|];
try(rewrite Z in Run);injection Run as <- <-;destruct Done as [H|[v H]];discriminate H. }
assert(Fn:FLOOKUP guest_table(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(function_body guestFn_incorporate_child_on_success,One))) by(vm_compute;reflexivity).
eapply reached_child;[exact At|eapply(called_run _ _ _ _ _ _ One);exists [ValWord child];split;[cbn [extra.OPT_MMAP eval];rewrite Ch;reflexivity|split;[unfold lookup_code;rewrite C,Fn;destruct(_ && _)%bool eqn:Ok;[reflexivity|exfalso;rewrite evaluate_eqn in Run;cbn [incorporate_success_call evaluate_body extra.OPT_MMAP eval] in Run;rewrite Ch in Run;cbn [option.OPTION_BIND Basics.compose] in Run;unfold lookup_code in Run;rewrite C,Fn,Ok in Run;injection Run as <- <-;destruct Done as[Bad|[v Bad]];discriminate Bad]|exact Tick]]].
Qed.
End Qz489.

Module Qz48a.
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

Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Local Opaque guest_table.

Import Qzde.

Import Qzf2.
Import Qz148 Qz149.
Import Qz2b2 Qz2b3 Qz17a.

Import Qz2b4 Qz81 Qze3 Qz17b.
Import Qz3e4 Qz17c Qz2c8 Qz3be Qz3d2.
Definition dispatch_before_release:=match finish_dispatch with Seq p _=>p|_=>panLang.Skip end.
Example dispatch_before_release_check:keeps_key(strlit "ev")leaves_active dispatch_before_release=true.
Proof. vm_compute;reflexivity. Qed.
End Qz48a.

Module Qz48b.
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
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import list.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2.
Import Qz463 Qz465.
Import Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz3e1.
Import Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz55 Qz54 Qz40.

Import Qz473.
Import Qz3e4 Qz17c Qz17b Qz16f Qz17a Qz466.
Import Qz474 Qz469 Qz1b3 Qz2c Qz1a9.
Import Qz475 Qz476.

Import Qz477.
Import Qz478.
Import Qz47c.
Import Qz47d.
Import Qz47e Qz47f.
Import Qz480 Qz482.
Import Qz3b9 Qz2e2.
Import Qz3c3 Qz2c8 Qzd2 Qz149 Qz3be Qz2ec Qz3d2 Qzde Qz50 Qz8c Qz3d1.
Import lemmas.
Import Qz486 Qzd3.

Import Qz3c6 Qz3c7 Qz3c5 Qz3c0.
Import Qz3df.
Definition unary_statement (f:mlstring)(arg:exp 64):prog 64:=panLang.Call(Some(None,None)) f [arg].
Definition unary_entry {F}(s:state 64 F) param (w:word 64):=set_locals(FEMPTY |+ (param,ValWord w))(dec_clock s).
Lemma unary_return {F}(s t:state 64 F)f name arg w body:
FLOOKUP(code s) f=Some([(name,One)],(body,One)) ->eval s arg=Some(ValWord w) ->
evaluate(unary_statement f arg,s)=(None,t) ->
exists ret last,evaluate(body,unary_entry s name w)=(Some(panSem.Return ret),last) /\t=set_locals(locals s)last.
Proof.
intros Fn A E;rewrite evaluate_eqn in E;cbn [unary_statement evaluate_body extra.OPT_MMAP] in E;rewrite A in E;cbn [option.OPTION_BIND Basics.compose] in E.
unfold lookup_code in E;rewrite Fn in E;destruct (_ && _)%bool in E;[|discriminate E].
destruct(clock s=?0) in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_)) as [[r|] last] eqn:B;try discriminate E;destruct r;try discriminate E.
destruct(negb _) in E;[discriminate E|injection E as <-];exists v,last;split;reflexivity.
Qed.
End Qz48b.

Module Qz48c.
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
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import list.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2.
Import Qz463 Qz465.
Import Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz3e1.
Import Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz55 Qz54 Qz40.

Import Qz473.
Import Qz3e4 Qz17c Qz17b Qz16f Qz17a Qz466.
Import Qz474 Qz469 Qz1b3 Qz2c Qz1a9.
Import Qz475 Qz476.

Import Qz477.
Import Qz478.
Import Qz47c.
Import Qz47d.
Import Qz47e Qz47f.
Import Qz480 Qz482.
Import Qz3b9 Qz2e2.
Import Qz3c3 Qz2c8 Qzd2 Qz149 Qz3be Qz2ec Qz3d2 Qzde Qz50 Qz8c Qz3d1.
Import lemmas.
Import Qz486 Qzd3.

Import Qz3c6 Qz3c7 Qz3c5 Qz3c0.
Import Qz3df.
Import Qz48b Qz148.
Definition refund_if_charged : prog 64:=
If (Cmp NotEqual (Var Local(strlit "new_account_charged"))(panLang.Const(n2w 0)))
(unary_statement(strlit "credit_state_gas_refund")(panLang.Const(n2w 183600))) panLang.Skip.
Definition failed_message_arm:=match finish_dispatch with
|Seq (If _ _ (Seq (If _ yes _) _)) _=>yes|_=>panLang.Skip end.
Definition failed_message_result:=match failed_message_arm with
|Seq _ (Seq _ (Seq _ q))=>q|_=>panLang.Skip end.
Definition rollback_child_call:=unary_statement(strlit "rollback_child_access")(Var Local(strlit "child")).
Example failed_message_code:failed_message_arm=Seq rollback_child_call (Seq child_merge_call (Seq refund_if_charged failed_message_result)).
Proof. reflexivity. Qed.
End Qz48c.

Module Qz48d.
Import Qz17b Qz81 Qz17c Qz2df Qz47a.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3.
Import SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate.
Fixpoint nonthrowing_loop_code (p:prog 64) : bool :=
match p with
|Seq a b|If _ a b=>nonthrowing_loop_code a && nonthrowing_loop_code b
|Dec _ _ _ b|While _ b=>nonthrowing_loop_code b
|Store _ _|StoreByte _ _=>true
|_=>no_throw_leaf p end.
Lemma nonthrowing_loop_sound {F} (x:prog 64*state 64 F):
nonthrowing_loop_code(fst x)=true ->forall tag err t,evaluate x<>(Some(Exception tag err),t).
Proof.
induction x as [[p st] IH] using (well_founded_induction eval_lt_wf);cbn [fst snd].
intros Q tag err t E.
assert(Desc:forall q u,child_run p st q u ->nonthrowing_loop_code q=true ->forall v,evaluate(q,u)<>(Some(Exception tag err),v)).
{ intros q u Step H;exact(IH (q,u) (child_decreases _ _ _ _ Step) H tag err). }
clear IH;destruct p;try solve[exact(no_throw_checked _ Q _ _ _ _ E)|exact(store_no_exception _ _ _ _ _ _ E)|discriminate Q].
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e) as [val|] eqn:V;[|discriminate];destruct(bool_decide _) eqn:S;[apply bool_decide_spec in S|discriminate].
destruct(evaluate(p,_)) as [o u] eqn:B;injection E as -> _;exact(Desc _ _ (dec_run _ _ _ _ _ _ V S) Q _ B).
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate.
- apply Bool.andb_true_iff in Q as [A B];destruct(evaluate(p1,st)) as [[res|] u] eqn:L.
+ injection E as -> <-;exact(Desc _ _ (seq_left_run _ _ _) A _ L).
+ exact(Desc _ _ (seq_right_run _ _ _ _ L) B _ E).
- apply Bool.andb_true_iff in Q as [A B];destruct(eval st e) as [[[w]| | ]|] eqn:G;try discriminate.
pose proof(branch_run _ p1 p2 _ _ G) as Step;destruct(negb _);[exact(Desc _ _ Step A _ E)|exact(Desc _ _ Step B _ E)].
- destruct(eval st e) as [[[w]| | ]|] eqn:G;try discriminate;destruct(negb _) eqn:Z;[|discriminate].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0) by(intro Eq;apply(proj2(bool_decide_spec _)) in Eq;congruence).
destruct(clock st=?0) eqn:C;[discriminate|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st)) as [[res|] u] eqn:R;[destruct res|];try discriminate.
all:try solve[injection E as -> -> <-;exact(Desc _ _ (while_body_run _ _ _ _ G Nz C) Q _ R)].
all:exact(Desc _ _ (while_next_run _ _ _ _ _ _ G Nz C R ltac:(auto)) Q _ E).
Qed.
Theorem memcpy_never_throws {F} (s t:state 64 F) tag err:
evaluate(function_body guestFn_memcpy,s)<>(Some(Exception tag err),t).
Proof. exact(nonthrowing_loop_sound (function_body guestFn_memcpy,s) eq_refl tag err t). Qed.
End Qz48d.

Module Qz48e.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import Qz3 Qz5 Qze3 Qz81 Qz48d Qz49.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition avoids_evm_error {F}(p:prog 64):=forall (s t:state 64 F) x,code s=guest_table ->
evaluate(p,s)<>(Some(Exception(strlit "EvmErr")x),t).
Lemma avoids_seq {F} p q:@avoids_evm_error F p ->@avoids_evm_error F q ->@avoids_evm_error F(Seq p q).
Proof.
intros P Q s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s)) as[[r|]u] eqn:B;[injection E as -> ->;exact(P _ _ _ C B)|exact(Q _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ B) C) E)].
Qed.
Lemma avoids_dec {F} k sh e p:@avoids_evm_error F p ->@avoids_evm_error F(Dec k sh e p).
Proof. intros P s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e);[destruct(bool_decide _)|];try discriminate E;destruct(evaluate(p,_)) as[r u] eqn:B;injection E as -> _;exact(P (set_var k v s) _ _ C B). Qed.
Lemma avoids_branch {F} g p q:@avoids_evm_error F p ->@avoids_evm_error F q ->@avoids_evm_error F(If g p q).
Proof. intros P Q s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as[[[w]| | ]|];try discriminate E;destruct(negb _) in E;[exact(P _ _ _ C E)|exact(Q _ _ _ C E)]. Qed.
Lemma avoids_loop {F} g p:@avoids_evm_error F p ->@avoids_evm_error F(While g p).
Proof.
intros P s;remember (clock s) as fuel eqn:Z;revert s Z;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s g) as[[[w]| | ]|];try discriminate E;destruct(negb _) in E;[|discriminate E].
destruct(clock s=?0) eqn:Tick in E;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,dec_clock s)) as[[r|]u] eqn:B;[destruct r|];try discriminate E.
all:try solve[injection E as -> -> <-;exact(P (dec_clock s) _ _ C B)].
all:pose proof(evaluate_clock _ _ _ _ B) as Bound;change(clock u<=clock s-1) in Bound;exact(IH (clock u) ltac:(lia) u eq_refl t x (eq_trans(evaluate_code_invariant _ _ _ _ B) C) E).
Qed.
End Qz48e.

Module Qz48f.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import Qz3 Qz5 Qze3 Qz81 Qz48d Qz49.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz48e.
Definition callee_avoids {F}(name:mlstring):=forall (args:list(panSem.v 64)) p ls rt,
lookup_code guest_table name args=Some(p,(ls,rt)) ->@avoids_evm_error F p.
Lemma avoids_bound {F} name k sh args tail:@callee_avoids F name ->@avoids_evm_error F tail ->
@avoids_evm_error F (DecCall k sh name args tail).
Proof.
intros Fn P s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate E].
destruct(lookup_code _ _ _) as[[b[ls rt]]|] eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s))) as[[r|]z] eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_ && _)%bool in E;[|discriminate E].
destruct(evaluate(tail,_)) as[o u] eqn:R in E;injection E as -> _.
exact(P (set_var k v(set_locals(locals s)z)) _ _ (eq_trans(evaluate_code_invariant _ _ _ _ B) C) R).
- injection E as -> -> _;exact(Fn _ _ _ _ L (set_locals ls(dec_clock s)) _ _ C B).
Qed.
Lemma avoids_plain_call {F} name args dst:@callee_avoids F name ->@avoids_evm_error F (panLang.Call(Some(dst,None))name args).
Proof.
intros Fn s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|];[|discriminate E];destruct(lookup_code _ _ _) as[[b[ls rt]]|] eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s))) as[[r|]z] eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(negb _) in E;[discriminate E|];destruct dst as[[vk key]|];try discriminate E;destruct(is_valid_value _ _ _ _) in E;discriminate E.
- injection E as -> -> _;exact(Fn _ _ _ _ L (set_locals ls(dec_clock s)) _ _ C B).
Qed.
Lemma avoids_tail_call {F} name args:@callee_avoids F name ->@avoids_evm_error F (panLang.Call None name args).
Proof.
intros Fn s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|];[|discriminate E];destruct(lookup_code _ _ _) as[[b[ls rt]]|] eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s))) as[[r|]z] eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
all:try solve[destruct(negb _) in E;discriminate E].
injection E as -> -> _;exact(Fn _ _ _ _ L (set_locals ls(dec_clock s)) _ _ C B).
Qed.
End Qz48f.

Module Qz490.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import Qz3 Qz5 Qze3 Qz81 Qz48d Qz49.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz48e.
Lemma avoids_foreign_raise {F} tag e:tag<>strlit "EvmErr" ->@avoids_evm_error F(Raise tag e).
Proof. intros N s t v C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(FLOOKUP _ _),(eval s e);try discriminate E;destruct(_ && _)%bool in E;congruence. Qed.
Lemma avoids_shared_store {F} op a v:@avoids_evm_error F(ShMemStore op a v).
Proof. intros s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;case_evals E.
unfold sh_mem_store in E;repeat match type of E with context [if ?b then _ else _]=>destruct b;try discriminate E end;
destruct(ffi.call_FFI _ _ _ _);discriminate E.
Qed.
Lemma avoids_external_call {F} f a b c d:@avoids_evm_error F(panLang.ExtCall f a b c d).
Proof. intros s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;case_evals E.
repeat match type of E with context[match ?v with Some _=>_|None=>_ end]=>destruct v;try discriminate E end.
destruct(ffi.call_FFI _ _ _ _);discriminate E.
Qed.
End Qz490.

Module Qz491.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import Qz3 Qz5 Qze3 Qz81 Qz48d Qz49.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz48e Qz48f Qz490.
Fixpoint evm_error_free (allow:mlstring->bool)(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>evm_error_free allow a && evm_error_free allow b
|Dec _ _ _ q|While _ q=>evm_error_free allow q
|panLang.Call None f _|panLang.Call (Some(_,None)) f _=>allow f
|panLang.Call _ _ _=>false
|DecCall _ _ f _ q=>allow f && evm_error_free allow q
|Raise tag _=>negb(bool_decide(tag=strlit "EvmErr"))
|panLang.Break|panLang.Continue|ShMemStore _ _ _|panLang.ExtCall _ _ _ _ _=>true
|_=>nonthrowing_loop_code p end.
Lemma evm_error_free_sound {F} allow: (forall f,allow f=true ->@callee_avoids F f) ->
forall p,evm_error_free allow p=true ->@avoids_evm_error F p.
Proof.
intros Env p;induction p;intro B;cbn [evm_error_free] in B.
all:try solve[intros s t err C;exact(nonthrowing_loop_sound (_,s) B _ err t)].
all:try solve[intros s t err C E;rewrite evaluate_eqn in E;discriminate E].
all:try solve[apply avoids_dec;auto|apply avoids_loop;auto|apply avoids_shared_store|apply avoids_external_call].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply avoids_seq;auto].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply avoids_branch;auto].
all:try solve[apply avoids_foreign_raise;intro E;subst;discriminate B].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply avoids_bound;auto].
destruct o as[[dst [[tag[key h]]|]]|];[discriminate B|apply avoids_plain_call;auto|apply avoids_tail_call;auto].
Qed.
Fixpoint evm_safe_callee (fuel:nat)(name:mlstring):bool:=
match fuel with O=>false|S k=>match FLOOKUP guest_table name with
|Some(_, (p,_))=>evm_error_free(evm_safe_callee k)p|None=>false end end.
Lemma evm_safe_callee_sound {F} fuel name:evm_safe_callee fuel name=true ->@callee_avoids F name.
Proof.
revert name;induction fuel as[|k IH];intros name H;[discriminate H|].
cbn [evm_safe_callee] in H;intros args p ls rt L;unfold lookup_code in L.
destruct(FLOOKUP guest_table name) as[[ps[b sh]]|] eqn:Fn;[|discriminate H];destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
exact(evm_error_free_sound _ (fun f=>IH f) b H).
Qed.
End Qz491.

Module Qz492.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import Qz3 Qz5 Qze3 Qz81 Qz48d Qz49.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz48e Qz48f Qz491 Qz2b4 Qz2b2 Qz148 Qz48c Qzd4.
Definition message_set_retdata:=match cleanup_result with Seq p _=>p|_=>panLang.Skip end.
Definition checked_cleanup_helpers:list(prog 64):=[rollback_child_call;child_merge_call;refund_if_charged;incorporate_success_call;message_set_retdata;cleanup_copy;cleanup_release].
Example cleanup_helpers_checked:forallb(evm_error_free(evm_safe_callee 16)) checked_cleanup_helpers=true.
Proof. vm_compute;reflexivity. Qed.
Theorem cleanup_helpers_avoid_evm {F} p:List.In p checked_cleanup_helpers ->@avoids_evm_error F p.
Proof. intro In;apply(evm_error_free_sound _ (@evm_safe_callee_sound F 16));exact(proj1(forallb_forall _ _) cleanup_helpers_checked _ In). Qed.
End Qz492.

Module Qz493.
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
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import list.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2.
Import Qz463 Qz465.
Import Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz3e1.
Import Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz55 Qz54 Qz40.

Import Qz473.
Import Qz3e4 Qz17c Qz17b Qz16f Qz17a Qz466.
Import Qz474 Qz469 Qz1b3 Qz2c Qz1a9.
Import Qz475 Qz476.

Import Qz477.
Import Qz478.
Import Qz47c.
Import Qz47d.
Import Qz47e Qz47f.
Import Qz480 Qz482.
Import Qz3b9 Qz2e2.
Import Qz3c3 Qz2c8 Qzd2 Qz149 Qz3be Qz2ec Qz3d2 Qzde Qz50 Qz8c Qz3d1.
Import lemmas.
Import Qz486 Qzd3.

Import Qz3c6 Qz3c7 Qz3c5 Qz3c0.
Import Qz3df.
Import Qz48b Qz148.
Import Qz48c.
Lemma sequence_normal_parts {F}(p q:prog 64)(s t:state 64 F):evaluate(Seq p q,s)=(None,t) ->
exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(None,t).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate;destruct(evaluate(p,s)) as [[r|] u] eqn:E;[discriminate|eauto].
Qed.
End Qz493.

Module Qz494.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import Qz3 Qz5 Qze3 Qz81 Qz48d Qz49.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz48e Qz48f Qz491 Qz2b4 Qz2b2 Qz148 Qz48c Qzd4.
Import Qz492 Qz493.
Definition returned_message_arm:=Seq incorporate_success_call cleanup_result.
Definition message_result_push (r:prog 64):=match r with Seq _ p=>p|_=>panLang.Skip end.
Example failed_result_shape:failed_message_result=Seq message_set_retdata(message_result_push failed_message_result).
Proof. reflexivity. Qed.
Example returned_result_shape:cleanup_result=Seq message_set_retdata(message_result_push cleanup_result).
Proof. reflexivity. Qed.


Ltac checked_cleanup_statement:=apply cleanup_helpers_avoid_evm;cbv [checked_cleanup_helpers List.In];tauto.
End Qz494.

Module Qz495.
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

Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Local Opaque guest_table.

Import Qzde.

Import Qzf2.
Import Qz148 Qz149.
Import Qz2b2 Qz2b3 Qz17a.

Import Qz2b4 Qz489 Qz81.
Import Qz48a Qze3.
Import Qz48c Qzf0.

Import Qz494.
Definition create_dispatch_guard:=Cmp Equal(Var Local(strlit "kind"))(Const(n2w 2)):exp 64.
Definition create_dispatch:=match dispatch_before_release with If _ yes _=>yes|_=>panLang.Skip end.
Definition create_choice:=match create_dispatch with Dec _ _ _ p=>p|_=>panLang.Skip end.
Definition successful_create_result:=match create_choice with If _ _ no=>no|_=>panLang.Skip end.
Example create_choice_shape:create_dispatch=Dec(strlit "empty")One (Var Global(strlit "evm_empty"))create_choice /\
create_choice=If(Cmp NotEqual(child_gas_load 160)(Const(n2w 0))) failed_message_arm successful_create_result.
Proof. split;reflexivity. Qed.
End Qz495.

Module Qz496.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz8c Qz5 Qz3 Qz81 Qze1 ProtectedGlobal Qz17a Qz9e Qz2b4 Qz2b5 Qz17b.
Open Scope N_scope.

Local Opaque evaluate guest_table.
Import Qz2c8.
Fixpoint bound_frame_writes (allow:mlstring->bool) (offsets:list N) (p:prog 64):bool:=match p with
| Store a e=>slot_write offsets a e
| Seq a b|If _ a b=>bound_frame_writes allow offsets a && bound_frame_writes allow offsets b
| Dec _ _ _ b=>bound_frame_writes allow offsets b
| DecCall _ _ f _ q=>allow f && bound_frame_writes allow offsets q
| Call(Some(None,None)) f _=>allow f
| Assign Global k _=>bool_decide(k<>strlit "ev")
| Assign Local _ _|panLang.Skip|panLang.Return _|Raise _ _=>true
| _=>false end.
Lemma bound_writes_keep_pointer allow offsets p:bound_frame_writes allow offsets p=true ->
globals_check (strlit "ev") allow p=true.
Proof.
induction p;cbn [bound_frame_writes globals_check];intro Q;try discriminate Q;try reflexivity;try exact Q;try (apply IHp,Q).
- rewrite Bool.andb_true_iff in *;destruct Q as [A B];auto.
- rewrite Bool.andb_true_iff in *;destruct Q as [A B];auto.
- apply Bool.andb_true_iff in Q as [A B];apply Bool.andb_true_iff;split;[exact A|apply IHp,B].
Qed.

Definition bound_slot_calls allow offsets:=forall f (vs:list(panSem.v 64)) b ls rt,
allow f=true ->lookup_code guest_table f vs=Some(b,(ls,rt)) ->bound_frame_writes allow offsets b=true.
Lemma reached_bound_slots {F} root (start:state 64 F) ev allow offsets:
code start=guest_table ->FLOOKUP(globals start)(strlit "ev")=Some(ValWord ev) ->
@global_env (strlit "ev") F allow ->bound_slot_calls allow offsets ->bound_frame_writes allow offsets root=true ->
forall p s,reached root start p s ->
bound_frame_writes allow offsets p=true /\ FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev).
Proof.
intros Code Active G Calls Check p s Path;induction Path;[auto|destruct IHPath as [P Ev]].
pose proof(path_code _ _ Code _ _ Path) as C.
destruct H;cbn [bound_frame_writes] in P;try discriminate P.
- auto.
- apply Bool.andb_true_iff in P;tauto.
- apply Bool.andb_true_iff in P as [A B];split;[exact B|].
rewrite(globals_check_sound _ _ G _ (bound_writes_keep_pointer _ _ _ A) _ _ _ C H);exact Ev.
- apply Bool.andb_true_iff in P;destruct(negb _);tauto.
- destruct kind as [[[dst|] [h|]]|];try discriminate P.
destruct H as (vs & _ & L & _);rewrite C in L;split;[exact(Calls _ _ _ _ _ P L)|exact Ev].
- apply Bool.andb_true_iff in P as [A _];destruct H as(vs & _ & L & _);rewrite C in L;split;[exact(Calls _ _ _ _ _ A L)|exact Ev].
- destruct dst;discriminate P.
- apply Bool.andb_true_iff in P as[A Q];split;[exact Q|].
destruct H as(vs & _ & L & _);rewrite C in L.
exact(eq_trans(G f A vs body ls rt L (set_locals ls(dec_clock s)) u _ C H0) Ev).
Qed.

Theorem bound_slots_separate {F} root (start:state 64 F) ev allow offsets addr:
code start=guest_table ->FLOOKUP(globals start)(strlit "ev")=Some(ValWord ev) ->
@global_env (strlit "ev") F allow ->bound_slot_calls allow offsets ->bound_frame_writes allow offsets root=true ->
(forall i,List.In i offsets ->addr<>(ev+n2w i)%w) ->table_writes_separate root start addr.
Proof.
intros C Ev G Calls Check Disjoint;split.
- intros a e s dst v R A V;destruct(reached_bound_slots _ _ _ _ _ C Ev G Calls Check _ _ R) as [Ok Es].
destruct(checked_slot_word _ _ _ _ _ _ _ Ok Es A V) as (i & w & H & -> & ->).
split;[exact(Disjoint _ H)|exact I].
- intros a e s dst R;discriminate(proj1(reached_bound_slots _ _ _ _ _ C Ev G Calls Check _ _ R)).
Qed.

Definition bound_slot_routine allow offsets key:=match FLOOKUP guest_table key with
|Some(_, (b,_))=>bound_frame_writes allow offsets b|None=>false end.
Lemma bound_slot_calls_checked names offsets:
forallb (bound_slot_routine (member_name names) offsets) names=true ->
bound_slot_calls (member_name names) offsets.
Proof.
intros Q f vs b ls rt H L;apply member_name_in in H;apply forallb_forall with (x:=f) in Q;[|exact H].
unfold bound_slot_routine in Q;destruct(FLOOKUP guest_table f) as [[args [p sh]]|] eqn:D;[|discriminate Q].
unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- _ _;exact Q|discriminate L].
Qed.
End Qz496.

Module Qz497.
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


Import Qz3c5 Qz3c3.
Lemma add_sat_bound {F} (s t:state 64 F) x y out:
has_word s(strlit "a")x ->has_word s(strlit "b")y ->
evaluate(function_body guestFn_add_sat,s)=(Some(panSem.Return out),t) ->
exists tot,out=ValWord tot /\ w2n tot<=w2n x+w2n y.
Proof.
intros X Y Run;destruct(N.lt_ge_cases (w2n x+w2n y)(dimword 64)) as [Fit|Wrap].
- exists (x+y)%w;split;[exact(add_sat_no_overflow s t x y out X Y Fit Run)|apply Qz3c3.word_add_no_gain].
- destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & u & V & B & _).
cbn [eval extra.OPT_MMAP] in V;rewrite X,Y in V;injection V as <-;rewrite (proj1 WORD_ADD_0) in B.
set(st:=set_var (strlit "s") (ValWord(x+y)%w) s) in *.
assert(A:has_word st (strlit "a") x) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(S:has_word st (strlit "s") (x+y)%w) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in B;cbn [evaluate_body] in B;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in B.
cbn [evaluate_body eval] in B;rewrite S,A in B;cbn [ValWord word_cmp] in B.

all: repeat match type of B with context[if ?b then _ else _]=>destruct b eqn:? end.
all: try rewrite (evaluate_eqn panLang.Skip) in B;try rewrite (evaluate_eqn(panLang.Return _)) in B;cbn [evaluate_body eval] in B;try rewrite S in B.
all: repeat match type of B with context[if ?b then _ else _]=>destruct b eqn:? end;try discriminate.
all: injection B as <- _;eexists;split;[reflexivity|pose proof(w2n_lt(x+y)%w);pose proof(w2n_lt(n2w 18446744073709551615:word 64));lia].
Qed.
Theorem state_charge_all_words {F} (s t:state 64 F) ev reg bank debt amount ret :
code s=guest_table -> FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) -> has_word s (strlit "amount") amount ->
(forall i,List.In i [64;72;192] ->memaddrs s (ev+n2w i)%w) ->
state_gas_fields s ev reg bank debt ->
evaluate(function_body guestFn_charge_state_gas,s)=(Some(panSem.Return ret),t) ->
exists reg' bank' debt',state_gas_fields t ev reg' bank' debt' /\
w2n reg'+w2n bank'+w2n amount=w2n reg+w2n bank /\
w2n bank'=w2n bank-w2n amount /\ debt'=(debt+n2w (w2n amount-w2n bank))%w.
Proof.
intros C G A Dom [R [B D]] Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (bv & z & Bank & Body & ->).
change(eval s (frame_slot 72)=Some bv) in Bank;rewrite(frame_slot_read s ev 72 bank G (Dom 72 ltac:(cbn;auto)) B) in Bank;injection Bank as <-.
destruct(returned_decl _ _ _ _ _ _ _ Body) as (rv & u & Reg & Branch & ->).
change(eval s (frame_slot 64)=Some rv) in Reg;rewrite(frame_slot_read s ev 64 reg G (Dom 64 ltac:(cbn;auto)) R) in Reg;injection Reg as <-.
lazymatch type of Branch with evaluate(_,?st)=_=>set(entry:=st) in Branch end.
assert (Args:has_word entry (strlit "sgl") bank /\ has_word entry (strlit "gl") reg /\ has_word entry (strlit "amount") amount).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as (Be & Ge & Ae).
lazymatch type of Branch with evaluate(Seq (If _ ?yes _) _,_)=_=>pose proof(charge_guard yes _ _ _ _ _ _ _ _ Be Ae eq_refl Branch) as Test end.
destruct(N.ltb_spec (w2n bank) (w2n amount)) as [Low|Enough].
- destruct(returned_bind_state _ _ _ _ _ _ _ _ Test) as (vs & pc & ls & rt & v & mid & last & V & L & Call & Later & ->).
cbn [extra.OPT_MMAP eval] in V;rewrite Be,Ge in V;injection V as <-.
assert(Fn:FLOOKUP guest_table (strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code entry) with (code s) in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set (callee:=st) in Call end.
destruct(add_sat_bound callee mid bank reg v eq_refl eq_refl Call) as (tot & -> & Bound).
pose proof(@read_only_observation F _ (fun x=>x) (fun _=>false) ltac:(intros f Fail;discriminate Fail)
(function_body guestFn_add_sat) eq_refl callee mid _ C Call) as Fr.
lazymatch type of Later with evaluate(_,?st)=_=>set(pre:=st) in Later end.
assert (PA:has_word pre (strlit "amount") amount /\ has_word pre (strlit "tot") tot).
{ unfold pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct PA as [Ap T].
lazymatch type of Later with evaluate(Seq (If _ ?yes _) _,_)=_=>pose proof(charge_guard yes _ _ _ _ _ _ _ _ T Ap eq_refl Later) as Guard end.
destruct(N.ltb_spec (w2n tot) (w2n amount)) as [Poor|Can].
{ exfalso;rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite fix_clock_evaluate,(evaluate_eqn (Raise _ _)) in Guard;
cbn [evaluate_body eval] in Guard;destruct(FLOOKUP (eshapes pre) (strlit "EvmErr")) in Guard;[destruct(_ && _)%bool in Guard|];discriminate Guard. }
destruct(returned_decl _ _ _ _ _ _ _ Guard) as (rem & final & Val & Stores & ->).
assert(Bp:has_word pre (strlit "sgl") bank) by (unfold pre,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Be).
cbn [eval extra.OPT_MMAP] in Val;rewrite Ap,Bp in Val;injection Val as <-.
lazymatch type of Stores with evaluate(_,?st)=_=>set(w:=st) in Stores end.
assert(Gw:globals w=globals s) by exact(f_equal (@globals 64 F) Fr).
assert(Mw:memory w=memory s) by exact(f_equal (@memory 64 F) Fr).
assert(Dw:memaddrs w=memaddrs s) by exact(f_equal (@memaddrs 64 F) Fr).
assert(Active:FLOOKUP(globals w)(strlit "ev")=Some(ValWord ev)) by (rewrite Gw;exact G).
assert(Rg:has_word w (strlit "gl") reg) by (unfold w,pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Ge).
assert(Rem:has_word w (strlit "rem") (amount-bank)%w) by (unfold w,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Debt:eval w (frame_slot 192)=Some(ValWord debt)) by
(apply(frame_slot_read _ _ _ _ Active);[rewrite Dw;apply Dom;cbn;auto|unfold gas_cell;rewrite Mw;exact D]).
pose proof(state_spill_stores w final _ _ _ _ _ Active Rg Rem Debt Stores) as Fields.
exists (reg-(amount-bank))%w,(n2w 0),(debt+(amount-bank))%w;split;[exact Fields|].
assert(Diff:w2n(amount-bank)%w=w2n amount-w2n bank) by (rewrite word_sub_w2n by (apply WORD_LS;lia);reflexivity).
split;[rewrite word_sub_w2n by (apply WORD_LS;lia);change (w2n(n2w 0:word 64)) with 0;lia|].
split;[change(0=w2n bank-w2n amount);lia|rewrite <-Diff,n2w_w2n;reflexivity].
- destruct(return_after_store _ _ _ _ _ _ Test) as (v & Save & End).
assert(X:eval entry (Op Sub [Var Local(strlit "sgl");Var Local(strlit "amount")])=Some(ValWord(bank-amount)%w))
by (cbn [eval extra.OPT_MMAP];rewrite Be,Ae;reflexivity).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval entry _ ev 72 G) X Save) as (_ & New & Other).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;injection End as _ <-.
exists reg,(bank-amount)%w,debt;split.
+ change(state_gas_fields v ev reg (bank-amount)%w debt);unfold state_gas_fields,gas_cell.
split;[rewrite Other by frame_offsets;exact R|split;[exact New|rewrite Other by frame_offsets;exact D]].
+ rewrite word_sub_w2n by (apply WORD_LS;lia);replace (w2n amount-w2n bank) with 0 by lia;rewrite(proj1 WORD_ADD_0);repeat split;try reflexivity;lia.
Qed.

Import Qz3c7.
Theorem saturated_charge_credit {F} (s t:state 64 F) ev reg bank spill amount ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->has_word s(strlit "amount")amount ->
(forall i,List.In i [64;72;192] ->memaddrs s(ev+n2w i)%w) ->
state_gas_fields s ev reg bank spill ->
evaluate(function_body guestFn_charge_state_gas,s)=(Some(panSem.Return ret),t) ->
spendable t ev<=spendable s ev.
Proof.
intros C Ev A Dom Fields Run.
destruct(state_charge_all_words s t ev reg bank spill amount ret C Ev A Dom Fields Run) as (r & b & d & (Reg & _ & Debt) & Sum & Bank & ->).
destruct Fields as (R & _ & S);rewrite(measured_fields s ev _ _ R S),(measured_fields t ev _ _ Reg Debt).
pose proof(word_add_no_gain spill (n2w(w2n amount-w2n bank))) as Cap.
rewrite w2n_n2w,N.mod_small in Cap by(pose proof(w2n_lt amount);lia);lia.
Qed.
End Qz497.

Module Qz498.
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
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import list.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2.
Import Qz463 Qz465.
Import Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz3e1.
Import Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz55 Qz54 Qz40.

Import Qz473.
Import Qz3e4 Qz17c Qz17b Qz16f Qz17a Qz466.
Import Qz474 Qz469 Qz1b3 Qz2c Qz1a9.
Import Qz475 Qz476.

Import Qz477.
Import Qz478.
Import Qz47c.
Import Qz47d.
Import Qz47e Qz47f.
Import Qz480 Qz482.
Import Qz3b9 Qz2e2.
Import Qz3c3 Qz2c8 Qzd2 Qz149 Qz3be Qz2ec Qz3d2 Qzde Qz50 Qz8c Qz3d1.
Import lemmas.
Import Qz486 Qzd3.
Import Qz488 Qz489 Qz2b4 Qz2b2 Qz462.
Import Qz48a.
Import Qz48c.
Import Qz495 Qz3e4 Qz3df.
Import Qz2b5 Qz496 ProtectedGlobal Qz497 Qz3c0 Qz3c5 Qze4 Qz3bf Qz55 Qz3d1 Qz2e3.
Definition state_charge_slots:list N:=[64;72;192].
Definition state_charge_leaves:=[strlit "add_sat"].
Example state_charge_writes_checked:
List.forallb(bound_slot_routine(member_name state_charge_leaves)state_charge_slots)state_charge_leaves=true /\
List.forallb(preserves_key(strlit "ev")4)state_charge_leaves=true /\
bound_frame_writes(member_name state_charge_leaves)state_charge_slots(function_body guestFn_charge_state_gas)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem placed_state_charge {F}(s t:state 64 F) ev rec tail amount ret:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->has_word s(strlit "amount")amount ->
evaluate(function_body guestFn_charge_state_gas,s)=(Some(panSem.Return ret),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail).
Proof.
intros M (Ev & Cur & Ch) Geo A Run;pose proof(frame_gas_slot_access s ev M (proj1 Geo)) as Dom.
destruct(gas_cell s ev 64) as[reg] eqn:Reg;destruct(gas_cell s ev 72) as[bank] eqn:Bank;destruct(gas_cell s ev 192) as[spill] eqn:Spill.
pose proof(saturated_charge_credit s t ev reg bank spill amount ret (proj1 M) Ev A Dom (conj Reg(conj Bank Spill)) Run) as Bound.
destruct state_charge_writes_checked as(Calls & Globals & Slots).
assert(Outside:forall addr,(forall i,List.In i state_charge_slots ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
{ intros addr Far;pose proof(bound_slots_separate _ s ev _ _ addr (proj1 M) Ev (slot_globals_checked _ _ Globals)(bound_slot_calls_checked _ _ Calls) Slots Far) as Safe.
exact(run_memory_cell _ _ _ (proj1 M) Safe (_,s) (reached_root _ _) eq_refl _ _ Run). }
destruct(placed_basic _ _ _ Geo) as(Room & Head & Older).
assert(Keep:forall a,outside_live_frame ev a ->memory t a=memory s a).
{ intros a H;apply Outside;intros i [<-|[<-|[<-|[]]]];apply separated_live_slot;try assumption;lia. }
assert(Flag:cell_nat t ev 104=cell_nat s ev 104).
{ unfold cell_nat,gas_cell;rewrite Outside;[reflexivity|intros i [<-|[<-|[<-|[]]]] Eq;apply(f_equal w2n) in Eq;rewrite !frame_address in Eq by lia;lia]. }
assert(Bits:runnable_bit t ev rec=runnable_bit s ev rec).
{ unfold runnable_bit;rewrite Flag;unfold cell_nat,gas_cell;rewrite Keep;[reflexivity|apply Head;cbn;auto]. }
split.
- split;[rewrite(run_keeps_key _ _ (proj1 active_writer_table) (function_body guestFn_charge_state_gas,s) (proj1 M) eq_refl _ _ Run);exact Ev|split].
+ rewrite(run_keeps_key _ _ (proj2 active_writer_table) (function_body guestFn_charge_state_gas,s) (proj1 M) eq_refl _ _ Run);exact Cur.
+ apply(transport_spill_chain s t ev rec _ (outside_live_frame ev) Ch);[intros f [<-|I];[exact Head|exact(proj2(Older _ I))]|exact Keep].
- change(frame_weight t (ev,rec)+chain_weight t tail<=frame_weight s (ev,rec)+chain_weight s tail).
rewrite(total_footprint s t tail _ Older Keep);unfold frame_weight;cbn [fst snd];rewrite Bits;unfold spendable in Bound;lia.
Qed.
End Qz498.

Module Qz499.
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

Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Local Opaque guest_table.

Import Qzde.

Import Qzf2.
Import Qz148 Qz3e4.
Import Qz462 Qz467 Qz2dd Qz2dc Qz17b Qz17a Qz16f Qz81 Qz8f.
Import Qz325 Qz2b2.
Import Qz488.
Import Qz495 Qz489 Qz40.
Definition failed_create_restore:=discard "state_restore" [Var Local(strlit "csnap")].
Definition creation_select_snapshot:=match creation_finish_prefix with If _ yes _=>yes|_=>panLang.Skip end.
Definition creation_select_error:=match creation_select_snapshot with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition creation_deposit_handler:=match creation_select_error with If _ yes _=>yes|_=>panLang.Skip end.
Example failed_prefix_shape:creation_finish_prefix=If create_dispatch_guard creation_select_snapshot panLang.Skip /\
creation_select_snapshot=Dec(strlit "csnap")One(read_record 96)creation_select_error /\
creation_select_error=If(Cmp Equal(child_gas_load 160)(Const(n2w 0))) creation_deposit_handler failed_create_restore.
Proof. repeat split;reflexivity. Qed.
End Qz499.

Module Qz49a.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import Qz3 Qz5 Qze3 Qz81 Qz48d Qz49.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz48e.
Import Qz48f Qz491 Qz467 Qz499.
Import Qz55 Qz54 Qz56 Qz3c5 Qz48.
Definition error_preserves_frame {F}(p:prog 64):=forall(s t:state 64 F) exn,
code s=guest_table ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")exn),t) ->memory_globals t=memory_globals s.
Lemma readonly_error_frame {F} p:read_only (fun _=>false)p=true ->@error_preserves_frame F p.
Proof. intros Check s t x C E;exact(read_only_sound _ no_reads_sound _ Check s t _ C E). Qed.
Lemma declared_error_frame {F} key sh e p:@error_preserves_frame F p ->@error_preserves_frame F (Dec key sh e p).
Proof.
intros S s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e) as[v|];[|discriminate E].
destruct(bool_decide _);[|discriminate E];destruct(evaluate(p,_)) as[r u] eqn:Body;injection E as -> <-.
exact(S (set_var key v s) u x C Body).
Qed.
Lemma guarded_error_frame {F} g yes q:always_leaves yes=true ->@avoids_evm_error F yes ->@error_preserves_frame F q ->
@error_preserves_frame F (Seq (If g yes panLang.Skip)q).
Proof.
intros Leaves Safe Q s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E.
cbn [evaluate_body] in E;destruct(eval s g) as[[[w]| | ]|];try discriminate E;destruct(negb _) eqn:Guard.
- destruct(evaluate(yes,s)) as[[r|]u] eqn:Y;[injection E as -> ->;exact(False_rect _ (Safe _ _ _ C Y))|exact(False_rect _ (always_leaves_sound _ Leaves _ _ Y))].
- rewrite(evaluate_eqn panLang.Skip) in E;exact(Q s t x C E).
Qed.
Lemma bound_readonly_error_frame {F} key sh f es q:
(forall (vs:list(panSem.v 64)) b ls rt,lookup_code guest_table f vs=Some(b,(ls,rt)) ->read_only (fun _=>false)b=true) ->
@error_preserves_frame F q ->@error_preserves_frame F (DecCall key sh f es q).
Proof.
intros Pure Safe s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(extra.OPT_MMAP _ _) as[vs|];[|discriminate E].
destruct(lookup_code _ _ _) as[[b[ls rt]]|] eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s))) as[[r|]z] eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_ && _)%bool in E;[|discriminate E];destruct(evaluate(q,_)) as[o u] eqn:Q in E;injection E as -> <-.
pose proof(Safe (set_var key v(set_locals(locals s)z)) u x (eq_trans(evaluate_code_invariant _ _ _ _ B) C) Q) as End.
exact(eq_trans End (read_only_sound _ no_reads_sound _ (Pure _ _ _ _ L) (set_locals ls(dec_clock s)) z _ C B)).
- injection E as -> -> <-;exact(read_only_sound _ no_reads_sound _ (Pure _ _ _ _ L) (set_locals ls(dec_clock s)) z _ C B).
Qed.
Theorem state_charge_exception_unchanged {F}:@error_preserves_frame F (function_body guestFn_charge_state_gas).
Proof.
apply declared_error_frame,declared_error_frame,guarded_error_frame;[reflexivity|apply(evm_error_free_sound _ (@evm_safe_callee_sound F 1));reflexivity|].
apply bound_readonly_error_frame.
- intros vs b ls rt L;unfold lookup_code in L.
assert(Fn:FLOOKUP guest_table(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One))) by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L].
- apply guarded_error_frame;[reflexivity|apply(evm_error_free_sound _ (@evm_safe_callee_sound F 1));reflexivity|apply readonly_error_frame;reflexivity].
Qed.
End Qz49a.

Module Qz49b.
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
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import list.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2.
Import Qz463 Qz465.
Import Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz3e1.
Import Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz55 Qz54 Qz40.

Import Qz473.
Import Qz3e4 Qz17c Qz17b Qz16f Qz17a Qz466.
Import Qz474 Qz469 Qz1b3 Qz2c Qz1a9.
Import Qz475 Qz476.

Import Qz477.
Import Qz478.
Import Qz47c.
Import Qz47d.
Import Qz47e Qz47f.
Import Qz480 Qz482.
Import Qz3b9 Qz2e2.
Import Qz3c3 Qz2c8 Qzd2 Qz149 Qz3be Qz2ec Qz3d2 Qzde Qz50 Qz8c Qz3d1.
Import lemmas.
Import Qz486 Qzd3.
Import Qz488 Qz489 Qz2b4 Qz2b2 Qz462.
Import Qz48a.
Import Qz48c.
Import Qz495 Qz3e4 Qz3df.
Import Qz2b5 Qz496 ProtectedGlobal Qz497 Qz3c0 Qz3c5 Qze4 Qz3bf Qz55 Qz3d1 Qz2e3.
Import Qz498 Qz47a Qz49a Qz48b Qz47b.
Definition gas_fee_name state_fee:=if state_fee:bool then strlit "charge_state_gas" else strlit "charge_gas".
Definition gas_fee_body state_fee:=function_body(if state_fee:bool then guestFn_charge_state_gas else guestFn_charge_gas).
Example gas_fee_lookup state_fee:FLOOKUP guest_table(gas_fee_name state_fee)=Some([(strlit "amount",One)],(gas_fee_body state_fee,One)).
Proof. destruct state_fee;vm_compute;reflexivity. Qed.
Definition paid_regular state_fee (amount:word 64)(normal:bool):N:=if (negb state_fee && normal)%bool then w2n amount else 0.
Theorem gas_fee_call_chain {F}(s t:state 64 F) state_fee arg amount ev rec tail r:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->eval s arg=Some(ValWord amount) ->
evaluate(unary_statement(gas_fee_name state_fee)arg,s)=(r,t) ->(r=None \/ exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)+paid_regular state_fee amount (match r with None=>true|_=>false end)<=chain_weight s ((ev,rec)::tail).
Proof.
intros M Ch Place A E End;unfold unary_statement in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E;rewrite A in E.
cbn [option.OPTION_BIND Basics.compose] in E;unfold lookup_code in E;rewrite(proj1 M),gas_fee_lookup in E.
destruct(_ && _)%bool in E;[|injection E as <- <-;destruct End as[Bad|[x Bad]];discriminate Bad].
destruct(clock s=?0) in E;[injection E as <- <-;destruct End as[Bad|[x Bad]];discriminate Bad|];rewrite fix_clock_evaluate in E.
set(en:=unary_entry s (strlit "amount")amount).
lazymatch type of E with context[evaluate(gas_fee_body _,?st)]=>change st with en in E end.
destruct(same_memory_chain s en ev rec tail eq_refl Ch) as(Ce & We).
assert(Amt:has_word en(strlit "amount")amount) by(unfold en,unary_entry,has_word;cbn [set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(evaluate(gas_fee_body state_fee,en)) as[[o|] v] eqn:Call;[destruct o as[| | | |out|tag exn|evt]|];try solve[injection E as <- <-;destruct End as[Bad|[x Bad]];discriminate Bad].
- destruct(negb _) in E;[injection E as <- <-;destruct End as[Bad|[x Bad]];discriminate Bad|injection E as <- <-].
assert(Done:current_chain v ev rec tail /\chain_weight v ((ev,rec)::tail)+paid_regular state_fee amount true<=chain_weight en ((ev,rec)::tail)).
{ destruct state_fee.
- destruct(placed_state_charge en v ev rec tail amount out M Ce Place Amt Call) as(Cv & Weight);split;[exact Cv|change (chain_weight v ((ev,rec)::tail)+0<=chain_weight en ((ev,rec)::tail));lia].
- destruct(charge_placed_chain en v ev rec tail amount out M Ce Place Amt Call) as(Cv & Weight);split;[exact Cv|change(chain_weight v ((ev,rec)::tail)+w2n amount<=chain_weight en ((ev,rec)::tail));lia]. }
destruct Done as(Cv & Less);destruct(same_memory_chain v (set_locals(locals s)v) ev rec tail eq_refl Cv) as(Ct & Wt);split;[exact Ct|rewrite Wt,<-We;exact Less].
- injection E as <- <-;destruct End as[Bad|[x B]];[discriminate Bad|injection B as -> ->].
assert(Same:memory_globals v=memory_globals en).
{ destruct state_fee;[exact(state_charge_exception_unchanged en v _ (proj1 M) Call)|exact(charge_exception_unchanged en v _ _ (proj1 M) Call)]. }
destruct(same_memory_chain en (empty_locals v) ev rec tail Same Ce) as(Ct & Wt);split;[exact Ct|destruct state_fee;change(chain_weight (empty_locals v) ((ev,rec)::tail)+0<=chain_weight s ((ev,rec)::tail));lia].
Qed.
End Qz49b.

Module Qz49c.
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
Import Qz3df Qz3e1.
Local Opaque evaluate.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Definition root_funding_words(ev rec:word 64):list(word 64):=[(rec+n2w 16)%w;(ev+n2w 64)%w;(ev+n2w 192)%w].
Lemma root_credit_words {F}(s t:state 64 F) ev rec cap:root_credit s ev rec cap ->
FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") ->
FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont") ->
(forall a,List.In a(root_funding_words ev rec) ->memory t a=memory s a) ->root_credit t ev rec cap.
Proof.
intros Credit Ge Gc Mem.
destruct Credit as((Ev & Cur & Ch) & Gas).
assert(K:gas_cell s rec 16=panSem.Word(n2w 0)) by(inversion Ch as[ec rc H|ec rc pa pr kind msg fs NZ L Older];subst;[exact H|inversion Older]).
split.
- split;[rewrite Ge;exact Ev|split;[rewrite Gc;exact Cur|]].
apply spill_root;unfold gas_cell;rewrite Mem;[exact K|left;reflexivity].
- unfold spendable,cell_nat,gas_cell;rewrite !Mem;[exact Gas|right;right;left;reflexivity|right;left;reflexivity].
Qed.
Lemma protected_root_credit {F} root(start:state 64 F) site f args ev rec cap:
code start=guest_table ->leaves_active f=true ->
(forall s p ls rt,reached root start site s ->Qz81.entry_call s f args p ls rt ->
forall a,List.In a(root_funding_words ev rec) ->table_writes_separate p (set_locals ls(dec_clock s)) a) ->
preserves_invocation root start (fun s=>root_credit s ev rec cap) site f args.
Proof.
intros Code Allowed Layout s p ls rt r t At Credit Enter Run End.
pose proof(path_code _ _ Code _ _ At) as Cs;set(en:=set_locals ls(dec_clock s)) in *.
assert(Mem:forall a,List.In a(root_funding_words ev rec) ->memory t a=memory s a).
{ intros a I;exact(run_memory_cell p en a Cs (Layout s p ls rt At Enter a I) (p,en)(reached_root _ _) (checked_callee _ _ _ _ _ _ Cs Enter) r t Run). }
assert(G:forall key,List.forallb(entry_ok key leaves_active)(functions guestAst)=true ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key Table;exact(run_keeps_key _ _ Table (p,en) Cs (allowed_callee _ _ Table _ _ _ _ _ _ Cs Enter Allowed) r t Run). }
exact(root_credit_words s t ev rec cap Credit (G _ (proj1 active_writer_table)) (G _ (proj2 active_writer_table)) Mem).
Qed.
End Qz49c.

Module Qz49d.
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
Import Qzd0 Qz8f.
Local Opaque evaluate.
Import Qz64 Qz40 Qz41 Qz68 Qze8.
Import Qz1a3 Qzd1 Qzb3.
Import Qz106.
Import Qz4a Qz50 Qz8c Qz51 Qz67 Qz55 Qz56.
Import Qzf0 Qz1a4 Qz2b9 Qz2bc Qz18 Qzde.
Import Parameters.
Theorem completed_jump_scan {F}(s t:state 64 F) pc len r:
mapped s ->has_word s(strlit "pc")pc ->has_word s(strlit "n")len ->
evaluate(jd_loop,s)=(r,t) ->
(r=None ->w2n len<=w2n pc+33*jd_rank s) /\(forall v,r<>Some(panSem.Return v)).
Proof.
revert pc t r;remember(clock s) as k eqn:K;revert s K.
induction k as[k IH] using(well_founded_induction N.lt_wf_0).
intros s -> pc t r M P N Run.
change(evaluate(While jd_test jd_body,s)=(r,t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s jd_test) as[[[flag]| | ]|] eqn:G;try solve[injection Run as <- <-;split;discriminate].
destruct(bool_decide(flag=n2w 0)) eqn:Z;cbn [negb] in Run.
{ injection Run as <- <-;split;[intros _|discriminate].
apply bool_decide_spec in Z;subst flag;cbn [jd_test eval] in G;rewrite P,N in G.
change(Some(ValWord(if word_lo pc len then n2w 1 else n2w 0):panSem.v 64)=Some(ValWord(n2w 0))) in G.
rewrite word_lo_w2n in G;destruct(N.ltb_spec(w2n pc)(w2n len));[discriminate G|lia]. }
destruct(clock s=?0) eqn:Zero;[injection Run as <- <-;split;discriminate|apply N.eqb_neq in Zero].
destruct(evaluate(jd_body,dec_clock s)) as[[exit|] u] eqn:Step.
{ pose proof(falls_through_sound jd_body eq_refl _ _ _ Step) as Fall;destruct exit;try contradiction;injection Run as <- <-;split;discriminate. }
destruct(jd_pc_delta (dec_clock s) u pc P Step) as(d & Width & Next).
pose proof(counter_effect_sound (strlit "n") jd_body 0 eq_refl (dec_clock s) len N) as Nu;rewrite Step,(proj1 WORD_ADD_0) in Nu.
assert(Lt:clock u<clock s) by(pose proof(evaluate_clock _ _ _ _ Step) as C;cbn [clock dec_clock set_clock] in C;lia).
destruct(IH _ Lt u eq_refl (pc+d)%w t r (mapped_preserved _ _ _ _ Step M) Next Nu Run) as(Done & NoReturn).
split;[intro Success|exact NoReturn];specialize(Done Success).
pose proof(jd_advance (dec_clock s) u M Step) as Drop;change(jd_rank(dec_clock s)) with (jd_rank s) in Drop.
unfold word_add in Done;rewrite w2n_n2w in Done;pose proof(N.Div0.mod_le (w2n pc+w2n d)(dimword 64));lia.
Qed.
Import Qz2bb Qz4d Qz67 Qza1.
Theorem returned_jumpdest_length {F}(s t:state 64 F) len ret:
mapped s ->has_word s(strlit "n")len ->
evaluate(function_body guestFn_compute_jumpdests,s)=(Some(panSem.Return ret),t) ->
w2n len<=33*(heapEnd-sourceBase).
Proof.
intros M Len E;rewrite compute_jumpdests_shape in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & rv & u & last & Args & Look & Alloc & Body & End).
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Me:mapped entry) by exact(mapped_preserved _ _ _ _ Alloc M).
assert(Le:has_word entry(strlit "n")len) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
destruct(call_then_return _ _ _ _ _ _ Body) as(vs2 & p & local & sh & val & z & A & L & Clear & Scan).
destruct(returned_decl _ _ _ _ _ _ _ Scan) as(init & v & [= <-] & Loop & _).
lazymatch type of Loop with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert(P:has_word st0(strlit "pc")(n2w 0) /\has_word st0(strlit "n")len) by(unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(M0:mapped st0) by exact(mapped_preserved _ _ _ _ Clear Me).
change(evaluate(Seq jd_loop bitmap_finish,st0)=(Some(panSem.Return ret),v)) in Loop.
rewrite evaluate_eqn in Loop;cbn [evaluate_body] in Loop;rewrite fix_clock_evaluate in Loop.
destruct(evaluate(jd_loop,st0)) as[r mid] eqn:ScanLoop.
destruct(completed_jump_scan st0 mid (n2w 0) len r M0 (proj1 P)(proj2 P) ScanLoop) as(Bound & NoReturn).
destruct r as[out|];[injection Loop as -> ->;exfalso;apply(NoReturn ret);reflexivity|].
specialize(Bound eq_refl);change(w2n len<=33*jd_rank st0) in Bound.
eapply N.le_trans;[exact Bound|apply N.mul_le_mono_l].
unfold jd_rank;destruct(eval st0 jd_addr) as[[[addr]| | ]|];try apply N.le_0_l;apply N.sub_le_mono_l,N.le_max_l.
Qed.
Corollary returned_jumpdest_length_fits {F}(s t:state 64 F) len ret:
mapped s ->has_word s(strlit "n")len ->
evaluate(function_body guestFn_compute_jumpdests,s)=(Some(panSem.Return ret),t) ->
w2n len+63<dimword 64.
Proof.
intros M L E;pose proof(returned_jumpdest_length s t len ret M L E) as Bound.
let bound:=eval vm_compute in (33*(heapEnd-sourceBase)) in change (w2n len<=bound) in Bound.
change(dimword 64) with 18446744073709551616;lia.
Qed.
End Qz49d.

Module Qz49e.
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
Import Qz49d Qz18 Qz2bd Qz2c3 Qz2c4 Qz2b6 Qz2c0 Qz3b9.
Lemma returned_bitmap_header_length {F}(s t:state 64 F) msg len ret:
mapped s ->has_word s(strlit "msg")msg ->gas_cell s msg 120=panSem.Word len ->
evaluate(after_header,s)=(Some(panSem.Return ret),t) ->w2n len+63<dimword 64.
Proof.
intros Map Sr Len E;pose proof(proj1 Map) as C.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & last & Args & L & Call & Tail & ->).
change (extra.OPT_MMAP (eval s) [panLang.Load One (source_slot 112);panLang.Load One (source_slot 120)]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;destruct (eval s (panLang.Load One (source_slot 112))) as [codeval|] in Args;try discriminate Args.
cbn [eval] in Args;unfold source_slot in Args;rewrite (increment_eval s _ _ (n2w 120) Sr) in Args;cbn [ValWord mem_load mem_load_f is_wf_shape] in Args.
destruct (classical_dec _) as [Accessible|] in Args;try discriminate Args;unfold gas_cell in Len;rewrite Len in Args;injection Args as <-.
assert (Fn:FLOOKUP guest_table (strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(function_body guestFn_compute_jumpdests,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set (entry:=st) in Call end.
exact(returned_jumpdest_length_fits entry z len rv Map eq_refl Call).
Qed.
Theorem returned_frame_new_length {F}(s t:state 64 F) msg fp sp len ret:
mapped s ->has_word s(strlit "msg")msg ->
FLOOKUP(globals s)frame_key=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->w2n len+63<dimword 64.
Proof.
intros Map Msg Fp Sp Ord Sep Room Len E.
destruct(gas_cell s msg 40) as[gas] eqn:G;destruct(gas_cell s msg 48) as[bank] eqn:B.
destruct (frame_new_header_disjoint s t msg fp sp gas bank ret (proj1 Map) Msg Fp Sp Ord Sep Room G B E)
as (u & last & e & _ & R & LowFrame & Gap & Eu & Mu & Gas & Bank & Mt & Gt & MapU & (lo & hi & Low & High & Order & Below) & Far & Run).
assert (Lu:gas_cell u msg 120=panSem.Word len).
{ unfold gas_cell;rewrite Far by (rewrite frame_slot_offset by lia;lia);exact Len. }
exact(returned_bitmap_header_length u last msg len ret (MapU Map) Mu Lu Run).
Qed.
Theorem returned_frame_open_length {F}(s t:state 64 F) ev msg fp sp len ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->has_word s(strlit "msg")msg ->
FLOOKUP(globals s)frame_key=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->w2n len+63<dimword 64.
Proof.
intros Map Ev Msg Fp Sp Order Sep Room Len E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (pv & last & Read & Body & ->).
change (FLOOKUP (globals s) (strlit "ev")=Some pv) in Read;rewrite Ev in Read;injection Read as <-.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (vs & pc & ls & sh & val & u & z & Args & Lookup & New & Tail & ->).
assert (Arg:vs=[ValWord msg]).
{ cbn [extra.OPT_MMAP eval set_var set_locals locals] in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity. }
subst vs.
assert (Fn:FLOOKUP guest_table (strlit "frame_new")=Some([(strlit "msg",One)],(function_body guestFn_frame_new,One))) by (vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn [set_var set_locals code] in Lookup;rewrite (proj1 Map),Fn in Lookup;destruct (_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set (entry:=st) in New end.
exact(returned_frame_new_length entry u msg fp sp len val Map eq_refl Fp Sp Order Sep Room Len New).
Qed.
End Qz49e.

Module Qz49f.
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
Import Qz3df Qz3e1.
Local Opaque evaluate.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz18e Qz47a Qz47b Qz50 Qz49b Qz49c Qzef Qz2ec.
Import list.
Import Qz329 Qz328 Qz327 Qz51 Qz50 Qz7.
Lemma snapshot_root_credit {F}(s t:state 64 F) ev rec w cap:
root_credit s ev rec cap ->separated_records ev rec [] ->has_word s(strlit "snapshot")w ->
evaluate(snapshot_store,s)=(None,t) ->root_credit t ev rec cap.
Proof.
intros Fund Geo W Run;pose proof(proj1(proj2(proj1 Fund))) as Cur.
destruct(store_keeps_bindings _ _ _ _ Run) as(_ & G).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval s _ rec 24 Cur) (W:eval s (Var Local(strlit "snapshot"))=_) Run) as(_ & _ & AA).
apply(root_credit_words s t ev rec cap Fund);[rewrite G;reflexivity|rewrite G;reflexivity|].
pose proof(proj1(placed_basic _ _ _ Geo)) as Room;pose proof(proj1(proj2 Geo)) as Gap.
intros a [<-|[<-|[<-|[]]]];apply AA;intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_address in Eq by lia;lia.
Qed.
End Qz49f.

Module Qz4a0.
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
Import Qz3df Qz3e1.
Local Opaque evaluate.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz18e Qz47a Qz47b Qz50 Qz49b Qz49c Qzef Qz2ec.
Import list.
Import Parameters.
Import Qz49e Qz2e8 Qz3da Qz63 Qz197 Qz1e Qz3de Qz3b4 Qzde.
Import Qz32b Qz329 Qz49f Qz1da Qz36d Qzc Qz10 Qze3.
Import Qz3b6.
Definition message_operand {F}(s:state 64 F) msg:=guest_arenas s /\w2n msg+176<=scratchStart /\cell_nat s msg 40<=200000000.
Lemma message_operand_frame {F}(s t:state 64 F) msg:memory_globals t=memory_globals s ->message_operand s msg ->message_operand t msg.
Proof.
intros Eq ((hp & fp & sp & Ptr & Ord) & Range & Gas);unfold memory_globals in Eq;injection Eq as Mem Globals.
split;[exists hp,fp,sp;split;[unfold arena_pointers;rewrite Globals;exact Ptr|exact Ord]|split;[exact Range|unfold cell_nat,gas_cell in *;rewrite Mem;exact Gas]].
Qed.
End Qz4a0.

Module Qz4a1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Definition allocated_operand {F}(s:state 64 F) msg:=exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\w2n msg+176<=w2n hp /\cell_nat s msg 40<=200000000.
Lemma allocated_message_operand {F}(s:state 64 F) msg:allocated_operand s msg ->message_operand s msg.
Proof. intros(hp & fp & sp & Ptr & Ord & End & Cap);split;[exists hp,fp,sp;auto|split;[unfold ordered_arenas in Ord;lia|exact Cap]]. Qed.
Definition out_path:=[seq_second;binding_tail;seq_second;declaration_tail].
Definition output_clear:=dynamic_clear(loc "out")(Const(n2w 96)).
Definition frame_local:=Dec(strlit "frame") One (Const(n2w 0)) route_site.
Definition after_output:=Seq output_clear frame_local.
Definition obtain_output:=DecCall(strlit "out")One(strlit "alloc")[Const(n2w 96)] after_output.
Lemma route_prefix_shape:route_body=Seq panLang.Skip obtain_output.
Proof. reflexivity. Qed.
Lemma follows_app {F} ds rest p(s:state 64 F) q t:
follows_route(ds++rest)p s q t ->exists b u,follows_route ds p s b u /\follows_route rest b u q t.
Proof.
revert p s;induction ds as[|d tail IH];intros p s H.
- exists p,s;split;[split;reflexivity|exact H].
- destruct H as(b & u & D & E & R);destruct(IH _ _ R) as(c & v & L & S);exists c,v;split;[exists b,u;auto|exact S].
Qed.
Local Opaque route_site evaluate guest_table guestAst.
Lemma output_prefix_funded {F} (s t:state 64 F) q msg:
code s=guest_table ->has_word s(strlit "msg")msg ->allocated_operand s msg ->
follows_route out_path route_body s q t ->q=route_site /\has_word t(strlit "msg")msg /\allocated_operand t msg.
Proof.
intros C Msg (hp & fp & sp & P & O & End & Gas) H;rewrite route_prefix_shape in H.
destruct H as(p & a & [= <-] & Skip & b & v & [= <-] & Alloc & c & z & [= <-] & Clear & f & last & [= <-] & Decl & Q & T);subst q t.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
unfold obtain_output in Alloc;inversion Alloc;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);injection Args as <-;
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;discriminate L end.
- match goal with Enter:Qz81.entry_call _ _ _ _ _ _,Body:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct Enter as(vs & A & L & _);injection A as <-;rewrite C in L;
destruct(alloc_array_call _ _ _ _ (dec_clock s) _ hp fp sp _ C P O L Body) as(-> & Room & New & Order & Mem) end.
change(w2n hp+96<=w2n(heap_next hp(n2w 96))) in Room.
unfold after_output in Clear;inversion Clear;subst.
assert(Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ H7) C).
lazymatch goal with E:evaluate(output_clear,?st)=(None,?u) |- _=>
assert(AtOut:eval st(loc "out")=Some(ValWord hp)) by(unfold loc;cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
pose proof(dynamic_clear_range st u (loc "out")(Const(n2w 96)) hp 96
Cu AtOut eq_refl ltac:(vm_compute;reflexivity)
ltac:(pose proof(w2n_lt(heap_next hp(n2w 96)));lia) E) as (Loc & Glob & Clean) end.
unfold frame_local in Decl;inversion Decl;subst;split;[reflexivity|split].
+ unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg.
+ exists(heap_next hp(n2w 96)),fp,sp;split;[unfold arena_pointers;cbn [set_var set_locals globals];rewrite Glob;exact New|split;[exact Order|split;[lia|]]].
unfold cell_nat,gas_cell in Gas|-*;cbn [set_var set_locals memory];rewrite Clean.
* cbn [set_var set_locals memory] in *;rewrite Mem;exact Gas.
* left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Lemma ordinary_selector_state {F}(s t:state 64 F):
follows_route[seq_first;conditional_no]route_site s (plain_route(strlit "process_message")) t ->t=s.
Proof.
intros H;rewrite(proj2 wrapper_route) in H.
destruct H as(p & u & [= <-] & First & q & last & [= <-] & Branch & _ & <-).
inversion First;subst;inversion Branch;subst;reflexivity.
Qed.
Lemma output_prefix_slot {F} (entry u:state 64 F) p:code entry=guest_table ->
follows_route out_path route_body entry p u ->FLOOKUP(locals u)(strlit "msg")=FLOOKUP(locals entry)(strlit "msg") /\p=route_site.
Proof.
intros C Prefix;rewrite route_prefix_shape in Prefix.
destruct Prefix as(o & a & [= <-] & Skip & b & v & [= <-] & Alloc & c & z & [= <-] & Clear & f & tail & [= <-] & Decl & Q & T);subst p u.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
unfold obtain_output in Alloc;inversion Alloc;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & A & L & _);injection A as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;discriminate L end.
- unfold after_output in Clear;inversion Clear;subst;unfold frame_local in Decl;inversion Decl;subst.
match goal with E:evaluate(output_clear,_)=(None,_) |- _=>pose proof(Qz42.framed_sound (strlit "msg") output_clear eq_refl _ _ _ E Logic.I) as Keep end.
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Keep;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;split;reflexivity.
Qed.
End Qz4a1.

Module Qz4a2.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzf5 Qzd0.
Definition allocated_region {F}(s:state 64 F)(msg:word 64):=exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\w2n msg+176<=w2n hp.
Lemma region_globals {F}(s t:state 64 F) msg:globals t=globals s ->allocated_region s msg ->allocated_region t msg.
Proof. intros G(hp & fp & sp & Ptr & Ord & Range);exists hp,fp,sp;split;[unfold arena_pointers;rewrite G;exact Ptr|auto]. Qed.
Lemma region_funded {F}(s:state 64 F) msg:allocated_region s msg ->cell_nat s msg 40<=200000000 ->allocated_operand s msg.
Proof. intros(hp & fp & sp & Ptr & Ord & Range) Gas;exists hp,fp,sp;auto. Qed.
Theorem constructed_region {F}(s t:state 64 F) ret:code s=guest_table ->guest_arenas s ->
evaluate(function_body guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->exists msg,ret=ValWord msg /\allocated_region t msg.
Proof.
intros C(hp & fp & sp & Ptr & Ord) E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;rewrite C in L;destruct(alloc_array_call _ _ _ _ (dec_clock s) u hp fp sp _ C Ptr Ord L B) as(-> & Room & New & Order & Mem).
change(w2n hp+176<=w2n(heap_next hp(n2w 176))) in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in Body end.
assert(M:has_word entry(strlit "m") hp) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(call_then_return _ _ _ _ _ _ Body) as(args & p & ls2 & rt2 & val & z & A & L2 & Clear & End).
cbn [extra.OPT_MMAP eval] in A;rewrite M in A;injection A as <-.
destruct(clear_branch_call entry z hp _ _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ B) C) L2 ltac:(unfold ordered_arenas in Ord;tauto) ltac:(pose proof(w2n_lt(heap_next hp(n2w 176)));lia) Clear) as(G & _).
pose proof(returned_expression _ _ _ _ End) as V;change(has_word entry(strlit "m")hp) in M;change(FLOOKUP(locals entry)(strlit "m")=Some ret) in V;rewrite M in V;injection V as <-.
apply return_local_state in End;subst last;exists hp;split;[reflexivity|].
exists(heap_next hp(n2w 176)),fp,sp;split;[unfold arena_pointers;change(arena_pointers z (heap_next hp(n2w 176)) fp sp);unfold arena_pointers;rewrite G;exact New|auto].
Qed.
End Qz4a2.

Module Qz4a3.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qzc Qzf Qz10 Qzb.
Open Scope N_scope.

Section Analysis.
Variable charge : prog 64 -> N.
Variable allowance : mlstring -> N.
Definition event_cost (p:prog 64) := match p with
| Call _ _ _ | DecCall _ _ _ _ _ | Store _ _=>charge p | _=>0 end.
(** Loops may execute arbitrarily often if their bodies consume no events. *)
Fixpoint event_quote (p:prog 64) : option N :=
match p with
| Seq x y=>sum_grades (event_quote x) (event_quote y)
| If _ x y=>both_cost N.max (event_quote x) (event_quote y)
| Dec _ _ _ b=>event_quote b
| While _ b=>match event_quote b with Some 0=>Some 0 | _=>None end
| Call (Some(_,Some(_,(_,h)))) f _ | DecCall _ _ f _ h =>
prefix_grade (event_cost p + allowance f) (event_quote h)
| Call _ f _=>Some(event_cost p + allowance f)
| _=>Some (event_cost p) end.
Definition budget_ok (f:mlstring) (p:prog 64) :=
match event_quote p with Some n=>n<=?allowance f | None=>false end.
Definition table_ok (tab:fmap mlstring (list (mlstring*shape)*(prog 64*shape))) := forall f args p sh,
FLOOKUP tab f=Some(args,(p,sh)) -> budget_ok f p=true.
Lemma checked_updates rows tab :
forallb (fun row=>budget_ok (fst row) (fst (snd (snd row)))) rows=true ->
table_ok tab -> table_ok (FUPDATE_LIST tab rows).
Proof.
revert tab;induction rows as [|[f [args [p sh]]] rows IH];intros tab Q T;[exact T|].
apply Bool.andb_true_iff in Q as [B Q]. apply IH;[exact Q|].
intros fn ps body ret L;rewrite FLOOKUP_UPDATE in L;destruct (decide _) as [->|].
- injection L as <- <- <-;exact B.
- eapply T;exact L.
Qed.
Hypothesis guest_checked : table_ok guest_table.
Section Soundness.
Context {F:Type}.


Local Opaque guest_table evaluate.







End Soundness.
End Analysis.
End Qz4a3.

Module Qz4a4.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qzc Qzf Qz10 Qzb.
Open Scope N_scope.

Import Qz4a3.

Definition system_entry := strlit "process_unchecked_system_transaction".
Definition entry_event (p:prog 64) : N :=
match p with
| Call _ f _ | DecCall _ _ f _ _ => if decide (f=system_entry) then 1 else 0
| _ => 0 end.
Definition body_allowance (f:mlstring) : N :=
if decide (f=strlit "process_checked_system_transaction") then 1 else
if decide (f=strlit "process_general_purpose_requests") then 4 else
if existsb (fun n=>bool_decide(f=n))
[strlit "execute_block";strlit "run_attempt";strlit "attempt_l1";strlit "attempt_l2";
strlit "attempt_l3";strlit "attempt_l4";strlit "attempt_l5";strlit "attempt_l6";
strlit "attempt_l7";strlit "verify_stateless_new_payload";strlit "main"]
then 6 else 0.

Definition system_table_checked : table_ok entry_event body_allowance guest_table.
Proof. apply checked_updates;[vm_compute;reflexivity|intros f ps p sh L;discriminate L]. Qed.
End Qz4a4.

Module Qz4a5.
Import Base.
Import words.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast GasLimit.
Import Qz4a4 Qz4a3 Qz10 Qz3 Qz5 Qze5.
Open Scope N_scope.

Definition system_amount (bank:bool) : N := if bank then 97920*16 else 30000000.
Definition funding_rhs (bank:bool) : exp 64 := if bank then
Panop Mul [Const (n2w 97920);Const (n2w 16)] else Const (n2w 30000000).
Definition funding_store (bank:bool) : prog 64 :=
Store (Op Add [Var Local (strlit "m");Const (n2w (if bank then 48 else 40))]) (funding_rhs bank).












Lemma funding_value {F} bank (s:state 64 F) :
eval s (funding_rhs bank)=Some(ValWord (n2w (system_amount bank))).
Proof. destruct bank;reflexivity. Qed.
End Qz4a5.

Module Qz4a6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qz8c Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qzef Qze7 Qze0 Qz55.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz4a5.
Fixpoint spine_route (mark:prog 64->bool)(p:prog 64):list lexical_edge:=
if mark p then [] else match p with
|Seq _ b=>seq_second::spine_route mark b|Dec _ _ _ b=>declaration_tail::spine_route mark b
|DecCall _ _ _ _ b=>binding_tail::spine_route mark b|_=>[] end.
Definition system_route_mark(p:prog 64):=match p with DecCall _ _ f _ (Seq panLang.Skip(Seq(Call _ g _) _))=>
bool_decide(f=strlit "process_message_call")&&bool_decide(g=strlit "incorporate_tx_into_block")|_=>false end.
Definition transaction_route_mark(p:prog 64):=match p with DecCall _ _ f _ (Dec k _ _ _)=>
bool_decide(f=strlit "process_message_call")&&bool_decide(k=strlit "used_before_refund")|_=>false end.
Definition system_constructor:=match find_binding(strlit "m")(function_body guestFn_process_unchecked_system_transaction) with Some p=>p|None=>panLang.Skip end.
Definition transaction_constructor:=match find_binding(strlit "m")launch_tail with Some p=>p|None=>panLang.Skip end.
Definition system_to_message:=spine_route system_route_mark system_constructor.
Definition transaction_to_message:=spine_route transaction_route_mark transaction_constructor.
Example system_constructor_route:unique_route system_to_message system_route_mark system_constructor system_route.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example transaction_constructor_route:unique_route transaction_to_message transaction_route_mark transaction_constructor invoke_message.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz4a6.

Module Qz4a7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzf5 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Definition system_fact {F}(paid:bool)(s:state 64 F) msg:=mapped s /\has_word s(strlit "m")msg /\allocated_region s msg /\
(paid=true ->gas_cell s msg 40=panSem.Word(n2w 30000000)).
Definition system_phase {F} paid ds p:=forall(s last:state 64 F) msg,system_fact paid s msg ->
follows_route ds p s system_route last ->system_fact true last msg.
Definition system_effect {F} paid next p:=forall(s t:state 64 F) msg,system_fact paid s msg ->evaluate(p,s)=(None,t) ->system_fact next t msg.
Lemma system_sequence {F} paid next a b ds:a<>b ->@system_effect F paid next a ->
@system_phase F next ds b ->@system_phase F paid (seq_second::ds)(Seq a b).
Proof.
intros Ne Fx More s last msg Fact (q & u & [= <-] & Edge & Steps).
inversion Edge;subst;[contradiction|];apply(More u last msg);[eapply Fx;eassumption|exact Steps].
Qed.
Lemma message_written {F} paid next s t msg off rhs:
system_fact paid (s:state 64 F) msg ->evaluate(Store(increment(strlit "m")(n2w off))rhs,s)=(None,t) ->
(next=true ->gas_cell t msg 40=panSem.Word(n2w 30000000)) ->system_fact next t msg.
Proof.
intros(Map & M & Region & _) W Keep;destruct(store_keeps_bindings _ _ _ _ W) as(L & G).
split;[eapply mapped_preserved;eassumption|split;[unfold has_word;rewrite L;exact M|split;[exact(region_globals s t msg G Region)|exact Keep]]].
Qed.
Lemma unpriced_store {F} off rhs:@system_effect F false false(Store(increment(strlit "m")(n2w off))rhs).
Proof. intros s t msg H W;eapply message_written;[exact H|exact W|discriminate]. Qed.
Lemma funding_write {F}:@system_effect F false true(funding_store false).
Proof.
intros s t msg H W;eapply message_written;[exact H|exact W|intro _H].
exact(proj1(proj2(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ (proj1(proj2 H))) (funding_value false s) W))).
Qed.
Lemma later_message_store {F} off e:40<off<176 ->@system_effect F true true(Store(increment(strlit "m")(n2w off))e).
Proof.
intros N s t msg H W;eapply message_written;[exact H|exact W|intro _H].
destruct H as(Map & M & (hp & fp & sp & Ptr & Ord & End) & Gas).
specialize(Gas eq_refl);unfold gas_cell in Gas|-*;rewrite <-Gas.
assert(Fit:w2n msg+176<=dimword 64) by(pose proof(w2n_lt hp);lia).
apply(store_above s t _ _ (msg+n2w off)%w (w2n msg+off) Map (increment_eval _ _ _ _ M) ltac:(rewrite frame_slot_offset by lia;lia) W).
rewrite frame_slot_offset by lia;lia.
Qed.
Lemma system_skip {F}:@system_effect F true true panLang.Skip.
Proof. intros s t msg H W;rewrite evaluate_eqn in W;injection W as <-;exact H. Qed.
Lemma paid_end {F}:@system_phase F true [] system_route.
Proof. intros s last msg H (_ & <-);exact H. Qed.
Lemma system_table {F} key args b ds:key<>strlit "m" ->b<>function_body guestFn_htab_new ->
@system_phase F true ds b ->@system_phase F true (binding_tail::ds)(DecCall key One(strlit "htab_new")args b).
Proof.
intros Ne Dist More s last msg (Map & M & (hp & fp & sp & Ptr & Ord & End) & Paid) (q & u & [= <-] & Edge & Steps).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One))) by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);exfalso;apply Dist;exact(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) end.
- match goal with E:Qz81.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);
pose proof(proj1(new_table_effect _ _ _ _ _ _ _ (msg+n2w 40)%w L Map B)) as Frame;
pose proof(mapped_preserved _ _ _ _ B Map) as Mt end.
destruct(Frame _ _ _ Ptr Ord ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia)) as(next & P & O & Grow & Clean).
eapply More;[|exact Steps];split;[exact Mt|split].
+ unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact M].
+ split;[exists next,fp,sp;split;[exact P|split;[exact O|lia]]|].
intro _H;unfold gas_cell;cbn [set_var set_locals memory];rewrite Clean;exact(Paid eq_refl).
Qed.
End Qz4a7.

Module Qz4a8.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzf5 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Definition system_fields:=match system_constructor with DecCall _ _ _ _ body=>body|_=>panLang.Skip end.
Definition system_field_steps:=spine_route system_route_mark system_fields.
Lemma system_fields_shape:system_constructor=DecCall(strlit "m")One(strlit "msg_new")[]system_fields /\system_to_message=binding_tail::system_field_steps.
Proof. split;reflexivity. Qed.
Lemma installed_system_fields {F}:@system_phase F false system_field_steps system_fields.
Proof.
repeat first [exact paid_end|
eapply system_sequence;[discriminate|first[apply funding_write|apply unpriced_store|apply later_message_store;split;reflexivity|apply system_skip]|]|
apply system_table;[discriminate|discriminate|]].
Qed.
Local Opaque system_fields system_field_steps system_route guest_table.
End Qz4a8.

Module Qz4a9.
Import Base Classical.
Import words.
Import string.
Import finite_map.

Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz3 Qz5 Qz55 Qz18.
Open Scope N_scope.
Section SingleEffect.
Variable allow:mlstring->bool.
Variable writer:mlstring.
Fixpoint single_effect (p:prog 64):bool:=match p with
| Seq a b=>(read_only allow a && single_effect b)||(single_effect a && read_only allow b)
| If _ a b=>single_effect a && single_effect b
| Dec _ _ _ b=>single_effect b
| DecCall _ _ f _ b=>allow f && single_effect b
| Call (Some(None,None)) f _=>allow f || bool_decide(f=writer)
| _=>read_only allow p end.
Context {F:Type} (env:@read_env F allow).




Local Opaque guest_table evaluate read_only.


End SingleEffect.
End Qz4a9.

Module Qz4aa.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Qz81 Qz18 Qz55 Qz56 Qz5.
Open Scope N_scope.

(** After a call, sequences containing only skips and returns need no
    further callee precondition. *)
Fixpoint needs_call_data (p:prog 64):bool:=match p with
| panLang.Skip|panLang.Return _=>false
| Seq a b=>needs_call_data a || needs_call_data b
| _=>true end.




Section Context.
Context {F:Type} (P:state 64 F->Prop)
(keep:forall s t,memory_globals t=memory_globals s -> P s -> P t)
(allow:mlstring->bool) (env:@read_env F allow).





End Context.
End Qz4aa.

Module Qz4ab.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz55 Qz56 Qz131 Qzdd Qz18 Qz3.

Lemma index_read_only {F}:@preserves_data F (function_body guestFn_precompile_index).
Proof.
apply (@read_only_sound F (grant (strlit "is_zero_bytes") no_reads)).
- apply grant_sound;[apply no_reads_sound|].
apply (read_only_entry no_reads _ _ _ _ zero_lookup_args no_reads_sound);reflexivity.
- vm_compute;reflexivity.
Qed.
Lemma index_declaration:FLOOKUP guest_table (strlit "precompile_index")=
Some([(strlit "addr",One)],(function_body guestFn_precompile_index,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
End Qz4ab.

Module Qz4ac.
Import Base.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz4aa Qz4ab Qz3dc Qz13a Qz81 Qzc7 Qz1a5 Qz3 Qz5 Qz312 Qz18 Qzcb Qz80 Qz1d7 Qz55 Qz56 Qz2ad Qzc.
Open Scope N_scope.

Local Opaque guest_table.
Definition index_allow:=grant(strlit "precompile_index")no_reads.
Lemma declaration_preserves_call {F} f ps b sh:
FLOOKUP guest_table f=Some(ps,(b,sh)) -> @preserves_data F b -> @preserves_call F f.
Proof.
intros D B vs p ls rt L;unfold lookup_code in L;rewrite D in L.
destruct(_ && _)%bool;[injection L as <- _ _;exact B|discriminate L].
Qed.
Lemma index_allow_sound {F}:@read_env F index_allow.
Proof.
apply grant_sound;[exact no_reads_sound|].
exact(declaration_preserves_call _ _ _ _ index_declaration index_read_only).
Qed.








Import Qz12.



Local Opaque constructor_prices guest_table prologue_dispatch.
End Qz4ac.

Module Qz4ad.
Import asm.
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
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz4a.
Import Qz18e.
Import Qz47a Qz51 Qzde Qzd1 Qz2c2.
Import Qz3df Qz50 Qz55 Qz67.
Lemma unmetered_slot {F} (s t:state 64 F) ev rec tail offset:
current_chain s ev rec tail ->separated_records ev rec tail ->offset<280 ->~List.In offset gas_offsets ->
globals t=globals s ->(forall a,a<>(ev+n2w offset)%w ->memory t a=memory s a) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)=chain_weight s ((ev,rec)::tail).
Proof.
intros (Ev & Cur & Chain) Place Bound Unused G Write;destruct(placed_basic _ _ _ Place) as (Room & Head & Stack).
assert(Outer:forall a,outside_live_frame ev a ->a<>(ev+n2w offset)%w) by(intros a Far;exact(separated_live_slot _ _ _ Far Room Bound)).
assert(Cells:chain_footprint ((ev,rec)::tail) (fun a=>a<>(ev+n2w offset)%w)).
{ intros f [<-|In].
- split.
+ intros i I Eq;apply(f_equal w2n) in Eq;assert(i<280) by(cbn [gas_offsets List.In] in I;intuition lia).
cbn [fst] in Eq;rewrite !frame_slot_offset in Eq by lia;apply Unused;replace offset with i by lia;exact I.
+ intros i I;apply Outer;exact(Head i I).
- exact(footprint_implies tail _ _ Outer Stack f In). }
split.
- split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|]].
exact(transport_spill_chain _ _ _ _ _ _ Chain (fun f I=>proj2(Cells f I)) Write).
- exact(total_footprint _ _ _ _ Cells Write).
Qed.
Lemma scalar_slot_store {F} (s t:state 64 F) ev rec tail offset e r:
current_chain s ev rec tail ->separated_records ev rec tail ->offset<280 ->~List.In offset gas_offsets ->
(forall v,eval s e=Some v ->exists w,v=ValWord w) ->
evaluate(Store(gas_addr(strlit "ev")offset)e,s)=(r,t) ->
locals t=locals s /\current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)=chain_weight s ((ev,rec)::tail).
Proof.
intros Ch Place Bound Unused Scalar E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite(gas_address_eval s _ ev offset (proj1 Ch)) in E.
destruct(eval s e) as [v|] eqn:V in E;[|injection E as _ <-;auto].
destruct(Scalar v V) as (w & ->);cbn [ValWord flatten mem_stores] in E;unfold mem_store in E.
destruct(classical_dec _) in E;injection E as _ <-;[|auto].
split;[reflexivity|];lazymatch goal with |-current_chain ?u _ _ _ /\ _=>apply(unmetered_slot s u ev rec tail offset Ch Place Bound Unused eq_refl) end.
intros a Apart;cbn [set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
End Qz4ad.

Module Qz4ae.
Import asm.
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
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz4a.
Import Qz18e.
Import Qz47a Qz51 Qzde Qzd1 Qz2c2.
Import Qz50 Qz55 Qz67.
Import Qz4ad Qz1c5 Qz9e Qz56 Qz2ee Qz3df Qz47b.
Definition chain_cap {F} ev rec tail cap (s:state 64 F):=current_chain s ev rec tail /\chain_weight s ((ev,rec)::tail)<=cap.
Definition typed_keys {F} keys (s:state 64 F):=forall k,List.In k keys ->exists w,has_word s k w.
Lemma typed_binding {F} key keys (s t:state 64 F) w:
typed_keys keys s ->typed_keys (key::keys) (set_var key (ValWord w)(set_locals(locals s)t)).
Proof.
intros K x In;destruct(decide(x=key)) as [->|Dif].
- exists w;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct In as [Eq|In];[congruence|];destruct(K x In) as (v & W);exists v;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Definition word_value keys (e:exp 64):bool:=match e with
|Var Local k=>existsb(fun x=>bool_decide(x=k))keys
|panLang.Const _|panLang.Load One _|Op _ _=>true|_=>false end.
Lemma word_value_sound {F} keys (s:state 64 F) e:
typed_keys keys s ->word_value keys e=true ->forall v,eval s e=Some v ->exists w,v=ValWord w.
Proof.
intros K Check v Read;destruct e;cbn [word_value] in Check;try discriminate Check.
- injection Read as <-;eauto.
- destruct v0;try discriminate Check;apply existsb_exists in Check as (x & In & Eq);apply bool_decide_spec in Eq;subst.
destruct(K _ In) as (w & W);cbn [eval] in Read;rewrite W in Read;injection Read as <-;eauto.
- destruct s0;try discriminate Check;exact(scalar_load_word _ _ _ Read).
- exact(op_returns_word _ _ _ _ Read).
Qed.

Section Cap.
Context {F:Type} (ev rec:word 64) (tail:list(word 64*word 64))(cap:N).
Let ok:=@chain_cap F ev rec tail cap.
Lemma cap_transport (s t:state 64 F):memory_globals t=memory_globals s ->ok s ->ok t.
Proof. intros Eq [Ch B];destruct(same_memory_chain s t _ _ _ Eq Ch) as (Ct & W);split;[exact Ct|lia]. Qed.
Hypothesis Place:separated_records ev rec tail.
Definition cap_calls (allow:mlstring->bool):=forall f vs b ls sh (s t:state 64 F) r,allow f=true ->
lookup_code guest_table f vs=Some(b,(ls,sh)) ->mapped s ->ok s ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->ok t.
Lemma cap_read_call {f} : @preserves_call F f ->forall vs b ls sh (s t:state 64 F) r,
lookup_code guest_table f vs=Some(b,(ls,sh)) ->mapped s ->ok s ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->ok t.
Proof.
intros Pure vs b ls sh s t r L M [Ch B] Run.
pose proof(Pure vs b ls sh L (set_locals ls(dec_clock s)) t r (proj1 M) Run) as Same.
destruct(same_memory_chain s t _ _ _ Same Ch) as (Ct & W);split;[exact Ct|lia].
Qed.
Lemma cap_charge_call vs b ls sh (s t:state 64 F) r:
lookup_code guest_table(strlit "charge_gas")vs=Some(b,(ls,sh)) ->mapped s ->ok s ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->ok t.
Proof.
intros L M [Ch B] Run;unfold lookup_code in L.
assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One))) by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool eqn:A in L;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in A as [_ T];apply bool_decide_spec in T.
assert(One:exists v,vs=[v]) by(inversion T as [|x y xs ys Eq Tl];subst;inversion Tl;subst;eauto).
destruct One as [v ->];destruct(single_arg_word _ _ T) as (amount & ->).
lazymatch type of Run with evaluate(_,?st)=_=>destruct(same_memory_chain s st _ _ _ eq_refl Ch) as (Ch' & Same);destruct(every_placed_charge st t ev rec tail amount r M Ch' Place eq_refl Run) as (Ct & W);
change(chain_weight st ((ev,rec)::tail)) with (chain_weight s ((ev,rec)::tail)) in W end.
split;[exact Ct|lia].
Qed.
End Cap.
End Qz4ae.

Module Qz4af.
Import asm.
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
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz4a.
Import Qz18e.
Import Qz47a Qz51 Qzde Qzd1 Qz2c2.
Import Qz50 Qz55 Qz67.
Import Qz4ad Qz1c5 Qz9e Qz56 Qz2ee Qz3df Qz47b.
Import Qz4ae Qz2c8.
Definition write_field keys offsets (a e:exp 64):=match frame_offset a with Some w=>existsb(fun i=>w2n w=?i)offsets && word_value keys e|None=>false end.
Definition cap_prefix calls keys offsets (p:prog 64):=match p with
|Store a e=>write_field keys offsets a e
|Call(Some(None,None)) f _=>calls f
|_=>false end.
Fixpoint cap_check calls keys offsets (p:prog 64):bool:=match p with
|Dec k One _ b=>cap_check calls (k::keys) offsets b
|DecCall k One f _ b=>calls f && cap_check calls (k::keys) offsets b
|Seq a b=>cap_prefix calls keys offsets a && cap_check calls keys offsets b
|If _ a b=>cap_check calls keys offsets a && cap_check calls keys offsets b
|panLang.Return _|panLang.Skip|Raise _ _=>true
| _=>cap_prefix calls keys offsets p end.
Lemma field_address a off:frame_offset a=Some off ->a=gas_addr(strlit "ev")(w2n off).
Proof.
unfold frame_offset;intros Addr;repeat first [discriminate Addr|match type of Addr with context [if bool_decide ?P then _ else _] =>
destruct(bool_decide P) eqn:K in Addr;[apply bool_decide_spec in K;subst|discriminate Addr] end|
match type of Addr with context [match ?x with _=>_ end]=>destruct x end].
injection Addr as ->;unfold gas_addr;rewrite n2w_w2n;reflexivity.
Qed.
Section Check.
Context {F:Type} (ev rec:word 64) (tail:list(word 64*word 64)) (cap:N).
Let ok:=@chain_cap F ev rec tail cap.
Variable calls:mlstring->bool.
Variable offsets:list N.
Hypothesis Place:separated_records ev rec tail.
Hypothesis Off:forall i,List.In i offsets ->i<280 /\~List.In i gas_offsets.
Hypothesis Env:@cap_calls F ev rec tail cap calls.
Ltac move_cap st H:=eapply (cap_transport ev rec tail cap st _);[reflexivity|exact H].
Lemma checked_prefix keys p:cap_prefix calls keys offsets p=true ->forall(s t:state 64 F) r,
mapped s ->typed_keys keys s ->ok s ->evaluate(p,s)=(r,t) ->ok t /\(r=None ->locals t=locals s).
Proof.
destruct p;cbn [cap_prefix];try discriminate.
- intros Q start fin r M K Ch E;unfold write_field in Q;lazymatch type of Q with context[frame_offset ?addr]=>destruct(frame_offset addr) as [off|] eqn:Addr in Q;[pose proof(field_address _ _ Addr) as Eq;subst addr|discriminate Q] end;apply Bool.andb_true_iff in Q as [A S];apply existsb_exists in A as (i & In & Same);apply N.eqb_eq in Same;subst i;set(i:=w2n off) in *.
destruct(Off i In) as (B & Unused);destruct Ch as (Chain & Limit).
destruct(scalar_slot_store start fin ev rec tail i _ r Chain Place B Unused (word_value_sound keys start _ K S) E) as (Loc & Ct & Eq);split;[split;[exact Ct|lia]|auto].
- destruct o as [[[dst|] [handler|]]|];try discriminate.
intros Q start fin r M K Ch E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as [vs|];[|injection E as <- <-;split;[move_cap start Ch|discriminate]].
rewrite(proj1 M) in E;destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;split;[move_cap start Ch|discriminate]].
destruct(clock start=?0);[injection E as <- <-;split;[move_cap start Ch|discriminate]|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as [out u] eqn:B;pose proof(Env _ _ _ _ _ _ _ _ Q L M Ch B) as Cu.
destruct out as [res|];[destruct res|];try solve[injection E as <- <-;split;[move_cap u Cu|discriminate]].
destruct(negb _) in E;injection E as <- <-;split;try (move_cap u Cu);auto;discriminate.
Qed.
Theorem cap_check_sound p:forall keys,cap_check calls keys offsets p=true ->forall(s t:state 64 F) r,
mapped s ->typed_keys keys s ->ok s ->evaluate(p,s)=(r,t) ->ok t.
Proof.
induction p;intros keys Q start fin r M K Ch E;try solve[exact(proj1(checked_prefix keys _ Q start fin r M K Ch E))].
all:try solve[lazymatch type of E with evaluate(?pc,_)=_=>pose proof(read_only_sound _ no_reads_sound pc eq_refl start fin r (proj1 M) E) as Same;exact(cap_transport ev rec tail cap start fin Same Ch) end].
- destruct s;cbn [cap_check cap_prefix] in Q;try discriminate;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval start e) as [v|];[|injection E as _ <-;exact Ch];destruct(bool_decide _) eqn:S;[apply bool_decide_spec in S|injection E as _ <-;exact Ch].
destruct v as [[w]| | ];try discriminate S.
destruct(evaluate(p,_)) as [out u] eqn:B;injection E as <- <-.
lazymatch type of B with evaluate(_,?st)=_=>assert(Cs:ok st) by(move_cap start Ch);
pose proof(IHp _ Q st u out M (typed_binding _ _ start start w K) Cs B) as Cu;move_cap u Cu end.
- cbn [cap_check] in Q;apply Bool.andb_true_iff in Q as [A D];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,start)) as [out u] eqn:B;destruct(checked_prefix _ _ A start u out M K Ch B) as (Cu & Loc).
destruct out;[injection E as _ <-;exact Cu|];refine(IHp2 keys D u fin r (mapped_preserved _ _ _ _ B M) _ Cu E).
intros k In;destruct(K k In) as (w & W);exists w;unfold has_word;rewrite Loc;auto.
- cbn [cap_check] in Q;apply Bool.andb_true_iff in Q as [A D];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval start e) as [[[w]| | ]|];try solve[injection E as _ <-;exact Ch].
destruct(negb _);[exact(IHp1 keys A _ _ _ M K Ch E)|exact(IHp2 keys D _ _ _ M K Ch E)].
- destruct s;cbn [cap_check cap_prefix] in Q;try discriminate;apply Bool.andb_true_iff in Q as [A D].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as [vs|];[|injection E as _ <-;exact Ch].
rewrite(proj1 M) in E;destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as _ <-;exact Ch].
destruct(clock start=?0);[injection E as _ <-;move_cap start Ch|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as [out u] eqn:B;pose proof(Env _ _ _ _ _ _ _ _ A L M Ch B) as Cu.
destruct out as [res|];[destruct res|];try solve[injection E as _ <-;move_cap u Cu].
destruct(_ && _)%bool eqn:S;[apply Bool.andb_true_iff in S as [S _];apply bool_decide_spec in S|injection E as _ <-;move_cap u Cu].
destruct v as [[w]| | ];try discriminate S.
destruct(evaluate(p,_)) as [o y] eqn:Y;injection E as <- <-.
lazymatch type of Y with evaluate(_,?st)=_=>assert(Cs:ok st) by(move_cap u Cu);
pose proof(IHp _ D st y o (mapped_preserved _ _ _ _ B M) (typed_binding _ _ start u w K) Cs Y) as Cy;move_cap y Cy end.
Qed.
End Check.
End Qz4af.

Module Qz4b0.
Import asm.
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
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz4a.
Import Qz18e.
Import Qz47a Qz51 Qzde Qzd1 Qz2c2.
Import Qz50 Qz55 Qz67.
Import Qz4ad Qz1c5 Qz9e Qz56 Qz2ee Qz3df Qz47b.
Import Qz4ae.
Definition arithmetic_reads:=grant (strlit "words_of")(grant(strlit "ceil32")(grant(strlit "add_sat")no_reads)).
Lemma arithmetic_read_env {F}:@read_env F arithmetic_reads.
Proof.
assert(A:@preserves_call F(strlit "add_sat")).
{ apply(read_only_entry no_reads _ [(strlit "a",One);(strlit "b",One)] (function_body guestFn_add_sat) One);[vm_compute;reflexivity|exact no_reads_sound|reflexivity]. }
assert(E1:@read_env F(grant(strlit "add_sat")no_reads)) by(apply grant_sound;[exact no_reads_sound|exact A]).
assert(B:@preserves_call F(strlit "ceil32")).
{ apply(read_only_entry (grant(strlit "add_sat")no_reads) _ [(strlit "v",One)] (function_body guestFn_ceil32) One);[vm_compute;reflexivity|exact E1|reflexivity]. }
assert(E2:@read_env F(grant(strlit "ceil32")(grant(strlit "add_sat")no_reads))) by(apply grant_sound;assumption).
unfold arithmetic_reads;apply grant_sound;[exact E2|].
apply(read_only_entry (grant(strlit "ceil32")(grant(strlit "add_sat")no_reads)) _ [(strlit "n",One)] (function_body guestFn_words_of) One);[vm_compute;reflexivity|exact E2|reflexivity].
Qed.
Definition metered_arithmetic:=grant(strlit "charge_gas")arithmetic_reads.
Lemma metered_arithmetic_sound {F} ev rec tail cap:separated_records ev rec tail ->
@cap_calls F ev rec tail cap metered_arithmetic.
Proof.
intros Place f vs b ls sh s t r A L M Ch Run;unfold metered_arithmetic,grant in A.
destruct(decide _) as [<-|Other].
- exact(cap_charge_call ev rec tail cap Place vs b ls sh s t r L M Ch Run).
- exact(cap_read_call ev rec tail cap (arithmetic_read_env f A) vs b ls sh s t r L M Ch Run).
Qed.
End Qz4b0.

Module Qz4b1.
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
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3d2 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a Qz56.
Fixpoint precompile_target p (plan:pre_plan p) idx:option mlstring:=match plan with
|Last _=>None|Arm i f _ rest=>if word_cmp Equal idx i then Some f else precompile_target _ rest idx end.
Fixpoint pure_fallback p (plan:pre_plan p):bool:=match plan with Last q=>read_only no_reads q|Arm _ _ _ rest=>pure_fallback _ rest end.
End Qz4b1.

Module Qz4b2.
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
Import Qz28 Qz2 Qz1 Qz5 Qz44 Qz43 Qzb9 Qz80 Qzb Qz7f Qzc Qz3 Qz18 Qz20 Qz12 Qz10.
Open Scope N_scope.

Import asm.
Import Qz13 Qzba Qzbb Qz42 Qz29 Qz64.
Import Qzbc Qz30a Qz2ac Qzcb Qz107 Qz61 Qzb5.
Definition outer_step (p:prog 64):=match p with Seq (Assign Local _ _) (Dec k _ _ _)=>bool_decide(k=strlit "ujn")|_=>false end.
Fixpoint outer_visit (p:prog 64) : option (prog 64) := match p with
|While _ b=>if outer_step b then Some p else outer_visit b
|Seq a b|If _ a b=>match outer_visit a with Some v=>Some v|None=>outer_visit b end
|Dec _ _ _ b|DecCall _ _ _ _ b=>outer_visit b|_=>None end.
Definition outer_loop:=match outer_visit (function_body guestFn_divmnu) with Some p=>p|_=>panLang.Skip end.
Definition outer_decls:=match outer_loop with While _ (Seq _ d)=>d|_=>panLang.Skip end.
Example outer_shape : outer_loop=While (positive_guard (strlit "j")) (Seq (subtract_one(strlit "j")) outer_decls).
Proof. reflexivity. Qed.


Definition outer_body_price n:=1+(statement_steps(subtract_one(strlit "j"))+declaration_work outer_decls n).
Lemma outer_body_sound {F} n : corrected_region_price=Some n ->
@fine_budget F statement_steps (Seq (subtract_one(strlit "j")) outer_decls) (outer_body_price n).
Proof.
intros Price s r t k M E ok W.
refine (seq_after_work s _ _ (statement_steps(subtract_one(strlit "j"))) _ _ _ r t k E ok W).
- intros out fin v;apply (normal_quote_sound _ division_fine_seed_sound (subtract_one(strlit "j")) _ eq_refl s out fin v M).
- intros u Run;apply declaration_work_sound.
pose proof (mapped_preserved _ _ _ _ Run M) as U.
cbn [outer_decls outer_loop outer_visit outer_step function_body guestFn_divmnu body after_declarations];
intros a _ b _ c _ q _ rh _.
intros out fin v;apply (corrected_region_sound n Price (set_var (strlit "rhat") rh (set_var (strlit "qhat") q (set_var (strlit "ujn2") c (set_var (strlit "ujn1") b (set_var (strlit "ujn") a u))))) out fin v U).
Qed.
Definition revised_extra g p:=if outer_step p then option_map (fun n=>
(statement_steps(While g p)+outer_body_price n)*word_iterations) corrected_region_price
else division_loop_extra 2 g p.
Definition revised_division_work:=normal_quote_using revised_extra division_fine_seed (function_body guestFn_divmnu).
Lemma outer_price_sound {F} extra :
revised_extra (positive_guard (strlit "j")) (Seq (subtract_one(strlit "j")) outer_decls)=Some extra ->
@fine_budget F statement_steps outer_loop (statement_steps outer_loop+extra).
Proof.
unfold revised_extra;change (outer_step (Seq (subtract_one(strlit "j")) outer_decls)) with true.
destruct corrected_region_price as [n|] eqn:Price;[intros [= <-]|discriminate].
rewrite outer_shape;apply countdown_work_cap;[reflexivity|apply outer_body_sound,Price].
Qed.
Lemma revised_loops {F}:@loop_obligations revised_extra F (function_body guestFn_divmnu).
Proof.
cbv [function_body guestFn_divmnu body];cbn [loop_obligations];repeat split.
all:first [exact (@outer_price_sound F)|unfold revised_extra;apply division_loop_rule;[division_obligations|division_iterations]].
Qed.
Theorem revised_division_sound {F} n : revised_division_work=Some n ->
@fine_budget F statement_steps (function_body guestFn_divmnu) n.
Proof. apply normal_quote_using_sound;[apply division_fine_seed_sound|apply revised_loops]. Qed.
Example revised_divider_checked :
revised_division_work=Some 32326824860103683439012061490490577518825.
Proof. vm_compute;reflexivity. Qed.



Import Qzc7 Qzcf Qzc8 Qz2c.
Definition divider_seed:summary_map:=FEMPTY |+ (strlit "divmnu",32326824860103683439012061490490577518825).
Lemma divider_seed_sound {F}:@normal_env F (normal_lookup divider_seed).
Proof.
assert (D:FLOOKUP guest_table (strlit "divmnu")=Some(map (fun k=>(strlit k,One)) ["q";"r";"u";"m";"v";"n"],(function_body guestFn_divmnu,One))) by (vm_compute;reflexivity).
refine (@put_body_bound F _ _ _ _ _ _ _ D (revised_division_sound _ revised_divider_checked)).
intros f args p sh n L Q;apply (normal_seed_sound _ _ _ _ _ L);unfold normal_lookup in Q;rewrite FLOOKUP_EMPTY in Q;exact Q.
Qed.
Definition divider_names:=map strlit ["trap_with";"scratch_alloc";"memcpy";"stack_pop";"charge_gas";"stack_push";"pc_add";"u256_lt";"u256_to_digits";"digits_to_u256";
"digits_divmod";"u256_divmod";"u256_div";"op_div";"u256_mod";"op_mod";"u256_neg";"u256_abs";"u256_sdiv";"u256_smod";"op_sdiv";"op_smod"].
Definition divider_prices:=List.fold_left add_normal divider_names divider_seed.
Lemma divider_prices_sound {F}:@normal_env F (normal_lookup divider_prices).
Proof.
unfold divider_prices;generalize (@divider_seed_sound F);generalize divider_seed;induction divider_names as [|f rest IH];intros m S;[exact S|apply IH,add_normal_sound,S].
Qed.
End Qz4b2.

Module Qz4b3.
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
Import Qz28 Qz2 Qz1 Qz5 Qz44 Qz43 Qzb9 Qz80 Qzb Qz7f Qzc Qz3 Qz18 Qz20 Qz12 Qz10.
Open Scope N_scope.

Import asm.
Import Qz13 Qzba Qzbb Qz42 Qz29 Qz64.
Import Qzbc Qz30a Qz2ac Qzcb Qz107 Qz61 Qzb5.
Import Qz4b2 Qz2ab Qz2bb.
Local Opaque evaluate.
Definition count_expr:exp 64:=Op Add [Op Sub [local_arg "m";local_arg "n"];panLang.Const(n2w 1)].
Definition init_outer:prog 64:=Assign Local (strlit "j") count_expr.
Definition packed_inputs {F} (s:state 64 F) (m n:word 64):=
mapped s /\ has_word s (strlit "m") m /\ has_word s (strlit "n") n.
Definition input_work {F} (p:prog 64) m n price:=forall s:state 64 F,packed_inputs s m n -> Qzcb.work_at s p price.

Lemma count_initial {F} (s t:state 64 F) m n :
has_word s (strlit "m") m -> has_word s (strlit "n") n ->
evaluate(init_outer,s)=(None,t) -> has_word t (strlit "j") ((m-n)+n2w 1)%w.
Proof.
intros M Nw E;destruct (assignment_state _ _ _ _ E) as (x & X & ->).
cbn [count_expr local_arg eval extra.OPT_MMAP] in X;rewrite M,Nw in X.
change (Some(ValWord((m-n)+(n2w 1+n2w 0))%w)=Some x) in X;rewrite (proj1 WORD_ADD_0) in X;injection X as <-.
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma count_value (m n:word 64):w2n n<=w2n m -> w2n m+1<dimword 64 ->
w2n ((m-n)+n2w 1)%w=w2n m-w2n n+1.
Proof.
intros A B;change(w2n m+1<18446744073709551616) in B;unfold word_add;rewrite w2n_n2w,word_sub_w2n by (apply WORD_LS;exact A).
change (w2n(n2w 1:word 64)) with 1;rewrite N.mod_small;[reflexivity|change (w2n m-w2n n+1<18446744073709551616);lia].
Qed.
Definition packed_loop_price m n :=statement_steps outer_loop+
(statement_steps outer_loop+outer_body_price 1752440687144141325498)*(m-n+1).
Lemma initialized_outer {F} (s t:state 64 F) m n :
packed_inputs s m n -> w2n n<=w2n m -> w2n m+1<dimword 64 -> evaluate(init_outer,s)=(None,t) ->
Qzcb.work_at t outer_loop (packed_loop_price (w2n m) (w2n n)).
Proof.
intros (Map & M & Nw) A B Init;pose proof (count_initial s t m n M Nw Init) as J.
intros r z k Run NT W;unfold packed_loop_price;rewrite outer_shape in *.
rewrite <-(count_value m n A B),<-(ordered_index_word w2n _ _ _ J).
eapply (ranked_fine_work statement_steps _ _ (fun st j=>mapped st /\ j=ordered_index w2n st (strlit "j")) (outer_body_price 1752440687144141325498));
[|exact (conj (mapped_preserved _ _ _ _ Init Map) eq_refl)|exact Run|exact NT|exact W].
intros st j v res u [S ->] G nz clk Step ok;split.
- intros h H;exact (outer_body_sound _ region_price_checked (dec_clock st) res u h S Step ok H).
- destruct (positive_guard_word _ _ _ G nz) as (w & Slot & Pos).
rewrite (ordered_index_word _ _ _ _ Slot);destruct res as [res|];[destruct res|];try exact Pos.
all:pose proof (countdown_running (strlit "j") outer_decls (dec_clock st) u w _ eq_refl Slot Step ltac:(auto)) as After;
exists (ordered_index w2n u (strlit "j"));split;
[rewrite (ordered_index_word _ _ _ _ After),word_sub_w2n;[change (w2n(n2w 1:word 64)) with 1;lia|apply WORD_LS;change (1<=w2n w);lia]
|split;[exact (mapped_preserved _ _ _ _ Step S)|reflexivity]].
Qed.

Definition simple_quote:=normal_quote_using (division_loop_extra 2) division_fine_seed.
Definition is_outer_start (p:prog 64):=match p with Seq _ (Seq (While _ b) _)=>outer_step b|_=>false end.
Definition outer_suffix:=match function_body guestFn_divmnu with
|Dec _ _ _ (Dec _ _ _ (Seq _ long))=>
let fix tail (p:prog 64):=if is_outer_start p then match p with Seq _ (Seq _ b)=>b|_=>panLang.Skip end
else match p with Seq _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>tail b|_=>panLang.Skip end in tail long
|_=>panLang.Skip end.
Definition outer_start:=Seq init_outer (Seq outer_loop outer_suffix).
Definition start_price m n tail:=1+(statement_steps init_outer+(1+(packed_loop_price m n+tail))).
Lemma start_sound {F} m n tail : w2n n<=w2n m -> w2n m+1<dimword 64 ->
@fine_budget F statement_steps outer_suffix tail -> @input_work F outer_start m n (start_price (w2n m) (w2n n) tail).
Proof.
intros Le Cap Tail s Inp;destruct Inp as (M & A & B);apply seq_after_work.
- intros r t k;apply (normal_quote_sound _ division_fine_seed_sound init_outer _ eq_refl s r t k M).
- intros u E;apply seq_after_work.
+ exact (initialized_outer s u m n (conj M (conj A B)) Le Cap E).
+ intros z L r t k;apply (Tail z r t k (mapped_preserved _ _ _ _ L (mapped_preserved _ _ _ _ E M))).
Qed.
Definition fresh_length k:=negb (bool_decide (k=strlit "m") || bool_decide (k=strlit "n")).
Lemma restore_lengths {F} (s t:state 64 F) k v m n : fresh_length k=true -> packed_inputs s m n -> mapped t ->
packed_inputs (set_var k v (set_locals(locals s)t)) m n.
Proof.
intros Good (Map & A & B) Mt;split;[exact Mt|].
unfold fresh_length in Good;apply Bool.negb_true_iff in Good;apply Bool.orb_false_iff in Good as [Km Kn].
unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;destruct (decide _) as [Same|Diff];try assumption;subst;rewrite (proj2(bool_decide_spec _) eq_refl) in *;discriminate.
Qed.
Lemma seq_length_work {F} p tail m n a b :
framed (strlit "m") p=true -> framed (strlit "n") p=true ->
@fine_budget F statement_steps p a -> @input_work F tail m n b ->
@input_work F (Seq p tail) m n (1+(a+b)).
Proof.
intros Mfr Nfr Paid Tail s (M & A & B);apply seq_after_work.
- intros r t k;exact (Paid s r t k M).
- intros u E;apply Tail;split;[exact (mapped_preserved _ _ _ _ E M)|].
unfold has_word;rewrite (framed_sound _ _ Mfr _ _ _ E Logic.I),(framed_sound _ _ Nfr _ _ _ E Logic.I);auto.
Qed.
Lemma dec_length_work {F} k sh e tail m n b :
fresh_length k=true -> @input_work F tail m n b ->
@input_work F (Dec k sh e tail) m n (statement_steps (Dec k sh e tail)+b).
Proof.
intros Fresh Tail s Inputs r t j E ok W;refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ E ok W).
intros v V z o h;apply Tail;exact (restore_lengths s s k v m n Fresh Inputs (proj1 Inputs)).
Qed.
Lemma bind_length_work {F} k sh f args tail m n a b :
fresh_length k=true -> division_fine_seed f=Some a -> @input_work F tail m n b ->
@input_work F (DecCall k sh f args tail) m n (statement_steps (DecCall k sh f args tail)+(a+b)).
Proof.
intros Fresh Price Tail s Inputs;apply (declaration_work_with_locals _ _ _ _ _ a b s (fun _=>True));[exact (proj1 Inputs)| |].
- intros ps p rt ls L;split;[|auto];intros r t h;exact (division_fine_seed_sound _ _ _ _ _ L Price (set_locals ls (dec_clock s)) r t h (proj1 Inputs)).
- intros u v Map _;apply Tail;exact (restore_lengths s u k v m n Fresh Inputs Map).
Qed.
Fixpoint packed_quote m n (p:prog 64):option N:=
if is_outer_start p then option_map (start_price m n) (simple_quote outer_suffix) else
match p with
|Seq a b=>prefix_grade 1 (sum_grades (simple_quote a) (packed_quote m n b))
|Dec _ _ _ b=>prefix_grade (statement_steps p) (packed_quote m n b)
|DecCall _ _ f _ b=>prefix_grade (statement_steps p) (sum_grades (division_fine_seed f) (packed_quote m n b))
|_=>None end.

Fixpoint spine_checks {F} (p:prog 64) : Prop :=
if is_outer_start p then p=outer_start /\ @loop_obligations (division_loop_extra 2) F outer_suffix else
match p with
|Seq a b=>framed (strlit "m") a=true /\ framed (strlit "n") a=true /\
@loop_obligations (division_loop_extra 2) F a /\ @spine_checks F b
|Dec k _ _ b|DecCall k _ _ _ b=>fresh_length k=true /\ @spine_checks F b
|_=>False end.
Lemma packed_quote_sound {F} m n p price : w2n n<=w2n m -> w2n m+1<dimword 64 ->
@spine_checks F p -> packed_quote (w2n m) (w2n n) p=Some price -> @input_work F p m n price.
Proof.
intros Le Cap;revert price;induction p;intros price C Q;cbn [spine_checks] in C;cbn [packed_quote] in Q;
match type of C with context [if is_outer_start ?cmd then _ else _]=>destruct (is_outer_start cmd) eqn:Mark end;
try solve [destruct C as (Eq & Checks);rewrite Eq;
destruct (simple_quote outer_suffix) as [b|] eqn:T;[injection Q as <-|discriminate];
apply start_sound;[exact Le|exact Cap|exact (normal_quote_using_sound _ _ division_fine_seed_sound _ _ Checks T)]];try contradiction.
- destruct C as (Fresh & Chk);destruct (packed_quote _ _ p) as [b|] eqn:B;[injection Q as <-|discriminate].
apply dec_length_work;[exact Fresh|apply IHp;[exact Chk|reflexivity]].
- destruct C as (M & Nw & Chk & Rest);destruct (simple_quote p1) as [a|] eqn:A,(packed_quote _ _ p2) as [b|] eqn:B;try discriminate.
injection Q as <-;apply seq_length_work;[exact M|exact Nw|exact (normal_quote_using_sound _ _ division_fine_seed_sound _ _ Chk A)|apply IHp2;[exact Rest|reflexivity]].
- destruct C as (Fresh & Rest);match type of Q with context [division_fine_seed ?f]=>destruct (division_fine_seed f) as [a|] eqn:A end;destruct (packed_quote _ _ p) as [b|] eqn:B;try discriminate.
injection Q as <-;apply bind_length_work;[exact Fresh|exact A|apply IHp;[exact Rest|reflexivity]].
Qed.
Lemma packed_spine_checked {F}:@spine_checks F (function_body guestFn_divmnu).
Proof.
cbv [function_body guestFn_divmnu body];cbn [spine_checks is_outer_start outer_step];repeat split;
first [reflexivity|division_obligations|unfold outer_suffix;cbn [function_body guestFn_divmnu body is_outer_start outer_step];division_obligations].
Qed.

Definition limb_counts:list N:=[0;1;2;3;4;5;6;7;8].
Lemma limb_counts_cover n:n<=8 -> List.In n limb_counts.
Proof. cbn [limb_counts List.In];lia. Qed.
Definition packed_divider_cap:=39660499759751141272831.
Definition checked_packed_prices:=forallb (fun m=>forallb (fun n=> if n<=?m then
match packed_quote m n (function_body guestFn_divmnu) with Some price=>price<=?packed_divider_cap|_=>false end
else true) limb_counts) limb_counts.
Example packed_prices_checked:checked_packed_prices=true.
Proof. vm_compute;reflexivity. Qed.
Theorem packed_divider_sound {F} (s:state 64 F) m n :
packed_inputs s m n -> w2n n<=w2n m -> w2n m<=8 ->
Qzcb.work_at s (function_body guestFn_divmnu) packed_divider_cap.
Proof.
intros Inputs Le Cap;pose proof packed_prices_checked as Check;unfold checked_packed_prices in Check.
apply forallb_forall with (x:=w2n m) in Check;[|apply limb_counts_cover;lia].
apply forallb_forall with (x:=w2n n) in Check;[|apply limb_counts_cover;lia].
rewrite (proj2(N.leb_le _ _) Le) in Check.
destruct (packed_quote _ _ _) as [p|] eqn:Price;[apply N.leb_le in Check|discriminate].
intros r t k E NT W;pose proof (packed_quote_sound m n _ p Le ltac:(change(w2n m+1<18446744073709551616);lia) packed_spine_checked Price s Inputs r t k E NT W);lia.
Qed.

Import Qz81.
End Qz4b3.

Module Qz4b4.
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
Import Qz28 Qz2 Qz1 Qz5 Qz44 Qz43 Qzb9 Qz80 Qzb Qz7f Qzc Qz3 Qz18 Qz20 Qz12 Qz10.
Open Scope N_scope.

Import asm.
Import Qz13 Qzba Qzbb Qz42 Qz29 Qz64.
Import Qzbc Qz30a Qz2ac Qzcb Qz107 Qz61 Qzb5.
Import Qz4b2 Qz2ab Qz2bb.
Import Qz4b3 Qz147 Qz81 Qz2aa Qz11 Qzc7.
Local Opaque evaluate guest_table.
Lemma actual_binding {F} (s:state 64 F) key sh f args tail a b :
(forall p ls rt,entry_call s f args p ls rt ->
let entry:=set_locals ls (dec_clock s) in
Qzcb.work_at entry p a /\
forall value mid,evaluate(p,entry)=(Some(panSem.Return value),mid) ->
Qzcb.work_at (set_var key value (set_locals(locals s)mid)) tail b) ->
Qzcb.work_at s (DecCall key sh f args tail) (statement_steps (DecCall key sh f args tail)+(a+b)).
Proof.
intros Paid r t k E Nt W;rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A;[|injection W as <-;lia].
destruct (lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|injection W as <-;lia].
destruct (clock s=?0) eqn:C;[injection W as <-;lia|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert (Entry:entry_call s f args pc ls rt) by (exists vs;auto).
destruct (Paid pc ls rt Entry) as (Body & Tail).
set (st:=set_locals ls (dec_clock s)) in *;destruct (evaluate(pc,st)) as [out u] eqn:R.
assert (Ok:out<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct (source_work_total statement_steps pc st) as (j & J);rewrite J in W.
pose proof (Body _ _ _ R Ok J) as BP;destruct out as [exit|];[destruct exit|];try solve [injection W as <-;lia].
destruct (_ && _)%bool;[|injection W as <-;lia].
match type of W with context [source_work _ tail ?entry]=>set (next:=entry) in * end.
destruct (source_work_total statement_steps tail next) as (h & H);rewrite H in W.
destruct (evaluate(tail,next)) as [res z] eqn:T;injection E as <- _.
pose proof (Tail _ _ eq_refl _ _ _ T Nt H);injection W as <-;lia.
Qed.
Definition scan_charge k ptr len p a b:=statement_steps(length_bind k ptr len p)+(a+b).
Lemma scan_with_result {F} (s:state 64 F) key ptr len p (count:word 64) b :
mapped s -> eval s len=Some(ValWord count) -> w2n count<=8 ->
(forall (mid:state 64 F) w, mapped mid -> w2n w<=w2n count ->
Qzcb.work_at (set_var(strlit key)(ValWord w)(set_locals(locals s)mid)) p b) ->
Qzcb.work_at s (length_bind key ptr len p) (scan_charge key ptr len p 183 b).
Proof.
intros M Read Cap Tail;apply actual_binding;intros pc ls rt Entry st.
destruct (digits_length_entry s _ _ _ _ _ _ (proj1 M) Read Entry) as (-> & Slot).
split;[intros r t k E ok W;pose proof (digits_length_work st t count r k Slot E ok W);lia|].
intros v u E;destruct (digits_length_result st u count v Slot E) as (w & -> & B);apply Tail;[exact (mapped_preserved _ st u _ E M)|exact B].
Qed.
Definition compare_lengths {F} (s:state 64 F) (mm n:word 64):=mapped s /\ has_word s (strlit "mm") mm /\ has_word s (strlit "n") n.
Lemma priced_divide_call {F} (s:state 64 F) mm n :
compare_lengths s mm n -> w2n n<=w2n mm -> w2n mm<=8 ->
Qzcb.work_at s divide_call (statement_steps divide_call+packed_divider_cap).
Proof.
intros (Map & MM & Nw) Le Cap;apply discard_call_work;intros vs pc ls rt A L.
destruct (divide_arguments s n mm vs Nw MM A) as (q & r & u & v & ->).
assert (D:FLOOKUP guest_table (strlit "divmnu")=Some(div_params,(function_body guestFn_divmnu,One))) by (vm_compute;reflexivity).
rewrite (proj1 Map) in L;destruct (division_lookup _ _ _ _ _ _ _ _ _ _ _ D L) as (-> & DM & DN).
exact (packed_divider_sound (set_locals ls (dec_clock s)) mm n (conj Map (conj DM DN)) Le Cap).
Qed.

Definition wrapper_quote:=normal_quote (normal_lookup divider_prices).
Definition clear_q:=match scan_suffix with Dec _ _ _ (Seq a _)=>a|_=>panLang.Skip end.
Definition reset_i:=match division_tail with Seq a _=>a|_=>panLang.Skip end.
Definition clear_r:=match division_tail with Seq _ (Seq a _)=>a|_=>panLang.Skip end.
Example scan_blocks : scan_suffix=Dec (strlit "i") One (panLang.Const(n2w 0))
(Seq clear_q (Seq shorter (Seq reset_i (Seq clear_r (Seq divide_call finish_digits))))).
Proof. reflexivity. Qed.
Lemma same_lengths {F} p (s t:state 64 F) mm n : framed (strlit "mm") p=true -> framed (strlit "n") p=true ->
compare_lengths s mm n -> evaluate(p,s)=(None,t) -> compare_lengths t mm n.
Proof.
intros A B (Map & M & Nw) E;split;[exact (mapped_preserved _ _ _ _ E Map)|].
unfold has_word;rewrite (framed_sound _ _ A _ _ _ E Logic.I),(framed_sound _ _ B _ _ _ E Logic.I);auto.
Qed.
Lemma wrapper_price_at {F} (s:state 64 F) p k : wrapper_quote p=Some k -> mapped s -> Qzcb.work_at s p k.
Proof. intros Q M r t h;exact (normal_quote_sound _ divider_prices_sound _ _ Q s r t h M). Qed.
Lemma shorter_falls {F} (s t:state 64 F) mm n : compare_lengths s mm n ->
evaluate(shorter,s)=(None,t) -> t=s /\ w2n n<=w2n mm.
Proof.
intros (_ & M & Nw) E;rewrite evaluate_eqn in E;cbn [shorter evaluate_body below local_arg eval] in E;rewrite M,Nw in E.
cbn [ValWord word_cmp] in E;rewrite word_lo_w2n in E;destruct (N.ltb_spec (w2n mm) (w2n n)).
- change (evaluate(panLang.Call None (strlit "digits_to_u256") [local_arg "u"],s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (extra.OPT_MMAP _ _);[|discriminate].
destruct (lookup_code _ _ _) as [[pc [ls rt]]|];[|discriminate];destruct (clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[o|] z];[destruct o|];try discriminate;destruct (negb _) in E;discriminate.
- change (evaluate(panLang.Skip,s)=(None,t)) in E;rewrite evaluate_eqn in E;injection E as <-;auto.
Qed.
Definition call_and_finish:=1+((statement_steps divide_call+packed_divider_cap)+46).
Definition after_guard_price:=1+(2+(1+(132+call_and_finish))).
Definition scan_suffix_price:=2+(1+(260+(1+(50+after_guard_price)))).
Local Opaque packed_divider_cap divider_prices.
Lemma scan_suffix_sound {F} (s:state 64 F) mm n :
compare_lengths s mm n -> w2n mm<=8 -> Qzcb.work_at s scan_suffix scan_suffix_price.
Proof.
intros (Map & M & Nw) Cap;rewrite scan_blocks;intros r t k E NT W;refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ E NT W).
intros v V rstate out cost;set (u:=set_var (strlit "i") v s).
assert (U:compare_lengths u mm n) by (split;[exact Map|];unfold u,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
refine (seq_after_work u _ _ 260 _ (wrapper_price_at u clear_q 260 eq_refl Map) _ out rstate cost).
intros z Q;pose proof (same_lengths clear_q u z mm n eq_refl eq_refl U Q) as Z.
apply (seq_after_work z _ _ 50 after_guard_price (wrapper_price_at z shorter 50 eq_refl (proj1 Z))).
intros zz Fall;destruct (shorter_falls z zz mm n Z Fall) as (-> & Le).
apply (seq_after_work z _ _ 2 _ (wrapper_price_at z reset_i 2 eq_refl (proj1 Z))).
intros y Reset;pose proof (same_lengths reset_i z y mm n eq_refl eq_refl Z Reset) as Y.
apply (seq_after_work y _ _ 132 call_and_finish (wrapper_price_at y clear_r 132 eq_refl (proj1 Y))).
intros w Clear;pose proof (same_lengths clear_r y w mm n eq_refl eq_refl Y Clear) as I.
apply (seq_after_work w _ _ _ 46 (priced_divide_call w mm n I Le Cap)).
intros fin Divide;exact (wrapper_price_at fin finish_digits 46 eq_refl (mapped_preserved _ _ _ _ Divide (proj1 I))).
Qed.
Definition pair_price:=scan_charge "n" "v" (panLang.Const(n2w 8))
(length_bind "mm" "u" (local_arg "m") scan_suffix) 183
(scan_charge "mm" "u" (local_arg "m") scan_suffix 183 scan_suffix_price).
Lemma scan_pair_sound {F} (s:state 64 F) m : mapped s -> has_word s (strlit "m") m -> w2n m<=8 ->
Qzcb.work_at s scan_pair pair_price.
Proof.
intros Map M Cap;apply (scan_with_result s _ _ _ _ (n2w 8));[exact Map|reflexivity|reflexivity|].
intros mid n Md Ncap;set (u:=set_var (strlit "n") (ValWord n) (set_locals(locals s)mid)).
assert (Read:eval u (local_arg "m")=Some(ValWord m)) by
(unfold u,local_arg;cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact M).
apply (scan_with_result u _ _ _ _ m);[exact Md|exact Read|exact Cap|].
intros z mm Mz Len;apply (scan_suffix_sound _ mm n);[|lia].
split;[exact Mz|];unfold u,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
Definition pack_digits:prog 64:=panLang.Call (Some(None,None)) (strlit "u256_to_digits") [local_arg "v";local_arg "d"].


Definition wrapper_cap:=declaration_work scan_body (1+(75+pair_price)).
Lemma packed_wrapper {F} (s:state 64 F) m : mapped s -> has_word s (strlit "m") m -> w2n m<=8 ->
Qzcb.work_at s scan_body wrapper_cap.
Proof.
intros Map M Cap;apply declaration_work_sound.
cbn [scan_body function_body guestFn_digits_divmod body after_declarations];intros q _ r _ v _.
set (u:=set_var (strlit "v") v (set_var (strlit "r") r (set_var (strlit "q") q s))).
apply (seq_after_work u pack_digits scan_pair 75 pair_price (wrapper_price_at u pack_digits 75 eq_refl Map)).
intros z Run;apply (scan_pair_sound z m (mapped_preserved _ _ _ _ Run (Map:mapped u)));[|exact Cap].
unfold has_word;rewrite (framed_sound (strlit "m") pack_digits eq_refl _ _ _ Run Logic.I).
unfold u;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact M.
Qed.

Import Qzcf Qz2c.
Definition packed_binding_site (p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "digits_divmod")|_=>false end.
Fixpoint u256_quote (p:prog 64) :option N:=
match p with
|Seq a b=>prefix_grade 1 (sum_grades (wrapper_quote a) (u256_quote b))
|Dec _ _ _ b=>prefix_grade (statement_steps p) (u256_quote b)
|DecCall _ _ f _ b=>prefix_grade (statement_steps p)
(if packed_binding_site p then sum_grades (Some wrapper_cap) (wrapper_quote b)
else sum_grades (normal_lookup divider_prices f) (u256_quote b))
|_=>wrapper_quote p end.

Definition packed_decl : FLOOKUP guest_table (strlit "digits_divmod")=
Some(scan_params,(scan_body,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma literal_packed_bind {F} key sh p b:wrapper_quote p=Some b ->
@fine_budget F statement_steps (DecCall key sh (strlit "digits_divmod") packed_args p)
(statement_steps(DecCall key sh (strlit "digits_divmod") packed_args p)+(wrapper_cap+b)).
Proof.
intros Tail s r t k M;refine (actual_binding s _ _ _ _ _ _ _ _ r t k);intros pc ls rt (args & A & L & _) st.
destruct (packed_values s args A) as (u & d & ->);rewrite (proj1 M) in L.
destruct (scan_lookup _ _ _ _ _ _ _ _ packed_decl L) as (-> & Len).
split;[exact (packed_wrapper st (n2w 8) M Len ltac:(reflexivity))|].
intros v z E;apply wrapper_price_at;[exact Tail|exact (mapped_preserved _ st z _ E M)].
Qed.
Fixpoint literal_sites (p:prog 64):Prop:=match p with
|Seq _ b|Dec _ _ _ b=>literal_sites b
|DecCall _ _ f args b=>if packed_binding_site p then f=strlit "digits_divmod" /\ args=packed_args else literal_sites b
|_=>True end.
Lemma u256_quote_sound {F} p n : literal_sites p -> u256_quote p=Some n -> @fine_budget F statement_steps p n.
Proof.
revert n;induction p;intros price Check Q;cbn [u256_quote] in Q;
try solve [apply normal_quote_sound with (callee:=normal_lookup divider_prices);[exact divider_prices_sound|exact Q]].
- destruct (u256_quote p) as [n|] eqn:N;[injection Q as <-|discriminate].
intros st r t k M E NT W;refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ E NT W).
intros v V u o h;exact (IHp n Check eq_refl (set_var m v st) o u h M).
- destruct (wrapper_quote p1) as [a|] eqn:A,(u256_quote p2) as [b|] eqn:B;try discriminate.
injection Q as <-;intros st r t k M;refine (seq_after_work st _ _ _ _ (wrapper_price_at st p1 a A M) _ r t k).
intros u Run o fin h;exact (IHp2 b Check eq_refl u o fin h (mapped_preserved _ _ _ _ Run M)).
- cbn [literal_sites] in Check;destruct (packed_binding_site _) eqn:Is in Check,Q.
+ destruct Check as (-> & ->);destruct (wrapper_quote p) as [b|] eqn:B;[injection Q as <-|discriminate].
apply literal_packed_bind,B.
+ destruct (normal_lookup divider_prices m0) as [a|] eqn:A,(u256_quote p) as [b|] eqn:B;try discriminate Q.
injection Q as <-;intros st r t k M;refine (declaration_work_with_locals _ _ _ _ _ a b st (fun _=>True) M _ _ r t k).
* intros ps pc rt ls D;split;[|auto];intros o u h;exact (divider_prices_sound _ _ _ _ _ D A (set_locals ls (dec_clock st)) o u h M).
* intros u v Map _ o fin h;exact (IHp b Check eq_refl (set_var m v (set_locals(locals st)u)) o fin h Map).
Qed.
Definition u256_packed_price:=u256_quote (function_body guestFn_u256_divmod).
Example u256_sites_checked:literal_sites (function_body guestFn_u256_divmod).
Proof. repeat split;reflexivity. Qed.
Definition packed_summary:summary_map:=FEMPTY |+ (strlit "u256_divmod",39660499759751141276386).
Example u256_price_checked:u256_packed_price=Some 39660499759751141276386.
Proof. vm_compute;reflexivity. Qed.
Definition packed_dispatch_table:=List.fold_left add_normal divider_names packed_summary.
Lemma packed_dispatch_table_sound {F}:@normal_env F (normal_lookup packed_dispatch_table).
Proof.
assert (D:FLOOKUP guest_table (strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],
(function_body guestFn_u256_divmod,Comb[One;One;One;One;One;One;One;One]))) by (vm_compute;reflexivity).
assert (Seed:@normal_env F (normal_lookup packed_summary)).
{ refine (@put_body_bound F _ _ _ _ _ _ _ D (u256_quote_sound _ _ u256_sites_checked u256_price_checked)).
intros f ps p sh n L Q;apply (normal_seed_sound _ _ _ _ _ L);unfold normal_lookup in Q;rewrite FLOOKUP_EMPTY in Q;exact Q. }
unfold packed_dispatch_table;generalize Seed;generalize packed_summary;induction divider_names as [|f rest IH];intros table Env;[exact Env|apply IH,add_normal_sound,Env].
Qed.
End Qz4b4.

Module Qz4b5.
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
Import SourceSemantics.
Import Qzed Qz190 Qzd4 Qz16d Qz4d Qz8c Qz68 Qz149 Qz1 Qz5 Qz3 Qzeb Qz67 Qzec Qz2c Qzc7 Qz4b4 Qz4b2 Qz10 Qzc Qz18 Qz171 Qz40.
Open Scope N_scope.
Local Opaque evaluate guest_table.



Definition pop_decl:=Comb[One;One;One;One].
Lemma stack_lookup:FLOOKUP guest_table (strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,pop_decl)).
Proof. vm_compute;reflexivity. Qed.

Definition direct_debit (p:prog 64):=match first_debit p with Some(exist _ (w,_) _)=>Some w|None=>None end.


Fixpoint stack_debit (p:prog 64) :option (word 64):=match p with
| DecCall _ _ f [] q=>if bool_decide(f=strlit "stack_pop") then stack_debit q else None
| Seq _ _=>direct_debit p | _=>None end.














Definition leaf_stack_debit (tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape))) (leaf:prog 64) :=
match nullary_name leaf with Some(exist _ f _)=>
match FLOOKUP tab f with Some([],(p,One))=>stack_debit p|_=>None end |_=>None end.




Local Opaque dispatch_route dispatcher leaf_stack_debit.
End Qz4b5.

Module Qz4b6.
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
Import Qz3d2.
Lemma parent_cells_above parent prev rest floor:
separated_records parent prev rest ->floor<=w2n prev ->
chain_footprint ((parent,prev)::rest) (fun a=>floor<=w2n a).
Proof.
intros ((Lo & Hi & Al) & Below & Tail) Low;change(w2n parent+280<=2965299200) in Hi.
assert(Room:w2n parent+280<=dimword 64) by(change(dimword 64) with 18446744073709551616;lia).
intros f [<-|In].
- split;cbn [fst snd];intros i I.
+ assert(i<=192) by(cbn [gas_offsets List.In] in I;intuition lia);rewrite frame_slot_offset by lia;lia.
+ assert(i<=40) by(cbn [record_offsets List.In] in I;intuition lia);rewrite frame_slot_offset by lia;lia.
- refine(footprint_implies _ _ _ _ Tail f In);intros a [_ H];lia.
Qed.
End Qz4b6.

Module Qz4b7.
Import asm.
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
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz4a.
Import Qz18e.
Import Qz47a Qz51 Qzde Qzd1 Qz2c2.
Import Qz3df Qz50 Qz55 Qz67.

Import Qz4b6 Qz74.
Definition outside_interval (lo size:N) (a:word 64):=w2n a<lo \/ lo+size<=w2n a.
Lemma consecutive_words_outside (ws:list(word_lab 64)) addr dom m m':
w2n addr+8*N.of_nat(List.length ws)<dimword 64 ->mem_stores addr ws dom m=Some m' ->
forall a,outside_interval(w2n addr)(8*N.of_nat(List.length ws))a ->m' a=m a.
Proof.
revert addr m;induction ws as [|v ws IH];intros addr m Room E a Out;cbn [mem_stores] in E;[injection E as <-;reflexivity|].
cbn [List.length] in Room,Out;rewrite Nat2N.inj_succ in Room,Out.
unfold mem_store in E;destruct(classical_dec _) in E;[|discriminate E].
assert(Next:w2n(addr+byte.bytes_in_word)%w=w2n addr+8) by(change(w2n(addr+n2w 8)%w=w2n addr+8);apply frame_slot_offset;lia).
rewrite(IH _ _ ltac:(rewrite Next;lia) E a);[rewrite combin.APPLY_UPDATE_THM;destruct(decide _) as [->|];[unfold outside_interval in Out;lia|reflexivity]|unfold outside_interval in *;rewrite Next;lia].
Qed.
Lemma bounded_store_effect {F} a e (s t:state 64 F) r dst size:
eval s a=Some(ValWord dst) ->w2n dst+size<dimword 64 ->
(forall v,eval s e=Some v ->8*N.of_nat(List.length(flatten v))<=size) ->
evaluate(Store a e,s)=(r,t) ->globals t=globals s /\
(forall x,outside_interval(w2n dst)size x ->memory t x=memory s x).
Proof.
intros A Room Width E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A in E;destruct(eval s e) as [v|] eqn:V in E;[|injection E as _ <-;auto].
cbn [ValWord] in E;destruct(mem_stores _ _ _ _) as [mem|] eqn:Write in E;injection E as _ <-;[|auto].
split;[reflexivity|intros x Out];apply(consecutive_words_outside (flatten v) dst (memaddrs s) (memory s) mem ltac:(pose proof(Width v V);lia) Write);unfold outside_interval in *;pose proof(Width v V);lia.
Qed.
Definition operand_region ev rec tail (base:word 64) count:=
w2n base+32*count<dimword 64 /\chain_footprint ((ev,rec)::tail) (outside_interval(w2n base)(32*count)).
Lemma stored_operand_chain {F} (s t:state 64 F) ev rec tail (base dst:word 64) count i a e r:
current_chain s ev rec tail ->operand_region ev rec tail base count ->
i<count ->w2n dst=w2n base+32*i ->eval s a=Some(ValWord dst) ->
(forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Store a e,s)=(r,t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)=chain_weight s ((ev,rec)::tail).
Proof.
intros (Ev & Cur & Ch) (Room & Cells) Range Addr A Width E.
destruct(bounded_store_effect a e s t r dst 32 A ltac:(lia) ltac:(intros v V;pose proof(Width v V);lia) E) as (G & Write).
assert(Safe:forall x,outside_interval(w2n base)(32*count)x ->memory t x=memory s x) by(intros x H;apply Write;unfold outside_interval in *;lia).
split;[split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|]]|exact(total_footprint _ _ _ _ Cells Safe)].
exact(transport_spill_chain _ _ _ _ _ _ Ch (fun f I=>proj2(Cells f I)) Safe).
Qed.
End Qz4b7.

Module Qz4b8.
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
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz4ad Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Definition common_slots:list N:=[0;16;120;128].
Lemma common_unmetered i:List.In i common_slots ->i<280 /\~List.In i gas_offsets.
Proof. intros [<-|[<-|[<-|[<-|[]]]]];split;cbn [gas_offsets List.In];intuition lia. Qed.
Definition pc_calls:=grant(strlit "pc_add")metered_arithmetic.
Lemma pc_calls_sound {F} ev rec tail cap:separated_records ev rec tail ->@cap_calls F ev rec tail cap pc_calls.
Proof.
intros Place f vs b ls sh s t r A L M Ch Run;unfold pc_calls,grant in A;destruct(decide _) as [<-|Other].
- assert(Fn:FLOOKUP guest_table(strlit "pc_add")=Some([(strlit "n",One)],(function_body guestFn_pc_add,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
assert(Q:cap_check metered_arithmetic [] common_slots (function_body guestFn_pc_add)=true) by(vm_compute;reflexivity).
lazymatch type of Run with evaluate(_,?st)=_=>exact(cap_check_sound ev rec tail cap metered_arithmetic common_slots Place common_unmetered (metered_arithmetic_sound _ _ _ _ Place) _ [] Q st t r M (fun k In=>False_rect _ In) (cap_transport _ _ _ _ s st eq_refl Ch) Run) end.
- exact(metered_arithmetic_sound _ _ _ _ Place _ _ _ _ _ _ _ _ A L M Ch Run).
Qed.
Lemma returned_pop_chain {F} (s t:state 64 F) ev rec tail ret:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->
evaluate(function_body guestFn_stack_pop,s)=(Some(panSem.Return ret),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)=chain_weight s ((ev,rec)::tail).
Proof.
intros M Ch Place Run;destruct(gas_cell s ev 16) as [sp] eqn:Cell.
assert(D:memaddrs s(ev+n2w 16)%w) by(apply(scalar_frame_access _ _ _ M (proj1 Place));vm_compute;congruence).
destruct(stack_pop_frame s t ev sp ret (proj1 Ch) (frame_slot_read s ev 16 sp (proj1 Ch) D Cell) Run) as (G & _ & Writes).
exact(unmetered_slot s t ev rec tail 16 Ch Place ltac:(lia) ltac:(cbn [gas_offsets List.In];intuition lia) G Writes).
Qed.
Definition priced_suffix p:=match first_debit p with
|Some(exist _ (w,q) _)=>if cap_check pc_calls [] common_slots q then Some w else None|None=>None end.
Fixpoint paid_body (p:prog 64):option(word 64):=match p with
|DecCall _ _ f [] q=>if bool_decide(f=strlit "stack_pop") then paid_body q else None
|Seq _ _=>priced_suffix p|_=>None end.
Theorem paid_body_sound {F} p w:paid_body p=Some w ->forall (s t:state 64 F) ev rec tail ret,
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->current_chain t ev rec tail /\
chain_weight t ((ev,rec)::tail)+w2n w<=chain_weight s ((ev,rec)::tail).
Proof.
induction p;intros Q start fin ev rec tail ret M Ch Place Run;try discriminate Q.
- change(priced_suffix(Seq p1 p2)=Some w) in Q;unfold priced_suffix in Q.
destruct(first_debit(Seq p1 p2)) as [[[amount q] Shape]|] eqn:S in Q;[|discriminate Q].
destruct(cap_check pc_calls [] common_slots q) eqn:Check in Q;[injection Q as ->|discriminate Q].
rewrite Shape in Run;destruct(literal_call_then_return _ _ _ _ _ q start fin ret (proj1 M) (literal_charge_lookup w) Run) as (val & paid & Pay & Rest).
lazymatch type of Pay with evaluate(_,?st)=_=>destruct(same_memory_chain start st _ _ _ eq_refl Ch) as (Ce & Before);
destruct(charge_placed_chain st paid ev rec tail w val M Ce Place eq_refl Pay) as (Cp & Debit) end.
set(cap:=chain_weight paid ((ev,rec)::tail)).
lazymatch type of Rest with evaluate(_,?st)=_=>destruct(cap_check_sound ev rec tail cap pc_calls common_slots Place common_unmetered (pc_calls_sound _ _ _ _ Place) _ [] Check st fin _ (mapped_preserved _ _ _ _ Pay M)
(fun k In=>False_rect _ In) (cap_transport _ _ _ _ paid st eq_refl (conj Cp (N.le_refl cap))) Rest) as (Cf & End) end.
unfold cap in End;split;[exact Cf|lia].
- destruct l as [|arg args];[|discriminate Q];change((if bool_decide(m0=strlit "stack_pop") then paid_body p else None)=Some w) in Q.
destruct(bool_decide _) eqn:Name in Q;[apply bool_decide_spec in Name;subst|discriminate Q].
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & sh & v & z & u & _ & L & Pop & End & ->).
rewrite(proj1 M) in L;rewrite(lookup_body _ _ _ _ _ _ _ _ stack_lookup L) in Pop.
lazymatch type of Pop with evaluate(_,?st)=_=>destruct(same_memory_chain start st _ _ _ eq_refl Ch) as (Cs & Initial);
destruct(returned_pop_chain st z ev rec tail _ M Cs Place Pop) as (Cz & After) end.
lazymatch type of End with evaluate(_,?st)=_=>destruct(same_memory_chain z st _ _ _ eq_refl Cz) as (Ce & Enter);
destruct(IHp Q st u ev rec tail _ (mapped_preserved _ _ _ _ Pop M) Ce Place End) as (Cu & Paid) end.
lazymatch goal with |-current_chain ?last _ _ _ /\ _=>destruct(same_memory_chain u last _ _ _ eq_refl Cu) as (Cf & Final);split;[exact Cf|lia] end.
Qed.
End Qz4b8.

Module Qz4b9.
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
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz4ad Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Definition push_address:exp 64:=Op Add [gas_load(strlit "ev")8;Panop Mul [Var Local(strlit "sp");panLang.Const(n2w 32)]].
Definition push_tail:prog 64:=match function_body guestFn_stack_push with Dec _ _ _ (Dec _ _ _ (Seq _ (Seq _ p)))=>p|_=>panLang.Skip end.
Definition push_increment:prog 64:=match push_tail with Seq _ p=>p|_=>panLang.Skip end.
Example push_tail_shape:push_tail=Seq(Store push_address (Var Local(strlit "v")))push_increment.
Proof. reflexivity. Qed.
Lemma push_slot_address {F} (s:state 64 F) base sp:
eval s (gas_load(strlit "ev")8)=Some(ValWord base) ->has_word s(strlit "sp")sp ->
eval s push_address=Some(ValWord(base+n2w(32*w2n sp))%w).
Proof.
intros B Sp.
assert(P:eval s(Panop Mul [Var Local(strlit "sp");panLang.Const(n2w 32)])=Some(ValWord(sp*n2w 32)%w)) by(cbn [eval extra.OPT_MMAP];rewrite Sp;reflexivity).
pose proof(Qzd1.sum_of_loads s _ _ _ _ B P) as Sum.
rewrite <-(n2w_w2n sp) in Sum at 1;rewrite word_mul_n2w,N.mul_comm in Sum;exact Sum.
Qed.
Theorem operand_push_tail {F} (s t:state 64 F) ev rec tail base count sp r:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_region ev rec tail base count ->
has_word s(strlit "sp")sp ->w2n sp<count ->gas_cell s ev 8=panSem.Word base ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(push_tail,s)=(r,t) ->current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail).
Proof.
intros M Ch Place Region Sp Less Base Width E.
assert(D:memaddrs s(ev+n2w 8)%w) by(apply(scalar_frame_access _ _ _ M (proj1 Place));vm_compute;congruence).
assert(A:=push_slot_address s base sp (frame_slot_read _ ev 8 base (proj1 Ch) D Base) Sp).
assert(Addr:w2n(base+n2w(32*w2n sp))%w=w2n base+32*w2n sp) by(apply frame_slot_offset;pose proof(proj1 Region);lia).
rewrite push_tail_shape,evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Store push_address (Var Local(strlit "v")),s)) as [o u] eqn:Put.
destruct(stored_operand_chain s u ev rec tail base _ count (w2n sp) push_address (Var Local(strlit "v")) o Ch Region Less Addr A Width Put) as (Cu & W).
destruct o;[injection E as _ <-;split;[exact Cu|lia]|].
set(cap:=chain_weight s ((ev,rec)::tail)).
assert(Q:cap_check metered_arithmetic [] common_slots push_increment=true) by(vm_compute;reflexivity).
exact(cap_check_sound ev rec tail cap metered_arithmetic common_slots Place common_unmetered (metered_arithmetic_sound _ _ _ _ Place)
_ [] Q u t r (mapped_preserved _ _ _ _ Put M) (fun k In=>False_rect _ In) (conj Cu (N.eq_le_incl _ _ W)) E).
Qed.
End Qz4b9.

Module Qz4ba.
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
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Import Qz4b9.
Import Qz156 Qz16a Qz86 Qz4b6 Qz1c Qz9d Qz50 Qz4ad.
Definition grow_copy:prog 64:=Qz156.copy_call (Var Local(strlit "ns")) (gas_load(strlit "ev")8)
(Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)]).
Definition grow_install:prog 64:=Seq grow_copy (Seq(Store(gas_addr(strlit "ev")8)(Var Local(strlit "ns")))
(Store(gas_addr(strlit "ev")232)(Var Local(strlit "ncap")))).


Lemma low_operand_region ev rec tail base count:separated_records ev rec tail ->w2n base+32*count<=w2n rec ->
operand_region ev rec tail base count.
Proof.
intros Place Low;split;[pose proof(w2n_lt rec);lia|].
refine(footprint_implies _ _ _ _ (parent_cells_above _ _ _ _ Place (N.le_refl (w2n rec))));intros a A;right;lia.
Qed.
Lemma times_slot_bytes {F} (s:state 64 F) k w:has_word s k w ->
eval s(Panop Mul[Var Local k;panLang.Const(n2w 32)])=Some(ValWord(n2w(32*w2n w))).
Proof.
intros W;cbn [eval extra.OPT_MMAP];rewrite W;change(Some(ValWord(w*n2w 32)%w)=Some(ValWord(n2w(32*w2n w)))).
rewrite <-(n2w_w2n w) at 1;rewrite word_mul_n2w,N.mul_comm;reflexivity.
Qed.
Theorem copy_operand_growth {F} (s t:state 64 F) ev rec tail ns sp capacity:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->has_word s(strlit "ns")ns ->
has_word s(strlit "sp")sp ->has_word s(strlit "ncap")capacity ->
w2n sp<w2n capacity ->w2n capacity<=1024 ->w2n ns+32*w2n capacity<=w2n rec ->
evaluate(grow_install,s)=(None,t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)=chain_weight s ((ev,rec)::tail) /\
gas_cell t ev 8=panSem.Word ns /\gas_cell t ev 232=panSem.Word capacity /\locals t=locals s /\globals t=globals s.
Proof.
intros M Ch Place Ns Sp Cap Bigger Limit Low Run.
destruct(seq_done _ _ _ _ Run) as (u & Copy & Rest).
destruct(seq_done _ _ _ _ Rest) as (v & Base & Size).
pose proof(proj1(placed_basic _ _ _ Place)) as Room.
destruct(Qz156.copy_call_range s u (Var Local(strlit "ns")) (gas_load(strlit "ev")8) (Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)]) ns (32*w2n sp) (proj1 M) Ns (times_slot_bytes _ _ _ Sp)
ltac:(change(dimword 64) with 18446744073709551616;lia) ltac:(pose proof(w2n_lt rec);lia) Copy) as (Loc & Around).
pose proof(globals_check_sound _ copy_globals_env grow_copy eq_refl s u _ (proj1 M) Copy) as G.
pose proof(parent_cells_above ev rec tail (w2n rec) Place (N.le_refl _)) as Cells.
assert(Keep:forall a,w2n rec<=w2n a ->memory u a=memory s a) by(intros a A;apply Around;right;lia).
destruct Ch as (Ev & Cur & C).
assert(Cu:current_chain u ev rec tail).
{ split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|exact(transport_spill_chain _ _ _ _ _ _ C (fun f I=>proj2(Cells f I)) Keep)]]. }
pose proof(total_footprint s u _ _ Cells Keep) as W.
assert(Nu:has_word u(strlit "ns")ns) by(unfold has_word;rewrite Loc;exact Ns).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval u _ ev 8 (proj1 Cu)) (Nu:eval u(Var Local(strlit "ns"))=Some(ValWord ns)) Base) as (_ & New & O1).
destruct(store_keeps_bindings _ _ _ _ Base) as (Lv & Gv).
destruct(unmetered_slot u v ev rec tail 8 Cu Place ltac:(lia) ltac:(cbn [gas_offsets List.In];intuition lia) Gv O1) as (Cv & W1).
assert(CapV:has_word v(strlit "ncap")capacity) by(unfold has_word;rewrite Lv,Loc;exact Cap).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval v _ ev 232 (proj1 Cv)) (CapV:eval v(Var Local(strlit "ncap"))=Some(ValWord capacity)) Size) as (_ & NewCap & O2).
destruct(store_keeps_bindings _ _ _ _ Size) as (Lt & Gt).
destruct(unmetered_slot v t ev rec tail 232 Cv Place ltac:(lia) ltac:(cbn [gas_offsets List.In];intuition lia) Gt O2) as (Ct & W2).
split;[exact Ct|split;[lia|split;[unfold gas_cell;rewrite O2;[exact New|intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia]|split;[exact NewCap|split;congruence]]]].
Qed.
End Qz4ba.

Module Qz4bb.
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
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Import Qz4b9.
Import Qz156 Qz16a Qz86 Qz4b6 Qz1c Qz9d Qz50 Qz4ad.
Import Qz4ba Qz4e Qz40.
Definition grow_alloc:prog 64:=DecCall(strlit "ns") One (strlit "scratch_alloc")
[Panop Mul[Var Local(strlit "ncap");panLang.Const(n2w 32)]] grow_install.
Lemma bind_done_state {F} key sh f es body (s t:state 64 F):
evaluate(DecCall key sh f es body,s)=(None,t) ->
exists vs b ls rt val u z,extra.OPT_MMAP(eval s)es=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) /\
evaluate(body,set_var key val(set_locals(locals s)u))=(None,z) /\ t=leave_local s z key.
Proof.
intros E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(extra.OPT_MMAP _ _) as [vs|] eqn:A;[|discriminate E].
destruct(lookup_code _ _ _) as [[b [ls rt]]|] eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as [[o|] u] eqn:B;[destruct o|];try discriminate E.
destruct(_ && _)%bool;[|discriminate E];destruct(evaluate(body,_)) as [r z] eqn:Run;injection E as -> <-.
exists vs,b,ls,rt,v,u,z;auto.
Qed.
Lemma restore_single (lc:fmap mlstring(panSem.v 64)) k v:
res_var (lc |+ (k,v)) (k,FLOOKUP lc k)=lc.
Proof. apply fmap_eq_flookup;intro x;rewrite FLOOKUP_pan_res_var_thm,FLOOKUP_UPDATE;repeat destruct(decide _);congruence. Qed.
Import Qz2c0.
Definition grown_operand {F} (s t:state 64 F) ev rec tail capacity:=
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)=chain_weight s ((ev,rec)::tail) /\
gas_cell t ev 232=panSem.Word capacity /\locals t=locals s /\
exists ns,gas_cell t ev 8=panSem.Word ns /\operand_region ev rec tail ns (w2n capacity) /\w2n ns+32*w2n capacity<=w2n rec /\child_arena t rec.
Theorem allocate_operand_growth {F} (s t:state 64 F) ev rec tail sp capacity fp top:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->
has_word s(strlit "sp")sp ->has_word s(strlit "ncap")capacity ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp<w2n capacity ->w2n capacity<=1024 ->
evaluate(grow_alloc,s)=(None,t) ->grown_operand s t ev rec tail capacity.
Proof.
intros M Ch Place Sp Cap Hi Lo Ordered Below Bigger Limit E.
destruct(bind_done_state _ _ _ _ _ s t E) as (vs & b & ls & rt & val & u & z & A & L & B & Install & ->).
pose proof(times_slot_bytes _ _ _ Cap) as Bytes.
cbn [extra.OPT_MMAP] in A;rewrite Bytes in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 M),scratch_lookup_sized in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(bytes:=n2w(32*w2n capacity):word 64) in *.
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st) in B end.
destruct(scratch_sized_return bytes entry u val (proj1 M) eq_refl B) as (p & low & H & Fp & Lower & Fits & -> & Mem & G).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p)) in H;rewrite Hi in H;injection H as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low)) in Fp;rewrite Lo in Fp;injection Fp as <-.
set(ns:=scratch_base bytes top) in *;specialize(Fits Ordered).
assert(Sz:w2n bytes=32*w2n capacity) by(unfold bytes;rewrite w2n_n2w,N.mod_small;[reflexivity|change(32*w2n capacity<18446744073709551616);lia]).
assert(Low:w2n ns+32*w2n capacity<=w2n rec) by lia.
lazymatch type of Install with evaluate(_,?st)=_=>set(x:=st) in Install end.
assert(Map:mapped x) by exact(mapped_preserved _ _ _ _ B M).
destruct Ch as (Ev & Cur & C).
assert(Chx:current_chain x ev rec tail).
{ split;[change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev));rewrite G,FLOOKUP_UPDATE;exact Ev|split;[change(FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec));rewrite G,FLOOKUP_UPDATE;exact Cur|]].
apply(transport_spill_chain s x ev rec _ (fun _=>True) C);[intros f I i In;exact Logic.I|intros a _;exact(f_equal(fun mem=>mem a) Mem)]. }
assert(W:chain_weight x ((ev,rec)::tail)=chain_weight s ((ev,rec)::tail)).
{ apply(total_footprint _ _ _ (fun _=>True));[intros f In;split;intros i J;exact Logic.I|intros a _;exact(f_equal(fun mem=>mem a) Mem)]. }
assert(K:has_word x(strlit "sp")sp /\has_word x(strlit "ncap")capacity) by(unfold x,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct(copy_operand_growth x z ev rec tail ns sp capacity Map Chx Place eq_refl (proj1 K) (proj2 K) Bigger Limit Low Install)
as (Cz & Wz & Base & Capacity & Loc & Gz).
lazymatch goal with |-grown_operand _ ?final _ _ _ _=>destruct(same_memory_chain z final _ _ _ eq_refl Cz) as (Cf & Wf) end.
split;[exact Cf|split;[lia|split;[exact Capacity|split]]].
- unfold leave_local;cbn [set_locals locals];rewrite Loc;apply restore_single.
- exists ns;split;[exact Base|split;[exact(low_operand_region _ _ _ _ _ Place Low)|split;[exact Low|]]].
exists fp,ns;change(globals(leave_local s z(strlit "ns"))) with (globals z);rewrite Gz;change(globals x) with (globals u);rewrite G,!FLOOKUP_UPDATE;repeat split;try reflexivity;assumption || lia.
Qed.
End Qz4bb.

Module Qz4bc.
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
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz4ad Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Import Qz4b9.
Lemma scalar_decl_result {F} k e b (s t:state 64 F) w r:
eval s e=Some(ValWord w) ->evaluate(Dec k One e b,s)=(r,t) ->
exists u,evaluate(b,set_var k(ValWord w)s)=(r,u) /\memory_globals t=memory_globals u.
Proof.
intros V E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite V in E.
assert(S:bool_decide(One=shape_of(ValWord w))=true) by(apply bool_decide_spec;reflexivity);rewrite S in E.
destruct(evaluate(b,_)) as [o u] eqn:B;injection E as -> <-;exists u;auto.
Qed.
Theorem stack_push_with_room {F} (s t:state 64 F) ev rec tail base capacity sp r:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_region ev rec tail base (w2n capacity) ->
gas_cell s ev 8=panSem.Word base ->gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word capacity ->
w2n sp<w2n capacity ->w2n capacity<=1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail).
Proof.
intros M Ch Place Bank Base Sp Cap Room Limit Width E.
assert(D:forall i,List.In i [16;232] ->memaddrs s(ev+n2w i)%w) by(intros i In;apply(scalar_frame_access _ _ _ M (proj1 Place));destruct In as [<-|[<-|[]]];vm_compute;congruence).
destruct(scalar_decl_result _ _ _ s t sp r (frame_slot_read s ev 16 sp (proj1 Ch) (D 16 ltac:(cbn;auto)) Sp) E) as (u & B & Last).
set(x:=set_var(strlit "sp")(ValWord sp)s) in B.
destruct(scalar_decl_result _ _ _ x u capacity r (frame_slot_read x ev 232 capacity (proj1 Ch) (D 232 ltac:(cbn;auto)) Cap) B) as (v & Body & End).
set(y:=set_var(strlit "cap")(ValWord capacity)x) in Body.
assert(S:has_word y(strlit "sp")sp /\has_word y(strlit "cap")capacity) by(unfold y,x,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct S as (S & C).
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Body;cbn [evaluate_body eval] in Body.
rewrite S,C in Body;cbn [ValWord word_cmp] in Body;rewrite word_lo_w2n in Body.
assert(L:(w2n sp<?w2n capacity)=true) by(apply N.ltb_lt;exact Room);rewrite L in Body;cbn [negb] in Body.
change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in Body;cbn iota in Body;rewrite(evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body.
rewrite(evaluate_eqn(Seq _ _)) in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Body;cbn [evaluate_body eval] in Body;rewrite S in Body;cbn [ValWord word_cmp] in Body.
destruct(bool_decide(sp=n2w 1024)) eqn:Full in Body.
{ apply bool_decide_spec in Full;subst sp;change(1024<w2n capacity) in Room;lia. }
change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in Body;cbn iota in Body;rewrite(evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body.
destruct(same_memory_chain s y ev rec tail eq_refl Ch) as (Cy & W).
assert(Wid:forall z,FLOOKUP(locals y)(strlit "v")=Some z ->N.of_nat(List.length(flatten z))<=4).
{ intros z V;apply(Width z);unfold y,x in V;cbn [set_var set_locals locals] in V;rewrite !FLOOKUP_UPDATE in V;exact V. }
destruct(operand_push_tail y v ev rec tail base (w2n capacity) sp r M Cy Place Bank S Room Base Wid Body) as (Cv & Bound).
destruct(same_memory_chain v t ev rec tail (eq_trans Last End) Cv) as (Ct & Eq);split;[exact Ct|lia].
Qed.
End Qz4bc.

Module Qz4bd.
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
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Import Qz4b9.
Import Qz156 Qz16a Qz86 Qz4b6 Qz1c Qz9d Qz50 Qz4ad.
Import Qz4ba Qz4e Qz40.
Import Qz4bb Qz4bc.
Definition clamp_operand:prog 64:=If(Cmp Lower (panLang.Const(n2w 1024))(Var Local(strlit "ncap")))
(Assign Local(strlit "ncap")(panLang.Const(n2w 1024))) panLang.Skip.
Definition grow_body:prog 64:=Dec(strlit "ncap") One (Panop Mul [Var Local(strlit "cap");panLang.Const(n2w 2)]) (Seq clamp_operand grow_alloc).
Definition increase_capacity (w:word 64):=N.min 1024 (2*w2n w).
Lemma clamp_result {F} (s t:state 64 F) size:has_word s(strlit "ncap")(n2w size) ->size<dimword 64 ->
evaluate(clamp_operand,s)=(None,t) ->
t=(if 1024<?size then set_var(strlit "ncap")(ValWord(n2w 1024))s else s).
Proof.
intros K Bound E;rewrite evaluate_eqn in E;cbn [clamp_operand evaluate_body eval] in E;rewrite K in E;cbn [ValWord word_cmp] in E;rewrite word_lo_w2n in E;change(w2n(n2w 1024:word 64)) with 1024 in E;rewrite w2n_n2w,N.mod_small in E by exact Bound.
destruct(1024<?size) eqn:C in *.
- change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E;rewrite(evaluate_eqn(Assign _ _ _)) in E;cbn [evaluate_body eval] in E;destruct(is_valid_value _ _ _ _) in E;[injection E as <-;reflexivity|discriminate E].
- change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in E;cbn iota in E;rewrite(evaluate_eqn panLang.Skip) in E;injection E as <-;reflexivity.
Qed.
Lemma grow_body_result {F} (s t:state 64 F) ev rec tail sp cap fp top:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->has_word s(strlit "sp")sp ->has_word s(strlit "cap")cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp=w2n cap ->0<w2n cap<1024 ->
evaluate(grow_body,s)=(None,t) ->grown_operand s t ev rec tail (n2w(increase_capacity cap)).
Proof.
intros M Ch Place Sp Cap Hi Lo O Below At Range E.
set(size:=2*w2n cap).
assert(Fit:size<dimword 64) by(unfold size;change(dimword 64) with 18446744073709551616;lia).
assert(Double:eval s(Panop Mul [Var Local(strlit "cap");panLang.Const(n2w 2)])=Some(ValWord(n2w size))).
{ cbn [eval extra.OPT_MMAP];rewrite Cap;change(Some(ValWord(cap*n2w 2)%w)=Some(ValWord(n2w size)));rewrite <-(n2w_w2n cap) at 1;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
rewrite evaluate_eqn in E;cbn [grow_body evaluate_body] in E;rewrite Double in E.
assert(Sh:bool_decide(One=shape_of(ValWord(n2w size:word 64)))=true) by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
set(x:=set_var(strlit "ncap")(ValWord(n2w size))s).
change(match evaluate(Seq clamp_operand grow_alloc,x) with (o,u)=>(o,leave_local s u (strlit "ncap")) end=(None,t)) in E.
destruct(evaluate(Seq clamp_operand grow_alloc,x)) as [r u] eqn:B in E;injection E as -> <-.
destruct(seq_done _ _ _ _ B) as (y & Clamp & Alloc).
pose proof(clamp_result x y size eq_refl Fit Clamp) as Y.
set(n:=increase_capacity cap).
assert(Ncap:w2n(n2w n:word 64)=n) by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold n,increase_capacity;change(dimword 64) with 18446744073709551616;lia]).
assert(Env:memory_globals y=memory_globals s /\ mapped y /\locals y=locals s |+ (strlit "ncap",ValWord(n2w n))).
{ rewrite Y;unfold n,increase_capacity;fold size;destruct(N.ltb_spec 1024 size) as [Big|Small].
- rewrite N.min_l by lia;split;[reflexivity|split;[exact M|]];unfold x;cbn [set_var set_locals locals];apply fmap_eq_flookup;intro k;rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite N.min_r by lia;auto. }
destruct Env as (Eq & My & Loc);pose proof(f_equal snd Eq) as G;change(globals y=globals s) in G.
destruct(same_memory_chain s y _ _ _ Eq Ch) as (Cy & W).
assert(Keys:has_word y(strlit "sp")sp /\has_word y(strlit "ncap")(n2w n)) by(unfold has_word;rewrite Loc,!FLOOKUP_UPDATE;auto).
destruct(allocate_operand_growth y u ev rec tail sp (n2w n) fp top My Cy Place (proj1 Keys) (proj2 Keys)
ltac:(rewrite G;exact Hi) ltac:(rewrite G;exact Lo) O Below ltac:(rewrite Ncap;unfold n,increase_capacity;lia) ltac:(rewrite Ncap;apply N.le_min_l) Alloc)
as (Cu & Wu & New & Lu & Base).
lazymatch goal with |-grown_operand _ ?final _ _ _ _=>destruct(same_memory_chain u final _ _ _ eq_refl Cu) as (Cf & Wf) end.
split;[exact Cf|split;[lia|split;[exact New|split;[|exact Base]]]].
unfold leave_local;cbn [set_locals locals];rewrite Lu,Loc;apply restore_single.
Qed.
End Qz4bd.

Module Qz4be.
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
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz4ad Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Definition push_address:exp 64:=Op Add [gas_load(strlit "ev")8;Panop Mul [Var Local(strlit "sp");panLang.Const(n2w 32)]].
Import Qz4b9.
Theorem push_tail_updates_height {F} (s t:state 64 F) ev base sp cap ret:
mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 8=panSem.Word base ->gas_cell s ev 232=panSem.Word cap ->has_word s(strlit "sp")sp ->
w2n base+32*w2n cap<=w2n ev ->w2n sp<w2n cap ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(push_tail,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\gas_cell t ev 8=panSem.Word base /\gas_cell t ev 232=panSem.Word cap /\gas_cell t ev 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros M Frame Ev B C Sp Gap Space Width R.
assert(Valid:memaddrs s(ev+n2w 8)%w) by(apply(scalar_frame_access _ _ _ M Frame);vm_compute;congruence).
assert(D:=push_slot_address s base sp (frame_slot_read _ ev 8 base Ev Valid B) Sp).
pose proof(w2n_lt ev) as EV.
assert(Addr:w2n(base+n2w(32*w2n sp))%w=w2n base+32*w2n sp) by(apply frame_slot_offset;lia).
rewrite push_tail_shape in R;destruct(return_after_store _ _ _ _ _ _ R) as (u & Put & Rest).
destruct(bounded_store_effect push_address (Var Local(strlit "v")) s u None _ 32 D ltac:(lia) ltac:(intros v V;pose proof(Width v V);lia) Put) as [Gu Keep].
destruct(store_keeps_bindings _ _ _ _ Put) as [Lu _].
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev)) by(rewrite Gu;exact Ev).
assert(Su:has_word u(strlit "sp")sp) by(unfold has_word;rewrite Lu;exact Sp).
destruct(return_after_store _ _ _ _ _ _ Rest) as (z & Write & End).
assert(Plus:eval u(Op Add [Var Local(strlit "sp");panLang.Const(n2w 1)])=Some(ValWord(sp+n2w 1)%w)) by(apply increment_eval;exact Su).
destruct(stored_word u z _ _ _ _ (gas_address_eval u _ ev 16 Eu) Plus Write) as (_ & Cell & Other).
destruct(store_keeps_bindings _ _ _ _ Write) as (_ & Gz).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate End].
assert(Room:w2n ev+280<=dimword 64) by(destruct Frame as (_ & Hi & _);change(w2n ev+280<=2965299200) in Hi;change(dimword 64) with 18446744073709551616;lia).
split;[exact(eq_trans Gz Gu)|split;[|split;[|exact Cell]]].
all:unfold gas_cell;change(memory (empty_locals z)) with (memory z);rewrite Other;[rewrite Keep|];try assumption;
try solve[intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];
right;rewrite Addr;rewrite frame_slot_offset by lia;lia.
Qed.
End Qz4be.

Module Qz4bf.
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
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Import Qz4b9.
Import Qz156 Qz16a Qz86 Qz4b6 Qz1c Qz9d Qz50 Qz4ad.
Import Qz4ba Qz4e Qz40.
Import Qz4bb Qz4bc.
Import Qz4bd Qzf0.
Definition stack_growth_test:prog 64:=match function_body guestFn_stack_push with Dec _ _ _ (Dec _ _ _ (Seq test _))=>test|_=>panLang.Skip end.
Definition after_growth:prog 64:=match function_body guestFn_stack_push with Dec _ _ _ (Dec _ _ _ (Seq _ p))=>p|_=>panLang.Skip end.
Lemma growth_test_normal {F} (s t:state 64 F) sp cap r:
has_word s(strlit "sp")sp ->has_word s(strlit "cap")cap ->
w2n sp=w2n cap ->w2n cap<1024 ->evaluate(stack_growth_test,s)=(r,t) ->
evaluate(grow_body,s)=(r,t).
Proof.
intros S C At Small E;rewrite evaluate_eqn in E;cbn [stack_growth_test function_body guestFn_stack_push body evaluate_body eval] in E;rewrite S,C in E;cbn [ValWord word_cmp] in E;rewrite word_lo_w2n,At,N.ltb_irrefl in E;cbn [negb] in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
rewrite(evaluate_eqn(Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body eval] in E;rewrite C in E;cbn [ValWord word_cmp] in E;rewrite word_lo_w2n in E.
change(w2n(n2w 1024:word 64)) with 1024 in E;apply N.ltb_lt in Small;rewrite Small in E;cbn [negb] in E.
change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in E;cbn iota in E;rewrite(evaluate_eqn panLang.Skip) in E;exact E.
Qed.
Lemma below_limit_tail {F} (s t:state 64 F) sp r:
has_word s(strlit "sp")sp ->w2n sp<1024 ->evaluate(after_growth,s)=(r,t) ->evaluate(push_tail,s)=(r,t).
Proof.
intros S Small E;rewrite evaluate_eqn in E;cbn [after_growth function_body guestFn_stack_push body evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body eval] in E;rewrite S in E;cbn [ValWord word_cmp] in E.
destruct(bool_decide(sp=n2w 1024)) eqn:Eq in E.
{ apply bool_decide_spec in Eq;subst sp;change(1024<1024) in Small;lia. }
change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in E;cbn iota in E;rewrite(evaluate_eqn panLang.Skip) in E;exact E.
Qed.
Import Qz4be Qz2c0.
Theorem growing_stack_push_layout {F} (s t:state 64 F) ev rec tail sp cap fp top ret:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->
gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp=w2n cap ->0<w2n cap<1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail) /\
exists base,operand_region ev rec tail base (increase_capacity cap) /\w2n base+32*increase_capacity cap<=w2n ev /\child_arena t rec /\
gas_cell t ev 8=panSem.Word base /\gas_cell t ev 16=panSem.Word(sp+n2w 1)%w /\gas_cell t ev 232=panSem.Word(n2w(increase_capacity cap)).
Proof.
intros M Ch Place Sp Cap Hi Lo Ordered Below At Range Width E.
assert(D:forall i,List.In i [16;232] ->memaddrs s(ev+n2w i)%w) by(intros i In;apply(scalar_frame_access _ _ _ M (proj1 Place));destruct In as [<-|[<-|[]]];vm_compute;congruence).
destruct(scalar_decl_result _ _ _ s t sp _ (frame_slot_read s ev 16 sp (proj1 Ch) (D 16 ltac:(cbn;auto)) Sp) E) as (u & B & Last).
set(x:=set_var(strlit "sp")(ValWord sp)s) in B.
destruct(scalar_decl_result _ _ _ x u cap _ (frame_slot_read x ev 232 cap (proj1 Ch) (D 232 ltac:(cbn;auto)) Cap) B) as (v & Body & End).
set(y:=set_var(strlit "cap")(ValWord cap)x) in Body.
assert(K:has_word y(strlit "sp")sp /\has_word y(strlit "cap")cap) by(unfold y,x,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq stack_growth_test after_growth,y)=(Some(panSem.Return ret),v)) in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(stack_growth_test,y)) as [[out|] mid] eqn:Test.
{ injection Body as -> ->;pose proof(growth_test_normal y v sp cap _ (proj1 K) (proj2 K) At (proj2 Range) Test) as R.
exfalso;exact(falls_through_sound grow_body eq_refl y v _ R). }
rename Body into After.
destruct(same_memory_chain s y _ _ _ eq_refl Ch) as (Cy & W).
destruct(grow_body_result y mid ev rec tail sp cap fp top M Cy Place (proj1 K) (proj2 K) Hi Lo Ordered Below At Range (growth_test_normal y mid sp cap _ (proj1 K) (proj2 K) At (proj2 Range) Test)) as (Cm & WM & New & Loc & ns & Base & Bank & BelowRec & Arena).
assert(Sm:has_word mid(strlit "sp")sp) by(unfold has_word;rewrite Loc;apply K).
pose proof(below_limit_tail mid v sp _ Sm ltac:(lia) After) as Tail.
assert(Sz:w2n(n2w(increase_capacity cap):word 64)=increase_capacity cap).
{ rewrite w2n_n2w,N.mod_small;[reflexivity|unfold increase_capacity;change(dimword 64) with 18446744073709551616;lia]. }
assert(Wid:forall z,FLOOKUP(locals mid)(strlit "v")=Some z ->N.of_nat(List.length(flatten z))<=4).
{ intros z V;apply(Width z);rewrite Loc in V;unfold y,x in V;cbn [set_var set_locals locals] in V;rewrite !FLOOKUP_UPDATE in V;exact V. }
destruct(operand_push_tail mid v ev rec tail ns _ sp _ (mapped_preserved _ _ _ _ Test (M:mapped y)) Cm Place Bank Sm ltac:(rewrite Sz;unfold increase_capacity;lia) Base Wid Tail) as (Cv & Bound).
assert(Gap:w2n ns+32*w2n(n2w(increase_capacity cap):word 64)<=w2n ev) by(destruct Place as (_ & RR & _);lia).
destruct(push_tail_updates_height mid v ev ns sp (n2w(increase_capacity cap)) ret (mapped_preserved _ _ _ _ Test (M:mapped y))
(proj1 Place) (proj1 Cm) Base New Sm Gap ltac:(rewrite Sz;unfold increase_capacity;lia) Wid Tail) as (Gv & Bv & Capv & Height).
pose proof(eq_trans Last End) as Mt;injection Mt as Mem Gl.
destruct(same_memory_chain v t _ _ _ (eq_trans Last End) Cv) as (Ct & Eq);split;[exact Ct|split;[lia|]].
exists ns;rewrite Sz in Bank,Gap;split;[exact Bank|split;[exact Gap|split;[unfold child_arena in *;rewrite Gl,Gv;exact Arena|]]].
unfold gas_cell in *;rewrite Mem;auto.
Qed.
Theorem growing_stack_push {F} (s t:state 64 F) ev rec tail sp cap fp top ret:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->
gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp=w2n cap ->0<w2n cap<1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail).
Proof.
intros M Ch Place Sp Cap Hi Lo Ordered Below At Range Width E.
destruct(growing_stack_push_layout s t ev rec tail sp cap fp top ret M Ch Place Sp Cap Hi Lo Ordered Below At Range Width E) as (Ct & Bound & _);auto.
Qed.
End Qz4bf.

Module Qz4c0.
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
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz4ad Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Import Qz4b9.
Import Qz4bc.
Theorem full_stack_exit {F} (s t:state 64 F) ev sp capacity r:
mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word capacity ->
1024<=w2n capacity ->w2n capacity<=w2n sp ->evaluate(function_body guestFn_stack_push,s)=(r,t) ->
(r=Some(Exception(strlit "EvmErr")(ValWord(n2w 3))) \/r=Some Error) /\memory_globals t=memory_globals s.
Proof.
intros M Frame Ev Sp Cap Limit Full E.
assert(D:forall i,List.In i [16;232] ->memaddrs s(ev+n2w i)%w) by(intros i In;apply(scalar_frame_access _ _ _ M Frame);destruct In as [<-|[<-|[]]];vm_compute;congruence).
destruct(scalar_decl_result _ _ _ s t sp r (frame_slot_read s ev 16 sp Ev (D 16 ltac:(cbn;auto)) Sp) E) as (u & B & Last).
set(x:=set_var(strlit "sp")(ValWord sp)s) in B.
destruct(scalar_decl_result _ _ _ x u capacity r (frame_slot_read x ev 232 capacity Ev (D 232 ltac:(cbn;auto)) Cap) B) as (v & Body & End).
set(y:=set_var(strlit "cap")(ValWord capacity)x) in Body.
assert(S:has_word y(strlit "sp")sp /\has_word y(strlit "cap")capacity) by(unfold y,x,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct S as (S & C).
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Body;cbn [evaluate_body eval] in Body.
rewrite S,C in Body;cbn [ValWord word_cmp] in Body;rewrite word_lo_w2n in Body.
assert(L:(w2n sp<?w2n capacity)=false) by(apply N.ltb_ge;exact Full);rewrite L in Body;cbn [negb] in Body.
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in Body;cbn iota in Body.
rewrite(evaluate_eqn(Seq _ _)) in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Body;cbn [evaluate_body eval] in Body;rewrite C in Body;cbn [ValWord word_cmp] in Body;rewrite word_lo_w2n in Body.
change(w2n(n2w 1024:word 64)) with 1024 in Body.
assert(K:(w2n capacity<?1024)=false) by(apply N.ltb_ge;exact Limit);rewrite K in Body;cbn [negb] in Body.
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in Body;cbn iota in Body.
rewrite(evaluate_eqn(Raise _ _)) in Body;cbn [evaluate_body eval] in Body.
destruct(FLOOKUP _ _) in Body;[destruct(_ && _)%bool in Body|];injection Body as <- <-;split;[auto|exact(eq_trans Last End)|auto|exact(eq_trans Last End)|auto|exact(eq_trans Last End)].
Qed.
End Qz4c0.

Module Qz4c1.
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
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Import Qz4b9.
Import Qz156 Qz16a Qz86 Qz4b6 Qz1c Qz9d Qz50 Qz4ad.
Import Qz4ba Qz4e Qz40.
Import Qz4bb Qz4bc.
Import Qz4bd Qzf0.
Import Qz4bf Qz4c0.
Theorem returning_stack_push {F} (s t:state 64 F) ev rec tail base sp cap fp top ret:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->
operand_region ev rec tail base (w2n cap) ->
gas_cell s ev 8=panSem.Word base ->gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp<=w2n cap ->0<w2n cap<=1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail).
Proof.
intros M Ch Place Bank Base Sp Cap Hi Lo Ordered Below Height Range Width E.
destruct (N.lt_ge_cases (w2n sp) (w2n cap)) as [Room|Full].
- exact(stack_push_with_room s t ev rec tail base cap sp _ M Ch Place Bank Base Sp Cap Room (proj2 Range) Width E).
- destruct (N.lt_ge_cases (w2n cap) 1024) as [Grow|Limit].
+ exact(growing_stack_push s t ev rec tail sp cap fp top ret M Ch Place Sp Cap Hi Lo Ordered Below ltac:(lia) ltac:(lia) Width E).
+ destruct(full_stack_exit s t ev sp cap _ M (proj1 Place) (proj1 Ch) Sp Cap Limit Full E) as ([H|H] & _);discriminate H.
Qed.
End Qz4c1.

Module Qz4c2.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import Qz5 Qz3 Qz48d Qz49.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Section Avoid.
Variable tag:mlstring.
Variable calls:funname->bool.
Fixpoint avoids_exception (p:prog 64):bool:=
match p with
|Seq x y|If _ x y=>avoids_exception x && avoids_exception y
|Dec _ _ _ q=>avoids_exception q
|DecCall _ _ f _ q=>calls f && avoids_exception q
|Call (Some(None,None)) f _=>calls f
|Raise label _=>bool_decide(label<>tag)
|ShMemStore _ _ _|panLang.ExtCall _ _ _ _ _=>true
|_=>nonthrowing_loop_code p end.
Definition excludes_tag {F} p:=forall(s t:state 64 F) err,code s=guest_table ->
evaluate(p,s)<>(Some(Exception tag err),t).
Hypothesis contracts:forall {F} f (vs:list(panSem.v 64)) b ls rt,calls f=true ->
lookup_code guest_table f vs=Some(b,(ls,rt)) ->@excludes_tag F b.
Lemma avoids_exception_sound {F} p:avoids_exception p=true ->@excludes_tag F p.
Proof.
induction p;cbn [avoids_exception];intros Q st t err C E;
try solve[exact(nonthrowing_loop_sound (_,st) Q tag err t E)].
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e) as [v|];[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_)) as [r u] eqn:R;injection E as -> _;eapply (IHp Q);[|exact R];exact C.
- apply Bool.andb_true_iff in Q as [A B];destruct(evaluate(p1,st)) as [[res|] u] eqn:R.
+ injection E as -> <-;exact(IHp1 A _ _ _ C R).
+ exact(IHp2 B _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ R) C) E).
- apply Bool.andb_true_iff in Q as [A B];destruct(eval st e) as [[[w]| | ]|];try discriminate E;destruct(negb _);[exact(IHp1 A _ _ _ C E)|exact(IHp2 B _ _ _ C E)].
- destruct o as [[[[k name]|] [h|]]|];try discriminate Q.
destruct(extra.OPT_MMAP _ _) as [vs|];[|discriminate E];rewrite C in E;destruct(lookup_code _ _ _) as [[b [ls rt]]|] eqn:L;[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_)) as [[res|] u] eqn:R;[destruct res|];try discriminate E.
+ destruct(negb _);discriminate E.
+ injection E as -> -> <-;eapply (contracts _ _ _ _ _ Q L);[|exact R];exact C.
- apply Bool.andb_true_iff in Q as [A B];destruct(extra.OPT_MMAP _ _) as [vs|];[|discriminate E];rewrite C in E;destruct(lookup_code _ _ _) as [[b [ls rt]]|] eqn:L;[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_)) as [[res|] u] eqn:R;[destruct res|];try discriminate E.
+ destruct(_ && _)%bool;[|discriminate E];destruct(evaluate(p,_)) as [r z] eqn:T;injection E as -> _;eapply (IHp B);[|exact T];exact(eq_trans(evaluate_code_invariant _ _ _ _ R) C).
+ injection E as -> -> <-;eapply (contracts _ _ _ _ _ A L);[|exact R];exact C.
- case_evals E;repeat match type of E with context [match ?v with Some _ => _ | None => _ end]=>destruct v;try discriminate E end;destruct(ffi.call_FFI _ _ _ _);discriminate E.
- apply bool_decide_spec in Q;destruct(FLOOKUP _ _),(eval st e);try discriminate E;destruct(_ && _)%bool;[injection E as Eq _ _;contradiction|discriminate E].
- case_evals E;unfold sh_mem_store in E;repeat match type of E with context[if ?b then _ else _]=>destruct b;try discriminate E end;destruct(ffi.call_FFI _ _ _ _);discriminate E.
Qed.
End Avoid.
End Qz4c2.

Module Qz4c3.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import Qz5 Qz3 Qz48d Qz49.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz4c2 Qz4bd Qz4e.
Lemma trap_excludes_evm {F}:@excludes_tag (strlit "EvmErr") F (function_body guestFn_trap_with).
Proof.
apply(avoids_exception_sound _ (fun _=>false));[intros F0 f vs b ls rt H L;discriminate H|vm_compute;reflexivity].
Qed.
Lemma scratch_excludes_evm {F}:@excludes_tag (strlit "EvmErr") F (function_body guestFn_scratch_alloc).
Proof.
apply(avoids_exception_sound _ (fun f=>bool_decide(f=strlit "trap_with"))).
- intros F0 f vs b ls rt A L;apply bool_decide_spec in A;subst f;unfold lookup_code in L;rewrite trap_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;apply trap_excludes_evm|discriminate L].
- vm_compute;reflexivity.
Qed.
Theorem growth_excludes_evm {F}:@excludes_tag (strlit "EvmErr") F grow_body.
Proof.
apply(avoids_exception_sound _ (fun f=>(bool_decide(f=strlit "scratch_alloc") || bool_decide(f=strlit "memcpy"))%bool)).
- intros F0 f vs b ls rt A L;apply Bool.orb_true_iff in A as [A|A];apply bool_decide_spec in A;subst f;unfold lookup_code in L.
+ rewrite scratch_lookup_sized in L;destruct(_ && _)%bool in L;[injection L as <- _ _;apply scratch_excludes_evm|discriminate L].
+ rewrite(proj2 scan_code_lookup) in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];intros s t err _;exact(memcpy_never_throws s t _ err).
- vm_compute;reflexivity.
Qed.
End Qz4c3.

Module Qz4c4.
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
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Import Qz4b9.
Import Qz156 Qz16a Qz86 Qz4b6 Qz1c Qz9d Qz50 Qz4ad.
Import Qz4ba Qz4e Qz40.
Import Qz4bb Qz4bc.
Import Qz4bd Qzf0.
Import Qz4bf Qz4c3 Qz48d Qz4c0.
Lemma room_growth_skipped {F} (s:state 64 F) sp cap:
has_word s(strlit "sp")sp ->has_word s(strlit "cap")cap ->w2n sp<w2n cap ->
evaluate(stack_growth_test,s)=(None,s).
Proof.
intros S C Room;rewrite evaluate_eqn;cbn [stack_growth_test function_body guestFn_stack_push body evaluate_body eval];rewrite S,C;cbn [ValWord word_cmp];rewrite word_lo_w2n;apply N.ltb_lt in Room;rewrite Room;cbn [negb].
change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false;cbn iota;rewrite(evaluate_eqn panLang.Skip);reflexivity.
Qed.
Theorem caught_stack_push {F} (s t:state 64 F) ev sp cap err:
mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word cap ->
w2n sp<=w2n cap ->w2n cap<=1024 ->
evaluate(function_body guestFn_stack_push,s)=(Some(Exception(strlit "EvmErr")err),t) ->
w2n sp=1024 /\ err=ValWord(n2w 3) /\ memory_globals t=memory_globals s.
Proof.
intros M Frame Ev Sp Cap Height Limit E.
destruct(N.eq_dec(w2n sp)1024) as [Full|Below].
{ destruct(full_stack_exit s t ev sp cap _ M Frame Ev Sp Cap ltac:(lia) ltac:(lia) E) as ([H|H] & Mem);[injection H as ->;auto|discriminate H]. }
assert(D:forall i,List.In i [16;232] ->memaddrs s(ev+n2w i)%w) by(intros i In;apply(scalar_frame_access _ _ _ M Frame);destruct In as [<-|[<-|[]]];vm_compute;congruence).
destruct(scalar_decl_result _ _ _ s t sp _ (frame_slot_read s ev 16 sp Ev (D 16 ltac:(cbn;auto)) Sp) E) as (u & B & Last).
set(x:=set_var(strlit "sp")(ValWord sp)s) in B.
destruct(scalar_decl_result _ _ _ x u cap _ (frame_slot_read x ev 232 cap Ev (D 232 ltac:(cbn;auto)) Cap) B) as (v & Body & End).
set(y:=set_var(strlit "cap")(ValWord cap)x) in Body.
assert(K:has_word y(strlit "sp")sp /\has_word y(strlit "cap")cap) by(unfold y,x,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq stack_growth_test after_growth,y)=(Some(Exception(strlit "EvmErr")err),v)) in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(stack_growth_test,y)) as [[out|] mid] eqn:Test.
{ injection Body as -> ->;destruct(N.lt_ge_cases(w2n sp)(w2n cap)) as [Room|At].
- rewrite(room_growth_skipped y sp cap (proj1 K) (proj2 K) Room) in Test;discriminate Test.
- exfalso;exact(growth_excludes_evm y v err (proj1 M) (growth_test_normal y v sp cap _ (proj1 K) (proj2 K) ltac:(lia) ltac:(lia) Test)). }
assert(Sm:has_word mid(strlit "sp")sp).
{ unfold has_word;rewrite(framed_sound (strlit "sp") stack_growth_test eq_refl y mid None Test I);apply K. }
exfalso;exact(nonthrowing_loop_sound (push_tail,mid) eq_refl _ err v (below_limit_tail mid v sp _ Sm ltac:(lia) Body)).
Qed.
End Qz4c4.

Module Qz4c5.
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
Import Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz4ad Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qzed Qz149.
Import Qz4b8 Qz47a Qz55 Qz56 Qz2ec.
Lemma exceptional_binding {F} k sh f es q b ls rt (s t:state 64 F) vs tag err:
extra.OPT_MMAP(eval s)es=Some vs ->lookup_code(code s)f vs=Some(b,(ls,rt)) ->
evaluate(DecCall k sh f es q,s)=(Some(Exception tag err),t) ->
(exists u,evaluate(b,set_locals ls(dec_clock s))=(Some(Exception tag err),u) /\memory_globals t=memory_globals u) \/
(exists v u z,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\
evaluate(q,set_var k v(set_locals(locals s)u))=(Some(Exception tag err),z) /\memory_globals t=memory_globals z).
Proof.
intros A L E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,L in E;destruct(clock s=?0) in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as [[res|] u] eqn:Run;[destruct res|];try discriminate E.
- destruct(_ && _)%bool in E;[|discriminate E];destruct(evaluate(q,_)) as [r z] eqn:Body;injection E as -> <-.
right;exists v,u,z;auto.
- injection E as -> -> <-;left;exists u;auto.
Qed.
Lemma exceptional_literal_prefix {F} f w b ls rt q (s t:state 64 F) tag err:
lookup_code(code s)f [ValWord w]=Some(b,(ls,rt)) ->
evaluate(charge_first f w q,s)=(Some(Exception tag err),t) ->
(exists u,evaluate(b,set_locals ls(dec_clock s))=(Some(Exception tag err),u) /\memory_globals t=memory_globals u) \/
(exists v u,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\
evaluate(q,set_locals(locals s)u)=(Some(Exception tag err),t)).
Proof.
intros L E;rewrite evaluate_eqn in E;cbn [charge_first evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(Call _ _ _)) in E;cbn [evaluate_body extra.OPT_MMAP eval option.OPTION_BIND] in E.
rewrite L in E;destruct(clock s=?0) in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as [[res|] u] eqn:B;[destruct res|];try discriminate E.
- destruct(negb _) in E;[discriminate E|right;exists v,u;auto].
- injection E as -> -> <-;left;exists u;auto.
Qed.
End Qz4c5.

Module Qz4c6.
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
Import Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz4ad Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qzed Qz149.
Import Qz4b8 Qz47a Qz55 Qz56 Qz2ec.
Lemma pop_exception_memory {F} (s t:state 64 F) tag err:
code s=guest_table ->evaluate(function_body guestFn_stack_pop,s)=(Some(Exception tag err),t) ->memory_globals t=memory_globals s.
Proof.
intros C E;rewrite evaluate_eqn in E;cbn [function_body guestFn_stack_pop body evaluate_body] in E.
destruct(eval s _) as [v|] in E;[|discriminate E];destruct(bool_decide _) in E;[|discriminate E].
lazymatch type of E with context[evaluate(?p,?st)]=>set(entry:=st) in E;destruct(evaluate(p,entry)) as [o u] eqn:Run in E end;injection E as -> <-.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(?guard,entry)]=>destruct(evaluate(guard,entry)) as [[res|] v1] eqn:Guard in Run;
[injection Run as -> <-;exact(read_only_sound _ no_reads_sound guard eq_refl entry v1 _ C Guard)|] end.
exfalso;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _)) in Run.
cbn [evaluate_body] in Run;destruct(eval _ _) in Run;[|discriminate Run];destruct(is_valid_value _ _ _ _) in Run;[|discriminate Run].
rewrite(evaluate_eqn(Seq _ _)) in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(Store ?a ?e,?st)]=>destruct(evaluate(Store a e,st)) as [[res|] v2] eqn:Put in Run;
[injection Run as -> <-;exact(store_no_exception a e st _ _ _ Put)|] end.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval _ _) in Run;[destruct(_<=?_) in Run|];discriminate Run.
Qed.
Lemma pop_keeps_runnable {F} (s t:state 64 F) ev rec tail ret:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->
evaluate(function_body guestFn_stack_pop,s)=(Some(panSem.Return ret),t) ->runnable_bit t ev rec=runnable_bit s ev rec.
Proof.
intros M Ch Place Run;destruct(gas_cell s ev 16) as [sp] eqn:R.
assert(D:memaddrs s(ev+n2w 16)%w) by(apply(scalar_frame_access _ _ _ M (proj1 Place));vm_compute;congruence).
destruct(stack_pop_frame s t ev sp ret (proj1 Ch) (frame_slot_read _ ev 16 sp (proj1 Ch) D R) Run) as (_ & _ & Keep).
destruct(placed_basic _ _ _ Place) as (Room & Head & _).
unfold runnable_bit,cell_nat,gas_cell.
rewrite (Keep (rec+n2w 32)%w (separated_live_slot ev _ 16 (Head 32 ltac:(cbv [record_offsets List.In];tauto)) Room ltac:(lia))).
rewrite (Keep (ev+n2w 104)%w);[reflexivity|intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia].
Qed.
End Qz4c6.

Module Qz4c7.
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
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz4ad Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b8 Qz4c5 Qz4c6.
Definition failure_bound {F} (s t:state 64 F) ev rec tail:=
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)+runnable_bit s ev rec<=chain_weight s ((ev,rec)::tail)+runnable_bit t ev rec.
Lemma failure_same {F} (s t:state 64 F) ev rec tail:memory_globals t=memory_globals s ->current_chain s ev rec tail ->failure_bound s t ev rec tail.
Proof.
intros Eq Ch;destruct(same_memory_chain _ _ _ _ _ Eq Ch) as (Ct & W).
pose proof(f_equal fst Eq) as Mem;change(memory t=memory s) in Mem.
assert(Bit:runnable_bit t ev rec=runnable_bit s ev rec) by(unfold runnable_bit,cell_nat,gas_cell;rewrite Mem;reflexivity).
split;[exact Ct|lia].
Qed.
Lemma paid_throw_sound {F} p w:paid_body p=Some w ->0<w2n w ->forall(s t:state 64 F) ev rec tail tag err,
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->
evaluate(p,s)=(Some(Exception tag err),t) ->failure_bound s t ev rec tail.
Proof.
induction p;intros Q Pos start fin ev rec tail tag err M Ch Place Run;try discriminate Q.
- change(priced_suffix(Seq p1 p2)=Some w) in Q;unfold priced_suffix in Q.
destruct(first_debit(Seq p1 p2)) as [[[amount q] Shape]|] eqn:S in Q;[|discriminate Q].
destruct(cap_check pc_calls [] common_slots q) eqn:Check in Q;[injection Q as ->|discriminate Q].
rewrite Shape in Run;assert(L:=literal_charge_lookup w);rewrite <-(proj1 M) in L.
destruct(exceptional_literal_prefix _ _ _ _ _ _ start fin tag err L Run) as [(u & Failed & End)|(v & u & Pay & Rest)].
+ lazymatch type of Failed with evaluate(_,?st)=_=>pose proof(charge_exception_unchanged st u tag err (proj1 M) Failed) as Same end.
exact(failure_same start fin ev rec tail (eq_trans End Same) Ch).
+ lazymatch type of Pay with evaluate(_,?st)=_=>destruct(same_memory_chain start st _ _ _ eq_refl Ch) as (Cs & W);
destruct(charge_placed_chain st u ev rec tail w v M Cs Place eq_refl Pay) as (Cu & Debit) end.
set(cap:=chain_weight u ((ev,rec)::tail)).
lazymatch type of Rest with evaluate(_,?st)=_=>destruct(cap_check_sound ev rec tail cap pc_calls common_slots Place common_unmetered (pc_calls_sound _ _ _ _ Place) _ [] Check st fin _ (mapped_preserved _ _ _ _ Pay M)
(fun k In=>False_rect _ In) (cap_transport _ _ _ _ u st eq_refl (conj Cu (N.le_refl cap))) Rest) as (Cf & End) end.
unfold cap in End;assert(B:runnable_bit start ev rec<=1) by(unfold runnable_bit;destruct(_ && _)%bool;lia).
split;[exact Cf|lia].
- destruct l as [|arg args];[|discriminate Q];change((if bool_decide(m0=strlit "stack_pop") then paid_body p else None)=Some w) in Q.
destruct(bool_decide _) eqn:Name in Q;[apply bool_decide_spec in Name;subst|discriminate Q].
assert(L:lookup_code(code start)(strlit "stack_pop")(@nil(panSem.v 64))=Some(function_body guestFn_stack_pop,(FEMPTY,pop_decl))).
{ unfold lookup_code;rewrite(proj1 M),stack_lookup;match goal with |-context[bool_decide ?T]=>assert(B:bool_decide T=true) by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity. }
destruct(exceptional_binding _ _ _ [] _ _ _ _ start fin [] tag err eq_refl L Run) as [(u & Bad & End)|(v & u & z & Pop & Body & End)].
+ lazymatch type of Bad with evaluate(_,?st)=_=>pose proof(pop_exception_memory st u tag err (proj1 M) Bad) as Same end.
exact(failure_same start fin ev rec tail (eq_trans End Same) Ch).
+ lazymatch type of Pop with evaluate(_,?st)=_=>destruct(same_memory_chain start st _ _ _ eq_refl Ch) as (Cs & W);
destruct(returned_pop_chain st u ev rec tail v M Cs Place Pop) as (Cu & EqW);
pose proof(pop_keeps_runnable st u ev rec tail v M Cs Place Pop) as Bit;
change(runnable_bit st ev rec) with (runnable_bit start ev rec) in Bit end.
lazymatch type of Body with evaluate(_,?st)=_=>destruct(same_memory_chain u st _ _ _ eq_refl Cu) as (Ce & Enter);
destruct(IHp Q Pos st z ev rec tail tag err (mapped_preserved _ _ _ _ Pop M) Ce Place Body) as (Cz & Paid);
change(runnable_bit st ev rec) with (runnable_bit u ev rec) in Paid end.
destruct(failure_same z fin ev rec tail End Cz) as (Cf & Final).
split;[exact Cf|lia].
Qed.
End Qz4c7.

Module Qz4c8.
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
Section KeptOffset.
Variable i:N.
Definition release_slot (e a:word 64):= w2n e+280<=dimword 64 /\ i<280 /\ a=(e+n2w i)%w.
Lemma slot_above e a:release_slot e a ->w2n e<=w2n a.
Proof. intros (Room & Small & ->);rewrite frame_slot_offset by lia;lia. Qed.
Definition tail_keeps_marks {F} keys (p:prog 64):=forall (s t:state 64 F) fp e a ret,
mapped s ->scratch_below s fp e ->empty_word s ->has_word s (strlit "e") e ->
word_locals keys s ->release_slot e a ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Lemma mark_field_tail {F} keys off rhs p: (w2n off<280 /\w2n off<>i) ->scalar_field keys rhs ->@tail_keeps_marks F keys p ->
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
apply Other;destruct Sep as (Room & Small & ->);intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;subst off;destruct Off as [_ Diff];apply Diff;rewrite w2n_n2w;apply N.mod_small;lia.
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
Definition operand_offset:=i=8 \/ i=16 \/ i=232 \/ i=128.
Theorem frame_tail_keeps_operand {F}:operand_offset ->@tail_keeps_marks F [strlit "msg"] after_bitmap.
Proof.
unfold operand_offset;intro Protected.
apply(bind_mark_field_tail _ (strlit "logs") _ _ _ ltac:(discriminate) (@list_effect F)).
do 3 (apply mark_field_tail;[split;[vm_compute;reflexivity|destruct Protected as [->|[->|[->| ->]]];vm_compute;discriminate]|cbn;auto 10|]).
apply(bind_mark_field_tail _ (strlit "del") _ _ _ ltac:(discriminate) (@table_effect F)).
do 3 (apply mark_field_tail;[split;[vm_compute;reflexivity|destruct Protected as [->|[->|[->| ->]]];vm_compute;discriminate]|cbn;auto 10|]).
apply(bind_mark_field_tail _ (strlit "acc_n") _ _ _ ltac:(discriminate) (@count_effect F _)).
apply mark_field_tail;[split;[vm_compute;reflexivity|destruct Protected as [->|[->|[->| ->]]];vm_compute;discriminate]|cbn;auto|].
apply(assign_mark_field_tail _ (strlit "acc_n") _ _ _ ltac:(discriminate) (@count_effect F _)).
do 4 (apply mark_field_tail;[split;[vm_compute;reflexivity|destruct Protected as [->|[->|[->| ->]]];vm_compute;discriminate]|cbn;auto 10|]).
intros s t fp e a ret M Ar Empty Ptr K Sep Run;apply return_local_state in Run;subst;reflexivity.
Qed.
End KeptOffset.
End Qz4c8.

Module Qz4c9.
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
Import Qz3d4 Qz4c8.
Theorem header_operand_context {F} (s t:state 64 F) e msg sm fm ret:
code s=guest_table ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
has_word s(strlit "mem_mark")fm ->gas_cell s e 208=panSem.Word sm ->w2n e+280<=dimword 64 ->
evaluate(frame_memory_binding,s)=(Some(panSem.Return ret),t) ->
exists u last,gas_cell u e 208=panSem.Word sm /\gas_cell u e 224=panSem.Word fm /\
(forall i,operand_offset i ->gas_cell u e i=gas_cell s e i) /\(mapped s ->mapped u) /\has_word u(strlit "e") e /\has_word u(strlit "msg")msg /\header_arena_change s u /\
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
assert(K:forall j,j=208 \/j=224 \/operand_offset j ->memory u(e+n2w j)%w=memory y(e+n2w j)%w).
{ intros j J;unfold operand_offset in J;rewrite Mu;apply copies_keep_other;intros d i In.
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
- intros i In;unfold gas_cell;rewrite K by auto;unfold operand_offset in In;rewrite Oy,Ow,Ov by(apply DistinctSlots;lia);exact(f_equal(fun m=>m (e+n2w i)%w) M).
Qed.
End Qz4c9.

Module Qz4ca.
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
Import Qz2bf.
Definition retains_scratch_ceiling {F} p:=forall (s t:state 64 F) fp ceiling ret,
mapped s ->scratch_below s fp ceiling ->evaluate(p,s)=(Some(panSem.Return ret),t) ->scratch_below t fp ceiling.
Lemma store_scratch_tail {F} a v p:@retains_scratch_ceiling F p ->@retains_scratch_ceiling F (Seq(Store a v)p).
Proof.
intros Safe s t fp ceiling ret M A Run;destruct(return_after_store _ _ _ _ _ _ Run) as (u & Put & Tail).
destruct(store_keeps_bindings _ _ _ _ Put) as [_ G];apply(Safe u t fp ceiling ret (mapped_preserved _ _ _ _ Put M));[unfold scratch_below;rewrite G;exact A|exact Tail].
Qed.
Lemma bind_scratch_tail {F} key shape f args p:@child_callee_safe F f args ->@retains_scratch_ceiling F p ->
@retains_scratch_ceiling F (DecCall key shape f args p).
Proof.
intros Call Safe s t fp ceiling ret M A Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & v & u & last & V & L & B & Tail & ->).
destruct(Call s u vs pc ls sh fp ceiling ceiling v M A (N.le_refl _) V L B) as [Au _].
lazymatch type of Tail with evaluate(_,?st)=_=>exact(Safe st last fp ceiling ret (mapped_preserved _ _ _ _ B M) Au Tail) end.
Qed.
Lemma counted_scratch_tail {F} k args tail : @retains_scratch_ceiling F tail ->
@retains_scratch_ceiling F (Seq (Call (Some(Some(Local,k),None)) (strlit "htab_count") args) tail).
Proof.
intros Safe s t fp e ret M A Run.
set (p:=Call (Some(Some(Local,k),None)) (strlit "htab_count") args:prog 64) in *.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct (evaluate(p,s)) as [[ex|] u] eqn:Call.
{ injection Run as -> ->;exfalso;exact (frame_statement_exit p eq_refl _ _ _ Call). }
assert (Eq:memory_globals u=memory_globals s).
{ unfold p in Call;rewrite evaluate_eqn in Call;cbn [evaluate_body] in Call.
destruct (extra.OPT_MMAP _ _) as [vs|] in Call;try discriminate Call;destruct (lookup_code _ _ _) as [[b [ls sh]]|] eqn:L in Call;try discriminate Call.
destruct (clock s=?0) in Call;try discriminate Call;rewrite fix_clock_evaluate in Call.
destruct (evaluate(b,_)) as [[res|] z] eqn:Body in Call;[destruct res|];try discriminate Call.
destruct (negb _) in Call;try discriminate Call;destruct (is_valid_value _ _ _ _) in Call;try discriminate Call;injection Call as <-.
rewrite (proj1 M) in L;exact (read_grant_sound _ _ (@no_reads_sound F) _ count_checked _ _ _ _ L _ _ _ (proj1 M:code (set_locals ls (dec_clock s))=guest_table) Body). }
pose proof (f_equal snd Eq) as G;change (globals u=globals s) in G.
assert (Au:scratch_below u fp e) by (unfold scratch_below;rewrite G;exact A).
exact(Safe u t fp e ret (mapped_preserved _ _ _ _ Call M) Au Run).
Qed.
Theorem bitmap_tail_retains_ceiling {F}:@retains_scratch_ceiling F after_bitmap.
Proof.
apply(bind_scratch_tail _ _ _ _ _ (@child_list_safe F));do 3 apply store_scratch_tail.
apply(bind_scratch_tail _ _ _ _ _ (@child_table_safe F));do 3 apply store_scratch_tail.
apply(bind_scratch_tail _ _ _ _ _ (@count_call_safe F _));apply store_scratch_tail;apply counted_scratch_tail;do 4 apply store_scratch_tail.
intros s t fp ceiling ret M A R;apply return_local_state in R;subst;exact A.
Qed.
End Qz4ca.

Module Qz4cb.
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
Import Qz3 Qz5 Qz1 Qz18 Qz1a3 Qz1a4 Qz2b9 Qz2bb Qzf0 Qz2bc Qza1 Qz67 Qz4d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma scan_return_length {F}(s t:state 64 F) len pc r:mapped s ->has_word s(strlit "pc")pc ->has_word s(strlit "n")len ->
evaluate(jd_loop,s)=(r,t) ->(r=None \/ exists v,r=Some(panSem.Return v)) ->
r=None /\w2n len<=w2n pc+33*jd_rank s.
Proof.
remember(jd_rank s)as rank eqn:R;revert s pc R.
induction rank as[k IH]using(well_founded_induction N.lt_wf_0);intros s pc R M P N Run Flow.
change(evaluate(While jd_test jd_body,s)=(r,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s jd_test)as[[[flag]| | ]|]eqn:G;try solve[injection Run as <- <-;destruct Flow as[H|[v H]];discriminate H].
destruct(bool_decide(flag=n2w 0))eqn:Z;cbn[negb]in Run.
{ apply bool_decide_spec in Z;subst flag;injection Run as <- <-;split;[reflexivity|].
cbn[jd_test eval]in G;rewrite P,N in G;change(Some(ValWord(if word_lo pc len then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G.
rewrite word_lo_w2n in G;destruct(N.ltb_spec(w2n pc)(w2n len));[discriminate G|lia]. }
destruct(clock s=?0);[injection Run as <- <-;destruct Flow as[H|[v H]];discriminate H|].
destruct(evaluate(jd_body,dec_clock s))as[[exit|]u]eqn:E.
{ pose proof(falls_through_sound jd_body eq_refl _ _ _ E)as F0.
destruct exit;try contradiction;injection Run as <- <-;destruct Flow as[H|[returned H]];discriminate H. }
pose proof(jd_advance (dec_clock s) u M E)as Drop.
change(jd_rank u<jd_rank s)in Drop.
destruct(jd_pc_delta (dec_clock s) u pc P E)as(d & Width & Next).
pose proof(counter_effect_sound (strlit "n") jd_body 0 eq_refl (dec_clock s) len N)as Same;rewrite E,(proj1 WORD_ADD_0)in Same.
destruct(IH(jd_rank u) ltac:(lia) u (pc+d)%w eq_refl (mapped_preserved _ _ _ _ E M) Next Same Run Flow)as(Done & Bound).
split;[exact Done|];unfold word_add in Bound;rewrite w2n_n2w in Bound.
pose proof(N.mod_le (w2n pc+w2n d)(dimword 64) ltac:(discriminate));lia.
Qed.
Theorem returning_bitmap_length {F}(s t:state 64 F) len ret:mapped s ->has_word s(strlit "n")len ->
evaluate(function_body guestFn_compute_jumpdests,s)=(Some(panSem.Return ret),t) ->w2n len+63<dimword 64.
Proof.
intros M N Run;rewrite compute_jumpdests_shape in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & rv & u & last & _ & _ & Alloc & Body & ->).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Mu.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(Ne:has_word entry(strlit "n")len)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(call_then_return _ _ _ entry last _ Body)as(args & b & lc & rt & value & z & _ & _ & Clear & Scan).
pose proof(mapped_preserved _ _ _ _ Clear (Mu:mapped(set_locals lc(dec_clock entry))))as Mz.
destruct(returned_decl _ _ _ _ _ _ _ Scan)as(init & end_ & [= <-] & Loop & ->).
lazymatch type of Loop with evaluate(_,?st)=_=>set(start:=st)in Loop end.
assert(P:has_word start(strlit "pc")(n2w 0))by(unfold start,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Len:has_word start(strlit "n")len)by(unfold start,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ne).
change(evaluate(Seq jd_loop bitmap_finish,start)=(Some(panSem.Return ret),end_))in Loop.
rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite fix_clock_evaluate in Loop.
destruct(evaluate(jd_loop,start))as[r mid]eqn:E.
assert(Flow:r=None \/exists v,r=Some(panSem.Return v)).
{ destruct r;[injection Loop as -> _;right;eauto|auto]. }
destruct(scan_return_length start mid len (n2w 0) r Mz P Len E Flow)as(_ & Bound).
assert(K:jd_rank start<=heapEnd)by(unfold jd_rank;destruct(eval start jd_addr)as[[[w]| | ]|];lia).
change(w2n (n2w 0:word 64))with 0 in Bound;change heapEnd with 33806089704 in K;change(dimword 64)with 18446744073709551616;lia.
Qed.
Import Qzef Qz81.
Lemma bitmap_call_length {F}(s t:state 64 F) xs b ls sh v:mapped s ->
Qz81.entry_call s(strlit "compute_jumpdests")xs b ls sh ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
exists len,b=function_body guestFn_compute_jumpdests /\ has_word(set_locals ls(dec_clock s))(strlit "n")len /\ w2n len+63<dimword 64.
Proof.
intros M (vs & _ & Look & _) Run;unfold lookup_code in Look;rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP guest_table(strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(function_body guestFn_compute_jumpdests,One)))by(vm_compute;reflexivity).
rewrite Fn in Look;destruct(_ && _)%bool eqn:Ok;[|discriminate Look].
apply andb_true_iff in Ok as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|k a ks vs' A Tail];subst;inversion Tail as[|k' n ks' rest Sh End_];subst;inversion End_;subst.
destruct(shaped_one n (eq_sym Sh))as[len ->];injection Look as <- <- <-.
assert(N:has_word(set_locals (FUPDATE_LIST FEMPTY [(strlit "code",a);(strlit "n",ValWord len)]) (dec_clock s))(strlit "n")len)by reflexivity.
exists len;split;[reflexivity|split;[exact N|eapply returning_bitmap_length;[|exact N|exact Run];exact M]].
Qed.
End Qz4cb.

Module Qz4cc.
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
Import Qz4c8 Qz4ca.
Import Qz4cb.
Theorem returned_operand_fields_kept {F} (s t:state 64 F) e msg fp sp ret :
mapped s ->empty_word s ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n e ->w2n e+280<=dimword 64 ->
evaluate(after_header,s)=(Some(panSem.Return ret),t) ->
scratch_below t fp sp /\ forall i,operand_offset i ->gas_cell t e i=gas_cell s e i.
Proof.
intros Map Empty De Sr Fp Sp Order Below Room E;pose proof(proj1 Map) as C.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & last & Args & L & Call & Tail & ->).
change (extra.OPT_MMAP (eval s) [panLang.Load One (source_slot 112);panLang.Load One (source_slot 120)]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;destruct (eval s (panLang.Load One (source_slot 112))) as [codeval|] in Args;try discriminate Args.
cbn [eval] in Args;unfold source_slot in Args;rewrite (increment_eval s _ _ (n2w 120) Sr) in Args;cbn [ValWord mem_load mem_load_f is_wf_shape] in Args.
destruct (classical_dec _) as [Accessible|] in Args;try discriminate Args;destruct(memory s (msg+n2w 120)%w)as[len]in Args;injection Args as <-.
assert (Fn:FLOOKUP guest_table (strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(function_body guestFn_compute_jumpdests,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set (entry:=st) in Call end.
pose proof(returning_bitmap_length entry z len rv Map eq_refl Call)as Fit.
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
split.
{ assert(Ceiling:scratch_below u fp sp).
{ exists bm;rewrite Gu;change(globals next) with (globals z);rewrite Gl,!FLOOKUP_UPDATE;repeat split;assumption || reflexivity || lia. }
exact(bitmap_tail_retains_ceiling u last fp sp ret MapU Ceiling End). }
intros i I;assert(Small:i<280 /\ i<>80) by(unfold operand_offset in I;lia).
assert(Slot:Qz4c8.release_slot i e (e+n2w i)%w) by(repeat split;try lia).
unfold gas_cell;change(memory last (e+n2w i)%w=memory s(e+n2w i)%w).
rewrite(frame_tail_keeps_operand i I u last fp e _ ret MapU Ar Em Eu K Slot End),Other.
- change(memory z(e+n2w i)%w=memory s(e+n2w i)%w);apply Mem;right;rewrite frame_slot_offset by lia;lia.
- intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
End Qz4cc.

Module Qz4cd.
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
Import Qz1c1 Qz1c0 Qz4c9 Qz4cc Qz4c8.
Lemma fresh_frame_zero_words {F} (s z:state 64 F) base pc ls sh value:
code s=guest_table ->lookup_code(code s)(strlit "memzero")[ValWord base;ValWord(n2w 280)]=Some(pc,(ls,sh)) ->
aligned 3 base ->w2n base+280<=dimword 64 ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->zero_words_before z base 35.
Proof.
intros C L A Room E;unfold lookup_code in L;rewrite C,memzero_lookup_region in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
refine(zeroed_word_range 280 _ z base value ltac:(vm_compute;reflexivity) eq_refl _ _ A Room E).
all:unfold has_word;change(locals(set_locals _ _)) with (FEMPTY |+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w 280)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem initialized_operand_stack {F} (s t:state 64 F) e msg sm fm ret:
mapped s ->empty_word s ->child_arena s e ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
has_word s(strlit "stack_mark")sm ->has_word s(strlit "mem_mark")fm ->
aligned 3 e ->w2n e+280<=dimword 64 ->
evaluate(frame_constructor_tail,s)=(Some(panSem.Return ret),t) ->
exists base,w2n base+1024<=w2n e /\child_arena t base /\gas_cell t e 8=panSem.Word base /\gas_cell t e 16=panSem.Word(n2w 0) /\gas_cell t e 232=panSem.Word(n2w 32) /\gas_cell t e 128=panSem.Word(n2w 0).
Proof.
intros Map Empty Arena De Sr Sm Fm Align Bounds E;pose proof(proj1 Map) as C.
destruct (call_then_return _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & A & L & Clear & Body).
cbn [extra.OPT_MMAP eval] in A;rewrite De in A;injection A as <-.
pose proof(fresh_frame_zero_words _ _ _ _ _ _ _ C L Align Bounds Clear)as Cleared.
pose proof(Cleared 2 ltac:(lia))as Fresh;pose proof(Cleared 16 ltac:(lia))as FreshOutput.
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
destruct(return_after_store _ _ _ _ _ _ T1) as (y & Put8 & T2).
destruct(store_keeps_bindings _ _ _ _ Put8) as (Ly & Gy).
destruct(stored_word x y _ (local_arg "stk") _ stack (increment_eval _ _ _ (n2w 8) Ex) Sx Put8) as (_ & W8 & Oy).
assert (Ey:has_word y (strlit "e") e) by (unfold has_word;rewrite Ly;exact Ex).
destruct(return_after_store _ _ _ _ _ _ T2) as (w & Put232 & Tail).
destruct(store_keeps_bindings _ _ _ _ Put232) as (Lw & Gw).
destruct(stored_word y w _ (panLang.Const(n2w 32)) _ (n2w 32) (increment_eval _ _ _ (n2w 232) Ey) eq_refl Put232) as (_ & W232 & Ow).
assert (Keys:has_word w (strlit "e") e /\ has_word w (strlit "msg") msg /\ has_word w (strlit "mem_mark") fm)
by (unfold has_word;rewrite Lw,Ly,Lx;auto).
destruct Keys as (Ew & Sw & Fw).
assert(Cell:gas_cell w e 208=panSem.Word sm).
{ unfold gas_cell;rewrite Ow,Oy;[exact W208|..];intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
assert (Cw:code w=guest_table).
{ pose proof (evaluate_code_invariant _ _ _ _ Tail) as Last.
pose proof (evaluate_code_invariant _ _ _ _ Stores) as Earlier.
rewrite Last in Earlier;exact (eq_trans Earlier (eq_trans Cv (eq_trans Cz C))). }
assert(Mw:mapped w) by(exact(mapped_backward _ _ _ _ Tail (mapped_preserved _ _ _ _ E Map))).
destruct(header_operand_context _ _ _ _ _ _ _ Cw Ew Sw Fw Cell Bounds Tail)
as (u & last & R208 & R224 & Keep & MapU & Eu & Mu & (q & sp & Gu & Spw & Order) & Out & -> & End).
assert(Size:w2n stack+1024<=w2n e).
{ destruct Arena as (f & p & Fp & Sp & Ord & Bnd);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord hi)) in Hi;change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord low)) in Low;rewrite Gz,Sp in Hi;rewrite Gz,Fp in Low;injection Hi as <-;injection Low as <-;specialize(Cap Ord);change(w2n stack+1024<=w2n p) in Cap;lia. }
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
destruct Au as (lowF & hiF & Fptr & Sptr & Ord & Bound).
assert(W16:gas_cell w e 16=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite Ow,Oy,Ox;[change(memory v (e+n2w 16)%w=panSem.Word(n2w 0));rewrite Mem;exact Fresh|..];
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq. }
assert(W128:gas_cell w e 128=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite Ow,Oy,Ox;[change(memory v (e+n2w 128)%w=panSem.Word(n2w 0));rewrite Mem;exact FreshOutput|..];
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq. }
pose proof(returned_operand_fields_kept _ _ _ _ _ _ _ (MapU Mw) EmptyU Eu Mu Fptr Sptr Ord Bound Bounds End) as [FinalArena K].
assert(SpStack:FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord stack)).
{ rewrite Gu,FLOOKUP_UPDATE,Gw,Gy,Gx;change(globals entry) with (globals v);rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
rewrite Sptr in SpStack;injection SpStack as ->.
exists stack;split;[exact Size|];split;[exists lowF;exact FinalArena|].
change(gas_cell last e 8=panSem.Word stack /\gas_cell last e 16=panSem.Word(n2w 0) /\gas_cell last e 232=panSem.Word(n2w 32) /\gas_cell last e 128=panSem.Word(n2w 0)).
rewrite !K,!Keep by(unfold operand_offset;auto).
repeat split;[unfold gas_cell;rewrite Ow;[exact W8|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq]|exact W16|exact W232|exact W128].
Qed.
End Qz4cd.

Module Qz4ce.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qzfe Qzff Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz115 Qz109 Qzd6 Qzdb Qzda.
Import Qz116 Qz5 Qz3 Qzdd Qz48 Qz101.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qz112 Qzd9.
Import Qz128 Qz113 Qz10f Qz116 Qz127 Qz119.
Lemma product_window a b ds last :
List.length a=8%nat -> List.length b=8%nat -> digit_sum a*digit_sum b<montgomery_radix*bn_prime ->
computed_outputs a b=(ds,last) -> List.length ds=7%nat /\ last<base32 /\ digit_sum ds+base32^7*last<2*bn_prime /\
equivalent (montgomery_radix*canonical_reduce(digit_sum ds+base32^7*last)) (digit_sum a*digit_sum b).
Proof.
intros A B Product;unfold computed_outputs;destruct (lower_columns a b 0 8 [] 0) as [m c] eqn:L;intro U.
destruct (lower_trace a b 8 0 [] 0 m c eq_refl ltac:(lia) L) as (ms & -> & Len & Small & T).
destruct (upper_trace a b ms 7 8 c ds last ltac:(lia) U) as [Out High].
assert (Eq:digit_sum a*digit_sum b+digit_sum ms*bn_prime=montgomery_radix*(digit_sum ds+base32^7*last)).
{ apply full_montgomery_balance;try assumption.
change (List.seq 0 15) with (List.seq 0 8++List.seq 8 7);rewrite List.map_app;eapply trace_append;[exact T|exact High]. }
pose proof(digits_below_radix _ Small) as M;rewrite Len in M;change (digit_sum ms<montgomery_radix) in M.
assert (P:2*bn_prime<montgomery_radix) by (vm_compute;reflexivity).
assert (Ubound:digit_sum ds+base32^7*last<2*bn_prime).
{ assert (digit_sum ms*bn_prime<montgomery_radix*bn_prime) by (apply N.mul_lt_mono_pos_r;[vm_compute;reflexivity|exact M]).
nia. }
split;[exact Out|split;[|split;[exact Ubound|]]].
-
change montgomery_radix with (base32^7*base32) in P;assert (0<base32^7) by (vm_compute;reflexivity);nia.
- pose proof(f_equal (fun n=>n mod bn_prime) Eq) as Cong;cbn beta in Cong;rewrite N.Div0.mod_add in Cong.
set(raw:=digit_sum ds+base32^7*last) in *;unfold equivalent,canonical_reduce;destruct(N.ltb_spec raw bn_prime);[symmetry;exact Cong|].
replace(montgomery_radix*raw) with (montgomery_radix*(raw-bn_prime)+montgomery_radix*bn_prime) in Cong by nia;rewrite N.Div0.mod_add in Cong;symmetry;exact Cong.
Qed.
Theorem accumulator_window {F} (s t:state 64 F) a b v :
code s=guest_table -> entry_registers s a b 0 -> List.length a=8%nat -> List.length b=8%nat ->
digit_sum a*digit_sum b<montgomery_radix*bn_prime ->
evaluate(accumulator,s)=(Some(panSem.Return v),t) -> number v (montgomery_product a b).
Proof.
intros C Entry A B Product E;pose proof(lower_execution 8 s 0 a b [] 0 ltac:(lia) eq_refl Entry ltac:(intros i I;lia)) as Low.
unfold montgomery_product;destruct (lower_columns a b 0 8 [] 0) as [m c] eqn:L;destruct Low as (u & Eu & Fu & Rl).
pose proof(upper_execution 7 u 8 a b m [] c ltac:(lia) eq_refl Eu Fu ltac:(intros i I;lia)) as High.
destruct (upper_columns a b m 8 7 c) as [ds last] eqn:U;destruct High as (z & (_ & _ & _ & Carry & _) & Out & Rh).
assert (Code:code z=guest_table) by (rewrite (run_preserves_code _ u z Rh),(run_preserves_code _ s u Rl);exact C).
assert (Calc:computed_outputs a b=(ds,last)) by (unfold computed_outputs;rewrite L;exact U).
destruct (product_window a b ds last A B Product Calc) as (Len & Small & _).
destruct (packed_outputs z ds last Len Small Out Carry) as (raw & V & Num).
rewrite guest_montgomery_columns in E;change (List.seq 0 15) with (List.seq 0 8++List.seq 8 7) in E.
rewrite List.flat_map_app,List.fold_right_app,Rl,Rh in E.
exact (output_reduction_value z t raw _ v Code V Num E).
Qed.
Theorem fq_mul_window {F} (s t:state 64 F) a b c d e f g h v :
let xs:=[a;b;c;d] in let ys:=[e;f;g;h] in code s=guest_table ->
holds_limbs s (strlit "a") xs -> holds_limbs s (strlit "b") ys ->
limbs_value xs*limbs_value ys<montgomery_radix*bn_prime ->
evaluate(function_body guestFn_fq_mul,s)=(Some(panSem.Return v),t) ->
number v (bn_mul (limbs_value xs) (limbs_value ys)).
Proof.
intros xs ys Code A B Product E;rewrite checked_setup_program in E.
set (st:=setup_state xs ys setup_steps s).
assert (Hx:split_digits 8 (limbs_value xs)=limb_parts xs).
{ rewrite <-limb_parts_value;exact (split_digits_unique _ (limb_parts_small xs)). }
assert (Hy:split_digits 8 (limbs_value ys)=limb_parts ys).
{ rewrite <-limb_parts_value;exact (split_digits_unique _ (limb_parts_small ys)). }
unfold bn_mul;rewrite Hx,Hy.
refine (setup_run setup_steps accumulator s a b c d e f g h
(fun ret=>number ret (montgomery_product (limb_parts xs) (limb_parts ys))) checked_setup A B _ _ _ E).
intros r u Run;destruct r as [res|];[destruct res;try exact Logic.I|exact Logic.I].
eapply (accumulator_window st u (limb_parts xs) (limb_parts ys));[unfold st;rewrite setup_code;exact Code|apply setup_entry|reflexivity|reflexivity|rewrite !limb_parts_value;exact Product|exact Run].
Qed.

Lemma column_product_value a b ds last:computed_outputs a b=(ds,last) ->montgomery_product a b=canonical_reduce(digit_sum ds+base32^7*last).
Proof.
unfold computed_outputs,montgomery_product;destruct(lower_columns a b 0 8 [] 0) as [m c];destruct(upper_columns a b m 8 7 c);intros [= <- <-];reflexivity.
Qed.
Local Opaque computed_outputs montgomery_product.
Lemma digit_product_window a b:List.length a=8%nat ->List.length b=8%nat ->digit_sum a*digit_sum b<montgomery_radix*bn_prime ->
montgomery_product a b<bn_prime /\equivalent (montgomery_radix*montgomery_product a b)(digit_sum a*digit_sum b).
Proof.
intros A B Product;destruct(computed_outputs a b) as [ds last] eqn:E.
destruct(product_window _ _ _ _ A B Product E) as (_ & _ & Bound & Cong).
rewrite(column_product_value _ _ _ _ E);split;[|exact Cong].
set(raw:=digit_sum ds+base32^7*last) in *;unfold canonical_reduce;destruct(N.ltb_spec raw bn_prime);lia.
Qed.
Theorem bn_mul_window a b:a<montgomery_radix ->b<montgomery_radix ->a*b<montgomery_radix*bn_prime ->
bn_mul a b<bn_prime /\equivalent (montgomery_radix*bn_mul a b)(a*b).
Proof.
intros A B Product;unfold bn_mul;pose proof(digit_product_window _ _ (split_count 8 a)(split_count 8 b)) as W.
rewrite(split_value 8 a A),(split_value 8 b B) in W;exact(W Product).
Qed.
Lemma mixed_product_size a b:a<montgomery_radix ->b<montgomery_radix ->(a<bn_prime \/ b<bn_prime) ->
a*b<montgomery_radix*bn_prime.
Proof. intros A B [R|R];[rewrite N.mul_comm|];apply N.mul_lt_mono;assumption. Qed.
Local Opaque bn_mul.
Theorem bn_mul_mixed a b:a<montgomery_radix ->b<montgomery_radix ->(a<bn_prime \/b<bn_prime) ->
bn_mul a b<bn_prime /\equivalent (bn_mul a b)(a*b*inverse_radix).
Proof.
intros A B One;destruct(bn_mul_window a b A B (mixed_product_size a b A B One)) as (Bound & H).
split;[exact Bound|];pose proof(equivalent_times _ _ inverse_radix H) as Scaled.
rewrite <-N.mul_assoc,(N.mul_comm (bn_mul a b) inverse_radix),N.mul_assoc in Scaled.
unfold equivalent in *;rewrite <-Scaled,N.Div0.mul_mod.
change((montgomery_radix*inverse_radix) mod bn_prime) with 1;rewrite N.mul_1_l,N.Div0.mod_mod;reflexivity.
Qed.
End Qz4ce.

Module Qz4cf.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qzfe Qzff Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz115 Qz109 Qzd6 Qzdb Qzda.
Import Qz116 Qz5 Qz3 Qzdd Qz48 Qz101.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qz112 Qzd9.
Import Qz128 Qz113 Qz10f Qz116 Qz127 Qz119.
Import Qz4ce Qz11b Qz129 Qz121.
Local Opaque bn_mul.
Theorem full_leading_product top lead inv :
top<montgomery_radix -> lead<montgomery_radix -> inv<bn_prime -> equivalent (inv*lead) 1 ->
bn_mul (bn_mul top (bn_mul inv inverse_scale)) lead=top mod bn_prime.
Proof.
intros T L I Unit.
assert (S:inverse_scale<bn_prime) by (vm_compute;reflexivity).
pose proof (proj1 (bn_mul_spec _ _ I S)) as IS.
assert(P:bn_prime<montgomery_radix) by(vm_compute;reflexivity).
destruct(bn_mul_mixed top (bn_mul inv inverse_scale) T ltac:(lia) (or_intror IS)) as (QS & Inner).
destruct(bn_mul_mixed _ _ ltac:(exact(N.lt_trans _ _ _ QS P)) L (or_introl QS)) as (Reduced & Outer).
assert (Eq:equivalent (bn_mul (bn_mul top (bn_mul inv inverse_scale)) lead) top).
{ eapply eq_trans;[exact Outer|].
pose proof (equivalent_times _ _ (lead*inverse_radix) Inner) as Q.
replace (bn_mul top (bn_mul inv inverse_scale)*lead*inverse_radix) with (bn_mul top (bn_mul inv inverse_scale)*(lead*inverse_radix)) by ring.
eapply eq_trans;[exact Q|].
pose proof (equivalent_times _ _ (top*inverse_radix*lead*inverse_radix) (bn_mul_reduced _ _ I S)) as C.
replace (top*bn_mul inv inverse_scale*inverse_radix*(lead*inverse_radix)) with
(bn_mul inv inverse_scale*(top*inverse_radix*lead*inverse_radix)) by ring.
eapply eq_trans;[exact C|].
replace (inv*inverse_scale*inverse_radix*(top*inverse_radix*lead*inverse_radix)) with
((inv*lead)*(inverse_scale*inverse_radix^3*top)) by (change (inverse_radix^3) with (inverse_radix*inverse_radix*inverse_radix);ring).
eapply eq_trans;[exact (equivalent_times _ _ _ Unit)|];rewrite N.mul_1_l.
pose proof(equivalent_times (inverse_scale*inverse_radix^3) 1 top ltac:(vm_compute;reflexivity)) as Last.
rewrite N.mul_1_l in Last;exact Last. }
unfold equivalent in Eq;rewrite N.mod_small in Eq at 1 by exact Reduced;exact Eq.
Qed.

Definition leading_remainder top:=top-top mod bn_prime.
Lemma leading_remainder_multiple top:leading_remainder top=(top/bn_prime)*bn_prime.
Proof.
unfold leading_remainder;pose proof(N.div_mod top bn_prime ltac:(vm_compute;discriminate));nia.
Qed.
Lemma leading_remainder_fixed top:leading_remainder(leading_remainder top)=leading_remainder top.
Proof.
unfold leading_remainder at 1;rewrite leading_remainder_multiple,N.Div0.mod_mul,N.sub_0_r;reflexivity.
Qed.
Lemma stalled_multiplier top inverse:top<montgomery_radix ->inverse<bn_prime ->top mod bn_prime=0 ->
bn_mul top inverse=0.
Proof.
intros T I Z;assert(P:bn_prime<montgomery_radix) by(vm_compute;reflexivity).
destruct(bn_mul_mixed top inverse T ltac:(lia) (or_intror I)) as (B & E).
unfold equivalent in E;rewrite N.mod_small in E at 1 by exact B.
rewrite N.Div0.mul_mod in E;rewrite (N.Div0.mul_mod top inverse bn_prime),Z in E;exact E.
Qed.
End Qz4cf.

Module Qz4d0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qzfe Qzff Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz115 Qz109 Qzd6 Qzdb Qzda.
Import Qz116 Qz5 Qz3 Qzdd Qz48 Qz101.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qz112 Qzd9.
Import Qz128 Qz113 Qz10f Qz116 Qz127 Qz119.
Import Qz4ce Qz11b Qz129 Qz121.
Local Opaque bn_mul.
Import Qz4cf Qz12a Qzd7.
Lemma number_radix v n:number v n ->n<montgomery_radix.
Proof. intros(a & b & c & d & _ & <-);exact(limbs_below_modulus [a;b;c;d]). Qed.
Lemma mixed_lookup:FLOOKUP guest_table(strlit "fq_mul")=Some([(strlit "a",quad_shape);(strlit "b",quad_shape)],(function_body guestFn_fq_mul,quad_shape)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table function_body guestFn_fq_mul.
Lemma multiply_mixed_arguments {F} (s t:state 64 F) q b pc ls sh v av bv:
number av q ->number bv b ->(q<bn_prime \/b<bn_prime) ->code s=guest_table ->
lookup_code(code s)(strlit "fq_mul")[av;bv]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) -> number v(bn_mul q b).
Proof.
intros A B One C L Run;pose proof(mixed_product_size _ _ (number_radix _ _ A)(number_radix _ _ B) One) as Product.
destruct A as (a1 & a2 & a3 & a4 & -> & <-);destruct B as (b1 & b2 & b3 & b4 & -> & <-).
unfold lookup_code in L;rewrite C,mixed_lookup in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
eapply(fq_mul_window entry t a1 a2 a3 a4 b1 b2 b3 b4 v C);[reflexivity|reflexivity|exact Product|exact Run].
Qed.
Theorem inverse_leading_residue lead top inverse:fq_inv_result lead inverse ->top<montgomery_radix ->lead<montgomery_radix ->
exists k,number inverse k /\k<bn_prime /\bn_mul(bn_mul top k)lead=top mod bn_prime /\
bn_mul (leading_remainder top) k=0.
Proof.
intros(x & (X & Inv) & Value) T L;exists(bn_mul x inverse_scale);split;[exact Value|].
assert(K:bn_mul x inverse_scale<bn_prime) by(exact(proj1(bn_mul_spec x inverse_scale X ltac:(vm_compute;reflexivity)))).
split;[exact K|split;[apply full_leading_product;try assumption;rewrite N.mul_comm;exact Inv|]].
apply stalled_multiplier;[unfold leading_remainder;lia|exact K|rewrite leading_remainder_multiple;apply N.Div0.mod_mul].
Qed.
End Qz4d0.

Module Qz4d1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qzfe Qzff Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz115 Qz109 Qzd6 Qzdb Qzda.
Import Qz116 Qz5 Qz3 Qzdd Qz48 Qz101.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qzdb Qzdc Qz102 Qz10b Qz100 Qzd9.
Import Qz117 Qz109.
Import Qz118 Qz11b Qz10a Qz11c.
Import Qz11a Qz11d Qz108.
Import Qz11e Qzea Qz119.
Import Qzd0 Qz11f Qz120 Qze8 Qze9.
Import Qz1c Qz121 Qz122 Qz82 Qz55 Qz40 Qz124 Qz41 Qz56.
Import Qz68 Qz133 Qz125 Qz12a Qz12d Qz12b Qz12c.
Import Qz134 Qz4d0 Qz4cf Qz4ce.
Lemma mixed_field_sub {F} (s t:state 64 F) x y v:
code s=guest_table -> local_number s (strlit "a") x -> local_number s (strlit "b") y ->
y<bn_prime -> evaluate(function_body guestFn_fq_sub,s)=(Some(panSem.Return v),t) ->
number v (sub_coefficient x y bn_prime).
Proof.
intros C X Y B Run;destruct(N.ltb_spec x y) as [Less|Ge].
- apply(fq_sub_value s t x y v C X Y ltac:(lia) B Run).
- unfold sub_coefficient;
replace (x <? y) with false by (symmetry;apply N.ltb_ge;exact Ge).
exact(field_sub_ordered s t x y v C X Y Ge Run).
Qed.
Theorem mixed_submul_store {F} (s t:state 64 F) x y base shift i :
code s=guest_table -> local_number s (strlit "ai") x -> local_number s (strlit "p") y -> y<bn_prime ->
has_word s (strlit "a") base -> has_word s (strlit "s") (n2w shift) -> has_word s (strlit "i") (n2w i) ->
shift+i<13 -> evaluate(submul_write,s)=(None,t) ->
slot_number t base (shift+i) (sub_coefficient x y bn_prime).
Proof.
intros C (av & A & An) (pv & P & Pn) Yb Base Sh Id Bound E.
destruct (seq_done _ _ _ _ E) as (mid & Sub & Rest).
destruct (seq_done _ _ _ _ Rest) as (z & Store & Inc).
destruct (updated_local _ _ _ _ _ Sub) as (args & p & ls & shape & ret & done_ & Args & Look & R & Loc).
cbn [extra.OPT_MMAP eval] in Args;rewrite A,P in Args;injection Args as <-.
assert (D:FLOOKUP guest_table (strlit "fq_sub")=Some([(strlit "a",quad_shape);(strlit "b",quad_shape)],(function_body guestFn_fq_sub,quad_shape))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct (_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
lazymatch type of R with evaluate(_,?entry)=_=>assert (Z:number ret (sub_coefficient x y bn_prime)) by
(apply (mixed_field_sub entry done_ x y ret C);[exists av;split;[reflexivity|exact An]|exists pv;split;[reflexivity|exact Pn]|exact Yb|exact R]) end.
assert (V:eval mid (Var Local(strlit "ai"))=Some ret) by (cbn [eval];rewrite Loc,FLOOKUP_UPDATE;reflexivity).
assert (At:eval mid submul_address=Some(ValWord(base+n2w(32*(shift+i)))%w)).
{ apply shifted_slot_addr;unfold has_word;rewrite Loc,FLOOKUP_UPDATE;assumption. }
pose proof (@read_only_sound F _ no_reads_sound submul_increment eq_refl z t _ (eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Sub) C)) Inc) as End.
apply (slot_memory z t);[exact (f_equal fst End)|exact (stored_slot_number mid z submul_address (Var Local(strlit "ai")) base (shift+i) _ ret Bound At V Z Store)].
Qed.
Theorem mixed_submul_iteration {F} (s t:state 64 F) dst src shift i quotient lead top :
code s=guest_table -> has_word s (strlit "a") dst -> has_word s (strlit "b") src ->
has_word s (strlit "s") (n2w shift) -> has_word s (strlit "i") (n2w i) ->
local_number s (strlit "q") quotient -> slot_number s src i lead -> slot_number s dst (shift+i) top ->
quotient<bn_prime -> shift+i<13 ->
evaluate(snd submul_loop,s)=(None,t) ->
slot_number t dst (shift+i) (sub_coefficient top (bn_mul quotient lead) bn_prime).
Proof.
intros C A B Sh I (q & Q & Qn) Lead Top Qb Bound Run.
destruct (normal_decl _ _ _ _ _ _ Run) as (bi & u & Read & Bind & ->).
set (sb:=set_var (strlit "bi") bi s) in *.
assert (Bi:number bi lead).
{ eapply (loaded_slot s coeff_addr src i lead bi);[|exact Lead|exact Read].
unfold coeff_addr;rewrite (indexed_eval _ _ _ _ _ 32 B I);unfold indexed_word;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
destruct (normal_bind _ _ _ _ _ _ _ Bind) as (vs & p & ls & sh & prod & z & last & Vs & Look & Mul & Decl & ->).
cbn [extra.OPT_MMAP eval sb locals set_var set_locals] in Vs;rewrite !FLOOKUP_UPDATE in Vs;rewrite Q in Vs;injection Vs as <-.
pose proof (multiply_mixed_arguments sb z quotient lead p ls sh prod q bi Qn Bi (or_introl Qb) C Look Mul) as Pr.
assert (Memory:memory z=memory s).
{ assert (Cs:code sb=guest_table) by exact C;rewrite Cs in Look.
exact (f_equal fst ((proj1 (@fq_arithmetic_frames F)) _ _ _ _ Look (set_locals ls (dec_clock sb)) z _ C Mul)). }
set (sp:=set_var (strlit "p") prod (set_locals (locals sb) z)) in *.
destruct (normal_decl _ _ _ _ _ _ Decl) as (ai & fin & Ai & Write & ->).
set (sa:=set_var (strlit "ai") ai sp) in *.
assert (Local: has_word sp (strlit "a") dst /\ has_word sp (strlit "s") (n2w shift) /\ has_word sp (strlit "i") (n2w i)).
{ unfold has_word,sp,sb;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Local as (Da & Ss & Ii).
assert (Num:number ai top).
{ apply (loaded_slot sp submul_address dst (shift+i) top ai (shifted_slot_addr sp dst shift i Da Ss Ii));[apply (slot_memory s);assumption|exact Ai]. }
change (slot_number fin dst (shift+i) (sub_coefficient top (bn_mul quotient lead) bn_prime)).
apply (mixed_submul_store sa fin top (bn_mul quotient lead) dst shift i);[exact (eq_trans(evaluate_code_invariant _ _ _ _ Mul) C)| | |exact (proj1(bn_mul_mixed quotient lead (number_radix _ _ Qn) (number_radix _ _ Bi) (or_introl Qb)))| | | |exact Bound|exact Write].
- exists ai;split;[unfold sa;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Num].
- exists prod;split;[unfold sa,sp;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Pr].
- unfold has_word,sa;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Da.
- unfold has_word,sa;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Ss.
- unfold has_word,sa;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Ii.
Qed.
End Qz4d1.

Module Qz4d2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qzfe Qzff Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz115 Qz109 Qzd6 Qzdb Qzda.
Import Qz116 Qz5 Qz3 Qzdd Qz48 Qz101.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qzdb Qzdc Qz102 Qz10b Qz100 Qzd9.
Import Qz117 Qz109.
Import Qz118 Qz11b Qz10a Qz11c.
Import Qz11a Qz11d Qz108.
Import Qz11e Qzea Qz119.
Import Qzd0 Qz11f Qz120 Qze8 Qze9.
Import Qz1c Qz121 Qz122 Qz82 Qz55 Qz40 Qz124 Qz41 Qz56.
Import Qz68 Qz133 Qz125 Qz12a Qz12d Qz12b Qz12c.
Import Qz134 Qz4d0 Qz4cf Qz4ce.
Import Qz4d1 Qzd7.
Import Logic.Classical_Pred_Type.
Lemma equal_limb_values (xs ys:list(word 64)):length xs=length ys ->limbs_value xs=limbs_value ys ->xs=ys.
Proof.
revert ys;induction xs as [|a xs IH];intros [|b ys] Size Eq;try discriminate Size;[reflexivity|].
cbn [limbs_value] in Eq.
assert(A:=w2n_lt a);assert(B:=w2n_lt b);change (dimword 64) with 18446744073709551616 in A,B.
assert(W:w2n a=w2n b).
{ pose proof(f_equal(fun n=>n mod 18446744073709551616) Eq) as M;cbn beta in M.
rewrite !(N.mul_comm 18446744073709551616),!N.Div0.mod_add in M;rewrite !N.mod_small in M by assumption;exact M. }
assert(a=b) by (rewrite <-(n2w_w2n a),<-(n2w_w2n b);rewrite W;reflexivity).
f_equal;[assumption|apply IH;[injection Size;auto|lia]].
Qed.
Lemma same_slot_value {F} (s t:state 64 F) base i x:
slot_number s base i x ->slot_number t base i x ->
forall k,k<4 ->coefficient_cell t base i k=coefficient_cell s base i k.
Proof.
intros(a & b & c & d & V & A & B & C & D)(e & f & g & h & U & E & G & H & I).
pose proof(equal_limb_values [a;b;c;d] [e;f;g;h] eq_refl (eq_trans V(eq_sym U))) as L.
injection L as <- <- <- <-;intros k K;assert(Cases:k=0 \/ k=1 \/ k=2 \/ k=3) by lia;destruct Cases as [->|[->|[->| ->]]];congruence.
Qed.
Lemma zero_mixed_product b:b<montgomery_radix -> bn_mul 0 b=0.
Proof.
intro B;assert(Z:0<bn_prime) by(vm_compute;reflexivity).
destruct(bn_mul_mixed 0 b ltac:(vm_compute;reflexivity) B (or_introl Z)) as (Bound & E).
unfold equivalent in E;rewrite N.mod_small in E at 1 by exact Bound;exact E.
Qed.
Theorem zero_submul_memory_step {F} (s t:state 64 F) dst src shift i lead top:
division_args s dst src shift 0 -> has_word s (strlit "i") (n2w i) ->
slot_number s src i lead ->slot_number s dst (shift+i) top ->shift+i<13 ->
evaluate(snd submul_loop,s)=(None,t) -> memory t=memory s.
Proof.
intros (Code & A & B & Sh & Q) I Lead Top Cap Run.
assert(L:lead<montgomery_radix).
{ destruct Lead as (a & b & c & d & <- & _);exact(limbs_below_modulus [a;b;c;d]). }
pose proof(mixed_submul_iteration s t dst src shift i 0 lead top Code A B Sh I Q Lead Top ltac:(vm_compute;reflexivity) Cap Run) as Updated.
rewrite (zero_mixed_product _ L) in Updated;unfold sub_coefficient in Updated.
replace (top <? 0) with false in Updated by (symmetry;apply N.ltb_ge;lia);rewrite N.sub_0_r in Updated.
apply functional_extensionality;intro addr;destruct(classical_dec (outside_slot dst addr (shift+i))) as [Out|Inside].
- exact(submul_iteration_other s t dst shift i Code A Sh I Run addr Out).
- unfold outside_slot in Inside;apply Classical_Pred_Type.not_all_ex_not in Inside;destruct Inside as [k K].
assert(Kb:k<4) by (apply NNPP;intro N;apply K;contradiction).
assert(At:addr=(dst+n2w(32*(shift+i)+8*k))%w) by (apply NNPP;intro N;apply K;auto).
subst addr;exact(same_slot_value s t dst (shift+i) top Top Updated k Kb).
Qed.
End Qz4d2.

Module Qz4d3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qzfe Qzff Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz115 Qz109 Qzd6 Qzdb Qzda.
Import Qz116 Qz5 Qz3 Qzdd Qz48 Qz101.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qzdb Qzdc Qz102 Qz10b Qz100 Qzd9.
Import Qz117 Qz109.
Import Qz118 Qz11b Qz10a Qz11c.
Import Qz11a Qz11d Qz108.
Import Qz11e Qzea Qz119.
Import Qzd0 Qz11f Qz120 Qze8 Qze9.
Import Qz1c Qz121 Qz122 Qz82 Qz55 Qz40 Qz124 Qz41 Qz56.
Import Qz68 Qz133 Qz125 Qz12a Qz12d Qz12b Qz12c.
Import Qz134 Qz4d0 Qz4cf Qz4ce.
Import Qz4d1 Qzd7.
Import Logic.Classical_Pred_Type.
Import Qz4d2 Qz129.
Definition leading_value_progress {F} (orig:state 64 F) dst src shift n q lead top i (s:state 64 F) :=
division_args s dst src shift q /\ slot_number s src n lead /\
(if i<=?n then slot_number s dst (shift+n) top else
slot_number s dst (shift+n) (sub_coefficient top (bn_mul q lead) bn_prime)) /\
forall j k,shift+n<j<13 -> k<4 -> coefficient_cell s dst j k=coefficient_cell orig dst j k.
Lemma full_step_progress {F} (orig s t:state 64 F) dst src shift n q lead top i :
shift+n<13 -> array_disjoint dst src -> q<bn_prime ->
i<=n -> has_word s (strlit "i") (n2w i) -> leading_value_progress orig dst src shift n q lead top i s ->
evaluate(snd submul_loop,dec_clock s)=(None,t) -> leading_value_progress orig dst src shift n q lead top (i+1) t.
Proof.
intros Cap Disjoint Q Active I (Args & Src & Top & High) Run.
pose proof (submul_step_args _ _ _ _ _ _ Args Run) as Args'.
destruct Args as (C & A & B & Sh & Qn).
pose proof (submul_iteration_other (dec_clock s) t dst shift i C A Sh I Run) as Frame.
rewrite (proj2 (N.leb_le _ _) Active) in Top.
split;[exact Args'|];split.
- apply (slot_cells_transfer s);[intros k K;apply Frame,Disjoint;lia|exact Src].
- split.
+ destruct (N.leb_spec (i+1) n) as [Earlier|Last].
* apply (slot_cells_transfer s);[intros k K;apply Frame,distinct_slot;lia|exact Top].
* assert (i=n) by lia;subst i;exact(mixed_submul_iteration (dec_clock s) t dst src shift n q lead top C A B Sh I Qn Src Top Q Cap Run).
+ intros j k J K;rewrite <- (High j k J K);apply Frame,distinct_slot;lia.
Qed.
Theorem full_submul_return {F} (s t:state 64 F) dst src shift n q lead top ret :
division_args s dst src shift q -> has_word s (strlit "db") (n2w n) ->
slot_number s src n lead -> slot_number s dst (shift+n) top -> shift+n<13 -> array_disjoint dst src ->
q<bn_prime ->
evaluate(function_body guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->
slot_number t dst (shift+n) (sub_coefficient top (bn_mul q lead) bn_prime) /\
(forall j k,shift+n<j<13 -> k<4 -> coefficient_cell t dst j k=coefficient_cell s dst j k).
Proof.
intros Args D Src Top Cap Disjoint Q E.
set (P:=leading_value_progress s dst src shift n q lead top).
assert (Start:P 0 (set_var (strlit "i") (ValWord(n2w 0)) s)).
{ unfold P,leading_value_progress;destruct Args as (C & A & B & Sh & v & V & Val).
split;[unfold division_args,has_word,local_number;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists v;auto|].
rewrite (proj2(N.leb_le 0 n)(N.le_0_l n));split;[exact Src|split;[exact Top|intros;reflexivity]]. }
destruct (submul_routine_fold n P s t ret ltac:(lia) D Start
(fun i u v=>full_step_progress s u v dst src shift n q lead top i Cap Disjoint Q) E) as (last & Post & Mem).
destruct Post as (_ & _ & Zero & High);rewrite (proj2(N.leb_gt (n+1) n) ltac:(lia)) in Zero.
split;[exact(slot_memory last t _ _ _ Mem Zero)|unfold coefficient_cell in *;rewrite Mem;exact High].
Qed.
End Qz4d3.

Module Qz4d4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qzfe Qzff Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz115 Qz109 Qzd6 Qzdb Qzda.
Import Qz116 Qz5 Qz3 Qzdd Qz48 Qz101.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qzdb Qzdc Qz102 Qz10b Qz100 Qzd9.
Import Qz117 Qz109.
Import Qz118 Qz11b Qz10a Qz11c.
Import Qz11a Qz11d Qz108.
Import Qz11e Qzea Qz119.
Import Qzd0 Qz11f Qz120 Qze8 Qze9.
Import Qz1c Qz121 Qz122 Qz82 Qz55 Qz40 Qz124 Qz41 Qz56.
Import Qz125 Qz129 Qz128.
Import Qz12a Qz68 Qz26.
Import Qz4d Qz12b Qz42 Qzf0 Qz73.
Import Qz12c Qz4a.
Import Qzc9 Qz12d Qz131 Qz132 Qz6e Qz6d Qz130 Qz12e.
Import byte alignment.
Import Qz134 Qz135.
Import Qz136.

Import Qz137 Qz8f.
Import Qz138 Qz51.
Import Qz4d3 Qz4d2 Qz4cf Qz4d0 Qz4ce Qzd7.
Lemma slot_number_empty {F} (s:state 64 F) base j x:
slot_number s base j x -> (empty_slot s base j <-> x=0).
Proof.
intros(a & b & c & d & V & A & B & C & D);split.
- intro Z;pose proof(Z 0 ltac:(lia)) as Z0;pose proof(Z 1 ltac:(lia)) as Z1;pose proof(Z 2 ltac:(lia)) as Z2;pose proof(Z 3 ltac:(lia)) as Z3.
rewrite A in Z0;rewrite B in Z1;rewrite C in Z2;rewrite D in Z3;injection Z0 as ->;injection Z1 as ->;injection Z2 as ->;injection Z3 as ->;exact(eq_sym V).
- intro X;rewrite X in V.
assert(E:=equal_limb_values [a;b;c;d] [n2w 0;n2w 0;n2w 0;n2w 0] eq_refl V).
injection E as -> -> -> ->;intros k K;assert(Cases:k=0 \/ k=1 \/ k=2 \/ k=3) by lia;destruct Cases as [->|[->|[->| ->]]];assumption.
Qed.
Lemma scan_full_leading {F} (s t:state 64 F) base d v x: d<13 ->
slot_number s base d x -> zero_suffix s base (d+1) ->known_degree s base v ->memory t=memory s ->
(x=0 /\ degree_certificate t base d v) \/ (x<>0 /\v=ValWord(n2w d)).
Proof.
intros Cap Slot High K Mem;pose proof(slot_number_empty s base d x Slot) as Empty.
destruct(N.eq_dec x 0) as [Z|NZ].
- left;split;[exact Z|apply(narrow_degree s t base d v Mem);[|exact K]].
intros j k J B;destruct(N.eq_dec d j) as [<-|Diff];[apply(proj2 Empty Z);exact B|apply High;lia].
- right;split;[exact NZ|]. assert(Full:~empty_slot s base d) by (intro H;apply NZ;apply Empty;exact H).
destruct K as [(V & All)|(j & Bound & -> & Nonzero & Tail)].
+ exfalso;apply Full;intros k Kb;apply All;lia.
+ assert(j=d) by (destruct (N.lt_trichotomy j d) as [Less|[Same|More]];[exfalso;apply Full;intros k Kb;apply Tail;lia|exact Same|exfalso;apply Nonzero;intros k Kb;apply High;lia]).
subst j;reflexivity.
Qed.
End Qz4d4.

Module Qz4d5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qzfe Qzff Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz115 Qz109 Qzd6 Qzdb Qzda.
Import Qz116 Qz5 Qz3 Qzdd Qz48 Qz101.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qzdb Qzdc Qz102 Qz10b Qz100 Qzd9.
Import Qz117 Qz109.
Import Qz118 Qz11b Qz10a Qz11c.
Import Qz11a Qz11d Qz108.
Import Qz11e Qzea Qz119.
Import Qzd0 Qz11f Qz120 Qze8 Qze9.
Import Qz1c Qz121 Qz122 Qz82 Qz55 Qz40 Qz124 Qz41 Qz56.
Import Qz125 Qz129 Qz128.
Import Qz12a Qz68 Qz26.
Import Qz4d Qz12b Qz42 Qzf0 Qz73.
Import Qz12c Qz4a.
Import Qzc9 Qz12d Qz131 Qz132 Qz6e Qz6d Qz130 Qz12e.
Import byte alignment.
Import Qz134 Qz135.
Import Qz136.

Import Qz137 Qz8f.
Import Qz138 Qz51.
Import Qz4d3 Qz4d2 Qz4cf Qz4d0 Qz4ce Qzd7.
Import Qz4d4.
Theorem division_full_tail {F} (s t:state 64 F) dst src d n q lead top :
code s=guest_table -> has_word s (strlit "r0") dst -> has_word s (strlit "r1") src ->
has_word s (strlit "d0") (n2w d) -> has_word s (strlit "d1") (n2w n) -> n<=d<13 ->
local_number s (strlit "cf") q -> slot_number s src n lead ->slot_number s dst d top ->
array_disjoint dst src ->accessible_coefficients s dst ->q<bn_prime ->bn_mul q lead=top mod bn_prime ->
zero_suffix s dst (d+1) ->evaluate(division_tail,s)=(None,t) ->
exists v,locals t=locals s |+ (strlit "d0",v) /\slot_number t src n lead /\
slot_number t dst d (leading_remainder top) /\ zero_suffix t dst (d+1) /\
((leading_remainder top=0 /\degree_certificate t dst d v) \/ (leading_remainder top<>0 /\v=ValWord(n2w d))).
Proof.
intros C D S D0 D1 Bound Qn Lead Top Apart Access Q Product High E.
destruct(seq_done _ _ _ _ E) as (u & Sub & Deg).
destruct(submul_call_entry s u dst src d n q C D S D0 D1 (proj1 Bound) Qn Sub) as (ent & fin & ret & Args & Db & Me & Run & Mu & Loc).
assert(Sum:d-n+n=d) by lia.
assert(Lead':slot_number ent src n lead) by (apply(slot_memory s);assumption).
assert(Top':slot_number ent dst (d-n+n) top) by (rewrite Sum;apply(slot_memory s);assumption).
destruct(full_submul_return ent fin dst src (d-n) n q lead top ret Args Db Lead' Top' ltac:(lia) Apart Q Run) as (Val & Above).
rewrite Sum,Product in Val;unfold sub_coefficient in Val;replace(top <? top mod bn_prime) with false in Val by (symmetry;apply N.ltb_ge,N.Div0.mod_le).
rewrite Sum in Above.
assert(HighU:zero_suffix u dst (d+1)).
{ intros j k J K;unfold coefficient_cell;rewrite Mu;change(coefficient_cell fin dst j k=panSem.Word(n2w 0)).
rewrite Above by lia;unfold coefficient_cell;rewrite Me;apply High;lia. }
assert(Lfin:slot_number fin src n lead).
{ apply(slot_cells_transfer ent);[|exact Lead'];intros k K;apply(outside_array_return ent fin dst src (d-n) n q ret _ Args Db ltac:(lia));[intros;apply Apart;lia|exact Run]. }
assert(Au:accessible_coefficients u dst).
{ destruct(evaluate_invariants _ _ _ _ Sub) as [Dom _];unfold accessible_coefficients in *;rewrite Dom;exact Access. }
assert(Du:has_word u (strlit "r0") dst) by(unfold has_word;rewrite Loc;exact D).
destruct(assigned_degree u t _ dst (eq_trans(evaluate_code_invariant _ _ _ _ Sub) C) Du Au Deg) as (v & Slots & Mt & Know).
assert(U:slot_number u dst d (leading_remainder top)) by (apply(slot_memory fin);assumption).
exists v;rewrite Loc in Slots;split;[exact Slots|split;[apply(slot_memory fin);[exact(eq_trans Mt Mu)|exact Lfin]|]].
split;[apply(slot_memory u);assumption|split;[unfold zero_suffix,coefficient_cell in *;rewrite Mt;exact HighU|]].
exact(scan_full_leading u t dst d v _ (proj2 Bound) U HighU Know Mt).
Qed.
End Qz4d5.

Module Qz4d6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qzfe Qzff Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz115 Qz109 Qzd6 Qzdb Qzda.
Import Qz116 Qz5 Qz3 Qzdd Qz48 Qz101.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qzdb Qzdc Qz102 Qz10b Qz100 Qzd9.
Import Qz117 Qz109.
Import Qz118 Qz11b Qz10a Qz11c.
Import Qz11a Qz11d Qz108.
Import Qz11e Qzea Qz119.
Import Qzd0 Qz11f Qz120 Qze8 Qze9.
Import Qz1c Qz121 Qz122 Qz82 Qz55 Qz40 Qz124 Qz41 Qz56.
Import Qz125 Qz129 Qz128.
Import Qz12a Qz68 Qz26.
Import Qz4d Qz12b Qz42 Qzf0 Qz73.
Import Qz12c Qz4a.
Import Qzc9 Qz12d Qz131 Qz132 Qz6e Qz6d Qz130 Qz12e.
Import byte alignment.
Import Qz134 Qz135.
Import Qz136.

Import Qz137 Qz8f.
Import Qz138 Qz51.
Import Qz4d3 Qz4d2 Qz4cf Qz4d0 Qz4ce Qzd7.
Import Qz4d4.
Import Qz4d5 Qz139.
Theorem full_division_iteration {F} (s t:state 64 F) dst src qbase d n lead top inverse :
code s=guest_table -> has_word s (strlit "r0") dst -> has_word s (strlit "r1") src ->
has_word s (strlit "q") qbase -> has_word s (strlit "d0") (n2w d) -> has_word s (strlit "d1") (n2w n) ->
FLOOKUP(locals s)(strlit "linv")=Some inverse -> fq_inv_result lead inverse ->
n<=d<13 -> slot_number s src n lead -> slot_number s dst d top ->
array_disjoint dst src -> array_disjoint qbase dst -> array_disjoint qbase src ->
accessible_coefficients s dst -> zero_suffix s dst (d+1) ->
evaluate(division_iteration,s)=(None,t) ->
exists v,FLOOKUP(locals t)(strlit "d0")=Some v /\ slot_number t src n lead /\slot_number t dst d (leading_remainder top) /\zero_suffix t dst (d+1) /\
((leading_remainder top=0 /\degree_certificate t dst d v) \/ (leading_remainder top<>0 /\v=ValWord(n2w d))) /\
exists k, number inverse k /\ bn_mul (leading_remainder top) k=0.
Proof.
intros C D S Q D0 D1 LInv Inv Bound Lead Top Apart Qd Qs Access High E.
assert(L:lead<montgomery_radix) by(destruct Lead as (a & b & c & e & <- & _);exact(limbs_below_modulus [a;b;c;e])).
assert(T:top<montgomery_radix) by(destruct Top as (a & b & c & e & <- & _);exact(limbs_below_modulus [a;b;c;e])).
destruct(inverse_leading_residue lead top inverse Inv T L) as (x & X & Xb & Cancel & Stuck).
destruct (normal_decl _ _ _ _ _ _ E) as (tv & u & Read & Bind & ->).
assert (Tn:number tv top).
{ apply (loaded_slot s (indexed_address (strlit "r0") (strlit "d0") 32) dst d top tv);[rewrite (indexed_eval _ _ _ _ _ 32 D D0);unfold indexed_word;rewrite word_mul_n2w,N.mul_comm;reflexivity|exact Top|exact Read]. }
set (st:=set_var (strlit "top") tv s) in *.
destruct (normal_bind _ _ _ _ _ _ _ Bind) as (vs & p & ls & sh & cf & z & fin & Args & Look & Mul & Tail & ->).
cbn [extra.OPT_MMAP eval st set_var set_locals locals] in Args;rewrite !FLOOKUP_UPDATE,LInv in Args;injection Args as <-.
pose proof(multiply_mixed_arguments st z top x p ls sh cf tv inverse Tn X (or_intror Xb) C Look Mul) as Cf.
assert (Mz:memory z=memory s).
{ change (code st) with (code s) in Look;rewrite C in Look;exact (f_equal fst ((proj1 (@fq_arithmetic_frames F)) _ _ _ _ Look (set_locals ls (dec_clock st)) z _ C Mul)). }
set (sc:=set_var (strlit "cf") cf (set_locals (locals st) z)) in *.
destruct (seq_done _ _ _ _ Tail) as (mid & Store & End).
assert (Inputs:has_word sc (strlit "q") qbase /\ has_word sc (strlit "d0") (n2w d) /\ has_word sc (strlit "d1") (n2w n) /\ FLOOKUP(locals sc)(strlit "cf")=Some cf).
{ unfold has_word,sc,st;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Inputs as (Qc & Dc & Nc & Fc).
assert (Same:forall base,array_disjoint qbase base -> same_coefficients s mid base).
{ intros base Ab j k J K;rewrite (quotient_store_frame sc mid qbase d n cf (bn_mul top x) Qc Dc Nc Bound Fc Cf Store base Ab j k J K).
unfold coefficient_cell;cbn [sc memory set_var set_locals];rewrite Mz;reflexivity. }
destruct (Qz51.store_keeps_bindings _ _ _ _ Store) as (Lm & Gm).
assert (Cm:code mid=guest_table) by exact (eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Mul) C)).
assert (Ac:accessible_coefficients mid dst).
{ destruct (evaluate_invariants _ _ _ _ Mul) as (Dm & _);destruct (evaluate_invariants _ _ _ _ Store) as (Ds & _).
unfold accessible_coefficients in *;rewrite Ds;change (memaddrs z=memaddrs s) in Dm;change (forall j k,j<13 -> k<4 -> let p:=(dst+n2w(32*j+8*k))%w in aligned 3 p=true /\ memaddrs z p);rewrite Dm;exact Access. }
assert (Slots:has_word mid (strlit "r0") dst /\ has_word mid (strlit "r1") src /\ has_word mid (strlit "d0") (n2w d) /\ has_word mid (strlit "d1") (n2w n) /\ local_number mid (strlit "cf") (bn_mul top x)).
{ unfold has_word,local_number;rewrite Lm;unfold sc,st;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists cf;auto. }
destruct Slots as (Md & Ms & M0 & M1 & Mn).
destruct (division_full_tail mid fin dst src d n (bn_mul top x) lead top Cm Md Ms M0 M1 Bound Mn
(slot_cells_transfer s mid src n lead (fun k K=>Same src Qs n k ltac:(lia) K) Lead)
(slot_cells_transfer s mid dst d top (fun k K=>Same dst Qd d k (proj2 Bound) K) Top)
Apart Ac (proj1(bn_mul_mixed top x T (number_radix _ _ X) (or_intror Xb))) Cancel
(zero_transfer s mid dst (d+1) (Same dst Qd) High) End) as (v & Loc & Lf & Vf & Hf & Cases).
exists v;split;[|split;[exact Lf|split;[exact Vf|split;[exact Hf|split;[exact Cases|exists x;auto]]]]].
cbn [leave_local set_locals locals];rewrite !FLOOKUP_pan_res_var_thm,Loc,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz4d6.

Module Qz4d7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qzfe Qzff Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz115 Qz109 Qzd6 Qzdb Qzda.
Import Qz116 Qz5 Qz3 Qzdd Qz48 Qz101.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qzdb Qzdc Qz102 Qz10b Qz100 Qzd9.
Import Qz117 Qz109.
Import Qz118 Qz11b Qz10a Qz11c.
Import Qz11a Qz11d Qz108.
Import Qz11e Qzea Qz119.
Import Qzd0 Qz11f Qz120 Qze8 Qze9.
Import Qz1c Qz121 Qz122 Qz82 Qz55 Qz40 Qz124 Qz41 Qz56.
Import Qz125 Qz129 Qz128.
Import Qz12a Qz68 Qz26.
Import Qz4d Qz12b Qz42 Qzf0 Qz73.
Import Qz12c Qz4a.
Import Qzc9 Qz12d Qz131 Qz132 Qz6e Qz6d Qz130 Qz12e.
Import byte alignment.
Import Qz134 Qz135.
Import Qz136.

Import Qz137 Qz8f.
Import Qz138 Qz51.
Import Qz4d3 Qz4d2 Qz4cf Qz4d0 Qz4ce Qzd7.
Import Qz4d4.
Import Qz4d5 Qz139.
Import Qz21e Qz4d6.
Definition stalled_context {F} (s:state 64 F) dst src qb d n lead top inverse:=
code s=guest_table /\has_word s (strlit "r0") dst /\has_word s (strlit "r1") src /\
has_word s (strlit "q") qb /\has_word s (strlit "d0") (n2w d) /\has_word s (strlit "d1") (n2w n) /\
FLOOKUP(locals s)(strlit "linv")=Some inverse /\slot_number s src n lead /\slot_number s dst d top /\
accessible_coefficients s dst /\zero_suffix s dst (d+1).
Theorem stalled_division_no_exit {F} (s t:state 64 F) dst src qb d n lead top inverse:
n<=d<13 ->fq_inv_result lead inverse ->array_disjoint dst src ->array_disjoint qb dst ->array_disjoint qb src ->
leading_remainder top=top ->top<>0 ->stalled_context s dst src qb d n lead top inverse ->
evaluate(While division_guard division_iteration,s)=(None,t) ->False.
Proof.
intros Bound Inv Apart Qd Qs Fixed NZ.
remember(clock s) as fuel eqn:Fuel;revert s Fuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s Fuel (C & D & S & Q & D0 & D1 & Linv & Lead & Top & Access & High) E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite(small_signed_guard s d n ltac:(lia) ltac:(lia) D0 D1) in E.
rewrite(proj2(N.leb_le n d)(proj1 Bound)) in E.
change (negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
destruct(clock s=?0) eqn:Live;[discriminate E|apply N.eqb_neq in Live];rewrite fix_clock_evaluate in E.
destruct(evaluate(division_iteration,dec_clock s)) as [[res|] u] eqn:Run.
{ pose proof(falls_through_sound division_iteration eq_refl (dec_clock s) u (Some res) Run) as No;destruct res;contradiction || discriminate E. }
destruct(full_division_iteration (dec_clock s) u dst src qb d n lead top inverse C D S Q D0 D1 Linv Inv Bound Lead Top Apart Qd Qs Access High Run)
as (v & D0' & Lead' & Top' & High' & Cases & _).
rewrite Fixed in Top',Cases;destruct Cases as [[Z _]|[_ ->]];[contradiction|].
pose proof(evaluate_clock _ _ _ _ Run) as Time;cbn [clock dec_clock set_clock] in Time.
apply(IH (clock u) ltac:(lia) u eq_refl);[|exact E].
unfold stalled_context;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run) C)|].
repeat match goal with |- has_word _ (strlit "d0") _ /\ _=>split;[exact D0'|]
| |- has_word _ ?key _ /\ _=>split;[unfold has_word;rewrite(framed_sound key division_iteration eq_refl _ _ _ Run Logic.I);assumption|] end.
split;[rewrite(framed_sound (strlit "linv") division_iteration eq_refl _ _ _ Run Logic.I);exact Linv|].
split;[exact Lead'|split;[exact Top'|split;[|exact High']]].
destruct(evaluate_invariants _ _ _ _ Run) as [Dom _];unfold accessible_coefficients in *;rewrite Dom;exact Access.
Qed.
End Qz4d7.

Module Qz4d8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qzfe Qzff Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz115 Qz109 Qzd6 Qzdb Qzda.
Import Qz116 Qz5 Qz3 Qzdd Qz48 Qz101.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qzdb Qzdc Qz102 Qz10b Qz100 Qzd9.
Import Qz117 Qz109.
Import Qz118 Qz11b Qz10a Qz11c.
Import Qz11a Qz11d Qz108.
Import Qz11e Qzea Qz119.
Import Qzd0 Qz11f Qz120 Qze8 Qze9.
Import Qz1c Qz121 Qz122 Qz82 Qz55 Qz40 Qz124 Qz41 Qz56.
Import Qz125 Qz129 Qz128.
Import Qz12a Qz68 Qz26.
Import Qz4d Qz12b Qz42 Qzf0 Qz73.
Import Qz12c Qz4a.
Import Qzc9 Qz12d Qz131 Qz132 Qz6e Qz6d Qz130 Qz12e.
Import byte alignment.
Import Qz134 Qz135.
Import Qz136.

Import Qz137 Qz8f.
Import Qz138 Qz51.
Import Qz4d3 Qz4d2 Qz4cf Qz4d0 Qz4ce Qzd7.
Import Qz4d4.
Import Qz4d5 Qz139.
Import Qz21e Qz4d6.
Import Qz4d7.
Theorem returning_division_decreases {F} (s t final:state 64 F) dst src qb d n lead top inverse:
n<=d<13 ->fq_inv_result lead inverse ->array_disjoint dst src ->array_disjoint qb dst ->array_disjoint qb src ->
stalled_context s dst src qb d n lead top inverse ->
evaluate(division_iteration,dec_clock s)=(None,t) ->
evaluate(While division_guard division_iteration,t)=(None,final) ->
exists v,FLOOKUP(locals t)(strlit "d0")=Some v /\degree_certificate t dst d v /\
slot_number t src n lead /\slot_number t dst d 0.
Proof.
intros Bound Inv Apart Qd Qs (C & D & S & Q & D0 & D1 & Linv & Lead & Top & Access & High) Run Tail.
destruct(full_division_iteration (dec_clock s) t dst src qb d n lead top inverse C D S Q D0 D1 Linv Inv Bound Lead Top Apart Qd Qs Access High Run)
as (v & D0' & Lead' & Top' & High' & Cases & _).
destruct Cases as [[Zero Cert]|[NZ ->]].
- exists v;rewrite Zero in Top';auto.
- exfalso;apply(stalled_division_no_exit t final dst src qb d n lead (leading_remainder top) inverse Bound Inv Apart Qd Qs (leading_remainder_fixed top) NZ);[|exact Tail].
unfold stalled_context;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run) C)|].
repeat match goal with |- has_word _ (strlit "d0") _ /\ _=>split;[exact D0'|]
| |- has_word _ ?key _ /\ _=>split;[unfold has_word;rewrite(framed_sound key division_iteration eq_refl _ _ _ Run Logic.I);assumption|] end.
split;[rewrite(framed_sound (strlit "linv") division_iteration eq_refl _ _ _ Run Logic.I);exact Linv|].
split;[exact Lead'|split;[exact Top'|split;[|exact High']]].
destruct(evaluate_invariants _ _ _ _ Run) as [Dom _];unfold accessible_coefficients in *;rewrite Dom;exact Access.
Qed.
End Qz4d8.

Module Qz4d9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qzfe Qzff Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz115 Qz109 Qzd6 Qzdb Qzda.
Import Qz116 Qz5 Qz3 Qzdd Qz48 Qz101.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qzdb Qzdc Qz102 Qz10b Qz100 Qzd9.
Import Qz117 Qz109.
Import Qz118 Qz11b Qz10a Qz11c.
Import Qz11a Qz11d Qz108.
Import Qz11e Qzea Qz119.
Import Qzd0 Qz11f Qz120 Qze8 Qze9.
Import Qz1c Qz121 Qz122 Qz82 Qz55 Qz40 Qz124 Qz41 Qz56.
Import Qz125 Qz129 Qz128.
Import Qz12a Qz68 Qz26.
Import Qz4d Qz12b Qz42 Qzf0 Qz73.
Import Qz12c Qz4a.
Import Qzc9 Qz12d Qz131 Qz132 Qz6e Qz6d Qz130 Qz12e.
Import byte alignment.
Import Qz134 Qz135.
Import Qz136.

Import Qz137 Qz8f.
Import Qz138 Qz51.
Import Qz4d3 Qz4d2 Qz4cf Qz4d0 Qz4ce Qzd7.
Import Qz4d4.
Import Qz4d5 Qz139.
Import Qz21e Qz4d6.
Import Qz4d7.
Import Qz4d8 Qz146 Qz21d Qz7f Qzc Qz10 Qzcb Qz18.


Definition full_context {F} (s:state 64 F) dst src qb n lead inverse :=
mapped s /\ has_word s (strlit "r0") dst /\ has_word s (strlit "r1") src /\ has_word s (strlit "q") qb /\
has_word s (strlit "d1") (n2w n) /\ FLOOKUP(locals s)(strlit "linv")=Some inverse /\
slot_number s src n lead /\ accessible_coefficients s dst.
Lemma arbitrary_slot {F} (s:state 64 F) base d :exists top,slot_number s base d top.
Proof.
exists(limbs_value [limb_at s base d 0;limb_at s base d 1;limb_at s base d 2;limb_at s base d 3]).
do 4 eexists;split;[reflexivity|repeat split;apply every_slot_word].
Qed.
End Qz4d9.

Module Qz4da.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qzfe Qzff Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz115 Qz109 Qzd6 Qzdb Qzda.
Import Qz116 Qz5 Qz3 Qzdd Qz48 Qz101.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qzdb Qzdc Qz102 Qz10b Qz100 Qzd9.
Import Qz117 Qz109.
Import Qz118 Qz11b Qz10a Qz11c.
Import Qz11a Qz11d Qz108.
Import Qz11e Qzea Qz119.
Import Qzd0 Qz11f Qz120 Qze8 Qze9.
Import Qz1c Qz121 Qz122 Qz82 Qz55 Qz40 Qz124 Qz41 Qz56.
Import Qz125 Qz129 Qz128.
Import Qz12a Qz68 Qz26.
Import Qz4d Qz12b Qz42 Qzf0 Qz73.
Import Qz12c Qz4a.
Import Qzc9 Qz12d Qz131 Qz132 Qz6e Qz6d Qz130 Qz12e.
Import byte alignment.
Import Qz134 Qz135.
Import Qz136.

Import Qz137 Qz8f.
Import Qz138 Qz51.
Import Qz4d3 Qz4d2 Qz4cf Qz4d0 Qz4ce Qzd7.
Import Qz4d4.
Import Qz4d5 Qz139.
Import Qz21e Qz4d6.
Import Qz4d7.
Import Qz4d8 Qz146 Qz21d Qz7f Qzc Qz10 Qzcb Qz18.
Import Qz4d9.
Theorem full_division_exit {F} (s t:state 64 F) dst src qb n lead inverse value :
n<13 -> fq_inv_result lead inverse -> array_disjoint dst src -> array_disjoint qb dst -> array_disjoint qb src ->
full_context s dst src qb n lead inverse -> FLOOKUP(locals s)(strlit "d0")=Some value -> degree_certificate s dst 13 value ->
evaluate(While division_guard division_iteration,s)=(None,t) ->
full_context t dst src qb n lead inverse /\ exists v,FLOOKUP(locals t)(strlit "d0")=Some v /\ degree_certificate t dst n v.
Proof.
intros Cap Inv Apart Qd Qs;remember (clock s) as fuel eqn:Fuel;revert s value Fuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s value Fuel Ctx D0 Cert E;destruct Ctx as (M & D & S & Q & D1 & LX & Lead & Ac).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct Cert as [(-> & Zero)|(d & Db & -> & NZ & High)].
- rewrite (sentinel_guard s n Cap D0 D1) in E;change ((@None (result 64),s)=(None,t)) in E;injection E as <-;split;[exact (conj M (conj D (conj S (conj Q (conj D1 (conj LX (conj Lead Ac)))))))|eexists;split;[exact D0|left;auto]].
- rewrite (small_signed_guard s d n Db Cap D0 D1) in E;destruct (N.leb_spec n d) as [Active|Exit].
2:{ change ((@None (result 64),s)=(None,t)) in E;injection E as <-;split;[exact (conj M (conj D (conj S (conj Q (conj D1 (conj LX (conj Lead Ac)))))))|exists (ValWord(n2w d));split;[exact D0|right;exists d;auto]]. }
change (negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
destruct (clock s=?0) eqn:Live;[discriminate E|apply N.eqb_neq in Live];rewrite fix_clock_evaluate in E.
destruct (evaluate(division_iteration,dec_clock s)) as [[res|] u] eqn:Run.
{ pose proof (falls_through_sound division_iteration eq_refl (dec_clock s) u (Some res) Run) as No;destruct res;contradiction || discriminate E. }
destruct(arbitrary_slot s dst d) as (top & Top).
assert(Context:stalled_context s dst src qb d n lead top inverse) by (unfold stalled_context;repeat first [assumption|exact(proj1 M)|split]).
destruct(returning_division_decreases s u t dst src qb d n lead top inverse (conj Active Db) Inv Apart Qd Qs Context Run E)
as (v & V & Next & Lu & Cleared).
pose proof(evaluate_clock _ _ _ _ Run) as Time;cbn [clock dec_clock set_clock] in Time.
apply (IH (clock u) ltac:(lia) u v eq_refl);[|exact V|apply (ranked_degree_weaken u dst d 13 v);[lia|exact Next]|exact E].
split;[exact (mapped_preserved _ _ _ _ Run M)|].
repeat match goal with |- has_word _ ?key _ /\ _ =>split;[unfold has_word;rewrite (framed_sound key division_iteration eq_refl _ _ _ Run Logic.I);assumption|] end.
split;[rewrite (framed_sound (strlit "linv") division_iteration eq_refl _ _ _ Run Logic.I);exact LX|].
split;[exact Lu|].
destruct (evaluate_invariants _ _ _ _ Run) as (Dom & _);unfold accessible_coefficients;rewrite Dom;exact Ac.
Qed.
End Qz4da.

Module Qz4db.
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
Import Qz2f8 Qz4d9 Qz4da.
Definition full_rotation_inputs {F} (s:state 64 F) n:=exists a b qb x y tmp lead inv v,
n<13 /\fq_inv_result lead inv /\array_disjoint a b /\array_disjoint qb a /\array_disjoint qb b /\
full_context s a b qb n lead inv /\FLOOKUP(locals s)(strlit "d0")=Some v /\degree_certificate s a 13 v /\
has_word s (strlit "s0") x /\has_word s (strlit "s1") y /\has_word s (strlit "tmp") tmp /\
w2n tmp+416<dimword 64 /\w2n a+416<dimword 64 /\separated_ranges tmp a.
Definition full_before_lead {F} (s:state 64 F) n:=exists a b qb x y tmp lead v,
mapped s /\has_word s (strlit "r0") a /\has_word s (strlit "r1") b /\has_word s (strlit "q") qb /\
has_word s (strlit "d1")(n2w n) /\FLOOKUP(locals s)(strlit "d0")=Some v /\degree_certificate s a 13 v /\
n<13 /\0<lead /\slot_number s b n lead /\
accessible_coefficients s a /\array_disjoint a b /\array_disjoint qb a /\array_disjoint qb b /\
has_word s (strlit "s0") x /\has_word s (strlit "s1") y /\has_word s (strlit "tmp") tmp /\
w2n tmp+416<dimword 64 /\w2n a+416<dimword 64 /\separated_ranges tmp a.
Lemma full_inverse_bind {F} (s u:state 64 F) n:
full_before_lead s n ->caller_path reduction_site_mark reduce_then_rotate u read_lead s ->full_rotation_inputs u n.
Proof.
intros (a & b & qb & x & y & tmp & lead & v & M & A & B & Q & D1 & D0 & Degree & N & Pos & Slot & Acc & AB & QA & QB & X & Y & Tmp & Tr & Ar & Sep) Path.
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
exists a,b,qb,x,y,tmp,lead,v1,v;split;[exact N|split;[exact Answer|split;[exact AB|split;[exact QA|split;[exact QB|]]]]].
assert(Slots:forall key,key<>strlit "linv" ->key<>strlit "lead" ->FLOOKUP(locals u)key=FLOOKUP(locals s)key).
{ intros key I L;unfold u;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- unfold full_context;split;[exact UM|];unfold has_word;repeat first [solve[unfold accessible_coefficients;rewrite Dom;exact Acc]|split|rewrite Slots by discriminate;assumption|exact eq_refl|exact (slot_memory s u b n lead Mem Slot)|apply(reduced_transfer s u _ (Cells _));assumption|unfold accessible_coefficients in *;rewrite Dom;exact Acc].
- split;[rewrite Slots by discriminate;exact D0|split;[exact Degree'|]].
unfold has_word;repeat first [split|rewrite Slots by discriminate;assumption|assumption].
Qed.
End Qz4db.

Module Qz4dc.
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
Import Qz4db Qz4d9 Qz2fb.
Lemma full_clearing_preserves_lead {F} (s t:state 64 F) n:
full_before_lead s n ->
(forall a b qb,has_word s (strlit "r0") a ->has_word s (strlit "r1") b ->has_word s (strlit "q") qb ->
aligned 3 qb /\w2n qb+416<=dimword 64 /\w2n b+416<dimword 64 /\separated_ranges qb a /\separated_ranges qb b) ->
evaluate(clear_quotient,s)=(None,t) ->full_before_lead t n.
Proof.
intros (a & b & qb & x & y & tmp & lead & v & M & A & B & Q & D1 & D0 & Degree & N & Pos & Slot & Acc & AB & QA & QB & X & Y & Tmp & Tr & Ar & Sep) Layout E.
destruct(Layout a b qb A B Q) as (Align & Room & Br & Sa & Sb).
destruct(quotient_clear_cells _ _ qb (proj1 M) Q Align Room E) as (Loc & Cells).
pose proof(Cells a Ar Sa) as Ca;pose proof(Cells b Br Sb) as Cb.
exists a,b,qb,x,y,tmp,lead,v;split;[exact(mapped_preserved _ _ _ _ E M)|].
unfold has_word in *;rewrite Loc.
repeat first [assumption|exact(degree_stable s t a 13 v ltac:(lia) Ca Degree)|exact(slot_cells_transfer s t b n lead (fun k K=>Cb n k N K) Slot)|
solve[unfold accessible_coefficients;rewrite(proj1(evaluate_invariants _ _ _ _ E));exact Acc]|split].
Qed.
Lemma full_clear_and_bind {F} (s u:state 64 F) n:full_before_lead s n ->
(forall a b qb,has_word s (strlit "r0") a ->has_word s (strlit "r1") b ->has_word s (strlit "q") qb ->
aligned 3 qb /\w2n qb+416<=dimword 64 /\w2n b+416<dimword 64 /\separated_ranges qb a /\separated_ranges qb b) ->
caller_path reduction_site_mark reduce_then_rotate u clearing_lead s ->full_rotation_inputs u n.
Proof.
intros Data Layout Path;unfold clearing_lead in Path;inversion Path;subst.
eapply full_inverse_bind;[eapply full_clearing_preserves_lead;[exact Data|exact Layout|eassumption]|eassumption].
Qed.
Definition full_pass_arrays {F} (s:state 64 F):=exists a b qb x y tmp,
has_word s (strlit "r0") a /\has_word s (strlit "r1") b /\has_word s (strlit "q") qb /\
has_word s (strlit "s0") x /\has_word s (strlit "s1") y /\has_word s (strlit "tmp") tmp /\
accessible_coefficients s a /\accessible_coefficients s b /\
aligned 3 qb /\w2n qb+416<=dimword 64 /\w2n a+416<dimword 64 /\w2n b+416<dimword 64 /\
w2n tmp+416<dimword 64 /\separated_ranges qb a /\separated_ranges qb b /\separated_ranges a b /\separated_ranges tmp a.
Local Opaque euclid_pass reduce_then_rotate clearing_lead dividend_scan guest_table evaluate.
Theorem full_pass_rotation {F} (s u:state 64 F):
mapped s ->full_pass_arrays s ->caller_path reduction_site_mark reduce_then_rotate u euclid_pass s ->
exists n,full_rotation_inputs u n.
Proof.
intros M (a & b & qb & x & y & tmp & A & B & Q & X & Y & T & Aa & Ab & Align & Rq & Ar & Br & Tr & Qa & Qb & Apart & Sep) Path.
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
exists n;eapply full_clear_and_bind;[| |exact Rest].
- destruct(arbitrary_slot s b n) as (lead & Slot).
assert(Pos:0<lead) by (destruct(N.eq_dec lead 0);[exfalso;exact(NZ (proj2(numbered_slot_empty _ _ _ _ Slot) e))|lia]).
assert(Cells:forall base,same_coefficients s st base) by (intros base j k J K;unfold coefficient_cell;rewrite Data;reflexivity).
exists a,b,qb,x,y,tmp,lead,v;split;[exact Map|split;[exact Ast|split;[exact Bst|split;[exact Qst|]]]].
split;[unfold has_word;rewrite Loc,FLOOKUP_UPDATE;exact Have1|split;[rewrite Loc,FLOOKUP_UPDATE;reflexivity|]].
split;[exact(degree_stable s1 st a 13 v ltac:(lia) (fun j k J K=>ltac:(unfold coefficient_cell;rewrite Mem;reflexivity)) Degree)|].
assert(Access:accessible_coefficients st a) by (unfold accessible_coefficients;rewrite Dom,Dom1;exact Aa).
repeat first [assumption|exact(slot_memory s st b n lead Data Slot)|
solve[apply array_disjoint_ranges;unfold separated_ranges in *;lia]|solve[unfold has_word;rewrite Keys by discriminate;assumption]|split].
- intros a' b' qb' A' B' Q';unfold has_word in Ast,Bst,Qst,A',B',Q';rewrite Ast in A';rewrite Bst in B';rewrite Qst in Q';injection A' as <-;injection B' as <-;injection Q' as <-;auto.
Qed.
End Qz4dc.

Module Qz4dd.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qzfe Qzff Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz115 Qz109 Qzd6 Qzdb Qzda.
Import Qz116 Qz5 Qz3 Qzdd Qz48 Qz101.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qzdb Qzdc Qz102 Qz10b Qz100 Qzd9.
Import Qz117 Qz109.
Import Qz118 Qz11b Qz10a Qz11c.
Import Qz11a Qz11d Qz108.
Import Qz11e Qzea Qz119.
Import Qzd0 Qz11f Qz120 Qze8 Qze9.
Import Qz1c Qz121 Qz122 Qz82 Qz55 Qz40 Qz124 Qz41 Qz56.
Import Qz68 Qz133 Qz125 Qz12a Qz12d Qz12b Qz12c.
Import Qz134 Qz4d0 Qz4cf Qz4ce.
Import Qz4d1 Qzd7.
Import Logic.Classical_Pred_Type.
Import Qz4d2.
Theorem zero_submul_memory_return {F} (s t:state 64 F) dst src shift n ret :
division_args s dst src shift 0 -> has_word s (strlit "db") (n2w n) -> shift+n<13 ->
(forall i,i<=n ->exists a b,slot_number s src i a /\ slot_number s dst (shift+i) b) ->
evaluate(function_body guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) -> memory t=memory s.
Proof.
intros Args Db Cap Slots Run.
set(P:=fun (_:N) (u:state 64 F)=>division_args u dst src shift 0 /\ memory u=memory s).
assert(Start:P 0 (set_var (strlit "i") (ValWord(n2w 0)) s)).
{ split;[|reflexivity];destruct Args as (C & A & B & Sh & v & V & Val).
unfold division_args,local_number,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists v;auto. }
assert(Step:forall i (u v:state 64 F),i<=n -> has_word u (strlit "i") (n2w i) -> P i u ->
evaluate(snd submul_loop,dec_clock u)=(None,v) -> P (i+1) v).
{ intros i u v Active I [Ar Mem] Body;split;[exact(submul_step_args _ _ _ _ _ _ Ar Body)|].
destruct(Slots i Active) as (a & b & Src & Dst).
transitivity(memory u);[|exact Mem].
exact(zero_submul_memory_step (dec_clock u) v dst src shift i a b Ar I
(slot_memory s (dec_clock u) src i a Mem Src) (slot_memory s (dec_clock u) dst (shift+i) b Mem Dst) ltac:(lia) Body). }
destruct (submul_routine_fold n P s t ret ltac:(lia) Db Start Step Run) as (last & [_ Preserved] & End).
exact(eq_trans End Preserved).
Qed.
End Qz4dd.

Module Qz4de.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qzfe Qzff Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz115 Qz109 Qzd6 Qzdb Qzda.
Import Qz116 Qz5 Qz3 Qzdd Qz48 Qz101.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qzdb Qzdc Qz102 Qz10b Qz100 Qzd9.
Import Qz117 Qz109.
Import Qz118 Qz11b Qz10a Qz11c.
Import Qz11a Qz11d Qz108.
Import Qz11e Qzea Qz119.
Import Qzd0 Qz11f Qz120 Qze8 Qze9.
Import Qz1c Qz121 Qz122 Qz82 Qz55 Qz40 Qz124 Qz41 Qz56.
Import Qz125 Qz129 Qz128.
Import Qz12a Qz68 Qz26.
Import Qz4d Qz12b Qz42 Qzf0 Qz73.
Import Qz12c Qz4a.
Import Qzc9 Qz12d Qz131 Qz132 Qz6e Qz6d Qz130 Qz12e.
Import byte alignment.
Import Qz134 Qz135.
Import Qz136.

Import Qz137 Qz8f.
Import Qz138 Qz51.
Import Qz4d3 Qz4d2 Qz4cf Qz4d0 Qz4ce Qzd7.
Import Qz4d4.
Import Qz4d5 Qz139.
Import Qz21e Qz4d6.
Import Qz4d7.
Import Qz4d8 Qz146 Qz21d Qz7f Qzc Qz10 Qzcb Qz18.
Import Qz4d9 Qz4dd.
Lemma zero_division_tail {F} (s t:state 64 F) dst src d n:
code s=guest_table ->has_word s (strlit "r0") dst ->has_word s (strlit "r1") src ->
has_word s (strlit "d0") (n2w d) ->has_word s (strlit "d1") (n2w n) ->n<=d<13 ->
local_number s (strlit "cf") 0 -> accessible_coefficients s dst ->
~empty_slot s dst d -> zero_suffix s dst (d+1) ->evaluate(division_tail,s)=(None,t) ->
memory t=memory s /\locals t=locals s.
Proof.
intros C D S D0 D1 Bounds Q Access NZ High End.
destruct(seq_done _ _ _ _ End) as (u & Sub & Deg).
destruct(submul_call_entry s u dst src d n 0 C D S D0 D1 (proj1 Bounds) Q Sub) as (ent & fin & ret & Args & Db & Me & R & Mu & Loc).
assert(P:memory fin=memory ent).
{ apply(zero_submul_memory_return ent fin dst src (d-n) n ret Args Db ltac:(lia));[|exact R].
intros j J;destruct(arbitrary_slot ent src j) as [a A];destruct(arbitrary_slot ent dst (d-n+j)) as [b B];exists a,b;auto. }
assert(M:memory u=memory s) by (rewrite Mu,P,Me;reflexivity).
assert(Au:accessible_coefficients u dst).
{ destruct(evaluate_invariants _ _ _ _ Sub) as [Dom _];unfold accessible_coefficients in *;rewrite Dom;exact Access. }
assert(Du:has_word u (strlit "r0") dst) by(unfold has_word;rewrite Loc;exact D).
destruct(assigned_degree u t _ dst (eq_trans(evaluate_code_invariant _ _ _ _ Sub) C) Du Au Deg) as (v & Slots & Mt & Know).
rewrite Loc in Slots;split;[exact(eq_trans Mt M)|].
destruct(arbitrary_slot s dst d) as [x X];assert(Xu:slot_number u dst d x) by(apply(slot_memory s);assumption).
assert(HighU:zero_suffix u dst (d+1)) by(unfold zero_suffix,coefficient_cell in *;rewrite M;exact High).
destruct(scan_full_leading u t dst d v x (proj2 Bounds) Xu HighU Know Mt) as [[Z _]|[_ ->]].
- exfalso;apply NZ;exact(proj2(numbered_slot_empty s dst d x X) Z).
- rewrite Slots;apply fmap_eq_flookup;intros key;rewrite FLOOKUP_UPDATE;destruct(decide _) as [Same|Diff];[subst key;symmetry;exact D0|reflexivity].
Qed.
End Qz4de.

Module Qz4df.
Import Base Classical.
Import string.
Import finite_map.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz55 Qz56.
Open Scope N_scope.
Import Qz54.
Definition ambient {F} (s:state 64 F):=(globals s,ffi s,top_addr s).
Definition ambient_preserved {F} (p:prog 64):=forall(s t:state 64 F) r,code s=guest_table ->
evaluate(p,s)=(r,t) ->ambient t=ambient s.
Definition ambient_call {F} f:=forall (vs:list(v 64)) pc ls sh,lookup_code guest_table f vs=Some(pc,(ls,sh)) ->@ambient_preserved F pc.
Definition ambient_env {F} allow:=forall f,allow f=true ->@ambient_call F f.
Definition ambient_atom(p:prog 64):=match p with
|Skip|Assign Local _ _|Store _ _|Store32 _ _|StoreByte _ _|panLang.Break|panLang.Continue|panLang.Return _|Raise _ _=>true|_=>false end.
Local Opaque evaluate guest_table.
Lemma atomic_ambient {F} p:ambient_atom p=true ->@ambient_preserved F p.
Proof.
destruct p;intro H;cbn [ambient_atom] in H;try discriminate H;
try match type of H with (match ?k with Local=>_ | Global=>_ end)=_=>destruct k;try discriminate H end;
intros s t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
repeat first [solve[injection E as <- <-;reflexivity]|match type of E with context[match ?x with _=>_ end]=>destruct x end].
Qed.
Fixpoint ambient_check (allow:mlstring->bool) (p:prog 64) :=
match p with
| panLang.Primitive _ _ _=>true
| panLang.Call (Some(None,None)) f _|panLang.Call None f _|panLang.Call (Some(Some(Local,_),None)) f _=>allow f
| Seq p q | If _ p q=>ambient_check allow p && ambient_check allow q
| Dec _ _ _ p|While _ p=>ambient_check allow p
| DecCall _ _ f _ p=>allow f && ambient_check allow p
| _=>ambient_atom p end.
Lemma ambient_check_sound {F} allow (env:@ambient_env F allow) p :
ambient_check allow p=true -> @ambient_preserved F p.
Proof.
induction p;try solve [apply atomic_ambient].
all:cbn [ambient_check];intros A st t r C E.
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval st e);[destruct (bool_decide _)|];try solve [injection E as <- <-;reflexivity].
destruct (evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;exact (IHp A (set_locals _ st) _ _ C B).
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (extra.OPT_MMAP _ _);[destruct (pan_primop _ _);[destruct (is_valid_value _ _ _ _)|]|];injection E as <- <-;reflexivity.
- apply Bool.andb_true_iff in A as [P Q];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p1,st)) as [o u] eqn:B;pose proof (IHp1 P _ _ _ C B) as D;destruct o;[injection E as <- <-;exact D|].
rewrite (IHp2 Q _ _ _ (eq_trans (evaluate_code_invariant _ _ _ _ B) C) E);exact D.
- apply Bool.andb_true_iff in A as [P Q];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval st e) as [[[w]| | ]|];try solve [injection E as <- <-;reflexivity].
destruct (negb _);[exact (IHp1 P _ _ _ C E)|exact (IHp2 Q _ _ _ C E)].
- exact (@while_preserves_observation F _ ambient _ _ (IHp A) _ _ _ C E).
- destruct o as [[[[kind key]|] [handler|]]|];try destruct kind;try discriminate A.
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (extra.OPT_MMAP _ _) as [vs|];[|injection E as <- <-;reflexivity].
all:rewrite C in E;destruct (lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
all:destruct (clock st=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
all:destruct (evaluate(b,_)) as [o u] eqn:B;pose proof (env _ A _ _ _ _ L (set_locals ls (dec_clock st)) _ _ C B) as D.
all:destruct o as [res|];[destruct res|];try solve [injection E as <- <-;exact D].
all:destruct (negb _);try destruct (is_valid_value _ _ _ _);injection E as <- <-;exact D.
- apply Bool.andb_true_iff in A as [P Q];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|];[|injection E as <- <-;reflexivity].
rewrite C in E;destruct (lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct (clock st=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [o u] eqn:B;pose proof (env _ P _ _ _ _ L (set_locals ls (dec_clock st)) _ _ C B) as D.
destruct o as [res|];[destruct res|];try solve [injection E as <- <-;exact D].
destruct (_ && _)%bool;[|injection E as <- <-;exact D];destruct (evaluate(p,_)) as [z y] eqn:Y;injection E as <- <-.
exact (eq_trans (IHp Q (set_var m v (set_locals (locals st) u)) _ _ (eq_trans (evaluate_code_invariant _ _ _ _ B) C) Y) D).
Qed.
Fixpoint ambient_routine (depth:nat) name :=
match depth with O=>false|S k=> match FLOOKUP guest_table name with
|Some(_,(p,_))=>ambient_check (ambient_routine k) p|None=>false end end.
Theorem ambient_routines_sound {F} k : @ambient_env F (ambient_routine k).
Proof.
induction k as [|k IH];intros f Safe;[discriminate Safe|];cbn [ambient_routine] in Safe.
destruct (FLOOKUP guest_table f) as [[args [p sh]]|] eqn:D;[|discriminate Safe].
intros vs q ls shape Look;unfold lookup_code in Look;rewrite D in Look;destruct (_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
exact (ambient_check_sound _ IH _ Safe).
Qed.
Import Qz139.
Lemma division_ambient {F}:@ambient_preserved F division_iteration.
Proof. apply(ambient_check_sound _ (ambient_routines_sound 10));vm_compute;reflexivity. Qed.
End Qz4df.

Module Qz4e0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qzfe Qzff Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz115 Qz109 Qzd6 Qzdb Qzda.
Import Qz116 Qz5 Qz3 Qzdd Qz48 Qz101.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qzdb Qzdc Qz102 Qz10b Qz100 Qzd9.
Import Qz117 Qz109.
Import Qz118 Qz11b Qz10a Qz11c.
Import Qz11a Qz11d Qz108.
Import Qz11e Qzea Qz119.
Import Qzd0 Qz11f Qz120 Qze8 Qze9.
Import Qz1c Qz121 Qz122 Qz82 Qz55 Qz40 Qz124 Qz41 Qz56.
Import Qz125 Qz129 Qz128.
Import Qz12a Qz68 Qz26.
Import Qz4d Qz12b Qz42 Qzf0 Qz73.
Import Qz12c Qz4a.
Import Qzc9 Qz12d Qz131 Qz132 Qz6e Qz6d Qz130 Qz12e.
Import byte alignment.
Import Qz134 Qz135.
Import Qz136.

Import Qz137 Qz8f.
Import Qz138 Qz51.
Import Qz4d3 Qz4d2 Qz4cf Qz4d0 Qz4ce Qzd7.
Import Qz4d4.
Import Qz4d5 Qz139.
Import Qz21e Qz4d6.
Import Qz4d7.
Import Qz4d8 Qz146 Qz21d Qz7f Qzc Qz10 Qzcb Qz18.
Import Qz4d9 Qz4dd.
Import Qz14b Qz4df.
Lemma zero_quotient_store {F} (s t:state 64 F) qb d n cf:
has_word s(strlit "q") qb ->has_word s(strlit "d0")(n2w d) ->has_word s(strlit "d1")(n2w n) ->
n<=d<13 ->FLOOKUP(locals s)(strlit "cf")=Some cf ->number cf 0 ->
evaluate(panLang.Store quotient_address (Var Local(strlit "cf")),s)=(None,t) ->
slot_number t qb (d-n) 0 /\ (empty_slot s qb (d-n) -> memory t=memory s).
Proof.
intros Q D Nn Bound V Num Store.
assert(Sub:(n2w d-n2w n:word 64)%w=n2w(d-n)).
{ replace d with ((d-n)+n) at 1 by lia;rewrite <-word_add_n2w;stack_removeProof.wring. }
assert(At:eval s quotient_address=Some(ValWord(qb+n2w(32*(d-n)))%w)).
{ cbn [quotient_address difference_expr eval extra.OPT_MMAP];rewrite Q,D,Nn.
change (Some(ValWord(qb+(((n2w d-n2w n)*n2w 32)+n2w 0))%w)=Some(ValWord(qb+n2w(32*(d-n)))%w));rewrite Sub,(proj1 WORD_ADD_0),word_mul_n2w,N.mul_comm;reflexivity. }
split;[exact(stored_slot_number s t quotient_address (Var Local(strlit "cf")) qb (d-n) 0 cf ltac:(lia) At V Num Store)|intro Empty].
destruct Num as (a & b & c & e & -> & Val);pose proof(zero_quad_digits a b c e Val) as Zero;injection Zero as -> -> -> ->.
apply functional_extensionality;intro addr;rewrite(store_coefficient_effect s t quotient_address (Var Local(strlit "cf")) qb _ _ _ _ _ At V Store addr).
set(slot:=d-n) in *;cbn [limb_writes written_value];repeat rewrite <-N.add_assoc.
pose proof(Empty 0 ltac:(lia)) as A;pose proof(Empty 1 ltac:(lia)) as B;pose proof(Empty 2 ltac:(lia)) as C;pose proof(Empty 3 ltac:(lia)) as H.
unfold coefficient_cell in A,B,C,H;rewrite N.add_0_r in A;change(8*1) with 8 in B;change(8*2) with 16 in C;change(8*3) with 24 in H.
repeat match goal with |-context[if decide ?P then _ else _]=>destruct(decide P) end;subst;try congruence.
all:symmetry;assumption.
Qed.
Lemma ambient_recover {F} p (s t:state 64 F):@ambient_preserved F p ->code s=guest_table ->
evaluate(p,s)=(None,t) ->locals t=locals s ->memory t=memory s ->t=set_clock(clock t)s.
Proof.
intros A C Run Loc Mem;pose proof(A s t None C Run) as Ambient;destruct(evaluate_invariants _ _ _ _ Run) as (Dom & Sh & Be & E & Base & Struct & Code & _).
destruct s,t;unfold ambient in Ambient;cbn in *;injection Ambient;intros;subst;reflexivity.
Qed.
End Qz4e0.

Module Qz4e1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qzfe Qzff Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz115 Qz109 Qzd6 Qzdb Qzda.
Import Qz116 Qz5 Qz3 Qzdd Qz48 Qz101.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qzdb Qzdc Qz102 Qz10b Qz100 Qzd9.
Import Qz117 Qz109.
Import Qz118 Qz11b Qz10a Qz11c.
Import Qz11a Qz11d Qz108.
Import Qz11e Qzea Qz119.
Import Qzd0 Qz11f Qz120 Qze8 Qze9.
Import Qz1c Qz121 Qz122 Qz82 Qz55 Qz40 Qz124 Qz41 Qz56.
Import Qz125 Qz129 Qz128.
Import Qz12a Qz68 Qz26.
Import Qz4d Qz12b Qz42 Qzf0 Qz73.
Import Qz12c Qz4a.
Import Qzc9 Qz12d Qz131 Qz132 Qz6e Qz6d Qz130 Qz12e.
Import byte alignment.
Import Qz134 Qz135.
Import Qz136.

Import Qz137 Qz8f.
Import Qz138 Qz51.
Import Qz4d3 Qz4d2 Qz4cf Qz4d0 Qz4ce Qzd7.
Import Qz4d4.
Import Qz4d5 Qz139.
Import Qz4d7 Qz4d9 Qz4de Qz4e0 Qz14b Qz4df.
Theorem stalled_iteration_effect {F} (s t:state 64 F) dst src qb d n lead top inverse:
stalled_context s dst src qb d n lead top inverse ->n<=d<13 ->fq_inv_result lead inverse ->
array_disjoint qb dst ->leading_remainder top=top ->top<>0 ->
evaluate(division_iteration,s)=(None,t) ->
empty_slot t qb (d-n) /\ (empty_slot s qb (d-n) ->t=set_clock(clock t)s).
Proof.
intros (C & D & S & Q & D0 & D1 & Linv & Lead & Top & Access & High) Bound Inv Qd Fixed NZ E;pose proof E as Original.
assert(L:lead<montgomery_radix) by(destruct Lead as (a & b & c & e & <- & _);exact(limbs_below_modulus [a;b;c;e])).
assert(T:top<montgomery_radix) by(destruct Top as (a & b & c & e & <- & _);exact(limbs_below_modulus [a;b;c;e])).
destruct(inverse_leading_residue lead top inverse Inv T L) as (x & X & Xb & Cancel & Stuck);rewrite Fixed in Stuck.
destruct (normal_decl _ _ _ _ _ _ E) as (tv & u & Read & Bind & ->).
assert (Tn:number tv top).
{ apply (loaded_slot s (indexed_address (strlit "r0") (strlit "d0") 32) dst d top tv);[rewrite (indexed_eval _ _ _ _ _ 32 D D0);unfold indexed_word;rewrite word_mul_n2w,N.mul_comm;reflexivity|exact Top|exact Read]. }
set (st:=set_var (strlit "top") tv s) in *.
destruct (normal_bind _ _ _ _ _ _ _ Bind) as (vs & p & ls & sh & cf & z & fin & Args & Look & Mul & Tail & ->).
cbn [extra.OPT_MMAP eval st set_var set_locals locals] in Args;rewrite !FLOOKUP_UPDATE,Linv in Args;injection Args as <-.
pose proof(multiply_mixed_arguments st z top x p ls sh cf tv inverse Tn X (or_intror Xb) C Look Mul) as Cf.
assert (Mz:memory z=memory s).
{ change (code st) with (code s) in Look;rewrite C in Look;exact (f_equal fst ((proj1 (@fq_arithmetic_frames F)) _ _ _ _ Look (set_locals ls (dec_clock st)) z _ C Mul)). }
set (sc:=set_var (strlit "cf") cf (set_locals (locals st) z)) in *.
destruct (seq_done _ _ _ _ Tail) as (mid & Store & End).
assert (Inputs:has_word sc (strlit "q") qb /\ has_word sc (strlit "d0") (n2w d) /\ has_word sc (strlit "d1") (n2w n) /\ FLOOKUP(locals sc)(strlit "cf")=Some cf).
{ unfold has_word,sc,st;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Inputs as (Qc & Dc & Nc & Fc).
assert (Saved:=zero_quotient_store sc mid qb d n cf Qc Dc Nc Bound Fc ltac:(rewrite <-Stuck;exact Cf) Store).
assert (Same:forall base,array_disjoint qb base -> same_coefficients s mid base).
{ intros base Ab j k J K;rewrite (quotient_store_frame sc mid qb d n cf (bn_mul top x) Qc Dc Nc Bound Fc Cf Store base Ab j k J K).
unfold coefficient_cell;cbn [sc memory set_var set_locals];rewrite Mz;reflexivity. }
destruct (Qz51.store_keeps_bindings _ _ _ _ Store) as (Lm & Gm).
assert (Cm:code mid=guest_table) by exact (eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Mul) C)).
assert (Ac:accessible_coefficients mid dst).
{ destruct (evaluate_invariants _ _ _ _ Mul) as (Dm & _);destruct (evaluate_invariants _ _ _ _ Store) as (Ds & _).
unfold accessible_coefficients in *;rewrite Ds;change (memaddrs z=memaddrs s) in Dm;change (forall j k,j<13 -> k<4 -> let p:=(dst+n2w(32*j+8*k))%w in aligned 3 p=true /\ memaddrs z p);rewrite Dm;exact Access. }
assert (Slots:has_word mid (strlit "r0") dst /\ has_word mid (strlit "r1") src /\ has_word mid (strlit "d0") (n2w d) /\ has_word mid (strlit "d1") (n2w n) /\ local_number mid (strlit "cf") (bn_mul top x)).
{ unfold has_word,local_number;rewrite Lm;unfold sc,st;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists cf;auto. }
destruct Slots as (Md & Ms & M0 & M1 & Mn).

assert(Mn0:local_number mid (strlit "cf") 0) by(rewrite <-Stuck;exact Mn).
assert(Tmid:slot_number mid dst d top) by(exact(slot_cells_transfer s mid dst d top (fun k K=>Same dst Qd d k (proj2 Bound) K) Top)).
destruct(zero_division_tail mid fin dst src d n Cm Md Ms M0 M1 Bound Mn0 Ac
ltac:(intro Z;apply NZ;apply(numbered_slot_empty mid dst d top Tmid);exact Z)
(zero_transfer s mid dst (d+1) (Same dst Qd) High) End) as [SameMem SameLoc].
destruct Saved as [Cleared Id];split.
- apply(proj2(numbered_slot_empty _ _ _ _ (slot_memory mid fin qb (d-n) 0 SameMem Cleared)));reflexivity.
- intro Empty;apply(ambient_recover division_iteration s _ division_ambient C Original).
+ apply(undo_binding (strlit "top") tv);apply(undo_binding (strlit "cf") cf);rewrite SameLoc,Lm;reflexivity.
+ change(memory fin=memory s);rewrite SameMem,Id;[exact Mz|].
unfold empty_slot,coefficient_cell in *;cbn [sc set_var set_locals memory];rewrite Mz;exact Empty.
Qed.
End Qz4e1.

Module Qz4e2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qzfe Qzff Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz115 Qz109 Qzd6 Qzdb Qzda.
Import Qz116 Qz5 Qz3 Qzdd Qz48 Qz101.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qzdb Qzdc Qz102 Qz10b Qz100 Qzd9.
Import Qz117 Qz109.
Import Qz118 Qz11b Qz10a Qz11c.
Import Qz11a Qz11d Qz108.
Import Qz11e Qzea Qz119.
Import Qzd0 Qz11f Qz120 Qze8 Qze9.
Import Qz1c Qz121 Qz122 Qz82 Qz55 Qz40 Qz124 Qz41 Qz56.
Import Qz125 Qz129 Qz128.
Import Qz12a Qz68 Qz26.
Import Qz4d Qz12b Qz42 Qzf0 Qz73.
Import Qz12c Qz4a.
Import Qzc9 Qz12d Qz131 Qz132 Qz6e Qz6d Qz130 Qz12e.
Import byte alignment.
Import Qz134 Qz135.
Import Qz136.

Import Qz137 Qz8f.
Import Qz138 Qz51.
Import Qz4d3 Qz4d2 Qz4cf Qz4d0 Qz4ce Qzd7.
Import Qz4d4.
Import Qz4d5 Qz139.
Import Qz21e Qz4d6.
Import Qz4d9 Qz4d7 Qz4e1 Qz7f Qzc Qz10 Qzcb Qz18 Qz20 Qz21d Qz146.
Lemma division_reenter {F} (s u t:state 64 F) flag r:
eval s division_guard=Some(ValWord flag) ->flag<>n2w 0 ->0<clock s ->
evaluate(division_iteration,dec_clock s)=(None,u) ->evaluate(While division_guard division_iteration,s)=(r,t) ->
evaluate(While division_guard division_iteration,u)=(r,t).
Proof.
intros G NZ Clock Body Loop;rewrite evaluate_eqn in Loop;cbn [evaluate_body] in Loop;rewrite G in Loop;cbn [ValWord] in Loop.
destruct(bool_decide(flag=n2w 0)) eqn:Z;[apply bool_decide_spec in Z;contradiction|].
destruct(clock s=?0) eqn:L;[apply N.eqb_eq in L;lia|].
cbn [negb] in Loop;rewrite fix_clock_evaluate,Body in Loop;exact Loop.
Qed.
Lemma division_stay {F} (s u:state 64 F) dst src qb n lead inverse:
full_context s dst src qb n lead inverse ->evaluate(division_iteration,dec_clock s)=(None,u) ->
slot_number u src n lead ->full_context u dst src qb n lead inverse.
Proof.
intros (M & D & S & Q & D1 & Linv & L & Access) Run Lu;unfold full_context;split;[exact(mapped_preserved _ _ _ _ Run M)|].
repeat match goal with |- has_word _ ?key _ /\ _=>split;[unfold has_word;rewrite(framed_sound key division_iteration eq_refl _ _ _ Run Logic.I);assumption|] end.
split;[rewrite(framed_sound (strlit "linv") division_iteration eq_refl _ _ _ Run Logic.I);exact Linv|].
split;[exact Lu|];destruct(evaluate_invariants _ _ _ _ Run) as [Dom _];unfold accessible_coefficients in *;rewrite Dom;exact Access.
Qed.
Definition division_phase {F} (s:state 64 F) dst qb n fuel:=
(exists j,division_index s dst j /\fuel=j+2) \/
exists d top,n<=d<13 /\has_word s (strlit "d0")(n2w d) /\zero_suffix s dst (d+1) /\
slot_number s dst d top /\leading_remainder top=top /\top<>0 /\
(fuel=2 \/ (fuel=1 /\empty_slot s qb (d-n))).
Lemma full_division_budget {F} (s:state 64 F) dst src qb n lead inverse fuel body:
(forall st:state 64 F,mapped st -> has_word st (strlit "d1") (n2w n) -> Qzcb.work_at st division_iteration body) ->
n<13 ->fq_inv_result lead inverse ->array_disjoint dst src ->array_disjoint qb dst ->array_disjoint qb src ->
full_context s dst src qb n lead inverse ->division_index s dst fuel ->
Qzcb.work_at s (While division_guard division_iteration)
(let g:=statement_steps(While division_guard division_iteration) in g+(g+body)*15).
Proof.
intros Paid Ncap Inv Apart Qd Qs Start Index r t k E Ok W.
set(P:=fun (u:state 64 F) j=>full_context u dst src qb n lead inverse /\division_phase u dst qb n j /\evaluate(While division_guard division_iteration,u)=(r,t)).
assert(Max:fuel<=13) by(destruct Index as [[-> _]|(d & D & -> & _)];lia).
eapply N.le_trans with(m:=statement_steps(While division_guard division_iteration)+(statement_steps(While division_guard division_iteration)+body)*(fuel+2)).
2:{ set(g:=statement_steps(While division_guard division_iteration));change(g+(g+body)*(fuel+2)<=g+(g+body)*15);nia. }
eapply(ranked_fine_work statement_steps division_guard division_iteration P body);[|split;[exact Start|split;[left;exists fuel;auto|exact E]]|exact E|exact Ok|exact W].
intros st j flag res u (Ctx & Phase & Loop) G NZ Cl Run Nt.
destruct Ctx as (M & D & S & Q & D1 & Linv & L & Acc).
assert(Ctx:full_context st dst src qb n lead inverse) by (unfold full_context;repeat first [assumption|split]).
split;[intros h H;exact(Paid (dec_clock st) M D1 res u h Run Nt H)|].
assert(Pos:0<j) by(destruct Phase as [(i & _ & ->)|(d & a & _ & _ & _ & _ & _ & _ & [->|[-> _]])];lia).
destruct res as [res|];[destruct res;try exact Pos;exfalso;exact(falls_through_sound division_iteration eq_refl (dec_clock st) u _ Run)|].
pose proof(division_reenter st u t flag r G NZ Cl Run Loop) as Again.
destruct Phase as [(i & Index' & ->)|(d & top & Bound & D0 & High & Top & Fixed & Nonzero & Reserve)].
- destruct(division_guard_taken st dst i n flag Ncap Index' D1 G NZ) as (d & Bound & -> & D0 & High).
destruct(arbitrary_slot st dst d) as (top & Top).
destruct(full_division_iteration (dec_clock st) u dst src qb d n lead top inverse (proj1 M) D S Q D0 D1 Linv Inv Bound L Top Apart Qd Qs Acc High Run)
as (v & Value & Lu & Tu & Hu & Cases & _).
pose proof(division_stay st u dst src qb n lead inverse Ctx Run Lu) as Stay.
destruct Cases as [[Z Cert]|[Ne ->]].
+ destruct Cert as [(-> & _)|(nd & Less & -> & _ & Above)].
* exists 2;split;[lia|split;[exact Stay|split;[left;exists 0;split;[left;auto|reflexivity]|exact Again]]].
* exists(nd+1+2);split;[lia|split;[exact Stay|split;[left;exists(nd+1);split;[right;exists nd;repeat split;try assumption;lia|reflexivity]|exact Again]]].
+ exists 2;split;[lia|split;[exact Stay|split;[right;exists d,(leading_remainder top);repeat first [assumption|exact(leading_remainder_fixed top)|left;reflexivity|split]|exact Again]]].
- assert(Context:stalled_context (dec_clock st) dst src qb d n lead top inverse) by(unfold stalled_context;repeat first [assumption|exact(proj1 M)|split]).
destruct(stalled_iteration_effect (dec_clock st) u dst src qb d n lead top inverse Context Bound Inv Qd Fixed Nonzero Run) as [Cleared Same].
destruct Reserve as [->|[-> Empty]].
+ destruct(full_division_iteration (dec_clock st) u dst src qb d n lead top inverse (proj1 M) D S Q D0 D1 Linv Inv Bound L Top Apart Qd Qs Acc High Run)
as (v & Value & Lu & Tu & Hu & Cases & _).
rewrite Fixed in Tu,Cases;destruct Cases as [[Z _]|[_ ->]];[contradiction|].
exists 1;split;[lia|split;[exact(division_stay st u dst src qb n lead inverse Ctx Run Lu)|split;[right;exists d,top;repeat first [assumption|right;split;[reflexivity|assumption]|split]|exact Again]]].
+ exfalso;apply Ok;assert(U:u=set_clock(clock u) st) by(specialize(Same Empty);rewrite Same at 1;destruct st;reflexivity).
assert(Sm:clock u<clock st) by(pose proof(evaluate_clock _ _ _ _ Run) as H;cbn [dec_clock set_clock clock] in H;lia).
apply(clock_cycle (While division_guard division_iteration) st (clock u) r t Sm Loop);rewrite <-U;exact Again.
Qed.

Definition full_division_price:=option_map (fun b=>let g:=statement_steps(While division_guard division_iteration) in g+(g+b)*15) bounded_body_quote.
Theorem full_division_price_sound {F} (s:state 64 F) dst src qb n lead inverse fuel price:
full_division_price=Some price ->n<13 ->fq_inv_result lead inverse ->array_disjoint dst src ->array_disjoint qb dst ->array_disjoint qb src ->
full_context s dst src qb n lead inverse ->division_index s dst fuel ->
Qzcb.work_at s (While division_guard division_iteration) price.
Proof.
unfold full_division_price;destruct bounded_body_quote as [b|] eqn:B;[|discriminate];intros [= <-] Cap.
apply full_division_budget;[intros st M D;exact(bounded_division_body st n b B Cap M D)|exact Cap].
Qed.
Example reflected_full_division:full_division_price=Some 913789.
Proof. vm_compute;reflexivity. Qed.
End Qz4e2.

Module Qz4e3.
Import Base.
Import finite_map.
Import string.
Import words.
Import mlstring.
Import panSem.
Import Qz21f Qz139 Qz146 Qz21d Qz138 Qz137 Qz129 Qz12d Qzfe Qz145 Qzc7 Qzb7 Qz80 Qzc Qz7f Qzcd Qzcb Qz1.
Open Scope N_scope.
Import Qz4d9 Qz4e2 Qz220 Qz194 Qz21b Qz21a.
Definition rotation_updates:=match rotate_after_division with panLang.Seq _ p=>p|_=>panLang.Skip end.
Definition full_rotation_price:=match literal_scan_site temporary_copy,counted_quote(normal_lookup scalar_table) 2 rotation_updates with
|Some a,Some b=>Some(1+(a+b))|_,_=>None end.
Example reflected_full_rotation:full_rotation_price=Some 42786813772655.
Proof. vm_compute;reflexivity. Qed.
Lemma full_rotation_work {F} price: full_rotation_price=Some price ->@fine_budget F statement_steps rotate_after_division price.
Proof.
unfold full_rotation_price;destruct(literal_scan_site temporary_copy) as [a|] eqn:A;[|discriminate].
destruct(counted_quote(normal_lookup scalar_table) 2 rotation_updates) as [b|] eqn:B;[|discriminate].
intros [= <-] s r t k M.
exact(sequence_work_at temporary_copy rotation_updates a b s M
(fun res u h=>literal_scan_site_sound temporary_copy a A s res u h M)
(@counted_quote_sound F (normal_lookup scalar_table) 2 scalar_table_sound rotation_updates b B) r t k).
Qed.
Theorem full_reduce_rotate_work {F} (s:state 64 F) a b qb n lead inv v:
n<13 ->fq_inv_result lead inv ->array_disjoint a b ->array_disjoint qb a ->array_disjoint qb b ->
full_context s a b qb n lead inv ->FLOOKUP(locals s)(strlit "d0")=Some v ->degree_certificate s a 13 v ->
work_at s reduce_then_rotate 42786814686445.
Proof.
intros N Inv AB QA QB Ctx Slot Cert;destruct(division_start_index s a v Slot Cert) as [fuel Index].
apply(sequence_work_at (panLang.While division_guard division_iteration) rotate_after_division 913789 42786813772655 s (proj1 Ctx)).
- exact(full_division_price_sound s a b qb n lead inv fuel 913789 reflected_full_division N Inv AB QA QB Ctx Index).
- exact(@full_rotation_work F _ reflected_full_rotation).
Qed.
End Qz4e3.

Module Qz4e4.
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
Import Qz4dc Qz4db Qz4e3 Qz4da Qz4d9 Qz2fd.
Lemma full_rotation_degree {F} (s t:state 64 F) n:full_rotation_inputs s n ->
evaluate(reduce_then_rotate,s)=(None,t) ->divisor_rank t<=n.
Proof.
intros (a & b & qb & x & y & tmp & lead & inv & v & N & Inv & AB & QA & QB & C & D & V & X & Y & T & Rt & Ra & Sep) E.
destruct(Qz1c.seq_done _ _ _ _ E) as (u & Div & Rot).
destruct(full_division_exit _ _ _ _ _ _ _ _ _ N Inv AB QA QB C D V Div)
as ((M & A & B & _) & val & _ & Rem).
assert(P:has_word u (strlit "s0") x /\has_word u (strlit "s1") y /\has_word u (strlit "tmp") tmp).
{ unfold has_word;repeat split;match goal with |-FLOOKUP _ ?key=_ =>rewrite(framed_sound key (While division_guard division_iteration) eq_refl _ _ _ Div Logic.I);assumption end. }
destruct P as (Xu & Yu & Tu).
destruct(euclid_rotation_result u t a b x y tmp (proj1 M) A B Xu Yu Tu Rt Rot)
as (_ & Next & _ & _ & _ & Cells).
unfold divisor_rank;rewrite Next;change(polynomial_rank t a<=n).
rewrite(rank_stable u t a (Cells a Ra Sep));exact(certified_remainder_rank _ _ _ _ Rem).
Qed.
Theorem full_array_pass_decreases {F} (s t:state 64 F) r:
mapped s ->full_pass_arrays s ->evaluate(euclid_pass,s)=(r,t) ->
(r=None \/ r=Some panSem.Continue) ->divisor_rank t<divisor_rank s.
Proof.
intros M Arrays E [->| ->];[|exfalso;exact(pass_cont_free _ _ _ E)].
destruct(pass_rotation_run _ _ _ _ (reached_root euclid_pass s) E) as (u & last & Path & _ & Rot & End).
destruct(full_pass_rotation _ _ M Arrays Path) as (n & Inputs).
pose proof(full_rotation_degree _ _ _ Inputs Rot) as Bound.
destruct Inputs as (a & b & qb & x & y & tmp & lead & inv & v & N & _ & _ & _ & _ & (_ & _ & _ & _ & D1 & _) & _).
destruct Arrays as (a0 & b0 & qb0 & x0 & y0 & tmp0 & _ & B & _ & _ & _ & _ & _ & Acc & _).
pose proof(scanned_pass_degree s u b0 n (proj1 M) B Acc N D1 Path);lia.
Qed.
Import Qz2fc Qz220.
Local Opaque euclid_pass reduce_then_rotate normal_lookup scalar_table source_work evaluate.
Lemma full_array_pass_work {F} (s t:state 64 F) r k:mapped s ->full_pass_arrays s ->
evaluate(euclid_pass,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps euclid_pass s=Some k ->k<=pass_cost.
Proof.
intros M Arrays E Good W.
pose proof(@normal_quote_sound F _ scalar_table_sound _ _ reflected_prefix) as Prefix.
destruct(cut_or_visit _ _ _ _ inverse_normal_tail s) as [[BE BW]|(u & Path)].
- pose proof(Prefix _ _ _ _ M (eq_trans BE E) Good (eq_trans BW W));unfold pass_cost,prefix_cost in *;lia.
- destruct(path_result _ _ _ _ _ Path _ _ E) as (last & Run).
destruct(source_work_total statement_steps reduce_then_rotate u) as (j & J).
destruct(prefix_work_split _ _ _ _ _ Path _ _ W J) as (z & i & PE & PW & Eq).
pose proof(Prefix _ _ _ _ M PE ltac:(discriminate) PW) as Paid.
destruct(full_pass_rotation _ _ M Arrays Path) as (n & Inputs).
destruct Inputs as (a & b & qb & x & y & tmp & lead & inv & v & Small & Inv & AB & QA & QB & C & D & Deg & _).
pose proof(full_reduce_rotate_work u a b qb n lead inv v Small Inv AB QA QB C D Deg r last j Run Good J) as Suffix.
unfold pass_cost,prefix_cost in *;lia.
Qed.
Import Qz2ad.
End Qz4e4.

Module Qz4e5.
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
Import Qz2ac Qz2ff Qz4dc Qz4e4.
Record full_workspace {F} (s:state 64 F) (a b qb x y tmp:word 64):Prop:={
workspace_r0:has_word s (strlit "r0") a;workspace_r1:has_word s (strlit "r1") b;
workspace_q:has_word s (strlit "q") qb;workspace_s0:has_word s (strlit "s0") x;
workspace_s1:has_word s (strlit "s1") y;workspace_tmp:has_word s (strlit "tmp") tmp;
workspace_a_read:accessible_coefficients s a;workspace_b_read:accessible_coefficients s b;
workspace_q_aligned:aligned 3 qb;workspace_q_limit:w2n qb+416<=dimword 64;
workspace_a_limit:w2n a+416<dimword 64;workspace_b_limit:w2n b+416<dimword 64;
workspace_q_a:separated_ranges qb a;workspace_q_b:separated_ranges qb b;workspace_a_b:separated_ranges a b;
workspace_s0_layout:inverse_scratch a b x;workspace_s1_layout:inverse_scratch a b y;workspace_tmp_layout:inverse_scratch a b tmp}.
Definition installed_full_workspace {F} (s:state 64 F):=exists a b qb x y tmp,full_workspace s a b qb x y tmp.
Lemma full_workspace_arrays {F} (s:state 64 F):installed_full_workspace s -> full_pass_arrays s.
Proof.
intros (a & b & qb & x & y & tmp & [A B Q X Y T Aa Ab Al Rq Ar Br Qa Qb AB Sx Sy [Tr [Sa Sb]]]).
exists a,b,qb,x,y,tmp;repeat first[assumption|split].
Qed.
Local Opaque euclid_pass reduce_then_rotate evaluate guest_table.
Lemma full_rotated_operands {F} (s t:state 64 F) a b qb x y tmp:
mapped s ->has_word s (strlit "r0") a ->has_word s (strlit "r1") b ->
has_word s (strlit "q") qb ->has_word s (strlit "s0") x ->has_word s (strlit "s1") y ->has_word s (strlit "tmp") tmp ->
w2n tmp+416<dimword 64 -> evaluate(reduce_then_rotate,s)=(None,t) ->
has_word t (strlit "r0") b /\has_word t (strlit "r1") a /\has_word t (strlit "q") qb /\
has_word t (strlit "s0") y /\has_word t (strlit "s1") tmp /\has_word t (strlit "tmp") x.
Proof.
intros Map A B Q X Y T Tr Run;destruct(Qz1c.seq_done _ _ _ _ Run) as (mid & Div & Rot).
assert(Keep:forall key,framed key (While division_guard division_iteration)=true ->FLOOKUP(locals mid)key=FLOOKUP(locals s)key)
by(intros;apply(framed_sound _ _ H _ _ _ Div Logic.I)).
assert(Keys:has_word mid (strlit "r0") a /\has_word mid(strlit "r1") b /\has_word mid(strlit "s0") x /\has_word mid(strlit "s1") y /\has_word mid(strlit "tmp") tmp)
by(unfold has_word;repeat split;rewrite Keep by reflexivity;assumption).
destruct Keys as (Am & Bm & Xm & Ym & Tm).
destruct(euclid_rotation_result mid t a b x y tmp (eq_trans(evaluate_code_invariant _ _ _ _ Div)(proj1 Map)) Am Bm Xm Ym Tm Tr Rot) as (At & Bt & Xt & Yt & Tt & _).
assert(Qt:has_word t (strlit "q") qb) by(unfold has_word;rewrite(framed_sound (strlit "q") reduce_then_rotate eq_refl _ _ _ Run Logic.I);exact Q).
auto 8.
Qed.
Theorem full_workspace_after_pass {F} (s t:state 64 F) a b qb x y tmp:
mapped s ->full_workspace s a b qb x y tmp ->evaluate(euclid_pass,s)=(None,t) ->
full_workspace t b a qb y tmp x.
Proof.
intros M Workspace Run.
destruct Workspace as [A B Q X Y T Aa Ab Al Rq Ar Br Qa Qb AB Sx Sy St].
destruct(pass_rotation_run _ _ _ _ (reached_root euclid_pass s) Run) as (u & last & Path & Here & Rot & _).
assert(Registers:forall key,In key workspace_keys ->
FLOOKUP(locals u)key=FLOOKUP(locals s)key /\FLOOKUP(locals t)key=FLOOKUP(locals last)key /\memory t=memory last)
by (intros key In;exact(pass_registers s t u last key In Path Run Rot)).
assert(Enter:forall key w,In key workspace_keys ->has_word s key w ->has_word u key w)
by (intros key w In;unfold has_word;rewrite(proj1(Registers key In));trivial).
assert(Exit:forall key w,In key workspace_keys ->has_word last key w ->has_word t key w)
by (intros key w In;unfold has_word;rewrite(proj1(proj2(Registers key In)));trivial).
Ltac workspace_key := cbn [workspace_keys List.map In];auto 7.
destruct(full_rotated_operands u last a b qb x y tmp (path_mapped _ _ _ _ M Here)
(Enter (strlit "r0") _ ltac:(workspace_key) A) (Enter (strlit "r1") _ ltac:(workspace_key) B) (Enter (strlit "q") _ ltac:(workspace_key) Q)
(Enter (strlit "s0") _ ltac:(workspace_key) X) (Enter (strlit "s1") _ ltac:(workspace_key) Y) (Enter (strlit "tmp") _ ltac:(workspace_key) T) (proj1 St) Rot)
as (At & Bt & Qt & Xt & Yt & Tt).
pose proof(proj2(proj2(Registers (strlit "r0") ltac:(workspace_key)))) as Mem.
assert(Cells:forall base,stable_coefficients last t base) by (intros base j k J K;unfold coefficient_cell;rewrite Mem;reflexivity).
pose proof(proj1(evaluate_invariants _ _ _ _ Run)) as Dom.
constructor;try assumption;try solve[eapply Exit;[workspace_key|assumption]].
- unfold accessible_coefficients;rewrite Dom;exact Ab.
- unfold accessible_coefficients;rewrite Dom;exact Aa.
- unfold separated_ranges in *;tauto.
- apply scratch_swapped;exact Sy.
- apply scratch_swapped;exact St.
- apply scratch_swapped;exact Sx.
Qed.
End Qz4e5.

Module Qz4e6.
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
Import Qz1c0 Qz2f7 Qz2f5 Qz300 Qz1bf Qz302 Qz303 Qz8f Qz4a Qza1.
Import alignment.
Import Qz304 Qzfd Qz9d.
Import Qz300 Qz2f9 Qz51.
Local Opaque inverse_driver.
Lemma initialization_step {F} (target:prog 64) (s u:state 64 F) a b :inverse_driver_mark (Seq a b)=false ->
caller_path inverse_driver_mark target u (Seq a b) s ->
exists t,evaluate(a,s)=(None,t) /\ caller_path inverse_driver_mark target u b t.
Proof. intros Off P;inversion P;subst;try congruence;eauto. Qed.
End Qz4e6.

Module Qz4e7.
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
Import Qz2ff Qz2fc Qzfc Qz2ad Qz80 Qz11.
Import Qz4e5 Qz4dc Qz4e4 Qz302 Qz300 Qz303 Qz2f6 Qz2f5 Qz63 Qz301.
Import Parameters SourceSemantics.

Import alignment.
Import Qz16 Qz4e6 Qz2f7 Qz122 Qz51.
Lemma ordinary_aligned_cell hp:ordinaryDomain hp ->aligned 3 hp=true.
Proof.
intro Dom;apply pan_globalsProof.in_addresses in Dom as (i & E & B).
change (i<3888119741) in B;change(hp=(n2w sourceBase+n2w i*n2w 8)%w) in E.
apply aligned_iff;rewrite E,word_mul_n2w,word_add_n2w,w2n_n2w;change(((2701131776+i*8) mod 18446744073709551616) mod 8=0).
rewrite (N.mod_small (2701131776+i*8) 18446744073709551616) by lia;rewrite N.Div0.mod_add;reflexivity.
Qed.
Lemma first_modulus_access {F} (s t:state 64 F) hp a b c d:
mapped s ->has_word s (strlit "r0") hp ->evaluate(modulus_store 0 a b c d,s)=(None,t) ->ordinaryDomain hp.
Proof.
intros M Ptr Run;unfold modulus_store in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
change(eval s (modulus_address 0)) with (FLOOKUP(locals s)(strlit "r0")) in Run;rewrite Ptr in Run.
change(eval s (modulus_rhs a b c d)) with (Some(quad(n2w a)(n2w b)(n2w c)(n2w d))) in Run.
cbn [ValWord] in Run;destruct(mem_stores hp _ _ _) as [m|] eqn:Stores in Run;[|discriminate Run].
change(mem_stores hp [panSem.Word(n2w a);panSem.Word(n2w b);panSem.Word(n2w c);panSem.Word(n2w d)] (memaddrs s)(memory s)=Some m) in Stores.
cbn [mem_stores] in Stores;unfold mem_store at 1 in Stores;destruct(classical_dec _) as [Dom|Miss];[rewrite <-(proj2 M);exact Dom|discriminate Stores].
Qed.
Theorem initialized_base_access {F} (s u:state 64 F) hp:
mapped s ->has_word s(strlit "r0")hp ->
caller_path inverse_driver_mark inverse_driver u initialized_body s ->ordinaryDomain hp.
Proof.
intros M Hp P;rewrite actual_modulus_setup in P.
destruct(initialization_step _ _ _ first_clear _ eq_refl P) as (st & Clear & Path).
destruct(initialization_step _ _ _ (modulus_store 0 5544790254283102953 13698472384431417117 4628036095437277618 2762764518496934255) _ eq_refl Path) as (mid & Store & _).
apply(first_modulus_access st mid hp 5544790254283102953 13698472384431417117 4628036095437277618 2762764518496934255 (mapped_preserved _ _ _ _ Clear M));[|exact Store].
unfold has_word;rewrite(framed_sound (strlit "r0") first_clear eq_refl _ _ _ Clear Logic.I);exact Hp.
Qed.
End Qz4e7.

Module Qz4e8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Qz3 Qz1 Qzde Qz50 Qz51 Qz170 Qz67 Qz40 Qz18 Qz42 Qz4a.
Open Scope N_scope.
Definition writes_slot key off (p:prog 64):=match p with
|Store a (Const _)=>bool_decide(fixed_offset key a=Some off)|_=>false end.
Fixpoint constructor_writes key off (p:prog 64):=match p with
|Seq a b=>frame_statement a && (writes_slot key off a || (framed key a && constructor_writes key off b))
|DecCall name _ _ _ b=>negb(bool_decide(name=key)) && constructor_writes key off b
|_=>false end.
Local Opaque evaluate.
Lemma constructor_writes_sound {F} key off p:constructor_writes key off p=true ->
forall(s t:state 64 F) base ret,mapped s ->has_word s key base ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->ordinaryDomain(base+n2w off)%w.
Proof.
induction p;cbn [constructor_writes];try discriminate;intros H st t base ret M B Run.
- apply andb_true_iff in H as(A & H).
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st)) as[[r|]u] eqn:Left.
{ injection Run as -> ->;exfalso;exact(frame_statement_exit _ A _ _ _ Left). }
apply orb_true_iff in H as[Hit|Next].
+ destruct p1;try discriminate Hit;match type of Left with evaluate(Store _ ?v,_)=_=>destruct v;try discriminate Hit end.
apply bool_decide_spec in Hit;rewrite <-(proj2 M).
exact(proj1(stored_word st u e (Const w) _ w (fixed_address _ _ _ _ _ Hit B) eq_refl Left)).
+ apply andb_true_iff in Next as(Fr & Next);apply(IHp2 Next u t base ret (mapped_preserved _ _ _ _ Left M));[|exact Run].
unfold has_word;rewrite(framed_sound _ _ Fr _ _ _ Left Logic.I);exact B.
- apply andb_true_iff in H as(Diff & H);apply Bool.negb_true_iff in Diff .
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & b & ls & rt & val & z & last & _ & _ & Call & Tail & _).
lazymatch type of Tail with evaluate(_,?en)=_=>apply(IHp H en last base ret (mapped_preserved _ _ _ _ Call M));[|exact Tail] end.
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _) as[Eq|];[subst;match type of Diff with context[bool_decide ?P]=>assert(Yes:bool_decide P=true) by(apply bool_decide_spec;reflexivity);congruence end|exact B].
Qed.
Example constructor_required_stores:constructor_writes (strlit "e") 40 frame_constructor_tail=true /\
constructor_writes (strlit "e") 216 frame_constructor_tail=true.
Proof. split;reflexivity. Qed.
Import lemmas.
Import alignment.

Import Parameters.
Import Qz16 Qz4e7 Qzde Qzd4.
Definition handler_frame_cells (ev:word 64):=w2n ev+280<=dimword 64 /\
forall i,40<=i<=216 -> i mod 8=0 ->ordinaryDomain(ev+n2w i)%w.
Lemma constructor_cells ev:ordinaryDomain(ev+n2w 40)%w ->ordinaryDomain(ev+n2w 216)%w ->handler_frame_cells ev.
Proof.
intros First Last;destruct(ordinary_cell _ First) as(Low & _);destruct(ordinary_cell _ Last) as(_ & High).
assert(Room:w2n ev+280<=dimword 64).
{ destruct(ordinary_cell _ First) as(L & H);unfold word_add in L,H;rewrite !w2n_n2w in L,H.
change(sourceBase) with 2701131776 in L;change(heapEnd) with 33806089704 in H.
change(dimword 64) with 18446744073709551616 in *;change(40 mod 18446744073709551616) with 40 in L,H.
pose proof(w2n_lt ev) as Bound;change(dimword 64) with 18446744073709551616 in Bound.
destruct(N.lt_ge_cases(w2n ev+40)18446744073709551616);[rewrite N.mod_small in H by lia;lia|].
replace(w2n ev+40) with ((w2n ev+40-18446744073709551616)+1*18446744073709551616) in L by lia.
rewrite N.Div0.mod_add,N.mod_small in L by lia;lia. }
assert(A:forall i,i<=216 -> w2n(ev+n2w i)%w=w2n ev+i) by(intros;apply frame_slot_offset;lia).
pose proof(ordinary_aligned_cell _ First) as Al;apply aligned_iff in Al;change(w2n(ev+n2w 40)%w mod 8=0) in Al.
rewrite A in Al,Low,High by lia;change(2701131776<=w2n ev+40) in Low;change(w2n ev+216+8<=33806089704) in High.
split;[exact Room|intros i I M];unfold ordinaryDomain;apply pan_globalsProof.in_addresses;exists((w2n ev+i-sourceBase)/8);split.
- change((ev+n2w i)%w=(n2w sourceBase+n2w((w2n ev+i-sourceBase)/8)*n2w 8)%w).
rewrite word_mul_n2w,word_add_n2w;rewrite <-(n2w_w2n(ev+n2w i)%w) at 1;rewrite A by lia;f_equal;unfold sourceBase;lia.
- change((w2n ev+i-2701131776)/8<3888119741);lia.
Qed.
End Qz4e8.

Module Qz4e9.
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
Import Qz4cd Qz4e8.
Lemma read_constructor_mark {F}(s t:state 64 F) name key pc ls sh ret:
FLOOKUP(code s)name=Some([],(panLang.Return(Var Global key),One)) ->
lookup_code(code s)name []=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
globals t=globals s /\code t=code s /\FLOOKUP(globals s)key=Some ret.
Proof.
intros Fn Lookup Run;unfold lookup_code in Lookup;rewrite Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval set_locals globals dec_clock set_clock]in Run.
destruct(FLOOKUP(globals s)key)as[v|]eqn:Value in Run;[|discriminate Run].
destruct(_<=?_)in Run;[injection Run as <- <-;auto|discriminate Run].
Qed.
Theorem frame_new_stack_and_output {F} (s t:state 64 F) msg ret:
mapped s ->empty_word s ->has_word s(strlit "msg")msg ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists fp sp child base,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ret=ValWord child /\w2n child+280<=dimword 64 /\w2n fp<=w2n child /\(w2n fp<=w2n sp ->w2n child+280<=w2n sp) /\
w2n base+1024<=w2n child /\child_arena t base /\gas_cell t child 8=panSem.Word base /\gas_cell t child 16=panSem.Word(n2w 0) /\gas_cell t child 232=panSem.Word(n2w 32) /\gas_cell t child 128=panSem.Word(n2w 0).
Proof.
intros Map Empty Msg E;pose proof(proj1 Map) as C.
assert (SM:FLOOKUP (code s) (strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One))) by (rewrite C;vm_compute;reflexivity).
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & m & u & last & Args & Look & M & Tail & ->).
injection Args as <-;destruct(read_constructor_mark _ _ _ _ _ _ _ _ SM Look M)as(Gu & Cu & Smark).
destruct (returned_bind_state _ _ _ _ _ _ _ _ Tail) as (vs & pc' & ls' & sh' & m' & v & last' & Args & Look' & M' & Tail' & ->).
injection Args as <-.
lazymatch type of Look' with lookup_code (code ?st) _ _=_=>set (mid:=st) in Look' end.
assert (FM:FLOOKUP (code mid) (strlit "frame_mem_mark")=Some([],(panLang.Return(Var Global(strlit "frame_mem_ptr")),One))) by (change (code mid) with (code u);rewrite Cu,C;vm_compute;reflexivity).
destruct(read_constructor_mark mid _ _ _ _ _ _ _ FM Look' M')as(Gv & Cv & Fmark).
destruct (returned_bind_state _ _ _ _ _ _ _ _ Tail') as (vs & pc'' & ls'' & sh'' & ptr & z & last'' & Args & Look'' & Alloc & Rest & ->).
injection Args as <-;change (code v=code u) in Cv.
unfold lookup_code in Look'';change (code (set_var _ _ _)) with (code v) in Look'';rewrite Cv,Cu,C,scratch_lookup_sized in Look''.
destruct (_ && _)%bool in Look'';[injection Look'' as <- <- <-|discriminate Look''].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cz.
apply (scratch_sized_return (n2w 280) _ _ _) in Alloc;[|exact (eq_trans Cv (eq_trans Cu C))|reflexivity].
destruct Alloc as (sp & fp & S0 & F0 & Above & Room & -> & Mz & Gz).
change (globals v=globals u) in Gv.
cbn [set_var set_locals globals dec_clock set_clock] in S0,F0;rewrite Gv,Gu in S0,F0.
change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some m')in Fmark;rewrite Gu,F0 in Fmark;rewrite S0 in Smark;injection Fmark as <-;injection Smark as <-.
set (e:=scratch_base (n2w 280) sp) in *;change(w2n fp<=w2n sp ->w2n e+280<=w2n sp)in Room.
lazymatch type of Rest with evaluate(_,?st)=_=>set (entry:=st) in Rest end.
assert (Keys:has_word entry (strlit "e") e /\ has_word entry (strlit "msg") msg /\ has_word entry (strlit "stack_mark") sp /\ has_word entry (strlit "mem_mark") fp)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as (De & Sr & Stack & Mark).
assert (Al:aligned 3 e=true) by (unfold e,scratch_base;change (n2w 0-n2w 8:word 64)%w with ((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align).
assert (Ret:ret=ValWord e) by (eapply (returns_binding_sound _ _ frame_constructor_returns_allocation);[exact De|exact Rest]).
assert (A0:child_arena entry e).
{ exists fp,e;change (globals entry) with (globals z);rewrite Gz,!FLOOKUP_UPDATE;change (globals (set_locals _ (dec_clock _))) with (globals v);rewrite Gv,Gu;repeat split;try reflexivity;assumption || lia. }
assert(Ma:mapped entry) by(exact(mapped_backward _ _ _ _ Rest (mapped_preserved _ _ _ _ E Map))).
assert(Em:empty_word entry).
{ destruct Empty as [w W];exists w;change(globals entry) with (globals z);rewrite Gz,FLOOKUP_UPDATE;change(globals(set_locals _ (dec_clock _))) with (globals v);rewrite Gv,Gu;exact W. }
assert(Cells:handler_frame_cells e).
{ apply constructor_cells.
- exact(constructor_writes_sound _ _ _ (proj1 constructor_required_stores) entry last'' e ret Ma De Rest).
- exact(constructor_writes_sound _ _ _ (proj2 constructor_required_stores) entry last'' e ret Ma De Rest). }
destruct(initialized_operand_stack entry last'' e msg sp fp ret Ma Em A0 De Sr Stack Mark Al (proj1 Cells) Rest) as (base & Limit & FinalArena & Slot & Height & Cap & Output).
pose proof(proj1 Cells)as End;exists fp,sp,e,base;repeat split;assumption || reflexivity.
Qed.
End Qz4e9.

Module Qz4ea.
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

Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Local Opaque guest_table.

Import Qzde.

Import Qzf2 Qz2c3 Qz2c0 Qz18 Qz2b6 Qz1bf Qz2b7.
Import Qza1 Qz2c4 Qz2df.
Theorem frame_open_tail_below {F} (s t:state 64 F) child parent kind msg ceiling ret :
code s=guest_table -> child_arena s ceiling -> continuation_word s ->
has_word s (strlit "parent") parent -> has_word s (strlit "child") child ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(frame_open_tail,s)=(Some(panSem.Return ret),t) ->
(exists rec,FLOOKUP (globals t) (strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n ceiling /\child_arena t rec) /\
(forall a,w2n ceiling<=w2n a -> memory t a=memory s a).
Proof.
intros C (fp & sp & Fp & Sp & Order & Below) Prev P Ch K M E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rec & u & z & Args & L & Alloc & Tail & ->).
injection Args as <-.
unfold lookup_code in L;rewrite C,scratch_lookup_sized in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cu.
apply (scratch_sized_return (n2w 104) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as (p & lo & Hi & Low & OrderedRec & Room & -> & Mem & Gl).
change (FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord p)) in Hi;rewrite Sp in Hi;injection Hi as <-.
change (FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord lo)) in Low;rewrite Fp in Low;injection Low as <-.
specialize (Room Order);set (rec:=scratch_base (n2w 104) sp) in *.
change (w2n rec+104<=w2n sp) in Room.
assert (Al:aligned 3 rec=true) by (unfold rec,scratch_base;change (n2w 0-n2w 8:word 64)%w with ((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align).
lazymatch type of Tail with evaluate(_,?st)=_=>set (v:=st) in Tail end.
assert (R:has_word v (strlit "rec") rec) by (unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct (call_then_return _ _ _ _ _ _ Tail) as (vs & pc & ls & sh & rv & w & Args & L & Zero & Finish).
cbn [extra.OPT_MMAP eval] in Args;rewrite R in Args;injection Args as <-.
destruct (clear_word_call v w 104 rec _ _ _ _ ltac:(vm_compute;reflexivity) eq_refl (eq_trans Cu C) L Al ltac:(pose proof (w2n_lt sp);lia) Zero) as (Gw & Clean).
lazymatch type of Finish with evaluate(_,?st)=_=>set (entry:=st) in Finish end.
destruct Prev as (prev & Prev).
assert (Now:FLOOKUP (globals entry) (strlit "cur_cont")=Some(ValWord prev)).
{ change (FLOOKUP (globals w) (strlit "cur_cont")=Some(ValWord prev));rewrite Gw;change (FLOOKUP (globals u) (strlit "cur_cont")=Some(ValWord prev));rewrite Gl,FLOOKUP_UPDATE;exact Prev. }
destruct (install_continuation_footprint entry z rec parent prev child kind msg ret) as (_ & _ & Cur & _ & Other);try exact Now;try exact Finish;
try solve [unfold entry,v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity].
split;[exists rec;split;[exact Cur|split;[lia|]]|intros a Above].
{ assert(Ce:code entry=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Zero)(eq_trans Cu C))).
exists fp,rec;change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord rec) /\ w2n fp<=w2n rec<=w2n rec).
rewrite(full_key_kept (strlit "frame_mem_ptr") install_continuation eq_refl entry z _ Ce Finish),(full_key_kept (strlit "scratch_ptr") install_continuation eq_refl entry z _ Ce Finish).
change(globals entry) with (globals w);rewrite Gw;change(globals v) with (globals u);rewrite Gl,!FLOOKUP_UPDATE;repeat split;try reflexivity;assumption || lia. }
change (memory z a=memory s a);rewrite Other.
- change (memory w a=memory s a);rewrite Clean by (right;lia);exact (f_equal (fun m=>m a) Mem).
- intros off Off Eq;subst a;assert (off<=40) by (cbn in Off;intuition lia).
rewrite frame_slot_offset in Above by (pose proof (w2n_lt sp);lia);lia.
Qed.
End Qz4ea.

Module Qz4eb.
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
Import Qz4e9 Qz4ea.
Theorem frame_open_stack_and_output {F} (s t:state 64 F) parent kind msg ret :
mapped s ->empty_word s -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) -> continuation_word s ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists fp sp child rec base,FLOOKUP(globals s)frame_key=Some(ValWord fp) /\FLOOKUP(globals s)scratch_key=Some(ValWord sp) /\ret=ValWord child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\child_arena t rec /\w2n rec+104<=w2n base /\w2n base+1024<=w2n child /\(w2n fp<=w2n sp ->w2n child+280<=w2n sp) /\
gas_cell t child 8=panSem.Word base /\gas_cell t child 16=panSem.Word(n2w 0) /\gas_cell t child 232=panSem.Word(n2w 32) /\gas_cell t child 128=panSem.Word(n2w 0).
Proof.
intros Map Empty Ev Cont K Msg E.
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
destruct(frame_new_stack_and_output entry u msg val Map Empty eq_refl New) as (fp & sp & child & base & Fp & Sp & -> & Room & Low & Gap & Size & Arena & Base & Height & Cap & Output).
lazymatch type of Tail with evaluate(_,?st)=_=>set (v:=st) in Tail end.
assert (Ch:has_word v (strlit "child") child) by (unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof (returns_binding_sound _ _ checked_open_return v z child ret Ch Tail) as Result.
rewrite Result in Ret;injection Ret as <-.
assert (Cv:code v=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert (Post:(exists ptr,FLOOKUP (globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n base /\child_arena z ptr) /\ (forall a,w2n base<=w2n a -> memory z a=memory u a)).
{ apply (frame_open_tail_below v z child parent kind msg base ret Cv Arena (continuation_word_preserved _ _ _ _ (Cont:continuation_word entry) New));try exact Ch;try exact Tail;
unfold v,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity. }
destruct Post as ((ptr & Cur & Below & NewArena) & Keep).
exists fp,sp,child,ptr,base;split;[exact Fp|split;[exact Sp|]];repeat first[exact Result|exact Global|exact Cur|exact NewArena|exact Below|exact Size|exact Gap|split].
all:lazymatch goal with |-gas_cell _ ?c ?i = ?rhs=>change(memory z(c+n2w i)%w=rhs) end;rewrite Keep;try assumption;rewrite frame_slot_offset by lia;lia.
Qed.
Theorem frame_open_operand_stack {F} (s t:state 64 F) parent kind msg fp sp len ret :
mapped s ->empty_word s -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) -> continuation_word s ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
FLOOKUP (globals s) frame_key=Some(ValWord fp) -> FLOOKUP (globals s) scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp -> (w2n msg+176<=w2n fp \/w2n sp<=w2n msg) -> w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len -> w2n len+63<dimword 64 ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec base,ret=ValWord child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\child_arena t rec /\w2n rec+104<=w2n base /\w2n base+1024<=w2n child /\w2n child+280<=w2n sp /\
gas_cell t child 8=panSem.Word base /\gas_cell t child 16=panSem.Word(n2w 0) /\gas_cell t child 232=panSem.Word(n2w 32).
Proof.
intros M Empty Ev Cont K Msg Fp Sp Order Sep Room Len Fit Run.
destruct(frame_open_stack_and_output s t parent kind msg ret M Empty Ev Cont K Msg Run)
as(f & p & child & rec & base & F0 & S0 & R & Current & Active & Arena & Below & Bank & End & Ptr & Height & Cap & _).
rewrite Fp in F0;injection F0 as <-;rewrite Sp in S0;injection S0 as <-;specialize(End Order).
exists child,rec,base;repeat first[assumption|split].
Qed.
End Qz4eb.

Module Qz4ec.
Import asm.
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
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz4a.
Import Qz18e.
Import Qz47a Qz51 Qzde Qzd1 Qz2c2.
Import Qz3df Qz50 Qz55 Qz67.

Import Qz4b6 Qz74.
Import Qz4b7.
Lemma operand_region_below ev rec tail base count:
separated_records ev rec tail ->chain_footprint tail (fun a=>w2n ev<=w2n a) ->
w2n base+32*count<=w2n ev ->
(w2n base+32*count<=w2n rec \/w2n rec+104<=w2n base) ->
operand_region ev rec tail base count.
Proof.
intros Place Old Upper Gap;pose proof(proj1(placed_basic _ _ _ Place)) as Room;destruct Place as (_ & Pos & _).
split;[lia|intros f [<-|In]].
- split.
+ intros i I;cbn [fst];right;assert(i<280) by(cbn [gas_offsets List.In] in I;intuition lia);rewrite frame_slot_offset by lia;lia.
+ intros i I;cbn [snd];assert(i<=40) by(cbn [record_offsets List.In] in I;intuition lia);unfold outside_interval;rewrite frame_slot_offset by lia;lia.
- refine(footprint_implies _ _ _ _ Old f In);intros a A;right;lia.
Qed.
End Qz4ec.

Module Qz4ed.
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
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Import Qz4b9.
Import Qz156 Qz16a Qz86 Qz4b6 Qz1c Qz9d Qz50 Qz4ad.
Import Qz4ba Qz4e Qz40.
Import Qz4bb Qz4bc.
Import Qz4bd Qzf0.
Import Qz4c1 Qz4c4 Qz4c7.
Lemma push_lookup_width (vs:list(panSem.v 64)) b ls rt:
lookup_code guest_table (strlit "stack_push") vs=Some(b,(ls,rt)) ->
b=function_body guestFn_stack_push /\ forall v,FLOOKUP ls(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4.
Proof.
assert(D:FLOOKUP guest_table(strlit "stack_push")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_stack_push,One))) by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_ && _)%bool eqn:A;[|intros L;discriminate L].
apply Bool.andb_true_iff in A as [_ A];apply bool_decide_spec in A.
inversion A as [|x val xs vals Shape Rest];subst;inversion Rest;subst.
intros [= <- <- <-];split;[reflexivity|];intros z Z.
change(Some val=Some z) in Z;injection Z as <-.
change(Comb[One;One;One;One]=shape_of val) in Shape.
assert(Len:forall (xs:list(panSem.word_lab 64)),N.of_nat(List.length xs)=list.LENGTH xs). { induction xs;[reflexivity|cbn [List.length list.LENGTH];rewrite Nat2N.inj_succ,IHxs;reflexivity]. }
rewrite Len;rewrite length_flatten_eq_size_of_shape,<-Shape;[reflexivity|rewrite <-Shape;reflexivity].
Qed.
Theorem stack_push_call_effect {F} (s t:state 64 F) ev rec tail base sp cap fp top es r:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->
operand_region ev rec tail base (w2n cap) ->
gas_cell s ev 8=panSem.Word base ->gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp<=w2n cap ->0<w2n cap<=1024 ->
evaluate(Call(Some(None,None))(strlit "stack_push")es,s)=(r,t) ->
match r with
|None=>current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail)
|Some(Exception tag err)=>tag=strlit "EvmErr" ->w2n sp=1024 /\err=ValWord(n2w 3) /\memory_globals t=memory_globals s
|_=>True end.
Proof.
intros M Ch Place Bank Base Sp Cap Hi Lo Ordered Below Height Range E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(extra.OPT_MMAP _ _) as [vs|];[|injection E as <- <-;exact I].
rewrite(proj1 M) in E;destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;exact I].
destruct(push_lookup_width _ _ _ _ L) as [-> Width].
destruct(clock s=?0);[injection E as <- <-;exact I|];rewrite fix_clock_evaluate in E.
set(x:=set_locals ls(dec_clock s)) in E.
destruct(same_memory_chain s x ev rec tail eq_refl Ch) as (Cx & Wx).
destruct(evaluate(_,x)) as [[res|] u] eqn:R;[destruct res|];try solve[injection E as <- <-;exact I].
- destruct(negb _) in E;[injection E as <- <-;exact I|injection E as <- <-].
destruct(returning_stack_push x u ev rec tail base sp cap fp top _ M Cx Place Bank Base Sp Cap Hi Lo Ordered Below Height Range Width R) as [Cu Le].
destruct(same_memory_chain u (set_locals(locals s)u) _ _ _ eq_refl Cu) as [Ct Eq];split;[exact Ct|lia].
- injection E as <- <-;intros ->;exact(caught_stack_push x u ev sp cap _ M (proj1 Place) (proj1 Ch) Sp Cap Height (proj2 Range) R).
Qed.
End Qz4ed.

Module Qz4ee.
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
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Import Qz4b9.
Import Qz156 Qz16a Qz86 Qz4b6 Qz1c Qz9d Qz50 Qz4ad.
Import Qz4ba Qz4e Qz40.
Import Qz4bb Qz4bc.
Import Qz4bd Qzf0.
Import Qz4c1 Qz4c4 Qz4c7.
Import Qz4eb Qz4ec Qz4ed Qz2c0.
Import Parameters.
Definition operand_layout {F} (s:state 64 F) ev rec tail:=
exists base sp cap,operand_region ev rec tail base (w2n cap) /\gas_cell s ev 8=panSem.Word base /\gas_cell s ev 16=panSem.Word sp /\gas_cell s ev 232=panSem.Word cap /\w2n sp<=w2n cap /\0<w2n cap<=1024 /\child_arena s rec.


Corollary placed_push_effect {F} (s t:state 64 F) ev rec tail es r:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
evaluate(Call(Some(None,None))(strlit "stack_push")es,s)=(r,t) ->
match r with
|None=>current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail)
|Some(Exception tag err)=>tag=strlit "EvmErr" ->memory_globals t=memory_globals s
|_=>True end.
Proof.
intros M C P (base & sp & cap & Bank & Base & Sp & Cap & Height & Range & fp & top & Lo & Hi & Ord & Below) Run.
pose proof(stack_push_call_effect s t ev rec tail base sp cap fp top es r M C P Bank Base Sp Cap Hi Lo Ord Below Height Range Run) as Bound.
destruct r as [[]|];try exact I;try exact Bound;intros T;exact(proj2(proj2(Bound T))).
Qed.
End Qz4ee.

Module Qz4ef.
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
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Import Qz4b9.
Import Qz156 Qz16a Qz86 Qz4b6 Qz1c Qz9d Qz50 Qz4ad.
Import Qz4ba Qz4e Qz40.
Import Qz4bb Qz4bc.
Import Qz4bd Qzf0.
Import Qz4c1 Qz4c4 Qz4c7.
Import Qz4ee Qz2c0 Qz18e.
Lemma operand_layout_transport {F} (s t:state 64 F) ev rec tail:
globals t=globals s ->(forall i,List.In i [8;16;232] ->gas_cell t ev i=gas_cell s ev i) ->
operand_layout s ev rec tail ->operand_layout t ev rec tail.
Proof.
intros G Cells (base & sp & cap & Region & B & S & C & Height & Range & Arena).
exists base,sp,cap;rewrite !Cells by(cbn;auto);split;[exact Region|];unfold child_arena in *;rewrite G;auto 8.
Qed.
Lemma same_memory_operands {F} (s t:state 64 F) ev rec tail:
memory_globals t=memory_globals s ->operand_layout s ev rec tail ->operand_layout t ev rec tail.
Proof.
intros Eq;injection Eq as Mem Gl;apply operand_layout_transport;[exact Gl|intros;unfold gas_cell;rewrite Mem;reflexivity].
Qed.
Theorem charge_preserves_operands {F} (s t:state 64 F) ev rec tail v:
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->operand_layout s ev rec tail ->
evaluate(function_body guestFn_charge_gas,s)=(Some(panSem.Return v),t) ->operand_layout t ev rec tail.
Proof.
intros Ev Layout R;destruct(charge_gas_frame s t ev v Ev R) as (G & W).
apply(operand_layout_transport s t ev rec tail G);[|exact Layout].
intros i [<-|[<-|[<-|[]]]];unfold gas_cell;apply W;intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate E.
Qed.
End Qz4ef.

Module Qz4f0.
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
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Import Qz4b9.
Import Qz156 Qz16a Qz86 Qz4b6 Qz1c Qz9d Qz50 Qz4ad.
Import Qz4ba Qz4e Qz40.
Import Qz4bb Qz4bc.
Import Qz4bd Qzf0.
Import Qz4c1 Qz4c4 Qz4c7.
Import Qz2c0 Qz18e.
Import Qz4ef Qz4ee.
Definition immediate_suffix:prog 64:=match function_body guestFn_op_push with Seq _ q=>q|_=>panLang.Skip end.
Definition immediate_price (n:word 64):word 64:=if bool_decide(n=n2w 0) then n2w 2 else n2w 3.
Theorem immediate_charge_selected {F} (s:state 64 F) n:
has_word s(strlit "nbytes")n ->
evaluate(function_body guestFn_op_push,s)=evaluate(charge_first(strlit "charge_gas")(immediate_price n)immediate_suffix,s).
Proof.
intros N;unfold charge_first;rewrite(evaluate_eqn(function_body guestFn_op_push)),(evaluate_eqn(Seq _ _));cbn [function_body guestFn_op_push body evaluate_body immediate_suffix].
rewrite(evaluate_eqn(If _ _ _));cbn [evaluate_body eval];rewrite N;cbn [ValWord word_cmp];unfold immediate_price.
destruct(bool_decide(n=n2w 0));reflexivity.
Qed.
End Qz4f0.

Module Qz4f1.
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
Import Qz3 Qz1 Qz51 Qz4d Qz5 Qz64 Qz9d Qzf4 Qz1a Qz2 Qz1c Qz4a Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzfd.
Import Qz3bb Qza1 Qz16a Qz86 Qz156.
Import Qz54.
Import Qz150 Qz3bc Qz42 Qz55 Qz50.
Definition buffer_prefix:prog 64:=match function_body guestFn_buffer_read with Dec _ _ _ (Seq p _)=>p|_=>panLang.Skip end.
Definition clip_avail:prog 64:=If(Cmp Lower(Var Local(strlit "size"))(Var Local(strlit "avail")))
(Assign Local(strlit "avail")(Var Local(strlit "size"))) panLang.Skip.
Lemma clip_avail_result {F} (s t:state 64 F) size avail:
has_word s(strlit "size")size ->has_word s(strlit "avail")avail ->evaluate(clip_avail,s)=(None,t) ->
exists n,w2n n<=w2n size /\has_word t(strlit "avail")n /\memory_globals t=memory_globals s /\
(forall k,k<>strlit "avail" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k).
Proof.
intros S A E;rewrite evaluate_eqn in E;cbn [clip_avail evaluate_body eval] in E;rewrite S,A in E;cbn [ValWord word_cmp] in E;rewrite word_lo_w2n in E.
destruct(N.ltb_spec(w2n size)(w2n avail)).
- change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E;rewrite(evaluate_eqn(Assign _ _ _)) in E;cbn [evaluate_body eval] in E;rewrite S in E;destruct(is_valid_value _ _ _ _) in E;[injection E as <-|discriminate E].
exists size;split;[lia|split;[apply bind_same|split;[reflexivity|]]];intros k Ne;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in E;cbn iota in E;rewrite(evaluate_eqn panLang.Skip) in E;injection E as <-;exists avail;repeat split;auto;lia.
Qed.
Theorem buffer_prefix_range {F} (s t:state 64 F) base size len start:
code s=guest_table ->has_word s(strlit "out")base ->has_word s(strlit "size")size ->has_word s(strlit "avail")(n2w 0) ->
has_word s(strlit "buf_len")len ->has_word s(strlit "start")start ->
w2n size+32<dimword 64 ->w2n base+w2n size<=dimword 64 ->evaluate(buffer_prefix,s)=(None,t) ->
exists n,w2n n<=w2n size /\has_word t(strlit "avail")n /\has_word t(strlit "out")base /\has_word t(strlit "size")size /\globals t=globals s /\unchanged_around_bytes s t (w2n base)(w2n size).
Proof.
intros C Out S A Len Start Fit Room E.
destruct(if_or_skip _ _ _ _ E) as [(w & _ & _ & R)| ->].
2:{exists(n2w 0);repeat first[exact A|exact Out|exact S|reflexivity|split|intros a H;reflexivity|apply N.le_0_l]. }
destruct(seq_done _ _ _ _ R) as (x & Assign & Rest);destruct(seq_done _ _ _ _ Rest) as (y & Clip & Copy).
destruct(assignment_state _ _ _ _ Assign) as (v & Sub & ->).
cbn [eval extra.OPT_MMAP] in Sub;rewrite Len,Start in Sub;injection Sub as <-.
lazymatch type of Clip with evaluate(_,?st)=_=>set(u:=st) in * end.
assert(Su:has_word u(strlit "size")size) by(unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact S).
destruct(clip_avail_result u y size _ Su ltac:(apply bind_same) Clip) as (n & Bound & Av & Same & Keys).
assert(Oy:has_word y(strlit "out")base) by(unfold has_word;rewrite Keys by discriminate;unfold u;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
assert(Sy:has_word y(strlit "size")size) by(unfold has_word;rewrite Keys by discriminate;exact Su).
injection Same as Mem G;assert(Cy:code y=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Clip) C)).
lazymatch type of Copy with evaluate(Call _ _ [_;?src;_],y)=_=>destruct(copy_call_range y t (Var Local(strlit "out")) src (Var Local(strlit "avail")) base (w2n n) Cy Oy ltac:(rewrite n2w_w2n;exact Av) ltac:(lia) ltac:(lia) Copy) as (L & W) end.
lazymatch type of Copy with evaluate(?p,_)=_=>pose proof(globals_check_sound _ copy_globals_env p eq_refl y t _ Cy Copy) as Gt end.
exists n;split;[exact Bound|];unfold has_word;rewrite L;repeat split;try assumption.
- exact(eq_trans Gt G).
- intros a H;rewrite W by lia;exact(f_equal(fun m=>m a) Mem).
Qed.
End Qz4f1.

Module Qz4f2.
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
Import Qz3 Qz1 Qz51 Qz4d Qz5 Qz64 Qz9d Qzf4 Qz1a Qz2 Qz1c Qz4a Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzfd.
Import Qz3bb Qza1 Qz16a Qz86 Qz156.
Import Qz54.
Import Qz150 Qz3bc Qz42 Qz55 Qz50.
Import Qz4f1 Qzf0.
Definition buffer_end:prog 64:=match function_body guestFn_buffer_read with Dec _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Theorem buffer_read_range {F} (s t:state 64 F) base size len start ret:
code s=guest_table ->has_word s(strlit "out")base ->has_word s(strlit "size")size ->
has_word s(strlit "buf_len")len ->has_word s(strlit "start")start ->
w2n size+32<dimword 64 ->w2n base+w2n size<dimword 64 ->
evaluate(function_body guestFn_buffer_read,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\unchanged_around_bytes s t (w2n base)(w2n size).
Proof.
intros C Out S Len Start Fit Room E;destruct(returned_decl _ _ _ _ _ _ _ E) as (z & last & [= <-] & Run & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Keys:forall k w,k<>strlit "avail" ->has_word s k w ->has_word entry k w).
{ intros k w Ne H;unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact H. }
destruct(seq_return_after buffer_prefix buffer_end entry last ret (fun a b v R=>falls_through_sound buffer_prefix eq_refl a b _ R) Run) as (u & Pref & End).
destruct(buffer_prefix_range entry u base size len start C (Keys (strlit "out") _ ltac:(discriminate) Out) (Keys (strlit "size") _ ltac:(discriminate) S) ltac:(apply bind_same)
(Keys (strlit "buf_len") _ ltac:(discriminate) Len)(Keys (strlit "start") _ ltac:(discriminate) Start) Fit ltac:(lia) Pref) as (n & Small & Av & Ou & Su & Gu & Prefix).
destruct(call_then_return _ _ _ _ _ _ End) as (vs & b & ls & sh & rv & mid & A & L & Clear & Return).
rewrite(return_zero_state _ _ _ Return).
assert(Cu:code u=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Pref) C)).
cbn [extra.OPT_MMAP eval] in A;rewrite Ou,Av,Su in A;injection A as <-.
unfold lookup_code in L;rewrite Cu,memzero_lookup_region in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(dst:=(base+(n+n2w 0))%w).
assert(At:w2n dst=w2n base+w2n n).
{ unfold dst;rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n n) at 1;apply frame_slot_offset;lia. }
assert(Bytes:(size-n)%w=n2w(w2n size-w2n n)) by(rewrite <-(n2w_w2n(size-n)%w);rewrite word_sub_w2n by(apply WORD_LS;exact Small);reflexivity).
lazymatch type of Clear with evaluate(_,?st)=_=>set(inner:=st) in Clear end.
assert(N:has_word inner(strlit "n")(n2w(w2n size-w2n n))) by(rewrite <-Bytes;reflexivity).
pose proof(cleared_range inner mid dst (w2n size-w2n n) rv eq_refl N ltac:(lia) ltac:(lia) Clear) as Z.
split;[exact(eq_trans(memzero_keeps_globals inner mid _ Cu Clear) Gu)|].
intros a Outside;change(memory mid a=memory s a);rewrite Z by lia;exact(Prefix a Outside).
Qed.
End Qz4f2.

Module Qz4f3.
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
Import Qz3 Qz1 Qz51 Qz4d Qz5 Qz64 Qz9d Qzf4 Qz1a Qz2 Qz1c Qz4a Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzfd.
Import Qz3bb Qza1 Qz16a Qz86 Qz156.
Import Qz54.
Import Qz150 Qz3bc Qz42 Qz55 Qz50.
Import Qz4f1 Qzf0.
Import Qz4f2.
Lemma five_scalar_args (a b c d e:mlstring) (vs:list(panSem.v 64)):
list.LIST_REL (fun p v=>snd p=shape_of v) [(a,One);(b,One);(c,One);(d,One);(e,One)] vs ->
exists wa wb wc wd we,vs=[ValWord wa;ValWord wb;ValWord wc;ValWord wd;ValWord we].
Proof.
intro H;repeat match goal with
|R:list.LIST_REL _ (_::_) _ |- _=>inversion R;subst;clear R
|R:list.LIST_REL _ [] _ |- _=>inversion R;subst;clear R end.
repeat match goal with H:snd (_,One)=shape_of ?v |- _=>change(One=shape_of v) in H;destruct v as [[?]| | ];try discriminate H end;repeat eexists.
Qed.
Lemma buffer_call_range {F} (s t:state 64 F) buf len start size out n dst:
code s=guest_table ->eval s size=Some(ValWord n) ->eval s out=Some(ValWord dst) ->
w2n n+32<dimword 64 ->w2n dst+w2n n<dimword 64 ->
evaluate(Call(Some(None,None))(strlit "buffer_read")[buf;len;start;size;out],s)=(None,t) ->
locals t=locals s /\globals t=globals s /\unchanged_around_bytes s t (w2n dst)(w2n n).
Proof.
intros C Sz Out Fit Room E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E;rewrite Sz,Out in E.
destruct(eval s buf) as [v0|],(eval s len) as [v1|],(eval s start) as [v2|];cbn [option.OPTION_BIND Basics.compose] in E;try discriminate E.
assert(Fn:FLOOKUP guest_table(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(function_body guestFn_buffer_read,One))) by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_ && _)%bool eqn:A in E;[|discriminate E];apply Bool.andb_true_iff in A as [_ Shape];apply bool_decide_spec in Shape.
destruct(five_scalar_args _ _ _ _ _ _ Shape) as (a & b & c & d & e & Eq);injection Eq as -> -> -> <- <-.
destruct(clock s=?0) in E;[discriminate E|];rewrite fix_clock_evaluate in E;lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st) in E end.
destruct(evaluate(_,entry)) as [[r|] u] eqn:Call;[destruct r|];try discriminate E;destruct(negb _) in E;[discriminate E|injection E as <-].
split;[reflexivity|exact(buffer_read_range entry u dst n b c v C eq_refl eq_refl eq_refl eq_refl Fit Room Call)].
Qed.
End Qz4f3.

Module Qz4f4.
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
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Import Qz4b9.
Import Qz156 Qz16a Qz86 Qz4b6 Qz1c Qz9d Qz50 Qz4ad.
Import Qz4ba Qz4e Qz40.
Import Qz4bb Qz4bc.
Import Qz4bd Qzf0.
Import Qz4c1 Qz4c4 Qz4c7.
Import Qz18e.
Import Qz4ef Qz4ee.
Import Qz4f0 Qz197 Qz4f Qz2c0.
Definition immediate_buffer:prog 64:=match immediate_suffix with DecCall _ _ _ _ (DecCall _ _ _ _ p)=>p|_=>panLang.Skip end.
Lemma immediate_buffer_allocated {F} (s t:state 64 F) hp n ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->has_word s(strlit "nbytes")n ->
evaluate(immediate_suffix,s)=(Some(panSem.Return ret),t) ->
exists (x last:state 64 F),mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\has_word x(strlit "nbytes")n /\
w2n hp+32<=w2n heap_limit /\evaluate(immediate_buffer,x)=(Some(panSem.Return ret),last) /\memory_globals t=memory_globals last.
Proof.
intros M Hp Hcap N E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & v & u & z & A & L & Mark & Rest & ->);injection A as <-.
assert(Fn:FLOOKUP(code s)(strlit "heap_mark")=Some([],(panLang.Return(Var Global(strlit "heap_ptr")),One))) by(rewrite(proj1 M);exact heap_mark_entry).
pose proof(mark_keeps_memory s u _ _ _ _ _ _ Fn L Mark) as Mu.
destruct(mark_binding_return _ _ _ _ _ s u _ _ Fn Hp L Mark) as (Gu & Cu & ->).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Rest) as (vs & b & ls' & sh' & v & mid & last & Args & Look & Alloc & Tail & ->);injection Args as <-.
unfold lookup_code in Look;change(code(set_var _ _ _)) with (code u) in Look;rewrite Cu,(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st) in Alloc end.
destruct(heap_alloc_return entry mid (n2w 32) v (eq_trans Cu(proj1 M)) eq_refl Alloc) as (p & Ptr & Fits & Top & -> & Mm & Gm).
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord p)) in Ptr;rewrite Gu,Hp in Ptr;injection Ptr as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,last end.
assert(Map:mapped mid) by(exact(mapped_preserved _ _ _ _ Alloc (mapped_preserved _ _ _ _ Mark M):mapped mid)).
split;[exact Map|split;[exact(eq_trans Mm Mu)|split;[change(globals mid=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))));rewrite Gm;change(globals entry) with (globals u);rewrite Gu;reflexivity|]]].
repeat first[exact Tail|reflexivity|split|unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N|exact(N.le_trans _ _ _ (Fits Hcap) Top)].
Qed.
End Qz4f4.

Module Qz4f5.
Import Base Classical.
Import string.
Import finite_map.
Import words.

Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5.
Open Scope N_scope.

Import Qz55 Qz56.
Fixpoint arithmetic_read_only allow (p:prog 64):=match p with
|Primitive _ _ _|panLang.Break|panLang.Continue=>true
|Call None f _|Call(Some(None,None))f _|Call(Some(Some(Local,_),None))f _=>allow f
|Call _ _ _=>false
|Seq p q|If _ p q=>arithmetic_read_only allow p && arithmetic_read_only allow q
|While _ p|Dec _ _ _ p=>arithmetic_read_only allow p
|DecCall _ _ f _ p=>allow f && arithmetic_read_only allow p
|_=>read_only allow p end.
Local Opaque guest_table evaluate.
Theorem arithmetic_read_only_sound {F} allow (env:@read_env F allow) p:
arithmetic_read_only allow p=true ->@preserves_data F p.
Proof.
induction p;cbn [arithmetic_read_only];try solve[apply(read_only_sound allow env)].
- intros Q st t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as <- <-;reflexivity].
destruct(evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;exact(IHp Q (set_locals _ st) _ _ C B).
- intros _ st t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _);[destruct(pan_primop _ _);[destruct(is_valid_value _ _ _ _)|]|];injection E as <- <-;reflexivity.
- intros Q st t r C E;apply Bool.andb_true_iff in Q as [A D];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st)) as [o u] eqn:B;pose proof(IHp1 A _ _ _ C B) as Mem.
destruct o;[injection E as <- <-;exact Mem|exact(eq_trans(IHp2 D _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ B) C) E) Mem)].
- intros Q st t r C E;apply Bool.andb_true_iff in Q as [A D];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e) as [[[w]| | ]|];try solve[injection E as <- <-;reflexivity].
destruct(negb _);[exact(IHp1 A _ _ _ C E)|exact(IHp2 D _ _ _ C E)].
- intro Q;apply while_preserves_data,IHp,Q.
- intros _ st t r C E;rewrite evaluate_eqn in E;injection E as <- <-;reflexivity.
- intros _ st t r C E;rewrite evaluate_eqn in E;injection E as <- <-;reflexivity.
- destruct o as [[[[kind key]|] [handler|]]|];try destruct kind;try solve[intros H;discriminate H].
all: intros A st t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct(extra.OPT_MMAP _ _) as [vs|];[|injection E as <- <-;reflexivity];
rewrite C in E;destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity];
destruct(clock st=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E;
destruct(evaluate(b,_)) as [o u] eqn:B;pose proof(env _ A _ _ _ _ L (set_locals ls(dec_clock st)) _ _ C B) as Mem;
destruct o as [res|];[destruct res|];try solve[injection E as <- <-;exact Mem];
destruct(negb _) in E;try destruct(is_valid_value _ _ _ _) in E;injection E as <- <-;exact Mem.
- intros Q st t r C E;apply Bool.andb_true_iff in Q as [A D];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as [vs|];[|injection E as <- <-;reflexivity].
rewrite C in E;destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as [o u] eqn:B;pose proof(env _ A _ _ _ _ L (set_locals ls(dec_clock st)) _ _ C B) as Mem.
destruct o as [res|];[destruct res|];try solve[injection E as <- <-;exact Mem].
destruct(_ && _)%bool;[|injection E as <- <-;exact Mem];destruct(evaluate(p,_)) as [z y] eqn:Y;injection E as <- <-.
exact(eq_trans(IHp D (set_var m v(set_locals(locals st)u)) _ _ (eq_trans(evaluate_code_invariant _ _ _ _ B) C) Y) Mem).
Qed.
Fixpoint arithmetic_reader (fuel:nat) f:=match fuel with
|O=>false|S n=>match FLOOKUP guest_table f with Some(_, (p,_))=>arithmetic_read_only (arithmetic_reader n) p|None=>false end end.
Theorem arithmetic_reader_sound {F} fuel:@read_env F (arithmetic_reader fuel).
Proof.
induction fuel as [|n IH];intros f Q;[discriminate Q|];cbn [arithmetic_reader] in Q.
destruct(FLOOKUP guest_table f) as [[args [b rt]]|] eqn:D in Q;[|discriminate Q].
intros vs pc ls sh L;unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(arithmetic_read_only_sound _ IH b Q).
Qed.
End Qz4f5.

Module Qz4f6.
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
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Import Qz4b9.
Import Qz156 Qz16a Qz86 Qz4b6 Qz1c Qz50 Qz4ad.
Import Qz4ba Qz4e Qz40.
Import Qz4bb Qz4bc.
Import Qz4bd Qzf0.
Import Qz4c1 Qz4c4 Qz4c7.
Import Qz18e.
Import Qz4ef Qz4ee.
Import Qz4f0 Qz197 Qz4f Qz2c0.
Import Qz4f3 Qz4f4 Qz4f5 Qz9d.
Definition immediate_push_end:prog 64:=match immediate_buffer with Seq _ (DecCall _ _ _ _ (Seq _ q))=>q|_=>panLang.Skip end.
Lemma release_mark_effect {F} (s t:state 64 F) mark:
code s=guest_table ->has_word s(strlit "mark")mark ->
evaluate(Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")],s)=(None,t) ->
locals t=locals s /\memory t=memory s /\globals t=globals s |+ (strlit "heap_ptr",ValWord mark).
Proof.
intros C Mk Run;rewrite evaluate_eqn in Run;cbn [evaluate_body extra.OPT_MMAP eval] in Run;rewrite Mk in Run;cbn [option.OPTION_BIND] in Run.
unfold lookup_code in Run;rewrite C,heap_release_entry in Run;destruct(_ && _)%bool in Run;[|discriminate Run].
destruct(clock s=?0) in Run;[discriminate Run|];rewrite fix_clock_evaluate,(evaluate_eqn(function_body guestFn_heap_release)) in Run.
cbn [function_body guestFn_heap_release body evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _)) in Run;cbn [evaluate_body eval] in Run.
lazymatch type of Run with context[FLOOKUP ?ls (strlit "m")]=>change(FLOOKUP ls(strlit "m")) with (Some(ValWord mark)) in Run end.
cbn iota in Run;destruct(is_valid_value _ _ _ _) in Run;[|discriminate Run];rewrite(evaluate_eqn(panLang.Return _)) in Run;cbn [evaluate_body eval] in Run.
destruct(_<=?_) in Run;[|discriminate Run];destruct(negb _) in Run;[discriminate Run|injection Run as <-;auto].
Qed.
Lemma immediate_buffer_return {F} (s t:state 64 F) dst n mark ret:
mapped s ->has_word s(strlit "tmp")dst ->has_word s(strlit "nbytes")n ->has_word s(strlit "mark")mark ->w2n n<=32 ->
w2n dst+32<dimword 64 ->evaluate(immediate_buffer,s)=(Some(panSem.Return ret),t) ->
exists (x z:state 64 F),mapped x /\globals x=globals s |+ (strlit "heap_ptr",ValWord mark) /\unchanged_around_bytes s x (w2n dst)(w2n n) /\
evaluate(immediate_push_end,x)=(Some(panSem.Return ret),z) /\memory_globals t=memory_globals z.
Proof.
intros M D N Mk Size Room Run.
lazymatch eval hnf in immediate_buffer with Seq ?p ?q=>destruct(seq_return_after p q s t ret (fun a b w R=>frame_statement_exit p eq_refl a b w R) Run) as (u & Read & Body) end.
lazymatch type of Read with evaluate(Call _ _ [?a;?b;?c;?d;?e],_)=_=>destruct(buffer_call_range s u a b c d e n dst (proj1 M) N D ltac:(change(dimword 64) with 18446744073709551616;lia) ltac:(lia) Read) as (Lu & Gu & W) end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as (vs & pc & ls & sh & v & y & z & _ & Look & Decode & Rest & ->).
assert(Cu:code u=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
rewrite Cu in Look;assert(Ok:arithmetic_reader 5 (strlit "u256_from_be")=true) by(vm_compute;reflexivity).
pose proof(arithmetic_reader_sound 5 _ Ok _ _ _ _ Look (set_locals ls(dec_clock u)) y _ Cu Decode) as Same;injection Same as Mem Gy.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(entry:=st) in Rest;destruct(seq_return_after p q entry z ret (fun a b w R=>frame_statement_exit p eq_refl a b w R) Rest) as (x & Release & Tail) end.
assert(Ce:code entry=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Decode) Cu)).
assert(Me:has_word entry(strlit "mark")mark) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Mk).
destruct(release_mark_effect entry x mark Ce Me Release) as (_ & Mx & Gx).
exists x,z;split;[exact(mapped_preserved _ _ _ _ Release (mapped_preserved _ _ _ _ Decode (mapped_preserved _ _ _ _ Read M)):mapped x)|].
split;[rewrite Gx;change(globals entry) with (globals y);change(globals y=globals u) in Gy;rewrite Gy,Gu;reflexivity|split;[|auto]].
intros a H;rewrite Mx;change(memory y a=memory s a);rewrite Mem;exact(W a H).
Qed.
End Qz4f6.

Module Qz4f7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8 Qz1c7.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Definition leaf_release_tail:=Seq(Call(Some(None,None))(strlit "heap_release")[loc "mark"])(panLang.Return(loc "r")).
Definition leads_to_release(p:prog 64):=match p with Seq(Call _ f _) (panLang.Return _)=>bool_decide(f=strlit "heap_release")|_=>false end.
Definition leaf_heap_body:=function_body guestFn_ws_account_leaf.
Definition leaf_mark_tail:=match leaf_heap_body with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Example leaf_heap_mark_path:prefix_target leads_to_release [strlit "mark"] leaf_mark_tail=Some leaf_release_tail.
Proof. reflexivity. Qed.
Local Opaque guest_table guestAst evaluate leaf_mark_tail.
Definition heap_scope (tail:prog 64):=DecCall(strlit "mark") One(strlit "heap_mark")[]tail.
Definition heap_scope_exit (e:exp 64):=Seq(Call(Some(None,None))(strlit "heap_release")[loc "mark"])(panLang.Return e).
Lemma returned_empty_locals {F}(x v:state 64 F)e ret:evaluate(panLang.Return e,x)=(Some(panSem.Return ret),v) ->v=empty_locals x.
Proof. rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval x e);[destruct(_<=?_)|];intro E;try discriminate E;injection E as _ <-;reflexivity. Qed.
Lemma scoped_heap_restored {F} tail result_expr(s t:state 64 F) hp ret:
prefix_target leads_to_release [strlit "mark"] tail=Some(heap_scope_exit result_expr) ->
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->evaluate(heap_scope tail,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp).
Proof.
intros Capture C Hp E;unfold heap_scope in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & p & ls & rt & mark & z & last & _ & L & B & Run & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry L) as ->.
destruct(encoding_return (set_locals ls(dec_clock s)) z (Var Global(strlit "heap_ptr")) hp mark Hp B) as(-> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(M:has_word en(strlit "mark")hp) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(checked_prefix_path _ _ _ _ Capture _ _ _ _ _ (reached_root _ en) Run) as(u & v & Path & Site & Slots & End).
assert(Mu:has_word u(strlit "mark")hp) by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact M).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ End) as(last' & R & Data);rewrite Run in R;injection R as <-.
destruct(returning_sequence (Call(Some(None,None))(strlit "heap_release")[loc "mark"]) (panLang.Return result_expr) u v ret eq_refl End) as(x & Release & Exit).
destruct(release_mark_effect u x hp (path_code tail en C _ _ Site) Mu Release) as(_ & _ & G).
apply returned_empty_locals in Exit;subst v;pose proof(f_equal snd Data) as Gl;change(globals last=globals x) in Gl.
change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,G,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma account_leaf_restores_heap {F}(s t:state 64 F) hp ret:code s=guest_table ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->evaluate(leaf_heap_body,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp).
Proof. exact(scoped_heap_restored leaf_mark_tail (loc "r") s t hp ret leaf_heap_mark_path). Qed.
Definition address_heap_tail:=match function_body guestFn_compute_contract_address with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma address_heap_mark_path:prefix_target leads_to_release [strlit "mark"] address_heap_tail=Some(heap_scope_exit(Const(n2w 0))).
Proof. reflexivity. Qed.
End Qz4f7.

Module Qz4f8.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8 Qz1c7.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Definition floor_base f:=if decide(f=strlit "alloc") then true else if decide(f=strlit "ws_account_leaf") then true else enabled(checked_keys(strlit "heap_ptr"))f.
Lemma floor_base_sound {F} low:@credit_env(allocated_through low) F floor_base.
Proof.
intros f;unfold floor_base;destruct(decide _) as[->|_];[intro H;exact(allocator_heap_floor low (strlit "alloc") eq_refl)|].
destruct(decide _) as[->|_].
- intros _ vs p ls sh L s t val Map (hp & Hp & Range) E.
assert(Fn:FLOOKUP guest_table(strlit "ws_account_leaf")=Some([(strlit "addr",One)],(leaf_heap_body,Comb[One;One;One]))) by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Map) Fn ltac:(rewrite(proj1 Map);exact L)) as ->.
exists hp;split;[exact(account_leaf_restores_heap (set_locals ls s) t hp val (proj1 Map) Hp E)|exact Range].
- intros Ok vs p ls sh L s t val Map (hp & Hp & Range) E;exists hp;split;[|exact Range].
rewrite(checked_keys_sound (strlit "heap_ptr") f Ok _ _ _ _ L (set_locals ls s) t _ (proj1 Map) E);exact Hp.
Qed.
Definition floor_read_names:=List.map strlit ["htab_new";"htab_find_leaf";"htab_first_diff";"memcpy";"htab_grow";"htab_new_node";"htab_new_internal";"htab_new_leaf";"memeq";"htab_set";"acct_new";"acct_empty";"htab_get";"record_pre_state_read";"memzero";"mpt_fail";"rlp_fail";"rlp_read_length";"rlp_item_header";"_rlp_validate_items_body";"scratch_mark";"rlp_validate_items";"rlp_item_total";"rlp_list_count";"rlp_item";"rlp_decode_fully";"rlp_item_total_unchecked";"rlp_list_to_slices"].
Definition floor_reads:=fold_left add_arena_routine floor_read_names floor_base.
Lemma floor_reads_sound {F} low:@credit_env(allocated_through low) F floor_reads.
Proof. exact(fold_property add_arena_routine (@credit_env(allocated_through low) F)
(@extend_credit_env(allocated_through low)(unrelated_heap_floor low)F) floor_read_names floor_base (floor_base_sound low)). Qed.
Example floor_decode_calls:floor_reads(strlit "rlp_decode_fully")=true /\arena_check floor_reads account_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma floor_decode_account {F} low:@credit_call_effect(allocated_through low) F (strlit "decode_account_from_leaf").
Proof.
intros vs p ls sh L s t v M A E.
assert(D:FLOOKUP guest_table(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(function_body guestFn_decode_account_from_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
destruct(returned_decl _ _ _ _ _ _ _ E) as(it & u & _ & R & ->).
destruct(returned_decl _ _ _ _ _ _ _ R) as(err & z & _ & T & ->).
lazymatch type of T with evaluate(_,?entry)=_ =>
destruct(after_caught_rlp_code 20 (strlit "it") (strlit "rlp_decode_fully") _ account_tail entry z v (proj1 M) T)
as(args & pc & lc & rt & item & out & _ & found & call & tail);
pose proof(floor_reads_sound low (strlit "rlp_decode_fully") (proj1 floor_decode_calls) _ _ _ _ found (dec_clock entry) out item M A call) as Kept end.
lazymatch type of tail with evaluate(_,?entry)=_=>exact(credit_check_sound _ (unrelated_heap_floor low) _ (floor_reads_sound low) account_tail (proj2 floor_decode_calls) entry z _ (mapped_preserved _ _ _ _ call M) Kept tail Logic.I) end.
Qed.
Definition with_floor_decoder f:=if decide(f=strlit "decode_account_from_leaf")then true else floor_reads f.
Lemma with_floor_decoder_sound {F} low:@credit_env(allocated_through low) F with_floor_decoder.
Proof. intros f;unfold with_floor_decoder;destruct(decide _) as[->|_];[intros _;apply floor_decode_account|apply floor_reads_sound]. Qed.
Definition tx_heap_names:=List.map strlit ["heap_mark";"keccak_f1600";"keccak_absorb_block";"keccak256";"key_to_nibbles";"trie_walk";"trie_lookup";"ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"get_account";"rlp_be_len";"rlp_put_be";"rlp_write_header";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_header_len";"rlp_list_header_len";"compute_contract_address"].
Definition other_tx_heap_env:=fold_left add_arena_routine tx_heap_names with_floor_decoder.
Lemma other_tx_heap_env_sound {F} low:@credit_env(allocated_through low) F other_tx_heap_env.
Proof. exact(fold_property add_arena_routine (@credit_env(allocated_through low) F)
(@extend_credit_env(allocated_through low)(unrelated_heap_floor low)F) tx_heap_names with_floor_decoder (with_floor_decoder_sound low)). Qed.

Definition tx_heap_env f:=if decide(f=strlit "compute_contract_address")then true else other_tx_heap_env f.
Lemma tx_heap_env_sound {F} low:@credit_env(allocated_through low) F tx_heap_env.
Proof.
intros f;unfold tx_heap_env;destruct(decide _) as[->|_];[|apply other_tx_heap_env_sound].
intros _ vs p ls sh L s t val Map(hp & Hp & Range) E.
assert(Fn:FLOOKUP guest_table(strlit "compute_contract_address")=Some([(strlit "addr",One);(strlit "nonce",One);(strlit "out",One)],(heap_scope address_heap_tail,One))) by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Map) Fn ltac:(rewrite(proj1 Map);exact L)) as ->.
exists hp;split;[exact(scoped_heap_restored _ _ (set_locals ls s) t hp val address_heap_mark_path (proj1 Map) Hp E)|exact Range].
Qed.
End Qz4f8.

Module Qz4f9.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qz8c Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qzef Qze7 Qze0 Qz55.
Import Qz32b.
Import Qz3b8 Qz42.
Fixpoint slot_route (key:mlstring) ds (p:prog 64):bool:=match ds,p with
|[],_=>true|seq_second::rest,Seq a b=>framed key a &&slot_route key rest b
|declaration_tail::rest,Dec k _ _ b|binding_tail::rest,DecCall k _ _ _ b=>negb(bool_decide(key=k)) &&slot_route key rest b
|_,_=>false end.
Lemma installed_binding_edge {F} rest mark key sh f args b target (s u:state 64 F):
unique_route(binding_tail::rest)mark(DecCall key sh f args b)target ->code s=guest_table ->
child_run(DecCall key sh f args b)s b u ->
exists body ls rt val z,Qz81.entry_call s f args body ls rt /\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
u=set_var key val(set_locals(locals s)z).
Proof.
intros (((Decl & _) & _) & Tail) C Edge;inversion Edge;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>
pose proof(marked_call_origin (path_mark rest mark) no_origin Decl _ _ _ _ _ _ C E (unique_mark _ _ _ _ Tail)) as Bad;discriminate Bad end.
- eauto 9.
Qed.
Lemma child_code {F} p(s:state 64 F)b u:code s=guest_table ->child_run p s b u ->code u=guest_table.
Proof. intros C Edge;exact(path_code p s C _ _ (reached_child p s p s b u(reached_root _ _)Edge)). Qed.
Local Opaque guest_table guestAst evaluate.
Lemma slot_update_unequal (key name:mlstring) (v0:panSem.v 64) tab:negb(bool_decide(key=name))=true ->FLOOKUP(tab |+ (name,v0))key=FLOOKUP tab key.
Proof. rewrite FLOOKUP_UPDATE;destruct(decide(name=key));[subst;rewrite bool_decide_eq_true_2 by reflexivity;discriminate|reflexivity]. Qed.
Theorem lexical_slot {F} ds mark p goal key(s t:state 64 F):unique_route ds mark p goal ->
slot_route key ds p=true ->code s=guest_table ->follows_route ds p s goal t ->
FLOOKUP(locals t) key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Unique Frame C Path.
- destruct Path as(_ & <-);reflexivity.
- destruct Path as(b & u & Child & Edge & Steps).
assert(Tail:unique_route rest mark b goal) by(cbn [unique_route] in Unique;rewrite Child in Unique;exact(proj2 Unique)).
assert(Cu:code u=guest_table) by(exact(child_code _ _ _ _ C Edge)).
destruct d,p;try discriminate Frame;injection Child as <-;apply andb_true_iff in Frame as(Safe & Next);
rewrite(IH _ _ Tail Next Cu Steps).
+ inversion Edge;subst;[reflexivity|];eapply(framed_sound _ _ Safe);[eassumption|exact Logic.I].
+ inversion Edge;subst;cbn [set_var set_locals locals];apply slot_update_unequal;exact Safe.
+ destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ Unique C Edge) as(pc & ls & rt & val & z & _ & _ & ->).
cbn [set_var set_locals locals];apply slot_update_unequal;exact Safe.
Qed.
End Qz4f9.

Module Qz4fa.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qz8c Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qzef Qze7 Qze0 Qz55.
Import Qz32b.
Import Qz3b8 Qz42.
Import Qz4f9 Qz2e9.
Fixpoint spine_check ds (origin stop:prog 64->bool)(p:prog 64):bool:=match ds,p with
|[],_=>stop p
|seq_second::rest,Seq a b=>negb(stop p)&&negb(path_mark rest origin a)&&spine_check rest origin stop b
|declaration_tail::rest,Dec _ _ _ b|binding_tail::rest,DecCall _ _ _ _ b=>negb(stop p)&&spine_check rest origin stop b
|_,_=>false end.
Local Opaque guest_table guestAst evaluate.
Theorem lexical_prefix {F} ds origin stop p goal(s t:state 64 F):unique_route ds origin p goal ->
spine_check ds origin stop p=true ->code s=guest_table ->follows_route ds p s goal t ->caller_path stop goal t p s.
Proof.
revert p s;induction ds as[|d rest IH];intros p s U Check C Path.
- destruct Path as[<- <-];apply at_mark;exact Check.
- destruct Path as(b & u & D & Edge & Tail).
assert(Next:unique_route rest origin b goal) by(cbn [unique_route] in U;rewrite D in U;exact(proj2 U)).
assert(Cu:code u=guest_table) by exact(child_code _ _ _ _ C Edge).
destruct d,p;try discriminate Check;injection D as <-;cbn [spine_check] in Check;repeat rewrite andb_true_iff in Check.
+ destruct Check as((Off & Other) & Ok);apply negb_true_iff in Off,Other.
inversion Edge;subst;[pose proof(unique_mark _ _ _ _ Next);congruence|].
eapply after_seq;[exact Off|eassumption|eapply IH;eassumption].
+ destruct Check as(Off & Ok);apply negb_true_iff in Off;inversion Edge;subst.
eapply after_dec;[exact Off|eassumption|reflexivity|eapply IH;eassumption].
+ destruct Check as(Off & Ok);apply negb_true_iff in Off;destruct U as(((Decl & _) & _) & _);inversion Edge;subst.
* match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(marked_call_origin (path_mark rest origin) no_origin Decl _ _ _ _ _ _ C E (unique_mark _ _ _ _ Next)) as Bad;discriminate Bad end.
* eapply after_bind;first [exact Off|eassumption|reflexivity|eapply IH;eassumption].
Qed.
End Qz4fa.

Module Qz4fb.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Definition tx_fields:=match transaction_constructor with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition tx_fields_steps:=spine_route transaction_route_mark tx_fields.
Definition tx_before_message:=before_mark process_message_binding tx_fields.
Definition tx_setup_arenas:=add_marked_routine (fold_left add_arena_routine (floor_read_names++tx_heap_names) runtime_effects) (strlit "compute_contract_address").
Lemma tx_setup_arenas_sound {F}:@arena_env F tx_setup_arenas.
Proof. apply extend_marked_env;exact(fold_arena_env _ _ (@runtime_effects_sound F)). Qed.
Example priced_heap_prefix:
arena_check tx_setup_arenas tx_before_message=true /\arena_check tx_heap_env tx_before_message=true /\
spine_check tx_fields_steps transaction_route_mark process_message_binding tx_fields=true /\slot_route(strlit "m")tx_fields_steps tx_fields=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma tx_fields_unique:unique_route tx_fields_steps transaction_route_mark tx_fields invoke_message.
Proof. exact(proj2 transaction_constructor_route). Qed.
End Qz4fb.

Module Qz4fc.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzf5 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8 Qz1c7 Qz4fb.






Lemma allocated_operand_frame {F}(s t:state 64 F) msg:memory_globals t=memory_globals s ->allocated_operand s msg ->allocated_operand t msg.
Proof.
intros E(hp & fp & sp & Ptr & Ord & End & Gas);unfold memory_globals in E;injection E as M G.
exists hp,fp,sp;split;[unfold arena_pointers;rewrite G;exact Ptr|split;[exact Ord|split;[exact End|unfold cell_nat,gas_cell in *;rewrite M;exact Gas]]].
Qed.
Local Opaque guest_table route_body process_body system_route invoke_message create_route.
End Qz4fc.

Module Qz4fd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz8c Qz50 Qz51 Qz40 Qz64 Qz4d Qz73 Qz1c5 Qz9e Qz68 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz67 Qz8f Qzf7 Qze7.
Import Qz381 Qz2e0.
Import Qzdf Qz3af Qz380 Qz42.
Import Qz3b0 Qz173 Qz55 Qz56.
Import Qz382 Qz3b1 Qz320 Qze3 Qze0 Qz18 Qz1da Qz81 Qzc3.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import Qz3b2 Qz2c2 Qzf0.
Definition collision_guard:=match create_branch with DecCall _ _ _ _ (Seq(If g _ _) _)=>g|_=>Const(n2w 0) end.
Definition creation_call:prog 64:=Call(Some(Some(Local,strlit "frame"),None))(strlit "process_create_message")[Var Local(strlit "msg")].
Definition deploy_arguments:=[panLang.Load One(increment(strlit "msg")(n2w 32))].
Example creation_shape:create_branch=DecCall(strlit "dep")One(strlit "account_deployable") deploy_arguments
(Seq(If collision_guard collision_stores Skip)creation_call).
Proof. reflexivity. Qed.
Local Opaque collision_guard creation_call collision_stores.
End Qz4fd.

Module Qz4fe.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Definition create_setup_names:=List.map strlit ["ws_storage_root_of";"ws_account_has_storage";"account_has_storage";"account_deployable";"htab_item";"trap_with";"alloc";"htab_del";"jdel";"sk_make";"destroy_storage";"mark_account_created";"acct_copy";"u256_is_zero";"acct_is_empty";"jset";"set_account";"destroy_account";"modify_state_commit";"increment_nonce";"state_snapshot"].
Definition create_arena_env:=fold_left add_arena_routine create_setup_names tx_setup_arenas.
Lemma create_arena_sound {F}:@arena_env F create_arena_env.
Proof. exact(fold_arena_env _ _ (@tx_setup_arenas_sound F)). Qed.
Definition before_child:=before_mark selects_child creation_body.
Example child_prefix_plan:spine_check to_child selects_child selects_child creation_body=true /\
slot_route(strlit "msg")to_child creation_body=true /\arena_check create_arena_env before_child=true /\checked_writes before_child=true /\
create_arena_env(strlit "account_deployable")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Local Opaque guest_table guestAst evaluate before_child creation_body create_route.
End Qz4fe.

Module Qz4ff.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Lemma route_reaches {F} ds p(s:state 64 F) q t:follows_route ds p s q t ->reached p s q t.
Proof.
revert p s;induction ds as[|d rest IH];intros p s R;[destruct R as[<- <-];apply reached_root|].
destruct R as(b & u & _ & Edge & Tail);eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact(IH _ _ Tail)].
Qed.
Lemma collision_fallthrough {F}(s t:state 64 F):evaluate(If collision_guard collision_stores panLang.Skip,s)=(None,t) ->t=s.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval s collision_guard) as[[[w]| | ]|];try discriminate.
destruct(negb _);[intro E;exact(False_rect _ (return_never_normal collision_stores eq_refl s t E))|rewrite evaluate_eqn;intro E;injection E;auto].
Qed.
Definition deploy_cont:=Seq(If collision_guard collision_stores panLang.Skip)creation_call.
Lemma deployable_edge_checked:unique_route[binding_tail;seq_second](selects_frame(strlit "process_create_message"))create_branch creation_call.
Proof. exact(proj2(proj2(proj2(proj2(proj2(proj2 create_route_checked)))))). Qed.


Local Opaque guest_table guestAst evaluate route_body creation_call route_site.
End Qz4ff.
