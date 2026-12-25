From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0002 ProofBatch0001.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.Guest Require Ast GasLimit.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module Qz80.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz10 Qz11 Qzc Qzb Qz3 Qz5 Qz18 Qz7f Qz12.
Open Scope N_scope.

(** A terminating path pays only for callees actually entered. A divergent
    callee can time out on every fuel and need not have a uniform price. *)
Section LoopPolicy.
Variable loop : exp 64 -> prog 64 -> option N.
Fixpoint normal_quote_using (callee:mlstring->option N) (p:prog 64) :=
prefix_grade (statement_steps p) (match p with
| Dec _ _ _ b=>normal_quote_using callee b
| Seq a b=>sum_grades (normal_quote_using callee a) (normal_quote_using callee b)
| If _ a b=>both_cost N.max (normal_quote_using callee a) (normal_quote_using callee b)
| DecCall _ _ f _ b|panLang.Call (Some(_,Some(_,(_,b)))) f _=>
sum_grades (callee f) (normal_quote_using callee b)
| panLang.Call _ f _=>callee f
| While g b=>loop g b
| _=>Some 0 end).

Fixpoint loop_obligations {F} (p:prog 64) : Prop := match p with
| Seq a b|If _ a b=>@loop_obligations F a /\ @loop_obligations F b
| Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call (Some(_,Some(_,(_,b)))) _ _=>@loop_obligations F b
| While g b=>forall extra,loop g b=Some extra -> @fine_budget F statement_steps p (statement_steps p+extra)
| _=>True end.
End LoopPolicy.

Definition normal_env {F} (callee:mlstring->option N) := forall name args p sh n,
FLOOKUP guest_table name=Some(args,(p,sh)) -> callee name=Some n -> @fine_budget F statement_steps p n.
Local Opaque guest_table evaluate source_work loop_extra_price.
Lemma normal_quote_using_sound {F} loop callee : @normal_env F callee -> forall p n,
@loop_obligations loop F p -> normal_quote_using loop callee p=Some n -> @fine_budget F statement_steps p n.
Proof.
intros prices;fix IH 1;intros p n checked Q s r t k M E good W.
pose proof W as full. rewrite source_work_unfold in W. destruct p;cbn [normal_quote_using] in Q;cbn [loop_obligations] in checked;cbn [work_layer] in W;
try solve [rewrite Q in W;injection W as <-;lia].
all:pose proof E as original;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct (normal_quote_using loop callee p) as [a|] eqn:A;[|discriminate Q]. injection Q as <-.
destruct (eval s e) as [v|];[destruct (bool_decide _)|];try solve [injection W as <-;lia].
rewrite <-source_work_unfold in W. match type of W with context [source_work _ _ ?entry] =>
destruct (source_work_total statement_steps p entry) as [j J];rewrite J in W;
destruct (evaluate(p,entry)) as [z u] eqn:B; injection E as <- _;
pose proof (IH _ _ checked A entry _ _ j M B good J) end. injection W as <-;lia.
- destruct checked as [left right]. destruct (normal_quote_using loop callee p1) as [a|] eqn:A,(normal_quote_using loop callee p2) as [b|] eqn:B;try discriminate Q.
injection Q as <-. destruct (evaluate (p1,s)) as [[z|] u] eqn:L;rewrite <-?source_work_unfold in W;
destruct (source_work_total statement_steps p1 s) as [j J];rewrite J in W.
+ injection E as <- <-;pose proof (IH _ _ left A s _ _ _ M L good J);injection W as <-;change (1+j<=1+(a+b));lia.
+ destruct (source_work_total statement_steps p2 u) as [h H];rewrite H in W.
pose proof (IH _ _ left A s _ _ _ M L ltac:(discriminate) J).
pose proof (IH _ _ right B u _ _ _ (mapped_preserved _ _ _ _ L M) E good H).
injection W as <-;change (1+(j+h)<=1+(a+b));lia.
- destruct checked as [left right]. destruct (normal_quote_using loop callee p1) as [a|] eqn:A,(normal_quote_using loop callee p2) as [b|] eqn:B;try discriminate Q.
injection Q as <-. destruct (eval s e) as [[[v]|fs|nm fs]|];try solve [injection W as <-;lia].
destruct (negb _);rewrite <-source_work_unfold in W;
match type of E with evaluate(?q,_)=_ =>
destruct (source_work_total statement_steps q s) as [j J];rewrite J in W;
first [pose proof (IH _ _ left A s _ _ _ M E good J)|pose proof (IH _ _ right B s _ _ _ M E good J)] end;
injection W as <-;lia.
- destruct (loop e p) as [a|] eqn:P;[|discriminate Q].
injection Q as <-;exact (checked _ eq_refl s _ _ k M original good full).
- unfold call_work in W. destruct (callee m) as [a|] eqn:A;
destruct o as [[dst [[tag [var h]]|]]|];try discriminate Q.
all:try (destruct (normal_quote_using loop callee h) as [b|] eqn:B;[|discriminate Q]);injection Q as <-.
all:destruct (OPT_MMAP _ _) as [vs|];[|injection W as <-;lia];
unfold lookup_code in W,E;rewrite (proj1 M) in W,E;
destruct (FLOOKUP guest_table m) as [[ps [body ret]]|] eqn:L;[|injection W as <-;lia];
destruct (andb _ _);[|injection W as <-;lia];destruct (clock s=?0);[injection W as <-;lia|];
rewrite ?fix_clock_evaluate in E.
all:lazymatch type of W with context [evaluate (?callee_body,?entry)] =>
destruct (evaluate(callee_body,entry)) as [res u] eqn:R;
assert (ok:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction);
destruct (source_work_total statement_steps callee_body entry) as [j J];rewrite J in W;
pose proof (prices _ _ _ _ _ L A entry _ _ _ M R ok J) as body_bound;
pose proof (mapped_preserved _ _ _ _ R (M:mapped entry)) as mid end.
all:destruct res as [res|];[destruct res|];cbn beta iota in W;try solve [injection W as <-;lia].
destruct (bool_decide (m0=tag));[destruct (FLOOKUP (eshapes s) m0) as [sh|];[destruct (bool_decide (shape_of v=sh) && is_valid_value s Local var v)|]|];try solve [injection W as <-;lia].
match type of W with context [source_work _ h ?entry] =>
destruct (source_work_total statement_steps h entry) as [z H];rewrite H in W;
pose proof (IH _ _ checked B entry _ _ _ mid E good H) end. injection W as <-;lia.
- destruct (callee m0) as [a|] eqn:A,(normal_quote_using loop callee p) as [b|] eqn:B;try discriminate Q.
injection Q as <-. unfold call_work in W.
destruct (OPT_MMAP _ _) as [vs|];[|injection W as <-;lia];unfold lookup_code in W,E;rewrite (proj1 M) in W,E.
destruct (FLOOKUP guest_table m0) as [[ps [body ret]]|] eqn:L;[|injection W as <-;lia].
destruct (andb _ _);[|injection W as <-;lia];destruct (clock s=?0);[injection W as <-;lia|].
rewrite ?fix_clock_evaluate in E. lazymatch type of W with context [evaluate(?callee_body,?entry)] =>
destruct (evaluate(callee_body,entry)) as [res u] eqn:R;
assert (ok:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction);
destruct (source_work_total statement_steps callee_body entry) as [j J];rewrite J in W;
pose proof (prices _ _ _ _ _ L A entry _ _ _ M R ok J) as body_bound;
pose proof (mapped_preserved _ _ _ _ R (M:mapped entry)) as mid end.
destruct res as [res|];[destruct res|];cbn beta iota in W;try solve [injection W as <-;lia].
destruct (andb _ _);[|injection W as <-;lia].
match type of W with context [source_work _ p ?entry] =>
destruct (source_work_total statement_steps p entry) as [z H];rewrite H in W;
destruct (evaluate(p,entry)) as [end_r end_s] eqn:T;injection E as <- _;
pose proof (IH _ _ checked B entry _ _ _ mid T good H) end. injection W as <-;lia.
Qed.

Definition normal_quote := normal_quote_using (loop_extra_price statement_steps).
Lemma default_loops {F} p : @loop_obligations (loop_extra_price statement_steps) F p.
Proof.
revert p;fix IH 1;intros p;destruct p;cbn [loop_obligations];try exact Logic.I;
try solve [split;apply IH|apply IH].
- intros n P s r t k M E good W;exact (checked_loop_price _ _ _ _ s k P (proj1 M) W).
- destruct o as [[dst [[tag [key h]]|]]|];try exact Logic.I;apply IH.
Qed.
Lemma normal_quote_sound {F} callee : @normal_env F callee -> forall p n,
normal_quote callee p=Some n -> @fine_budget F statement_steps p n.
Proof. intros S p n;apply normal_quote_using_sound;[exact S|apply default_loops]. Qed.
End Qz80.

Module Qz81.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz10 Qz11 Qzc Qzb Qz3 Qz5 Qz18 Qz7f Qz12.
Open Scope N_scope.

Import Qz80.
Section Reached.
Context {F:Type}.
Definition entry_call (s:state 64 F) name args body ls rt :=
exists vs,extra.OPT_MMAP (eval s) args=Some vs /\ lookup_code (code s) name vs=Some(body,(ls,rt)) /\ clock s<>0.
Inductive child_run:prog 64 -> state 64 F -> prog 64 -> state 64 F -> Prop:=
| dec_run x sh e p s val:eval s e=Some val -> sh=shape_of val ->
child_run (Dec x sh e p) s p (set_var x val s)
| seq_left_run p q s:child_run (Seq p q) s p s
| seq_right_run p q s u:evaluate(p,s)=(None,u) -> child_run (Seq p q) s q u
| branch_run g p q s w:eval s g=Some(ValWord w) ->
child_run (If g p q) s (if negb(bool_decide(w=n2w 0)) then p else q) s
| called_run kind f args s body ls rt:entry_call s f args body ls rt ->
child_run (Call kind f args) s body (set_locals ls (dec_clock s))
| bound_run key sh f args q s body ls rt:entry_call s f args body ls rt ->
child_run (DecCall key sh f args q) s body (set_locals ls (dec_clock s))
| while_body_run g p s w:eval s g=Some(ValWord w) -> w<>n2w 0 -> clock s<>0 ->
child_run (While g p) s p (dec_clock s)
| while_next_run g p s w r u:eval s g=Some(ValWord w) -> w<>n2w 0 -> clock s<>0 ->
evaluate(p,dec_clock s)=(r,u) -> (r=None \/ r=Some Continue) -> child_run (While g p) s (While g p) u
| handler_run dst tag key h f args s body ls rt exn u sh:
entry_call s f args body ls rt -> evaluate(body,set_locals ls (dec_clock s))=(Some(Exception tag exn),u) ->
FLOOKUP(eshapes s)tag=Some sh -> shape_of exn=sh -> is_valid_value s Local key exn=true ->
child_run (Call(Some(dst,Some(tag,(key,h))))f args) s h (set_var key exn (set_locals(locals s)u))
| continuation_run key sh f args q s body ls rt val u:
entry_call s f args body ls rt -> evaluate(body,set_locals ls (dec_clock s))=(Some(panSem.Return val),u) ->
shape_of val=sh -> shape_of val=rt ->
child_run (DecCall key sh f args q) s q (set_var key val (set_locals(locals s)u)).
Inductive reached (root:prog 64) (start:state 64 F):prog 64->state 64 F->Prop:=
| reached_root:reached root start root start
| reached_child p s q u:reached root start p s -> child_run p s q u -> reached root start q u.
Definition reached_budget root start p n:=forall (s:state 64 F) r t k,reached root start p s -> mapped s ->
evaluate(p,s)=(r,t) -> r<>Some TimeOut -> source_work statement_steps p s=Some k -> k<=n.
Definition reached_env root start prices:=forall f ps p sh n,FLOOKUP guest_table f=Some(ps,(p,sh)) -> prices f=Some n ->
reached_budget root start p n.
Lemma everywhere_reached root start p n:@fine_budget F statement_steps p n -> reached_budget root start p n.
Proof. intros B s r t k _;apply B. Qed.
Local Opaque evaluate guest_table source_work.
Fixpoint reached_loops root start (loop:exp 64 -> prog 64 -> option N) (p:prog 64) : Prop :=
match p with
| Seq a b|If _ a b=>reached_loops root start loop a /\ reached_loops root start loop b
| Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call (Some(_,Some(_,(_,b)))) _ _=>reached_loops root start loop b
| While g b=>forall extra,loop g b=Some extra -> reached_budget root start p (statement_steps p+extra)
| _=>True end.
Section ContextPrice.
Variable valid : prog 64 -> state 64 F -> Prop.
Variable safe : prog 64 -> bool.
Variable descend : forall p s q u,safe p=true -> mapped s -> valid p s -> child_run p s q u -> valid q u.
Definition contextual_budget p n:=forall (s:state 64 F) r t k,valid p s -> mapped s ->
evaluate(p,s)=(r,t) -> r<>Some TimeOut -> source_work statement_steps p s=Some k -> k<=n.
Definition contextual_env prices:=forall f ps p sh n,FLOOKUP guest_table f=Some(ps,(p,sh)) -> prices f=Some n ->
contextual_budget p n.
Fixpoint context_checks (loop:exp 64 -> prog 64 -> option N) (p:prog 64) : Prop :=
safe p=true /\ match p with
| Seq a b|If _ a b=>context_checks loop a /\ context_checks loop b
| Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call (Some(_,Some(_,(_,b)))) _ _=>context_checks loop b
| While g b=>forall extra,loop g b=Some extra -> contextual_budget p (statement_steps p+extra)
| _=>True end.
Definition quote_node (loop:exp 64 -> prog 64 -> option N) (callee:mlstring -> option N)
(subprice:prog 64 -> option N) (p:prog 64) :=
prefix_grade (statement_steps p) (match p with
| Dec _ _ _ b=>subprice b
| Seq a b=>sum_grades (subprice a) (subprice b)
| If _ a b=>both_cost N.max (subprice a) (subprice b)
| DecCall _ _ f _ b|panLang.Call (Some(_,Some(_,(_,b)))) f _=>
sum_grades (callee f) (subprice b)
| panLang.Call _ f _=>callee f
| While g b=>loop g b
| _=>Some 0 end).
Fixpoint region_checks (marks:prog 64 -> option N) (p:prog 64) : Prop :=
match marks p with Some n=>contextual_budget p n|None=>match p with
| Seq a b|If _ a b=>region_checks marks a /\ region_checks marks b
| Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call (Some(_,Some(_,(_,b)))) _ _=>region_checks marks b
| _=>True end end.
Lemma contextual_quote_core marks loop callee quote :
(forall p,quote p=match marks p with Some n=>Some n|None=>quote_node loop callee quote p end) ->
contextual_env callee -> forall p n,region_checks marks p ->
context_checks loop p -> quote p=Some n -> contextual_budget p n.
Proof.
intros Unfold prices;fix IH 1;intros p n Regions checked Q s r t k Reach M E good W.
rewrite Unfold in Q;destruct (marks p) as [v|] eqn:IsMark.
{ injection Q as <-;assert (Known:contextual_budget p v) by (destruct p;cbn [region_checks] in Regions;rewrite IsMark in Regions;exact Regions);exact (Known s r t k Reach M E good W). }
assert (Safe:safe p=true) by (destruct p;exact (proj1 checked)).
assert (step:forall q u,child_run p s q u -> valid q u) by (intros; eapply descend;eassumption).
pose proof W as full. rewrite source_work_unfold in W. destruct p;cbn [region_checks] in Regions;rewrite IsMark in Regions;unfold quote_node in Q;cbn beta iota in Q;cbn [context_checks] in checked;destruct checked as [_ checked];cbn [work_layer] in W;
try solve [rewrite Q in W;injection W as <-;lia].
all:pose proof E as original;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct (quote p) as [a|] eqn:A;[|discriminate Q]. injection Q as <-.
destruct (eval s e) as [v|] eqn:Val;[destruct (bool_decide _) eqn:Sh|];try solve [injection W as <-;lia].
rewrite <-source_work_unfold in W. match type of W with context [source_work _ _ ?entry] =>
destruct (source_work_total statement_steps p entry) as [j J];rewrite J in W;
destruct (evaluate(p,entry)) as [z u] eqn:B; injection E as <- _;
pose proof (IH _ _ Regions checked A entry _ _ j (step _ _ (dec_run _ _ _ _ _ _ Val (proj1(bool_decide_spec _) Sh))) M B good J) end. injection W as <-;lia.
- destruct Regions as [RegL RegR];destruct checked as [left right]. destruct (quote p1) as [a|] eqn:A,(quote p2) as [b|] eqn:B;try discriminate Q.
injection Q as <-. destruct (evaluate (p1,s)) as [[z|] u] eqn:L;rewrite <-?source_work_unfold in W;
destruct (source_work_total statement_steps p1 s) as [j J];rewrite J in W.
+ injection E as <- <-;pose proof (IH _ _ RegL left A s _ _ _ (step _ _ (seq_left_run _ _ _)) M L good J);injection W as <-;change (1+j<=1+(a+b));lia.
+ destruct (source_work_total statement_steps p2 u) as [h H];rewrite H in W.
pose proof (IH _ _ RegL left A s _ _ _ (step _ _ (seq_left_run _ _ _)) M L ltac:(discriminate) J).
pose proof (IH _ _ RegR right B u _ _ _ (step _ _ (seq_right_run _ _ _ _ L)) (mapped_preserved _ _ _ _ L M) E good H).
injection W as <-;change (1+(j+h)<=1+(a+b));lia.
- destruct Regions as [RegL RegR];destruct checked as [left right]. destruct (quote p1) as [a|] eqn:A,(quote p2) as [b|] eqn:B;try discriminate Q.
injection Q as <-. destruct (eval s e) as [[[v]|fs|nm fs]|] eqn:V;try solve [injection W as <-;lia].
pose proof(step _ _ (branch_run _ p1 p2 s v V)) as Branch;
destruct (negb _);rewrite <-source_work_unfold in W;
match type of E with evaluate(?q,_)=_ =>
destruct (source_work_total statement_steps q s) as [j J];rewrite J in W;
first [pose proof (IH _ _ RegL left A s _ _ _ Branch M E good J)|pose proof (IH _ _ RegR right B s _ _ _ Branch M E good J)] end;
injection W as <-;lia.
- destruct (loop e p) as [a|] eqn:P;[|discriminate Q].
injection Q as <-;exact (checked _ eq_refl s _ _ k Reach M original good full).
- unfold call_work in W. destruct (callee m) as [a|] eqn:A;
destruct o as [[dst [[tag [var h]]|]]|];try discriminate Q.
all:try (destruct (quote h) as [b|] eqn:B;[|discriminate Q]);injection Q as <-.
all:destruct (OPT_MMAP _ _) as [vs|] eqn:Args;[|injection W as <-;lia];
unfold lookup_code in W,E;rewrite (proj1 M) in W,E;
destruct (FLOOKUP guest_table m) as [[ps [body ret]]|] eqn:L;[|injection W as <-;lia];
destruct (andb _ _) eqn:OK;[|injection W as <-;lia];destruct (clock s=?0) eqn:Clock;[injection W as <-;lia|];
rewrite ?fix_clock_evaluate in E.
all:lazymatch type of W with context [evaluate (?callee_body,?entry)] =>
destruct (evaluate(callee_body,entry)) as [res u] eqn:R;
assert (ok:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction);
destruct (source_work_total statement_steps callee_body entry) as [j J];rewrite J in W;
lazymatch type of Args with extra.OPT_MMAP _ ?args=Some _ =>
lazymatch type of L with FLOOKUP _ ?name=_ =>
assert (Enter:entry_call s name args callee_body (FEMPTY |++ list.ZIP(map fst ps,vs)) ret)
by (exists vs;split;[exact Args|split;[unfold lookup_code;rewrite (proj1 M),L,OK;reflexivity|apply N.eqb_neq;exact Clock]]) end end;
assert (BodyReached:valid callee_body entry) by (eapply step;first [eapply called_run;exact Enter|eapply bound_run;exact Enter]);
pose proof (prices _ _ _ _ _ L A entry _ _ _ BodyReached M R ok J) as body_bound;
pose proof (mapped_preserved _ _ _ _ R (M:mapped entry)) as mid end.
all:destruct res as [res|];[destruct res|];cbn beta iota in W;try solve [injection W as <-;lia].
destruct (bool_decide (m0=tag)) eqn:Tag;[destruct (FLOOKUP (eshapes s) m0) as [sh|] eqn:Shape;[destruct (bool_decide (shape_of v=sh) && is_valid_value s Local var v) eqn:Valid|]|];try solve [injection W as <-;lia].
apply bool_decide_spec in Tag;subst m0;apply Bool.andb_true_iff in Valid as (Sh & Valid);apply bool_decide_spec in Sh.
match type of W with context [source_work _ h ?entry] =>
destruct (source_work_total statement_steps h entry) as [z H];rewrite H in W;
assert (RH:valid h entry) by (eapply step;eapply handler_run;eassumption);
pose proof (IH _ _ Regions checked B entry _ _ _ RH mid E good H) end. injection W as <-;lia.
- destruct (callee m0) as [a|] eqn:A,(quote p) as [b|] eqn:B;try discriminate Q.
injection Q as <-. unfold call_work in W.
destruct (OPT_MMAP _ _) as [vs|] eqn:Args;[|injection W as <-;lia];unfold lookup_code in W,E;rewrite (proj1 M) in W,E.
destruct (FLOOKUP guest_table m0) as [[ps [body ret]]|] eqn:L;[|injection W as <-;lia].
destruct (andb _ _) eqn:OK;[|injection W as <-;lia];destruct (clock s=?0) eqn:Clock;[injection W as <-;lia|].
rewrite ?fix_clock_evaluate in E. lazymatch type of W with context [evaluate(?callee_body,?entry)] =>
destruct (evaluate(callee_body,entry)) as [res u] eqn:R;
assert (ok:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction);
destruct (source_work_total statement_steps callee_body entry) as [j J];rewrite J in W;
lazymatch type of Args with extra.OPT_MMAP _ ?args=Some _ =>
lazymatch type of L with FLOOKUP _ ?name=_ =>
assert (Enter:entry_call s name args callee_body (FEMPTY |++ list.ZIP(map fst ps,vs)) ret)
by (exists vs;split;[exact Args|split;[unfold lookup_code;rewrite (proj1 M),L,OK;reflexivity|apply N.eqb_neq;exact Clock]]) end end;
assert (BodyReached:valid callee_body entry) by (eapply step;first [eapply called_run;exact Enter|eapply bound_run;exact Enter]);
pose proof (prices _ _ _ _ _ L A entry _ _ _ BodyReached M R ok J) as body_bound;
pose proof (mapped_preserved _ _ _ _ R (M:mapped entry)) as mid end.
destruct res as [res|];[destruct res|];cbn beta iota in W;try solve [injection W as <-;lia].
lazymatch type of W with context [if ?test then _ else _]=>destruct test eqn:Shapes in E,W end;[|injection W as <-;lia].
apply Bool.andb_true_iff in Shapes as (S1 & S2);apply bool_decide_spec in S1,S2.
match type of W with context [source_work _ p ?entry] =>
destruct (source_work_total statement_steps p entry) as [z H];rewrite H in W;
destruct (evaluate(p,entry)) as [end_r end_s] eqn:T;injection E as <- _;
assert (RC:valid p entry) by (eapply step;eapply continuation_run;eassumption);
pose proof (IH _ _ Regions checked B entry _ _ _ RC mid T good H) end. injection W as <-;lia.
Qed.
Lemma contextual_quote loop callee:contextual_env callee -> forall p n,
context_checks loop p -> normal_quote_using loop callee p=Some n -> contextual_budget p n.
Proof.
intros env p n C Q;apply (contextual_quote_core (fun _=>None) loop callee (normal_quote_using loop callee));[intros [];reflexivity|exact env| |exact C|exact Q].
clear Q C;revert p;fix IH 1;intro p;destruct p;cbn [region_checks];try exact I;try solve [apply IH|split;apply IH].
destruct o as [[dst [[tag [var h]]|]]|];try exact I;apply IH.
Qed.

End ContextPrice.
Lemma reached_quote_with_loops root start loop callee:reached_env root start callee -> forall p n,
reached_loops root start loop p -> normal_quote_using loop callee p=Some n -> reached_budget root start p n.
Proof.
intros env p n H;apply (contextual_quote (reached root start) (fun _=>true));[intros; eapply reached_child;eassumption|exact env|].
revert p H;fix IH 1;intros p;destruct p;cbn [reached_loops context_checks];intro H;split;try reflexivity;
try solve [exact H|apply IH,H|destruct H as [L R];split;apply IH;assumption].
destruct o as [[dst [[tag [var h]]|]]|];try exact I;apply IH,H.
Qed.
Lemma reached_quote_sound root start loop callee:reached_env root start callee -> forall p n,
@loop_obligations loop F p -> normal_quote_using loop callee p=Some n -> reached_budget root start p n.
Proof.
intros env p n checked;apply reached_quote_with_loops;[exact env|].
revert p checked;fix IH 1;intros p;destruct p;cbn [reached_loops loop_obligations];
try solve [trivial|apply IH|intros [A B];split;apply IH;assumption].
- intros checked j Q;apply everywhere_reached,checked,Q.
- destruct o as [[dst [[tag [key h]]|]]|];try trivial;apply IH.
Qed.
End Reached.
End Qz81.

Module Qz82.
Import Base Classical.
Import string.
Import finite_map.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz55 Qz56.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Fixpoint arithmetic_body (allow:mlstring->bool) (p:prog 64) :=
match p with
| panLang.Primitive _ _ _=>true
| panLang.Call None f _|panLang.Call (Some(Some(Local,_),None)) f _=>allow f
| Seq p q | If _ p q=>arithmetic_body allow p && arithmetic_body allow q
| Dec _ _ _ p|While _ p=>arithmetic_body allow p
| DecCall _ _ f _ p=>allow f && arithmetic_body allow p
| _=>read_only no_reads p end.
Lemma arithmetic_body_sound {F} allow (env:@read_env F allow) p :
arithmetic_body allow p=true -> @preserves_data F p.
Proof.
induction p;try solve [apply (read_only_sound _ no_reads_sound)].
all:cbn [arithmetic_body];intros A st t r C E.
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval st e);[destruct (bool_decide _)|];try solve [injection E as <- <-;reflexivity].
destruct (evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;exact (IHp A (set_locals _ st) _ _ C B).
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (extra.OPT_MMAP _ _);[destruct (pan_primop _ _);[destruct (is_valid_value _ _ _ _)|]|];injection E as <- <-;reflexivity.
- apply Bool.andb_true_iff in A as [P Q];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p1,st)) as [o u] eqn:B;pose proof (IHp1 P _ _ _ C B) as D;destruct o;[injection E as <- <-;exact D|].
rewrite (IHp2 Q _ _ _ (eq_trans (evaluate_code_invariant _ _ _ _ B) C) E);exact D.
- apply Bool.andb_true_iff in A as [P Q];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval st e) as [[[w]| | ]|];try solve [injection E as <- <-;reflexivity].
destruct (negb _);[exact (IHp1 P _ _ _ C E)|exact (IHp2 Q _ _ _ C E)].
- exact (while_preserves_data _ _ (IHp A) _ _ _ C E).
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
Fixpoint arithmetic_function (depth:nat) name :=
match depth with O=>false|S k=> match FLOOKUP guest_table name with
|Some(_,(p,_))=>arithmetic_body (arithmetic_function k) p|None=>false end end.
Theorem arithmetic_functions_sound {F} k : @read_env F (arithmetic_function k).
Proof.
induction k as [|k IH];intros f Safe;[discriminate Safe|];cbn [arithmetic_function] in Safe.
destruct (FLOOKUP guest_table f) as [[args [p sh]]|] eqn:D;[|discriminate Safe].
intros vs q ls shape Look;unfold lookup_code in Look;rewrite D in Look;destruct (_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
exact (arithmetic_body_sound _ IH _ Safe).
Qed.
Lemma fq_arithmetic_frames {F} : @preserves_call F (strlit "fq_mul") /\ @preserves_call F (strlit "fq_sub").
Proof. split;apply (arithmetic_functions_sound 2);vm_compute;reflexivity. Qed.
End Qz82.

Module Qz83.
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

Definition sha_body := function_body guestFn_sha256.
Definition sha_step := Seq (discard "sha256_block" [Var Global (strlit "sha_st");hash_ptr])
(Assign Local (strlit "i") (increment (strlit "i") (n2w 64))).
Definition sha_rank {F} (s:state 64 F) :=
match eval s hash_ptr with Some(Val(Word w))=>heapEnd-w2n w | _=>0 end.
Local Opaque guest_table evaluate.
Lemma sha_progress {F} (s t:state 64 F) : mapped s -> evaluate(sha_step,s)=(None,t) ->
sha_rank t<sha_rank s.
Proof.
intros M E;pose proof E as Run;unfold sha_step in E;destruct (seq_done _ _ _ _ E) as (u & C & S).
destruct (discard_done _ _ _ _ C) as [_ [vs args]];cbn [extra.OPT_MMAP] in args.
destruct (eval s (Var Global (strlit "sha_st"))),(eval s hash_ptr) as [actual|] eqn:ptr;try discriminate args.
cbn [hash_ptr local_arg eval extra.OPT_MMAP] in ptr.
destruct (FLOOKUP (locals s) (strlit "p")) as [[[base]|fs|nm fs]|] eqn:B,
(FLOOKUP (locals s) (strlit "i")) as [[[idx]|gs|nm' gs]|] eqn:I;try discriminate ptr.
pose proof (indexed_pointer s "p" base idx B I) as A.
pose proof (sha_call_reads s u _ hash_ptr _ M A C) as Valid.
pose proof (counter_effect_sound (strlit "p") sha_step 0 eq_refl s base B) as K.
pose proof (counter_effect_sound (strlit "i") sha_step 64 eq_refl s idx I) as Inc.
rewrite Run,(proj1 WORD_ADD_0) in K;rewrite Run in Inc.
unfold sha_rank,hash_ptr;rewrite A,(indexed_pointer _ _ _ _ K Inc),WORD_ADD_ASSOC.
cbn [ValWord];unfold writable_base in Valid;unfold word_add at 1;rewrite w2n_n2w;
change (w2n (n2w 64:word 64)) with 64;rewrite N.mod_small;
change heapEnd with 33806089704 in *;change (dimword 64) with 18446744073709551616;lia.
Qed.

Definition sha_prices := fold_left add_nested (map strlit
["sha256_state_init";"sha256_block";"bswap64";"st_be32";"st_be64";"sha256_finish"]) header_costs.
Lemma sha_prices_sound {F}: @term_sound F sha_prices.
Proof. exact (fold_property add_nested (@term_sound F) (@add_nested_sound F) _ _ (@header_costs_sound F)). Qed.
Lemma sha_step_price {F} : @terminating_budget F sha_step 1.
Proof. apply (nested_quote_sound sha_prices sha_prices_sound);vm_compute;reflexivity. Qed.

Definition sha_window := 2*(1+heapEnd).
Lemma sha_loop_price {F} g : @terminating_budget F (While g sha_step) sha_window.
Proof.
intros s r t M E Ok.
set (inv:=fun (st:state 64 F) n=>mapped st /\ n=1+sha_rank st).
assert (Bound:clock s<=2*(1+sha_rank s)+clock t).
{ eapply (ranked_while g sha_step inv 2);[|split;auto|exact E|exact Ok].
intros st n v ret u [T ->] guard nz pos Run Good;split.
- pose proof (sha_step_price (dec_clock st) _ _ T Run Good) as Price;cbn [dec_clock clock set_clock] in Price;lia.
- destruct ret as [exit|];[destruct exit|];try lia.
+ exfalso;exact (no_continue sha_step eq_refl _ _ Run).
+ exists (1+sha_rank u);split;[|split;[exact (mapped_preserved _ _ _ _ Run T)|reflexivity]].
pose proof (sha_progress (dec_clock st) u T Run) as Smaller;change (sha_rank (dec_clock st)) with (sha_rank st) in Smaller;lia. }
assert (Cap:sha_rank s<=heapEnd) by
(unfold sha_rank;destruct (eval s hash_ptr) as [[[w]| | ]|];lia).
unfold sha_window;lia.
Qed.

Definition sha_ticks := 18446744181174958418.
Theorem sha_budget {F} : @terminating_callee F (strlit "sha256") sha_ticks.
Proof.
apply (term_checked_callee _ [(strlit "p",One);(strlit "len",One);(strlit "out",One)] sha_body One);
[vm_compute;reflexivity|].
assert (weaken:forall p n m,@terminating_budget F p n -> n<=m -> @terminating_budget F p m)
by (intros p n m P L s r t M E G;pose proof (P s r t M E G);lia).
eapply weaken;[|shelve].
unfold sha_body,function_body;cbn [guestFn_sha256 body].
Ltac sha_quote := match goal with |- @terminating_budget _ ?p _ =>
let q:=eval vm_compute in (nested_quote sha_prices p) in
lazymatch q with Some ?k=>exact (nested_quote_sound sha_prices sha_prices_sound p k ltac:(vm_compute;reflexivity)) end end.
apply term_seq;[sha_quote|];apply term_decl,term_seq;[apply sha_loop_price|sha_quote].
Unshelve. apply N.le_refl.
Qed.
End Qz83.

Module Qz84.
Import Base.
Import words.
Import list.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qzc Qzf.
Open Scope N_scope.

Import option.
Import extra.
Import Qz10 Qzb Qz0.
Import Qz12.
Import Qz3.
Import Ast.
Example memory_loop_prices :
loop_prices statement_steps (function_body guestFn_memcpy)=Some(38,96) /\
loop_prices statement_steps (function_body guestFn_memzero)=Some(36,65).
Proof. vm_compute;split;reflexivity. Qed.

Import Qz1 Qz16.
Import string.
Import mlstring.
Import finite_map.
Import Qz5 Qz2b.
Import SourceSemantics.
Definition memory_fine_price name :=
if bool_decide (name=strlit "memcpy") then Some(38+96*39853227350) else
if bool_decide (name=strlit "memzero") then Some(36+65*39853227350) else None.
Lemma memory_fine_sound {F} :
@bounded_call statement_steps F (fun D=>D=ordinaryDomain) memory_fine_price.
Proof.
intros name args p ret price L Q.
unfold memory_fine_price in Q;destruct (bool_decide _) eqn:C in Q.
- apply bool_decide_spec in C;subst name;rewrite (proj2 scan_code_lookup) in L;injection L as _ <- _.
injection Q as <-. intros s k [_ D] W.
pose proof (reflected_loop_work statement_steps _ _ _ s k (proj1 memory_loop_prices) W).
pose proof (guest_memory_budget _ (proj1 checked_memory_routines) s D);lia.
- destruct (bool_decide _) eqn:Z in Q;[|discriminate Q]. apply bool_decide_spec in Z;subst name.
rewrite (proj1 scan_code_lookup) in L;injection L as _ <- _.
injection Q as <-. intros s k [_ D] W.
pose proof (reflected_loop_work statement_steps _ _ _ s k (proj2 memory_loop_prices) W).
pose proof (guest_memory_budget _ (proj2 checked_memory_routines) s D);lia.
Qed.

Lemma memcpy_fine_by_length {F} (s:state 64 F) size k :
size+32<dimword 64 -> has_word s (strlit "n") (n2w size) ->
source_work statement_steps (function_body guestFn_memcpy) s=Some k ->
k<=38+96*(size/8+size mod 8).
Proof.
intros cap arg W. pose proof (guest_scan_cost _ s _ (proj1 actual_scans) cap arg) as C.
rewrite scan_cost_exact in C.
pose proof (reflected_loop_work statement_steps _ _ _ s k (proj1 memory_loop_prices) W);lia.
Qed.
End Qz84.

Module Qz85.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qz2c Qz84 Qz2b Qzc Qz10 Qzb Qz5 Qz18 Qz1.
Open Scope N_scope.
Definition cached_price (m:summary_map) f :=
match FLOOKUP m f with Some n=>Some n|None=>memory_fine_price f end.
Definition remember_price (m:summary_map) f :=
match cached_price m f with Some _=>m|None=>
match FLOOKUP guest_table f with Some(_, (p,_))=>
match quote_layer statement_steps (cached_price m) p with Some n=>m |+ (f,n)|None=>m end
| None=>m end end.
Definition price_pass (m:summary_map) (ds:list(decl 64)) := List.fold_left (fun acc d=>match d with
| Function f=>remember_price acc (name f)|_=>acc end) ds m.
Fixpoint guest_prices (passes:nat) : summary_map :=
match passes with O=>FEMPTY|S n=>price_pass (guest_prices n) guestAst end.

Section Sound.
Context {F:Type}.
Definition cache_sound m := @bounded_call statement_steps F (fun D=>D=ordinaryDomain) (cached_price m).
Local Opaque guest_table.
Lemma remember_price_sound m name : cache_sound m -> cache_sound (remember_price m name).
Proof.
intros S. unfold remember_price. destruct (cached_price m name);[exact S|].
destruct (FLOOKUP guest_table name) as [[args [p ret]]|] eqn:L;[|exact S].
destruct (quote_layer statement_steps (cached_price m) p) as [n|] eqn:Q;[|exact S].
intros f params q sh price found entry. unfold cached_price in entry;rewrite FLOOKUP_UPDATE in entry.
destruct (decide _) as [same|diff].
- subst f;rewrite L in found;injection found as _ <- _;injection entry as <-.
exact (quote_layer_sound _ _ _ S _ _ Q).
- exact (S _ _ _ _ _ found entry).
Qed.
Lemma price_pass_sound m ds : cache_sound m -> cache_sound (price_pass m ds).
Proof. revert m;induction ds as [|d ds IH];intros m S;[exact S|].
apply IH;destruct d;try exact S;apply remember_price_sound,S. Qed.
Lemma guest_prices_sound n : cache_sound (guest_prices n).
Proof. induction n;[apply (@memory_fine_sound F)|apply price_pass_sound,IHn]. Qed.





End Sound.
End Qz85.

Module Qz86.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz1 Qz4e.
Open Scope N_scope.
Import Qz55 Qz56 Qz3.
Import Ast.
Definition global_call {F} f := forall (vs:list (panSem.v 64)) pc ls sh,lookup_code guest_table f vs=Some(pc,(ls,sh)) ->
forall (s t:state 64 F) r, code s=guest_table -> evaluate(pc,s)=(r,t) -> globals t=globals s.
Definition global_env {F} allow := forall f,allow f=true -> @global_call F f.
Definition elementary_global_frame (p:prog 64) := match p with
| Skip|Assign Local _ _|Store _ _|Store32 _ _|StoreByte _ _|panLang.Return _|Raise _ _ =>true | _=>false end.
Fixpoint globals_check (allow:mlstring->bool) (p:prog 64) := match p with
| Seq a b|If _ a b=>globals_check allow a && globals_check allow b
| Dec _ _ _ b=>globals_check allow b
| DecCall _ _ f _ b=>allow f && globals_check allow b
| panLang.Call (Some(None,None)) f _=>allow f
| _=>elementary_global_frame p end.
Definition global_frame {F} p := forall (s t:state 64 F) r,code s=guest_table ->
evaluate(p,s)=(r,t) -> globals t=globals s.
Local Opaque guest_table evaluate.
Lemma elementary_globals {F} p : elementary_global_frame p=true -> @global_frame F p.
Proof.
destruct p;intro Check;cbn [elementary_global_frame] in Check;try discriminate Check;
try match type of Check with (match ?k with Local=>_ | Global=>_ end)=_=>destruct k;[|discriminate Check] end;
intros st t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
repeat first [solve [injection E as <- <-;reflexivity]|match type of E with context [match ?x with _=>_ end]=>destruct x end].
Qed.
Lemma globals_check_sound {F} allow : @global_env F allow -> forall p,globals_check allow p=true -> @global_frame F p.
Proof.
intros Env p;induction p;cbn [globals_check];try apply elementary_globals.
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
End Qz86.

Module Qz87.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz1 Qz4e.
Open Scope N_scope.
Definition scratch_credit (gs:fmap mlstring (panSem.v 64)) :=
match FLOOKUP gs (strlit "scratch_ptr"),FLOOKUP gs (strlit "frame_mem_ptr") with
| Some(Val(Word p)),Some(Val(Word low))=>
if w2n low<=?w2n p then 1+(w2n p-w2n low)/8 else 2+dimword 64/8
| _,_=>2+dimword 64/8 end.

Lemma scratch_credit_range gs : 0<scratch_credit gs<dimword 64.
Proof.
assert (Closed:0<2+dimword 64/8<dimword 64) by (vm_compute;split;discriminate || reflexivity).
unfold scratch_credit;destruct (FLOOKUP gs (strlit "scratch_ptr")) as [[[p]| | ]|],(FLOOKUP gs (strlit "frame_mem_ptr")) as [[[low]| | ]|];try exact Closed.
destruct (N.leb_spec (w2n low) (w2n p));[|exact Closed].
pose proof (w2n_lt p);assert ((w2n p-w2n low)/8<=dimword 64/8) by (apply N.Div0.div_le_mono;lia).
change (dimword 64/8) with 2305843009213693952 in *;change (dimword 64) with 18446744073709551616 in *;lia.
Qed.

Lemma scratch_call_spends {F} bytes pc ls sh (s t:state 64 F) value :
code s=guest_table -> 8<=w2n bytes ->
lookup_code guest_table (strlit "scratch_alloc") [ValWord bytes]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),t) ->
scratch_credit (globals t)<scratch_credit (globals s).
Proof.
intros C Size L E;unfold lookup_code in L;rewrite scratch_lookup_sized in L;
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
apply (scratch_sized_return bytes _ _ _) in E;[|exact C|unfold has_word;
change (FLOOKUP (FEMPTY |+ (strlit "n",ValWord bytes)) (strlit "n")=Some(ValWord bytes));rewrite FLOOKUP_UPDATE;reflexivity].
destruct E as (p & low & P & Low & Above & Room & _ & _ & G).
change (FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord p)) in P;
change (FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord low)) in Low.
unfold scratch_credit;cbn [globals set_locals] in G;rewrite G,!FLOOKUP_UPDATE;
rewrite P,Low;change ((if w2n low<=?w2n(scratch_base bytes p) then 1+(w2n(scratch_base bytes p)-w2n low)/8 else 2+dimword 64/8) <
(if w2n low<=?w2n p then 1+(w2n p-w2n low)/8 else 2+dimword 64/8));destruct (N.leb_spec (w2n low) (w2n (scratch_base bytes p)));[|lia].
destruct (N.leb_spec (w2n low) (w2n p)) as [Ord|Bad].
- specialize (Room Ord).
assert (Div:((w2n (scratch_base bytes p)-w2n low)+1*8)/8<=(w2n p-w2n low)/8) by (apply N.Div0.div_le_mono;lia).
rewrite (N.div_add (w2n (scratch_base bytes p)-w2n low) 1 8) in Div by lia;lia.
- pose proof (w2n_lt (scratch_base bytes p));assert ((w2n (scratch_base bytes p)-w2n low)/8<=dimword 64/8) by (apply N.Div0.div_le_mono;lia);lia.
Qed.
End Qz87.

Module Qz88.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz1 Qz4e.
Open Scope N_scope.
Import Qz55 Qz56 Qz3.
Import Ast.
Import Qz86.
Import Qz87 Qz40 Qz42 Qz1c Qz3.
Definition inactive {F} key (s:state 64 F) := has_word s key (n2w 0).
Definition halt_or_spend {F} key (s t:state 64 F) := inactive key t \/ scratch_credit (globals t)<scratch_credit (globals s).
Definition progress_check {F} key p := forall (s t:state 64 F), code s=guest_table -> inactive key s ->
evaluate(p,s)=(None,t) -> halt_or_spend key s t.

Definition plain_step allow key p := globals_check allow p && Qz42.framed key p.
Definition scratch_args (args:list (exp 64)) := match args with [Const w]=>8<=?w2n w|_=>false end.
Fixpoint progress_after_reset allow key (p:prog 64) := match p with
| Seq a b=>plain_step allow key a && progress_after_reset allow key b
| If _ a b=>progress_after_reset allow key a && progress_after_reset allow key b
| Dec name _ _ b=>bool_decide(name<>key) && progress_after_reset allow key b
| DecCall name _ f args b=>if bool_decide(f=strlit "scratch_alloc") then
scratch_args args && globals_check allow b
else bool_decide(name<>key) && allow f && progress_after_reset allow key b
| _=>Qz42.framed key p end.

Lemma local_binding_inactive {F} key name v (s u:state 64 F) : name<>key -> inactive key s ->
inactive key (set_var name v (set_locals (locals s) u)).
Proof. intros D I;unfold inactive,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;
destruct (decide _);congruence || exact I. Qed.
Lemma leave_inactive {F} key name (s z:state 64 F) : name<>key -> inactive key z -> inactive key (leave_local s z name).
Proof. intros D I;unfold inactive,has_word,leave_local;cbn [set_locals locals];rewrite FLOOKUP_pan_res_var_thm;
destruct (decide _);congruence || exact I. Qed.
Lemma plain_step_normal {F} allow key p : @global_env F allow -> plain_step allow key p=true ->
forall (s t:state 64 F), code s=guest_table -> inactive key s -> evaluate(p,s)=(None,t) ->
inactive key t /\ globals t=globals s.
Proof.
intros Env C s t Code Old E;apply Bool.andb_true_iff in C as [G Fr];split;
[unfold inactive,has_word;rewrite (framed_sound key p Fr s t None E Logic.I);exact Old|
exact (globals_check_sound _ Env _ G s t _ Code E)].
Qed.
Lemma scratch_args_sound {F} args (s:state 64 F) vs : scratch_args args=true ->
extra.OPT_MMAP (eval s) args=Some vs -> exists bytes,vs=[ValWord bytes] /\ 8<=w2n bytes.
Proof.
destruct args as [|e [|e2 es]];try discriminate;destruct e;try discriminate;
cbn [scratch_args extra.OPT_MMAP eval];intros Size [= <-];exists w;split;[reflexivity|apply N.leb_le,Size].
Qed.
Local Opaque guest_table evaluate.
Theorem progress_after_reset_sound {F} allow key : @global_env F allow ->
forall p,progress_after_reset allow key p=true -> @progress_check F key p.
Proof.
intros Env p;induction p;cbn [progress_after_reset];
try solve [intros C s t Code I E;left;unfold inactive,has_word;rewrite (framed_sound key _ C s t None E Logic.I);exact I].
- intros C st t Code I E;apply Bool.andb_true_iff in C as [D C];apply bool_decide_spec in D.
destruct (normal_decl _ _ _ _ _ _ E) as (v & u & _ & B & ->).
destruct (IHp C (set_var m v st) u Code (local_binding_inactive _ _ _ st st D I) B) as [H|H];
[left;apply leave_inactive;assumption|right;exact H].
- intros C st t Code I E;apply Bool.andb_true_iff in C as [Ca Cb];destruct (seq_done _ _ _ _ E) as (u & A & B).
destruct (plain_step_normal _ _ _ Env Ca _ _ Code I A) as [Old G];destruct (IHp2 Cb u t (eq_trans (evaluate_code_invariant _ _ _ _ A) Code) Old B) as [H|H];
[left;exact H|right;rewrite <-G;exact H].
- intros C st t Code I E;apply Bool.andb_true_iff in C as [Ca Cb];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct (eval st e) as [[[w]| | ]|];try discriminate E;destruct (negb _);[apply (IHp1 Ca st t Code I E)|apply (IHp2 Cb st t Code I E)].
- intros C st t Code I E;destruct (normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & v & u & z & Args & L & Run & B & ->);rewrite Code in L.
pose proof (eq_trans (evaluate_code_invariant _ _ _ _ Run) Code) as Cu.
destruct (bool_decide _) eqn:Alloc.
+ apply bool_decide_spec in Alloc;subst;apply Bool.andb_true_iff in C as [Size G];
destruct (scratch_args_sound _ _ _ Size Args) as (w & -> & W).
right;change (scratch_credit (globals z)<scratch_credit (globals st)).
rewrite (globals_check_sound _ Env _ G (set_var m v (set_locals (locals st) u)) _ _ Cu B).
exact (scratch_call_spends _ _ _ _ (dec_clock st) _ _ Code W L Run).
+ repeat rewrite Bool.andb_true_iff in C;destruct C as [[D Safe] Tail];apply bool_decide_spec in D.
pose proof (Env _ Safe _ _ _ _ L (set_locals ls (dec_clock st)) _ _ Code Run) as G.
match type of B with evaluate(_,?entry)=_=>destruct (IHp Tail entry z Cu (local_binding_inactive _ _ _ st u D I) B) as [H|H] end.
* left;apply leave_inactive;assumption.
* right;change (scratch_credit (globals z)<scratch_credit (globals st));change (scratch_credit (globals z)<scratch_credit (globals u)) in H;rewrite G in H;exact H.
Qed.
End Qz88.

Module Qz89.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz1 Qz4e.
Open Scope N_scope.
Import Qz55 Qz56 Qz3.
Import Ast.
Import Qz86.
Definition read_grant allow f := match FLOOKUP guest_table f with
| Some (_,(p,_))=>if read_only allow p then grant f allow else allow | None=>allow end.
Lemma read_grant_sound {F} allow f : @read_env F allow -> @read_env F (read_grant allow f).
Proof.
intro Env;unfold read_grant;destruct (FLOOKUP guest_table f) as [[args [p sh]]|] eqn:D;[|exact Env].
destruct (read_only allow p) eqn:Check;[|exact Env];apply grant_sound;[exact Env|eapply read_only_entry;eassumption].
Qed.
Definition erase_read_env := fold_left read_grant (map strlit ["min";"mpt_fail";"memeq";"common_prefix_length"]) no_reads.
Import Qz76.
Lemma erase_reads_sound {F} : @read_env F erase_read_env.
Proof. exact (fold_property read_grant (@read_env F) (@read_grant_sound F) _ _ (@no_reads_sound F)). Qed.
Definition erase_global_env := grant (strlit "node_invalidate") erase_read_env.
Lemma invalidate_entry : FLOOKUP guest_table (strlit "node_invalidate") =
Some ([(strlit "nd",One)],(function_body guestFn_node_invalidate,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
Lemma erase_globals_sound {F} : @global_env F erase_global_env.
Proof.
intros f A;unfold erase_global_env,grant in A;destruct (decide _) as [Eq|D].
- subst f. intros vs pc ls sh L. unfold lookup_code in L. rewrite invalidate_entry in L.
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
assert (Empty:@global_env F (fun _=>false)) by (intros n Bad;discriminate Bad).
exact (globals_check_sound (fun _=>false) Empty (function_body guestFn_node_invalidate) eq_refl).
- intros vs pc ls sh L s t r C E;exact (f_equal snd
(erase_reads_sound f A _ _ _ _ L s t r C E)).
Qed.
End Qz89.

Module Qz8a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz60 Qz62 Qz65 Qz1 Qz4a Qz50 Qz51 Qz1c Qz64.
Open Scope N_scope.

(** The resolver saves a hash in the top frame. Its tag, cursor and link
    determine the decoder rank and live in other words of the frame. *)
Lemma witness_metadata_store mem mem' lo hi top f fs offset :
0<offset<88 -> offset<>8 -> offset<>32 -> hi<=dimword 64 ->
witness_chain mem lo hi top (f::fs) ->
(forall a,a<>(top+n2w offset)%w -> mem' a=mem a) ->
witness_chain mem' lo hi top (f::fs).
Proof.
intros Range Kind Cursor Bound (NZ & L & U & Fields & prev & Link & Rest) Same.
assert (At:forall i,i<88 -> w2n (top+n2w i)%w=w2n top+i)
by (intros i I;apply frame_slot_offset;lia).
assert (Distinct:forall i,i<88 -> i<>offset -> (top+n2w i)%w<>(top+n2w offset)%w).
{ intros i I D E;apply (f_equal w2n) in E;rewrite !At in E by lia;lia. }
cbn [witness_chain];split;[exact NZ|split;[exact L|split;[exact U|split]]].
- destruct f;cbn [frame_fields] in *;rewrite Same by (apply Distinct;lia);[exact Fields|].
rewrite (Same (top+n2w 32)%w) by (apply Distinct;lia);exact Fields.
- exists prev;split.
+ rewrite Same;[exact Link|intro E;apply (f_equal w2n) in E;rewrite At in E by lia;lia].
+ apply (witness_chain_protected fs mem mem' (w2n top+88));try assumption;try lia.
intros a H;apply Same;intros ->;rewrite At in H by lia;lia.
Qed.

Definition resolve_tail := match snd witness_loop with
| If _ _ (If _ (Dec _ _ _ (DecCall _ _ _ _ tail)) _) =>tail
| _=>panLang.Skip end.
Definition resolve_mode (descend:bool) : N := if descend then 1 else 0.

Theorem resolved_witness_state {F} descend (s t:state 64 F) root data size hash lo hi f fs free :
has_word s top_key root ->
FLOOKUP (locals s) (strlit "r")=Some(panSem.RStruct
[ValWord(n2w(resolve_mode descend));ValWord data;ValWord size;ValWord hash]) ->
hi<=dimword 64 -> witness_chain (memory s) lo hi root (f::fs) ->
evaluate(resolve_tail,s)=(None,t) ->
has_word t top_key root /\ has_word t empty_mode (n2w(resolve_mode descend)) /\
(if descend then has_word t (strlit "cur_p") data /\ has_word t (strlit "cur_n") size
else has_word t (strlit "result") data) /\
globals t=globals s /\ witness_chain (memory t) lo hi root (f::fs) /\
decoder_rank free (f::fs) (resolve_mode descend)<decoder_rank free (f::fs) 2.
Proof.
intros Top R Bound Chain E;unfold resolve_tail in E.
cbv [witness_loop snd Qz3.function_body Ast.guestFn__decode_witness_node_body body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite R in E.
destruct descend;cbn [resolve_mode] in *.
all: destruct (seq_done _ _ _ _ E) as (u & Store & Assigns).
all: assert (Address:=increment_eval s top_key root (n2w 80) Top);unfold increment,top_key in Address.
- assert (V:eval s (RField 3 (Var Local (strlit "r")))=Some(ValWord hash)) by (cbn [eval];rewrite R;reflexivity).
destruct (stored_word _ _ _ _ _ _ Address V Store) as (_ & _ & Same).
destruct (store_keeps_bindings _ _ _ _ Store) as [L G].
destruct (seq_done _ _ _ _ Assigns) as (v & SetP & Rest).
destruct (seq_done _ _ _ _ Rest) as (z & SetN & SetMode).
destruct (assignment_state _ _ _ _ SetP) as (p & P & ->).
cbn [eval] in P;rewrite L,R in P;injection P as <-.
destruct (assignment_state _ _ _ _ SetN) as (n & N0 & ->).
cbn [eval set_var set_locals locals] in N0;rewrite FLOOKUP_UPDATE,L,R in N0;injection N0 as <-.
destruct (assignment_state _ _ _ _ SetMode) as (m & [= <-] & ->).
unfold has_word,top_key,empty_mode in *;cbn [set_var set_locals locals globals memory];
rewrite !FLOOKUP_UPDATE,L;repeat first [assumption|reflexivity|match goal with |- _ /\ _ => split end];try assumption;try reflexivity;
try (eapply witness_metadata_store;[| | |exact Bound|exact Chain|exact Same];lia);
unfold decoder_rank;lia.
- destruct (stored_word s _ _ (Const(n2w 0)) _ (n2w 0) Address eq_refl Store) as (_ & _ & Same).
destruct (store_keeps_bindings _ _ _ _ Store) as [L G].
destruct (seq_done _ _ _ _ Assigns) as (v & SetResult & SetMode).
destruct (assignment_state _ _ _ _ SetResult) as (p & P & ->).
cbn [eval] in P;rewrite L,R in P;injection P as <-.
destruct (assignment_state _ _ _ _ SetMode) as (m & [= <-] & ->).
unfold has_word,top_key,empty_mode in *;cbn [set_var set_locals locals globals memory];
rewrite !FLOOKUP_UPDATE,L;repeat first [assumption|reflexivity|match goal with |- _ /\ _ => split end];try assumption;try reflexivity;
try (eapply witness_metadata_store;[| | |exact Bound|exact Chain|exact Same];lia);
unfold decoder_rank;lia.
Qed.
End Qz8a.

Module Qz8b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz60 Qz62 Qz65 Qz1 Qz4a Qz50 Qz51 Qz1c Qz64.
Open Scope N_scope.

Import asm.


Definition advance_branch := match snd witness_loop with
| If _ _ (If _ _ (If _ _ (Dec _ _ _ (Seq _ (If _ _
(Dec _ _ _ (Dec _ _ _ (Seq _ (Seq _ next)))))))))=> next
| _=>panLang.Skip end.

Lemma updated_branch_cursor mem mem' root lo hi slot fs :
hi<=dimword 64 -> slot<15 -> witness_chain mem lo hi root (BranchFrame slot::fs) ->
mem' (root+n2w 32)%w=panSem.Word(n2w(slot+1)) ->
(forall x,x<>(root+n2w 32)%w -> mem' x=mem x) ->
witness_chain mem' lo hi root (BranchFrame(slot+1)::fs).
Proof.
intros Cap I (NZ & L & U & (_ & Kind & _) & prev & Link & Rest) Written Other.
assert (At:forall i,i<88 -> w2n (root+n2w i)%w=w2n root+i)
by (intros i LT;apply frame_slot_offset;lia).
cbn [witness_chain frame_fields];split;[exact NZ|split;[exact L|split;[exact U|split]]].
- split;[lia|split;[|exact Written]]. rewrite Other;[exact Kind|].
intro E;apply (f_equal w2n) in E;rewrite !At in E by lia;lia.
- exists prev;split.
+ rewrite Other;[exact Link|intro E;apply (f_equal w2n) in E;rewrite At in E by lia;lia].
+ apply (witness_chain_protected fs mem mem' (w2n root+88));auto;try lia.
intros a A;apply Other;intros ->;rewrite At in A by lia;lia.
Qed.

Theorem advance_witness_state {F} (s t:state 64 F) root lo hi slot fs free :
slot<15 -> has_word s top_key root -> has_word s (strlit "i") (n2w slot) ->
hi<=dimword 64 -> witness_chain (memory s) lo hi root (BranchFrame slot::fs) ->
evaluate(advance_branch,s)=(None,t) ->
has_word t top_key root /\ has_word t (strlit "slot") (n2w(slot+1)) /\
has_word t empty_mode (n2w 2) /\ globals t=globals s /\
witness_chain (memory t) lo hi root (BranchFrame(slot+1)::fs) /\
decoder_rank free (BranchFrame(slot+1)::fs) 2 < decoder_rank free (BranchFrame slot::fs) 0.
Proof.
intros Small Top Index Cap Chain Run.
destruct (seq_done _ _ _ _ Run) as (u & Inc & Test).
destruct (assignment_state _ _ _ _ Inc) as (i & I & ->).
pose proof (increment_eval s _ _ (n2w 1) Index) as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as <-.
set (u:=set_var (strlit "i") (ValWord(n2w(slot+1))) s) in *.
rewrite evaluate_eqn in Test;cbn [evaluate_body eval] in Test.
assert (IU:has_word u (strlit "i") (n2w(slot+1))).
{ unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite IU in Test;cbn [ValWord word_cmp] in Test.
assert (Cmp:word_lt (n2w(slot+1):word 64) (n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change ((9223372036854775808<=?(slot+1) mod 18446744073709551616)=false /\
(slot+1) mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Cmp in Test.
destruct (seq_done _ _ _ _ Test) as (v & Store & Assigns).
assert (TU:has_word u top_key root).
{ unfold u,has_word,top_key;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top. }
pose proof (increment_eval u _ _ (n2w 32) TU) as Addr;unfold increment,top_key in Addr.
destruct (stored_word u v _ (Var Local (strlit "i")) _ _ Addr IU Store) as (_ & W & Other).
pose proof (updated_branch_cursor (memory u) (memory v) root lo hi slot fs Cap Small Chain W Other) as New.
destruct (store_keeps_bindings _ _ _ _ Store) as (L & G).
destruct (seq_done _ _ _ _ Assigns) as (z & S & M).
assert (IV:has_word v (strlit "i") (n2w(slot+1))) by (unfold has_word;rewrite L;exact IU).
pose proof (assign_from_word _ _ _ _ _ IV S) as ->.
destruct (assignment_state _ _ _ _ M) as (m & [= <-] & ->).
unfold has_word,empty_mode,top_key in *;cbn [set_var set_locals locals globals memory];rewrite !FLOOKUP_UPDATE,L;
repeat first [assumption|reflexivity|match goal with |- _ /\ _ => split end].
apply decoder_branch_advance,Small.
Qed.
End Qz8b.

Module Qz8c.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz18 Qz20 Qz27 Qz21 Qz26 Qz28.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz16 Qz24 Qz40.
Import Qz41 Qz38.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz25 Qzb.
Import Qz42 Qz43 Qz19.
Import Qz44 Qz1c Qz40.
Import Qz60 Qz62 Qz66 Qz4a Qz50 Qz51 Qz65 Qz64.
Import Qz46 Qz68.
Import option.
Import Qz69 Qz55 Qz56.
Import Qz48 Qz6a Qz70 Qz6f Qz72.
Import Qz73 Qz45 Qz4c Qz4b.
Import SourceSemantics Parameters.
Import Qz52 Qz51 Qz50 Qz4d Qz63 Qz4e.
Import Qz5c Qz67.
Import GasLimit.
Definition gas_addr key (offset:N) : exp 64 := Op Add [Var Global key;Const(n2w offset)].
Definition gas_load key offset := panLang.Load One (gas_addr key offset).
Lemma gas_address_eval {F} (s:state 64 F) key p offset :
FLOOKUP (globals s) key=Some(ValWord p) -> eval s (gas_addr key offset)=Some(ValWord(p+n2w offset)%w).
Proof. intro P;unfold gas_addr;cbn [eval extra.OPT_MMAP];rewrite P.
change (Some(ValWord(p+(n2w offset+n2w 0))%w)=Some(ValWord(p+n2w offset)%w));rewrite (proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma after_raise_guard {F} g eid arg tail (s t:state 64 F) value :
evaluate(Seq (If g (Raise eid arg) panLang.Skip) tail,s)=(Some(panSem.Return value),t) ->
eval s g=Some(ValWord(n2w 0)) /\ evaluate(tail,s)=(Some(panSem.Return value),t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]|fs|nm fs]|] eqn:G;try discriminate E.
destruct (bool_decide (w=n2w 0)) eqn:Z;cbn [negb] in E.
- apply bool_decide_spec in Z;subst w;rewrite (evaluate_eqn panLang.Skip) in E;auto.
- rewrite (evaluate_eqn (Raise _ _)) in E;cbn [evaluate_body] in E.
destruct (FLOOKUP _ _),(eval s arg);try discriminate E;destruct (_ && _)%bool;discriminate E.
Qed.
Lemma return_after_store {F} a e q (s t:state 64 F) v :
evaluate(Seq (Store a e) q,s)=(Some(panSem.Return v),t) ->
exists u,evaluate(Store a e,s)=(None,u) /\ evaluate(q,u)=(Some(panSem.Return v),t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(Store a e,s)) as [[r|] u] eqn:W;[injection E as -> ->;pose proof (Qz73.ordinary_code_sound (Store a e) eq_refl _ _ _ W);contradiction|eauto].
Qed.
Lemma stored_value {F} (s t:state 64 F) a e : evaluate(Store a e,s)=(None,t) -> exists v,eval s e=Some v.
Proof. rewrite evaluate_eqn;cbn [evaluate_body];destruct (eval s a) as [[[x]|xs|n xs]|],(eval s e);try discriminate;eauto. Qed.

Theorem charge_gas_debit {F} (s t:state 64 F) ev before amount ret :
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) -> has_word s (strlit "amount") amount ->
eval s (gas_load (strlit "ev") 64)=Some(ValWord before) ->
evaluate(function_body guestFn_charge_gas,s)=(Some(panSem.Return ret),t) ->
exists after,memory t (ev+n2w 64)%w=panSem.Word after /\ w2n after+w2n amount=w2n before.
Proof.
intros Ev Amt Gas E;unfold function_body in E;cbn [guestFn_charge_gas body] in E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (gl & u & Loaded & Body & ->).
change (eval s (gas_load (strlit "ev") 64)=Some gl) in Loaded;rewrite Gas in Loaded;injection Loaded as <-.
set (entry:=set_var (strlit "gl") (ValWord before) s) in *.
destruct (after_raise_guard _ _ _ _ _ _ _ Body) as (Guard & Stores).
assert (G:has_word entry (strlit "gl") before /\ has_word entry (strlit "amount") amount).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct G as [Bal Cost].
assert (Fits:w2n amount<=w2n before).
{ cbn [eval] in Guard;rewrite Bal,Cost in Guard;cbn [ValWord word_cmp] in Guard;rewrite word_lo_w2n in Guard.
destruct (N.ltb_spec (w2n before) (w2n amount));[discriminate|assumption]. }
destruct (return_after_store _ _ _ _ _ _ Stores) as (x & Debit & Next).
assert (Diff:eval entry (Op Sub [Var Local (strlit "gl");Var Local (strlit "amount")])=Some(ValWord(before-amount)%w))
by (cbn [eval extra.OPT_MMAP];rewrite Bal,Cost;reflexivity).
pose proof (gas_address_eval entry _ ev 64 Ev) as Slot.
destruct (stored_word _ _ _ _ _ _ Slot Diff Debit) as (_ & Balance & _).
destruct (store_keeps_bindings _ _ _ _ Debit) as (Loc & Globals).
destruct (return_after_store _ _ _ _ _ _ Next) as (y & Charge & Run).
destruct (stored_value _ _ _ _ Charge) as (val & Sum).
destruct (addition_inputs _ _ _ _ Sum) as (left & right & _ & _ & ->).
assert (EvX:FLOOKUP (globals x) (strlit "ev")=Some(ValWord ev)) by (rewrite Globals;exact Ev).
destruct (stored_word _ _ _ _ _ _ (gas_address_eval x _ ev 184 EvX) Sum Charge) as (_ & _ & Other).
rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;destruct (_<=?_);[injection Run as <- <-|discriminate Run].
exists (before-amount)%w;split.
- change (memory y (ev+n2w 64)%w=panSem.Word(before-amount)%w).
rewrite Other;[exact Balance|intro Eq;pose proof (proj1 (Qz68.offset_equal ev 64 184 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) Eq) as Bad;discriminate Bad].
- rewrite word_sub_w2n by (apply WORD_LS;exact Fits);lia.
Qed.
End Qz8c.

Module Qz8d.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz60 Qz62 Qz65 Qz1 Qz4a Qz50 Qz51 Qz1c Qz64.
Open Scope N_scope.

Import asm.


Import Qz8a Qz8b Qz5c Qz8c.

Import Qz74 Qz63 Qz4e Qz4d Qz52 Qz40 Qz18 Qz70.

Lemma save_frame_window {F} (s t:state 64 F) q after finish top :
has_word s (strlit "rec") q -> has_word s (strlit "after") after ->
has_word s (strlit "end") finish -> has_word s top_key top ->
w2n q+24<=dimword 64 -> evaluate(save_frame,s)=(None,t) ->
forall a,w2n a<w2n q \/ w2n q+24<=w2n a -> memory t a=memory s a.
Proof.
intros Q A Fin Top Room B.
destruct (seq_done _ _ _ _ B) as (s1 & W0 & B1).
destruct (seq_done _ _ _ _ B1) as (s2 & W8 & B2).
destruct (seq_done _ _ _ _ B2) as (s3 & W16 & B3).
destruct (seq_done _ _ _ _ B3) as (s4 & SetT & B4).
destruct (seq_done _ _ _ _ B4) as (s5 & SetP & SetE).
destruct (store_keeps_bindings _ _ _ _ W0) as [L1 _].
destruct (store_keeps_bindings _ _ _ _ W8) as [L2 _].
assert (Q1:has_word s1 (strlit "rec") q) by (unfold has_word;rewrite L1;exact Q).
assert (Q2:has_word s2 (strlit "rec") q) by (unfold has_word;rewrite L2,L1;exact Q).
assert (F1:has_word s1 (strlit "end") finish) by (unfold has_word;rewrite L1;exact Fin).
assert (T2:has_word s2 top_key top) by (unfold has_word;rewrite L2,L1;exact Top).
destruct (stored_word s s1 (local_word "rec") (local_word "after") _ _ Q A W0) as (_ & _ & M0).
destruct (stored_word s1 s2 _ (local_word "end") _ _ (increment_eval _ _ _ (n2w 8) Q1) F1 W8) as (_ & _ & M8).
destruct (stored_word s2 s3 _ (local_word "top") _ _ (increment_eval _ _ _ (n2w 16) Q2) T2 W16) as (_ & _ & M16).
destruct (assignment_state _ _ _ _ SetT) as (? & _ & ->).
destruct (assignment_state _ _ _ _ SetP) as (? & _ & ->).
destruct (assignment_state _ _ _ _ SetE) as (? & _ & ->).
intros a Outside;cbn [set_var set_locals memory].
rewrite M16,M8,M0;try reflexivity;intros ->;rewrite ?frame_slot_offset in Outside by lia;lia.
Qed.

Theorem validator_push_keeps_witness {F} (s t:state 64 F) hp fp ceiling after finish top :
mapped s -> validator_arena hp fp ceiling s ->
has_word s (strlit "after") after -> has_word s (strlit "end") finish -> has_word s top_key top ->
evaluate(allocate_and_save,s)=(None,t) ->
validator_arena hp fp ceiling t /\ unchanged_below s t (w2n fp) /\
forall a,ceiling<=w2n a -> memory t a=memory s a.
Proof.
intros M Arena A Fini Top E.
destruct (push_scratch_footprint _ _ _ _ _ M Arena E) as [Post Below];split;[exact Post|split;[exact Below|]].
destruct Arena as (sp & [Hp [Fp Sp]] & Order & Ceiling).
destruct (normal_bind _ _ _ _ _ _ _ E) as (vs & b & ls & sh & ret & z & u & Args & Look & B & U & ->).
change (Some [ValWord (n2w 24)]=Some vs) in Args;injection Args as <-.
rewrite (proj1 M) in Look;unfold lookup_code in Look;rewrite scratch_lookup in Look.
destruct (_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
match type of B with evaluate(_,?st)=_=>set (entry:=st) in B end.
assert (Narg:has_word entry (strlit "n") (n2w 24)).
{ change (FLOOKUP (FEMPTY |+ (strlit "n",ValWord(n2w 24:word 64))) (strlit "n")=Some(ValWord(n2w 24:word 64)));rewrite FLOOKUP_UPDATE;reflexivity. }
destruct (scratch_sized_return _ entry z ret (proj1 M) Narg B) as (old & low & Old & Lower & Above & Room & -> & Mem & Globals).
change (globals entry) with (globals s) in *;rewrite Sp in Old;injection Old as <-;rewrite Fp in Lower;injection Lower as <-.
specialize (Room ltac:(unfold ordered_arenas in Order;tauto));change (w2n(n2w 24:word 64)) with 24 in Room.
set (q:=scratch_base (n2w 24) sp) in *.
match type of U with evaluate(_,?st)=_=>set (start:=st) in U end.
assert (Pre:has_word start (strlit "rec") q /\ has_word start (strlit "after") after /\
has_word start (strlit "end") finish /\ has_word start top_key top).
{ unfold start,has_word,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Pre as (Q & A' & F' & T').
pose proof (w2n_lt sp).
intros a X;change (memory u a=memory s a).
rewrite (save_frame_window start u q after finish top Q A' F' T' ltac:(lia) U a ltac:(right;lia)).
change (memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
End Qz8d.

Module Qz8e.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz60 Qz62 Qz65 Qz1 Qz4a Qz50 Qz51 Qz1c Qz64.
Open Scope N_scope.

Import asm.


Import Qz8a Qz8b Qz8c.

Import Qz63 Qz4e Qz4d Qz52 Qz40 Qz18 Qz70.

Import Qz5 Qz3 Qz8d Qz75 Qz57 Qz53 Qz58 Qz3f Qz5c Qz56 Qz55 Qz3d Qz3a Qz74 Qz26.
Import panProps.

Definition unchanged_above {F} (s t:state 64 F) ceiling :=
forall a,ceiling<=w2n a -> memory t a=memory s a.
Local Opaque evaluate guest_table.

Lemma consume_keeps_above {F} (s t:state 64 F) hp fp ceiling top finish :
mapped s -> validator_arena hp fp ceiling s ->
has_word s top_key top -> has_word s (strlit "end") finish ->
evaluate(consume_item,s)=(None,t) -> unchanged_above s t ceiling.
Proof.
intros M Arena Top End E;rewrite consume_shape in E.
destruct (normal_bind _ _ _ _ _ _ _ E) as (vs & b & ls & sh & h & z & u & Args & Look & B & U & ->).
rewrite (proj1 M) in Look.
pose proof (rlp_header_preserves_memory_and_globals _ _ _ _ Look (set_locals ls (dec_clock s)) z _ (proj1 M) B) as Keep.
unfold memory_globals in Keep;injection Keep as Mem G.
set (s1:=set_var (strlit "h") h (set_locals (locals s) z)) in *.
destruct (normal_decl _ _ _ _ _ _ U) as (payload & v & Vp & V & ->).
set (s2:=set_var (strlit "payload") payload s1) in *.
destruct (normal_decl _ _ _ _ _ _ V) as (aval & y & Va & Y & ->).
destruct (addition_inputs _ _ _ _ Va) as (a & bword & _ & _ & ->).
set (s3:=set_var (strlit "after") (ValWord(a+bword)%w) s2) in *.
assert (M3:mapped s3) by (eapply (mapped_preserved _ _ _ _ B);exact M).
assert (A3:validator_arena hp fp ceiling s3).
{ destruct Arena as (sp & Ptr & Order & Cap);exists sp;split;[|auto].
change (arena_pointers z hp fp sp);unfold arena_pointers;rewrite G;exact Ptr. }
assert (Loc:has_word s3 top_key top /\ has_word s3 (strlit "end") finish /\
has_word s3 (strlit "after") (a+bword)%w).
{ unfold has_word,s3,s2,s1,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as (T3 & F3 & After).
rewrite (evaluate_eqn enter_or_advance) in Y;cbn [enter_or_advance evaluate_body] in Y.
destruct (eval s3 _) as [[[w]| | ]|];try discriminate Y.
intros x High;change (memory y x=memory s x).
destruct (negb _).
- destruct (validator_push_keeps_witness s3 y hp fp ceiling _ _ _ M3 A3 After F3 T3 Y) as (_ & _ & H).
rewrite H by assumption;exact (f_equal (fun m=>m x) Mem).
- destruct (assignment_state _ _ _ _ Y) as (? & _ & ->);exact (f_equal (fun m=>m x) Mem).
Qed.

Lemma validator_iteration_keeps_above {F} (s t:state 64 F) hp fp ceiling base limit pos finish top floor ends :
mapped s -> validator_arena hp fp ceiling s -> running_parser s base limit pos finish top floor ends ->
evaluate(snd validator_loop,s)=(None,t) -> unchanged_above s t ceiling.
Proof.
intros M A (P & End & Top & _) E;rewrite validator_body_shape,evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s _) as [[[w]| | ]|];try discriminate E.
destruct (negb _).
- assert (R:@preserves_data F complete_item) by (apply (read_only_sound _ no_reads_sound);reflexivity).
pose proof (R _ _ _ (proj1 M) E) as Eq;unfold memory_globals in Eq;injection Eq as Mem G.
intros x _;now rewrite Mem.
- exact (consume_keeps_above s t hp fp ceiling top finish M A Top End E).
Qed.

Theorem validator_loop_keeps_above {F} (s t:state 64 F) hp fp ceiling base limit n :
mapped s -> validator_arena hp fp ceiling s -> parser_invariant base limit s n ->
evaluate(While (fst validator_loop) (snd validator_loop),s)=(None,t) -> unchanged_above s t ceiling.
Proof.
revert s t;induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros s t M Arena Inv Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct (eval s (fst validator_loop)) as [[[w]| | ]|] eqn:G;try discriminate Run.
destruct (negb _) eqn:Go;[|injection Run as <-;intros x _;reflexivity].
destruct Inv as [[Stop _]|(pos & finish & top & floor & ends & Live & ->)].
{ rewrite validator_guard in G;cbn [eval local_word] in G;rewrite Stop in G;
change (Some(ValWord(n2w 0:word 64))=Some(ValWord w)) in G;injection G as <-;discriminate Go. }
destruct (clock s=?0);[discriminate Run|].
destruct (evaluate(snd validator_loop,dec_clock s)) as [[r|] u] eqn:E.
- destruct r;try discriminate Run.
+ exfalso;exact (break_free_sound (snd validator_loop) eq_refl (dec_clock s) u E).
+ exfalso;exact (falls_without_continue_sound (snd validator_loop) eq_refl (dec_clock s) u E).
- destruct (live_body_descends (dec_clock s) u base limit pos finish top floor ends M Live E) as (m & smaller & next).
assert (Eff:@within_region F (snd validator_loop)).
{ cbv [validator_loop snd Qz3.function_body Ast.guestFn__rlp_validate_items_body body];validator_effect. }
assert (Start:region s (dec_clock s) hp fp ceiling) by (split;[exact M|split;[exact Arena|repeat split;reflexivity]]).
destruct (Eff _ _ _ _ _ _ _ Start E Logic.I) as (Mu & Au & Below).
pose proof (validator_iteration_keeps_above (dec_clock s) u hp fp ceiling base limit pos finish top floor ends M Arena Live E) as Prior.
intros x X;rewrite (IH _ smaller u t Mu Au next Run x X);exact (Prior x X).
Qed.
Lemma falls_without_return {F} p : falls_without_continue p=true ->
forall (s t:state 64 F) v,evaluate(p,s)<>(Some(panSem.Return v),t).
Proof.
induction p;intros ok st t vret E;try discriminate ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct (eval st e);[|discriminate E];destruct (bool_decide _);[|discriminate E].
destruct (evaluate(p,_)) as [r u] eqn:B;injection E as -> _;exact (IHp ok _ _ vret B).
- destruct (eval st e);[destruct (is_valid_value _ _ _ _)|];discriminate E.
- destruct (eval st e) as [[[w]|fs|nm fs]|], (eval st e0);try discriminate E;destruct (mem_stores _ _ _ _);discriminate E.
- apply Bool.andb_true_iff in ok as [A B];destruct (evaluate(p1,st)) as [[r|] u] eqn:U.
+ injection E as -> ->;exact (IHp1 A _ _ vret U).
+ exact (IHp2 B _ _ vret E).
- apply Bool.andb_true_iff in ok as [A B];destruct (eval st e) as [[[w]|fs|nm fs]|];try discriminate E.
destruct (negb _);[exact (IHp1 A _ _ vret E)|exact (IHp2 B _ _ vret E)].
- destruct (extra.OPT_MMAP _ _);[|discriminate E];destruct (lookup_code _ _ _) as [[b [ls sh]]|];[|discriminate E].
destruct (clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E;destruct (evaluate(b,_)) as [[r|] u] eqn:B;[destruct r|];try discriminate E.
destruct (_ && _)%bool;[|discriminate E];destruct (evaluate(p,_)) as [r z] eqn:U;injection E as -> _;exact (IHp ok _ _ vret U).
Qed.

Lemma while_without_return {F} g p : falls_without_continue p=true ->
forall (s t:state 64 F) v,evaluate(While g p,s)<>(Some(panSem.Return v),t).
Proof.
intros Shape s;remember (clock s) as n;revert s Heqn;induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros s -> t v E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]| | ]|];try discriminate E;destruct (negb _);[|discriminate E].
destruct (clock s=?0) eqn:C;[discriminate E|apply N.eqb_neq in C].
destruct (evaluate(p,dec_clock s)) as [r u] eqn:B.
assert (Small:clock u<clock s) by (pose proof (evaluate_clock _ _ _ _ B) as K;cbn [clock dec_clock set_clock] in K;lia).
destruct r as [r|];[destruct r|];try discriminate E;try exact (IH _ Small u eq_refl t v E).
injection E as -> ->;exact (falls_without_return p Shape _ _ _ B).
Qed.

Theorem validator_return_keeps_above {F} (s t:state 64 F) hp fp ceiling value :
mapped s -> validator_arena hp fp ceiling s ->
evaluate(Qz3.function_body Ast.guestFn__rlp_validate_items_body,s)=(Some(panSem.Return value),t) ->
unchanged_above s t ceiling.
Proof.
intros M Arena E;rewrite validator_entry_shape in E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (zero & u & [= <-] & B1 & ->).
destruct (returned_decl _ _ _ _ _ _ _ B1) as (pos & v & P & B2 & ->).
destruct (returned_decl _ _ _ _ _ _ _ B2) as (finish & y & End & B3 & ->).
destruct (addition_inputs _ _ _ _ End) as (base & len & Base & Len & ->).
cbn [local_word eval set_var set_locals locals] in P,Base;rewrite !FLOOKUP_UPDATE in P,Base.
change (FLOOKUP (locals s) (strlit "p")=Some pos) in P.
change (FLOOKUP (locals s) (strlit "p")=Some(ValWord base)) in Base;rewrite Base in P;injection P as <-.
destruct (returned_decl _ _ _ _ _ _ _ B3) as (one & z & [= <-] & Z & ->).
match type of Z with evaluate(_,?st)=_=>set (entry:=st) in * end.
set (limit:=cursor_offset base (base+len)%w).
assert (off:cursor_offset base base=0) by (unfold cursor_offset;rewrite WORD_SUB_REFL;reflexivity).
assert (ranked:parser_invariant base limit entry (live_rank base limit base [])).
{ right;exists base,(base+len)%w,(n2w 0),0,([]:list (word 64));split;[|reflexivity].
unfold running_parser,has_word;cbn [entry set_locals set_var locals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
rewrite off;split;[lia|split;[split;[reflexivity|unfold limit;lia]|contradiction]]. }
rewrite evaluate_eqn in Z;cbn [evaluate_body] in Z;rewrite fix_clock_evaluate in Z.
destruct (evaluate(While (fst validator_loop) (snd validator_loop),entry)) as [[r|] final] eqn:Loop.
- injection Z as -> ->;exfalso;exact (while_without_return _ (snd validator_loop) eq_refl _ _ _ Loop).
- rewrite evaluate_eqn in Z;cbn [evaluate_body eval] in Z;destruct (_<=?_) ;[injection Z as _ <-|discriminate Z].
exact (validator_loop_keeps_above entry final hp fp ceiling base limit _ M Arena ranked Loop).
Qed.
End Qz8e.

Module Qz8f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz63 Qz74 Qz70 Qz75 Qz8e Qz4d Qz67 Qz1.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Definition normal_or_return (r:option(result 64)) :=
match r with None|Some(panSem.Return _)=>True | _=>False end.

Lemma ordinary_call_exit {F} f args (s t:state 64 F) r :
evaluate(Call (Some(None,None)) f args,s)=(r,t) -> normal_or_return r ->
exists vs p ls rt v u, extra.OPT_MMAP (eval s) args=Some vs /\
lookup_code (code s) f vs=Some(p,(ls,rt)) /\
evaluate(p,set_locals ls (dec_clock s))=(Some(panSem.Return v),u) /\
r=None /\ t=set_locals (locals s) u.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body].
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A;
[destruct (lookup_code _ _ _) as [[p [ls rt]]|] eqn:L|];try (intros [= <- <-];contradiction).
destruct (clock s=?0);[intros [= <- <-];contradiction|];rewrite fix_clock_evaluate.
destruct (evaluate(p,_)) as [[z|] u] eqn:E;[destruct z|];try (intros [= <- <-];contradiction).
destruct (negb _);[intros [= <- <-];contradiction|intros [= <- <-] _;eauto 12].
Qed.

Definition releasing_handler eid key fn args : prog 64 :=
Seq (Call (Some(None,None)) fn args) (Raise eid (Var Local key)).
Lemma releasing_handler_exit {F} eid key fn args (s t:state 64 F) r :
evaluate(releasing_handler eid key fn args,s)=(r,t) -> normal_or_return r -> False.
Proof.
unfold releasing_handler;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
destruct (evaluate(Call _ _ _,s)) as [[z|] u] eqn:E.
- intros [= <- <-] Good;destruct (ordinary_call_exit _ _ _ _ _ E Good) as (? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _);discriminate.
- rewrite evaluate_eqn;cbn [evaluate_body];destruct (FLOOKUP _ _),(eval u (Var Local key));try (intros [= <- <-];contradiction).
destruct (_ && _)%bool;intros [= <- <-];contradiction.
Qed.

Lemma caught_call_exit {F} f args eid key fn cleanup (s t:state 64 F) r :
evaluate(Call (Some(None,Some(eid,(key,releasing_handler eid key fn cleanup)))) f args,s)=(r,t) ->
normal_or_return r ->
exists vs p ls rt v u, extra.OPT_MMAP (eval s) args=Some vs /\
lookup_code (code s) f vs=Some(p,(ls,rt)) /\
evaluate(p,set_locals ls (dec_clock s))=(Some(panSem.Return v),u) /\
r=None /\ t=set_locals (locals s) u.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body].
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A;
[destruct (lookup_code _ _ _) as [[p [ls rt]]|] eqn:L|];try (intros [= <- <-];contradiction).
destruct (clock s=?0);[intros [= <- <-];contradiction|];rewrite fix_clock_evaluate.
destruct (evaluate(p,_)) as [[z|] u] eqn:E;[destruct z|];try (intros [= <- <-];contradiction).
- destruct (negb _);[intros [= <- <-];contradiction|intros [= <- <-] _;eauto 12].
- destruct (bool_decide _);[destruct (FLOOKUP _ _) |];try (intros [= <- <-];contradiction).
destruct (_ && _)%bool;[intros H G;exfalso;eapply releasing_handler_exit;eassumption|intros [= <- <-];contradiction].
Qed.

Lemma seq_return_after {F} (p q:prog 64) (s t:state 64 F) v :
(forall (a b:state 64 F) w,evaluate(p,a)<>(Some(panSem.Return w),b)) ->
evaluate(Seq p q,s)=(Some(panSem.Return v),t) ->
exists u,evaluate(p,s)=(None,u) /\ evaluate(q,u)=(Some(panSem.Return v),t).
Proof.
intros No E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p,s)) as [[z|] u] eqn:P;[injection E as -> ->;exfalso;exact (No _ _ _ P)|eauto].
Qed.
Lemma mark_lookup : FLOOKUP guest_table (strlit "scratch_mark")=
Some ([],(function_body guestFn_scratch_mark,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma release_lookup : FLOOKUP guest_table (strlit "scratch_release")=
Some ([(strlit "m",One)],(function_body guestFn_scratch_release,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma validate_lookup : FLOOKUP guest_table (strlit "_rlp_validate_items_body")=
Some ([(strlit "p",One);(strlit "len",One)],(function_body guestFn__rlp_validate_items_body,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma mark_result {F} pc ls rt (s t:state 64 F) sp v :
lookup_code guest_table (strlit "scratch_mark") []=Some(pc,(ls,rt)) ->
FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->
evaluate(pc,set_locals ls (dec_clock s))=(Some(panSem.Return v),t) ->
v=ValWord sp /\ t=empty_locals (set_locals ls (dec_clock s)).
Proof.
unfold lookup_code;rewrite mark_lookup;destruct (_ && _)%bool;[intros [= <- <- <-] P E|discriminate].
rewrite evaluate_eqn in E;cbn [function_body guestFn_scratch_mark body evaluate_body eval set_locals dec_clock set_clock globals] in E;rewrite P in E.
destruct (_<=?_) eqn:Ok;[injection E as <- <-;auto|discriminate E].
Qed.
Lemma release_result {F} pc ls rt (s t:state 64 F) sp v :
lookup_code guest_table (strlit "scratch_release") [ValWord sp]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls (dec_clock s))=(Some(panSem.Return v),t) ->
globals t=globals s |+ (strlit "scratch_ptr",ValWord sp) /\ memory t=memory s.
Proof.
unfold lookup_code;rewrite release_lookup;destruct (_ && _)%bool;[intros [= <- <- <-] E|discriminate].
unfold function_body in E;cbn [guestFn_scratch_release body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (Assign _ _ _)) in E;cbn [evaluate_body] in E.
match type of E with context [eval ?entry ?ex]=>assert (V:eval entry ex=Some(ValWord sp)) by (change (FLOOKUP (FEMPTY |+ (strlit "m",ValWord sp)) (strlit "m")=Some(ValWord sp));rewrite FLOOKUP_UPDATE;reflexivity);rewrite V in E end.
destruct (is_valid_value _ _ _ _);[|discriminate E].
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;destruct (_<=?_);[injection E as <- <-;auto|discriminate E].
Qed.

Lemma return_zero_state {F} (s t:state 64 F) v :
evaluate(panLang.Return (Const(n2w 0)),s)=(Some(panSem.Return v),t) -> t=empty_locals s.
Proof. rewrite evaluate_eqn;cbn [evaluate_body eval];destruct (_<=?_);[intros [= _ <-];reflexivity|discriminate]. Qed.

Definition scratch_frame_restored {F} (s t:state 64 F) hp fp sp :=
arena_pointers t hp fp sp /\ unchanged_below s t (w2n fp) /\ unchanged_above s t (w2n sp).

Theorem validate_items_restores_frame {F} (s t:state 64 F) hp fp sp v :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(function_body guestFn_rlp_validate_items,s)=(Some(panSem.Return v),t) ->
scratch_frame_restored s t hp fp sp.
Proof.
intros M Ptr Ord E;destruct (evaluate_invariants _ _ _ _ E) as (Dom & _ & Endian & _).
unfold function_body in E;cbn [guestFn_rlp_validate_items body] in E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & mark & z & u & [= <-] & L & Call & Rest & ->).
rewrite (proj1 M) in L.
destruct (mark_result pc ls rt s z sp mark L (proj2 (proj2 Ptr)) Call) as [-> ->].
destruct (returned_decl _ _ _ _ _ _ _ Rest) as (zero & y & [= <-] & Body & ->).
match type of Body with evaluate(Seq ?handler _,?entry)=_=>set (start:=entry) in *;set (h:=handler) in * end.
assert (No:forall (a b:state 64 F) v,evaluate(h,a)<>(Some(panSem.Return v),b)).
{ intros a b w H;destruct (caught_call_exit _ _ _ _ _ _ a b _ H I) as (? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _);discriminate. }
destruct (seq_return_after _ _ _ _ _ No Body) as (middle & Hand & Tail).
destruct (caught_call_exit _ _ _ _ _ _ start middle _ Hand I) as (vs & body0 & ls0 & sh & result0 & parsed & A & L0 & Run & _ & ->).
assert (C:code start=guest_table) by exact (proj1 M).
unfold lookup_code in L0;rewrite C,validate_lookup in L0;destruct (_ && _)%bool;[injection L0 as <- <- <-|discriminate L0].
match type of Run with evaluate(_,?entry)=_=>set (input:=entry) in * end.
assert (Arena:validator_arena hp fp (w2n sp) input) by (exists sp;split;[exact Ptr|split;[exact Ord|lia]]).
assert (R:region s input hp fp (w2n sp)) by (split;[exact M|split;[exact Arena|repeat split;reflexivity]]).
destruct (validator_body_region s input parsed hp fp _ _ R Run I) as (Mp & (temp & Pp & _ & _) & Lower).
pose proof (validator_return_keeps_above input parsed hp fp _ _ M Arena Run) as Upper.
assert (NoR:forall (a b:state 64 F) v,evaluate(panLang.Call (Some(None,None)) (strlit "scratch_release") [Var Local (strlit "mark")],a)<>(Some(panSem.Return v),b)).
{ intros a b w H;destruct (ordinary_call_exit _ _ _ _ _ H I) as (? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _);discriminate. }
destruct (seq_return_after _ _ _ _ _ NoR Tail) as (released & Rel & Finish).
destruct (ordinary_call_exit _ _ _ _ _ Rel I) as (args' & pc' & ls' & rt' & v' & done0 & Args & Look & Ran & _ & ->).
assert (Va:has_word start (strlit "mark") sp).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
cbn [extra.OPT_MMAP eval set_locals locals] in Args;rewrite Va in Args;injection Args as <-.
cbn [set_locals code] in Look;rewrite (proj1 Mp) in Look.
destruct (release_result _ _ _ _ _ _ _ Look Ran) as [G Mem].
pose proof (return_zero_state _ _ _ Finish) as Final. subst y.
unfold scratch_frame_restored;split.
- change (arena_pointers done0 hp fp sp);destruct Pp as (H & P & _);unfold arena_pointers;rewrite G,!FLOOKUP_UPDATE;repeat split;assumption || reflexivity.
- split;[split;[exact Dom|split;[exact Endian|]]|];intros a Bound;change (memory done0 a=memory s a);rewrite Mem;[apply (proj2 (proj2 Lower))|apply Upper];exact Bound.
Qed.
End Qz8f.

Module Qz90.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz63 Qz74 Qz70 Qz75 Qz8e Qz4d Qz67 Qz1.
Open Scope N_scope.
Import Qz8f Qz55 Qz56 Qz62.
Local Opaque guest_table evaluate.

Definition framed {F} (orig s:state 64 F) hp fp sp :=
mapped s /\ ordered_arenas hp fp sp /\ scratch_frame_restored orig s hp fp sp.
Definition frame_program {F} (p:prog 64) := forall (orig s t:state 64 F) hp fp sp r,
framed orig s hp fp sp -> evaluate(p,s)=(r,t) -> successful r -> framed orig t hp fp sp.
Definition frame_call {F} f := forall (args:list (panSem.v 64)) b ls rt,lookup_code guest_table f args=Some(b,(ls,rt)) ->
forall (orig s t:state 64 F) hp fp sp v, framed orig s hp fp sp ->
evaluate(b,s)=(Some(panSem.Return v),t) -> framed orig t hp fp sp.

Lemma frame_read {F} p : @preserves_data F p -> @frame_program F p.
Proof.
intros Read orig s t hp fp sp r (M & Ord & Ptr & Low & Hi) E ok.
pose proof (Read s t r (proj1 M) E) as D;unfold memory_globals in D;injection D as Mem G.
destruct (evaluate_invariants _ _ _ _ E) as (Dom & _ & Be & _).
split;[exact (mapped_preserved _ _ _ _ E M)|split;[exact Ord|]].
split;[unfold arena_pointers;rewrite G;exact Ptr|split].
- apply (region_chain _ s _ _ Low);repeat split;try assumption;intros;rewrite Mem;reflexivity.
- intros a A;rewrite Mem;exact (Hi a A).
Qed.
Lemma frame_read_call {F} f : @preserves_call F f -> @frame_call F f.
Proof. intros C args b ls rt L orig s t hp fp sp v Pre E;exact (frame_read _ (C _ _ _ _ L) _ _ _ _ _ _ _ Pre E I). Qed.

Lemma validator_framed_call {F} : @frame_call F (strlit "rlp_validate_items").
Proof.
assert (Lookup:FLOOKUP guest_table (strlit "rlp_validate_items")=
Some ([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_validate_items,One))) by (vm_compute;reflexivity).
intros args b ls rt L orig s t hp fp sp v (M & Ord & Ptr & Low & High) E.
unfold lookup_code in L;rewrite Lookup in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
destruct (validate_items_restores_frame s t hp fp sp v M Ptr Ord E) as (Post & Low' & High').
split;[exact (mapped_preserved _ _ _ _ E M)|split;[exact Ord|]].
split;[exact Post|split;[exact (region_chain _ _ _ _ Low Low')|]].
intros a A;rewrite High',High by exact A;reflexivity.
Qed.
Lemma frame_seq {F} p q : @frame_program F p -> @frame_program F q -> @frame_program F (Seq p q).
Proof.
intros P Q orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p,s)) as [o u] eqn:A;destruct o;[injection E as <- <-;exact (P _ _ _ _ _ _ _ Pre A ok)|exact (Q _ _ _ _ _ _ _ (P _ _ _ _ _ _ _ Pre A Logic.I) E ok)].
Qed.
Lemma frame_if {F} g p q : @frame_program F p -> @frame_program F q -> @frame_program F (If g p q).
Proof.
intros P Q orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]|fs|n fs]|];try solve [injection E as <- <-;contradiction];destruct (negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma frame_dec {F} key shape e p : @frame_program F p -> @frame_program F (Dec key shape e p).
Proof.
intros P orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s e) as [v|];[|injection E as <- <-;contradiction];destruct (bool_decide _);[|injection E as <- <-;contradiction].
destruct (evaluate(p,_)) as [o u] eqn:A;injection E as <- <-.
match type of A with evaluate(_,?st)=_=>exact (P orig st u hp fp cap o Pre A ok) end.
Qed.
Lemma frame_bind_read {F} key shape fn args p :
@frame_call F fn -> @frame_program F p -> @frame_program F (DecCall key shape fn args p).
Proof.
intros Read P orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|];[|injection E as <- <-;contradiction].
rewrite (proj1 (proj1 Pre)) in E;destruct (lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|injection E as <- <-;contradiction].
destruct (clock s=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[res|] z] eqn:B;[destruct res|];try solve [injection E as <- <-;contradiction].
destruct (_ && _)%bool;[|injection E as <- <-;contradiction];destruct (evaluate(p,_)) as [o u] eqn:A;injection E as <- <-.
pose proof (Read _ _ _ _ L orig (set_locals ls (dec_clock s)) z hp fp cap _ Pre B) as Post.
match type of A with evaluate(_,?st)=_=>exact (P orig st u hp fp cap o Post A ok) end.
Qed.
Lemma frame_while {F} g p : @frame_program F p -> @frame_program F (While g p).
Proof.
intros P orig s;remember (clock s) as fuel;revert s Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]|fs|n fs]|];try solve [injection E as <- <-;contradiction].
destruct (negb _);[|injection E as <- <-;exact Pre].
destruct (clock s=?0) eqn:Z;[injection E as <- <-;contradiction|apply N.eqb_neq in Z];rewrite fix_clock_evaluate in E.
destruct (evaluate(p,dec_clock s)) as [o u] eqn:A;pose proof (evaluate_clock _ _ _ _ A) as spent;cbn [clock dec_clock set_clock] in spent.
destruct o as [res|];[destruct res|];try solve [injection E as <- <-;contradiction].
all: first [injection E as <- <-;exact (P orig (dec_clock s) u hp fp cap _ Pre A Logic.I)|apply (IH (clock u) ltac:(lia) u eq_refl t hp fp cap r (P orig (dec_clock s) u hp fp cap _ Pre A Logic.I) E ok)].
Qed.
Lemma frame_standalone {F} fn args : @frame_call F fn ->
@frame_program F (Call (Some(None,None)) fn args).
Proof.
intros C orig s t hp fp sp r Pre E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|];[|injection E as <- <-;contradiction].
rewrite (proj1 (proj1 Pre)) in E;destruct (lookup_code _ _ _) as [[b [ls rt]]|] eqn:L;[|injection E as <- <-;contradiction].
destruct (clock s=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [[res|] u] eqn:B;[destruct res|];try solve [injection E as <- <-;contradiction].
destruct (negb _);[injection E as <- <-;contradiction|injection E as <- <-].
exact (C _ _ _ _ L orig (set_locals ls (dec_clock s)) u hp fp sp _ Pre B).
Qed.
Lemma frame_entry {F} f args b rt :
FLOOKUP guest_table f=Some(args,(b,rt)) -> @frame_program F b -> @frame_call F f.
Proof.
intros L P vs pc ls sh;unfold lookup_code;rewrite L;destruct (_ && _)%bool;[intros [= <- <- <-]|discriminate].
intros; eapply P;[eassumption|eassumption|exact I].
Qed.

Ltac rlp_frame_effect callee :=
first [apply frame_read;apply (read_only_sound _ rlp_length_read_only);reflexivity
|apply frame_standalone;exact callee
|apply frame_dec;rlp_frame_effect callee
|apply frame_seq;rlp_frame_effect callee
|apply frame_if;rlp_frame_effect callee
|apply frame_bind_read;[first [exact callee|apply frame_read_call;exact rlp_header_preserves_memory_and_globals|apply frame_read_call;apply rlp_length_read_only;reflexivity]|rlp_frame_effect callee]
|apply frame_while;rlp_frame_effect callee].
Lemma item_total_framed {F} : @frame_call F (strlit "rlp_item_total").
Proof.
apply (frame_entry _ [(strlit "p",One);(strlit "len",One)] (function_body guestFn_rlp_item_total) One).
- vm_compute;reflexivity.
- unfold function_body;cbn [guestFn_rlp_item_total body];rlp_frame_effect (@validator_framed_call F).
Qed.
Lemma list_count_framed {F} : @frame_call F (strlit "rlp_list_count").
Proof.
apply (frame_entry _ [(strlit "p",One);(strlit "len",One)] (function_body guestFn_rlp_list_count) One).
- vm_compute;reflexivity.
- unfold function_body;cbn [guestFn_rlp_list_count body];rlp_frame_effect (@item_total_framed F).
Qed.
Theorem item_framed {F} : @frame_call F (strlit "rlp_item").
Proof.
apply (frame_entry _ [(strlit "p",One);(strlit "len",One)] (function_body guestFn_rlp_item) (Comb [One;One;One;One])).
- vm_compute;reflexivity.
- unfold function_body;cbn [guestFn_rlp_item body];rlp_frame_effect (@list_count_framed F).
Qed.

Corollary item_keeps_witness {F} (args:list (panSem.v 64)) b ls rt (s t:state 64 F) hp fp sp hi top fs v :
lookup_code guest_table (strlit "rlp_item") args=Some(b,(ls,rt)) ->
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi top fs ->
evaluate(b,s)=(Some(panSem.Return v),t) ->
scratch_frame_restored s t hp fp sp /\ witness_chain (memory t) (w2n sp) hi top fs.
Proof.
intros L M P O Bound Chain E.
assert (Pre:framed s s hp fp sp) by (split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct (item_framed _ _ _ _ L s s t hp fp sp v Pre E) as (_ & _ & Keep).
split;[exact Keep|eapply witness_chain_protected;[apply N.le_refl|exact Bound| |exact Chain]].
intros a [Low _];exact ((proj2 (proj2 Keep)) a Low).
Qed.
End Qz90.

Module Qz91.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz60 Qz62 Qz65 Qz1 Qz4a Qz50 Qz51 Qz1c Qz64.
Open Scope N_scope.

Import Qz3e.
Definition finish_witness_node key : prog 64 :=
Seq (restore_slot top_key 0) (Assign Local (strlit "result") (Var Local key)).

Fixpoint find_finish (p:prog 64) (key:mlstring) : option (prog 64) :=
match p with
| Seq (Assign Local dst (panLang.Load One (Op asm.Add [Var Local base;Const offset])))
(Assign Local result (Var Local src)) =>
if decide(src=key) then Some p else None
| Seq a b | If _ a b => match find_finish a key with Some q=>Some q | None=>find_finish b key end
| Dec _ _ _ tail | DecCall _ _ _ _ tail => find_finish tail key
| _=>None end.



Lemma finish_witness_node_state {F} key (s t:state 64 F) root node lo hi f fs free :
key<>top_key -> has_word s key node -> has_word s top_key root ->
has_word s empty_mode (n2w 0) -> hi<=dimword 64 ->
witness_chain (memory s) lo hi root (f::fs) ->
evaluate(finish_witness_node key,s)=(None,t) ->
exists prev,has_word t top_key prev /\ has_word t (strlit "result") node /\
has_word t empty_mode (n2w 0) /\ globals t=globals s /\ memory t=memory s /\
witness_chain (memory t) lo hi prev fs /\
decoder_rank free fs 0<decoder_rank free (f::fs) 0.
Proof.
intros Diff Node Top Mode Bound (NZ & L & U & Fields & prev & Link & Rest) Run.
destruct (seq_done _ _ _ _ Run) as (u & Read & Save).
assert (Slot:memory s (root+n2w 0)%w=Word prev) by (rewrite (proj1 WORD_ADD_0);exact Link).
pose proof (restore_slot_state s u top_key 0 root prev Top Slot Read) as ->.
assert (Current:has_word (set_var top_key (ValWord prev) s) key node).
{ unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. }
pose proof (assign_from_word _ _ _ _ _ Current Save) as ->.
exists prev;unfold has_word,top_key,empty_mode in *;cbn [set_var set_locals locals globals memory];
rewrite !FLOOKUP_UPDATE;repeat first [assumption|reflexivity|match goal with |- _ /\ _ => split end].
- apply (witness_chain_protected fs (memory s) (memory s) (w2n root+88));auto;lia.
- apply decoder_pop.
Qed.
End Qz91.

Module Qz92.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz60 Qz62 Qz65 Qz1 Qz4a Qz50 Qz51 Qz1c Qz64.
Open Scope N_scope.

Import Qz3e.
Import Qz91.

Definition copy_frame_field key dst src : prog 64 :=
Store (increment key (n2w dst)) (panLang.Load One (increment top_key (n2w src))).
Definition finish_node_fields key :=
Seq (copy_frame_field key 8 48)
(Seq (copy_frame_field key 16 56) (finish_witness_node key)).

(** Identify the complete write-and-pop suffix in both guest arms. *)
Fixpoint find_node_fields (p:prog 64) key : option (prog 64) :=
match p with
| Seq (Store (Op asm.Add [Var Local dst;Const _]) _) (Seq (Store _ _) (Seq (Assign _ _ _) (Assign _ _ _))) =>
if decide(dst=key) then Some p else None
| Seq a b | If _ a b=>match find_node_fields a key with Some q=>Some q|None=>find_node_fields b key end
| Dec _ _ _ q | DecCall _ _ _ _ q=>find_node_fields q key
| _=>None end.



Lemma copy_frame_field_effect {F} key dst src (s t:state 64 F) node root :
has_word s key node -> has_word s top_key root -> evaluate(copy_frame_field key dst src,s)=(None,t) ->
locals t=locals s /\ globals t=globals s /\
memory t (node+n2w dst)%w=memory s (root+n2w src)%w /\
forall x,x<>(node+n2w dst)%w -> memory t x=memory s x.
Proof.
intros Node Root E;destruct (store_keeps_bindings _ _ _ _ E) as (L & G).
unfold copy_frame_field in E;rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E.
rewrite (increment_eval _ _ _ _ Node),(increment_eval _ _ _ _ Root) in E.
cbn [ValWord mem_load mem_load_f] in E.
destruct (classical_dec (pred_set.IN (root+n2w src)%w (memaddrs s)));[|discriminate E].
destruct (is_wf_shape (structs s) One);[|discriminate E].
cbn [flatten mem_stores] in E;unfold mem_store in E.
destruct (classical_dec (pred_set.IN (node+n2w dst)%w (memaddrs s)));[|discriminate E].
injection E as <-;cbn [memory set_memory].
split;[exact L|split;[exact G|split]].
- rewrite combin.APPLY_UPDATE_THM;destruct (decide _);congruence.
- intros x D;rewrite combin.APPLY_UPDATE_THM;destruct (decide _);congruence.
Qed.

Theorem finish_node_fields_state {F} key (s t:state 64 F) root node lo hi f fs free :
key<>top_key -> has_word s key node -> has_word s top_key root -> has_word s empty_mode (n2w 0) ->
w2n node+24<=lo -> hi<=dimword 64 -> witness_chain (memory s) lo hi root (f::fs) ->
evaluate(finish_node_fields key,s)=(None,t) ->
exists prev,has_word t top_key prev /\ has_word t (strlit "result") node /\
has_word t empty_mode (n2w 0) /\ globals t=globals s /\
witness_chain (memory t) lo hi prev fs /\
decoder_rank free fs 0<decoder_rank free (f::fs) 0.
Proof.
intros Diff N T M Room Bound Chain Run.
destruct (seq_done _ _ _ _ Run) as (u & First & Tail).
destruct (seq_done _ _ _ _ Tail) as (v & Second & Pop).
destruct (copy_frame_field_effect key 8 48 s u node root N T First) as (L1 & G1 & W1 & O1).
assert (U:forall key w,has_word s key w -> has_word u key w) by (intros a w;unfold has_word;rewrite L1;auto).
destruct (copy_frame_field_effect key 16 56 u v node root (U _ _ N) (U _ _ T) Second) as (L2 & G2 & W2 & O2).
assert (V:forall key w,has_word s key w -> has_word v key w) by (intros a w;unfold has_word;rewrite L2,L1;auto).
assert (Valid:lo<=hi) by (destruct Chain as (_ & A & B & _);lia).
assert (CV:witness_chain (memory v) lo hi root (f::fs)).
{ apply (witness_chain_protected _ (memory s) _ lo);try assumption;try lia.
intros x A;rewrite O2,O1;try reflexivity;intros ->;rewrite frame_slot_offset in A by lia;lia. }
destruct (finish_witness_node_state key v t root node lo hi f fs free Diff (V _ _ N)
(V _ _ T) (V _ _ M) Bound CV Pop) as (prev & Top & Result & Mode & G & Mem & C & Decreased).
exists prev;rewrite G2,G1 in G;auto 8.
Qed.
End Qz92.

Module Qz93.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz60 Qz62 Qz65 Qz1 Qz4a Qz50 Qz51 Qz1c Qz64.
Open Scope N_scope.

Import asm.


Import Qz8a Qz8b Qz5c Qz8c Qz40 Qz68.

Definition branch_updates := match snd witness_loop with
| If _ _ (If _ _ (If _ _ (Dec _ _ _ (Seq _ (If _ _
(Dec _ _ _ (Dec _ _ _ updates)))))))=>updates
| _=>panLang.Skip end.

Definition child_address : exp 64 := Op Add [Var Local (strlit "br");panLang.Const(n2w 32);
Panop Mul [Var Local (strlit "i");panLang.Const(n2w 8)]].

Lemma child_address_eval {F} (s:state 64 F) br slot :
has_word s (strlit "br") br -> has_word s (strlit "i") (n2w slot) ->
eval s child_address=Some(ValWord(br+n2w(32+slot*8))%w).
Proof.
intros Br I;unfold child_address;cbn [eval extra.OPT_MMAP];rewrite Br,I.
change (Some(ValWord(br+(n2w 32+((n2w slot*n2w 8)+n2w 0)))%w)=Some(ValWord(br+n2w(32+slot*8))%w)).
rewrite (proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.

Lemma update_occupancy {F} (s t:state 64 F) root lo hi f fs guard :
has_word s top_key root -> hi<=dimword 64 ->
witness_chain (memory s) lo hi root (f::fs) ->
evaluate(If guard (panLang.Store (increment top_key (n2w 40))
(Op Add [panLang.Load One (increment top_key (n2w 40));panLang.Const(n2w 1)])) panLang.Skip,s)=(None,t) ->
locals t=locals s /\ globals t=globals s /\ witness_chain (memory t) lo hi root (f::fs).
Proof.
intros Top Bound Chain Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct (eval s guard) as [[[b]| | ]|];try discriminate Run.
destruct (negb _).
- destruct (stored_value _ _ _ _ Run) as (v & Val).
destruct (addition_inputs _ _ _ _ Val) as (x & y & _ & _ & ->).
destruct (stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Top) Val Run) as (_ & _ & Other).
destruct (store_keeps_bindings _ _ _ _ Run) as [L G];split;[exact L|split;[exact G|]].
apply (witness_metadata_store (memory s) (memory t) lo hi root f fs 40);try assumption;lia.
- rewrite evaluate_eqn in Run;injection Run as <-;auto.
Qed.

Theorem branch_updates_advance {F} (s t:state 64 F) br root rv lo hi slot fs free :
slot<15 -> has_word s top_key root -> has_word s (strlit "i") (n2w slot) ->
has_word s (strlit "br") br -> has_word s (strlit "result") rv ->
w2n br+176<=lo -> hi<=dimword 64 -> witness_chain (memory s) lo hi root (BranchFrame slot::fs) ->
evaluate(branch_updates,s)=(None,t) ->
has_word t top_key root /\ has_word t (strlit "slot") (n2w(slot+1)) /\
has_word t empty_mode (n2w 2) /\ globals t=globals s /\
witness_chain (memory t) lo hi root (BranchFrame(slot+1)::fs) /\
decoder_rank free (BranchFrame(slot+1)::fs) 2 < decoder_rank free (BranchFrame slot::fs) 0.
Proof.
intros Small Top Idx Br Rv Room Cap Chain Run.
destruct (seq_done _ _ _ _ Run) as (u & Child & Tail).
destruct (seq_done _ _ _ _ Tail) as (v & Occupancy & Cursor).
destruct (stored_word s u child_address (Var Local (strlit "result")) _ _
(child_address_eval _ _ _ Br Idx) Rv Child) as (_ & _ & Other).
destruct (store_keeps_bindings _ _ _ _ Child) as (L & G).
assert (ChainU:witness_chain (memory u) lo hi root (BranchFrame slot::fs)).
{ apply (witness_chain_protected _ (memory s) _ lo);try assumption;try lia.
intros a A;apply Other;intros ->;rewrite frame_slot_offset in A by lia;lia. }
assert (TopU:has_word u top_key root) by (unfold has_word;rewrite L;exact Top).
destruct (update_occupancy u v root lo hi _ _ _ TopU Cap ChainU Occupancy) as (Lv & Gv & ChainV).
assert (TopV:has_word v top_key root) by (unfold has_word;rewrite Lv,L;exact Top).
assert (IdxV:has_word v (strlit "i") (n2w slot)) by (unfold has_word;rewrite Lv,L;exact Idx).
destruct (advance_witness_state v t root lo hi slot fs free Small TopV IdxV Cap ChainV Cursor)
as (T & S & M & FinalG & C & Rank).
rewrite Gv,G in FinalG;auto 8.
Qed.

Lemma initialized_branch_pointer {F} (s t:state 64 F) q br arr p n v :
has_word s (strlit "rec2") q -> has_word s (strlit "br") br -> has_word s (strlit "arr") arr ->
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(frame_init (strlit "rec2"),s)=(Some(panSem.Return v),t) ->
memory t (q+n2w 16)%w=Word br.
Proof.
intros Q B A P Narg E.
pose proof (branch_trace _ _ _ _ _ _ Q B A P Narg) as Trace.
destruct (store_trace_sound s s t _ _ _ _ v eq_refl Trace E) as (_ & _ & M).
rewrite M,read_written_offset;[reflexivity|vm_compute;reflexivity|repeat constructor].
Qed.

Lemma frame_load_value {F} (s:state 64 F) root offset w v :
has_word s top_key root -> memory s (root+n2w offset)%w=Word w ->
eval s (panLang.Load One (increment top_key (n2w offset)))=Some v -> v=ValWord w.
Proof.
intros Top M E;cbn [eval] in E;rewrite (increment_eval _ _ _ _ Top) in E;
cbn [ValWord mem_load mem_load_f] in E.
destruct (classical_dec _) ;[rewrite M in E;now injection E|discriminate E].
Qed.

Definition resume_branch := Dec (strlit "br") One (panLang.Load One (increment top_key (n2w 16)))
(Dec (strlit "i") One (panLang.Load One (increment top_key (n2w 32))) branch_updates).



Theorem resume_witness_branch {F} (s t:state 64 F) br root rv lo hi slot fs free :
slot<15 -> has_word s top_key root -> has_word s (strlit "result") rv ->
memory s (root+n2w 16)%w=Word br -> w2n br+176<=lo -> hi<=dimword 64 ->
witness_chain (memory s) lo hi root (BranchFrame slot::fs) ->
evaluate(resume_branch,s)=(None,t) ->
has_word t top_key root /\ has_word t (strlit "slot") (n2w(slot+1)) /\
has_word t empty_mode (n2w 2) /\ globals t=globals s /\
witness_chain (memory t) lo hi root (BranchFrame(slot+1)::fs) /\
decoder_rank free (BranchFrame(slot+1)::fs) 2 < decoder_rank free (BranchFrame slot::fs) 0.
Proof.
intros Small Top Result Br Room Cap Chain E.
destruct (normal_decl _ _ _ _ _ _ E) as (v & u & V & Body & ->).
rewrite (frame_load_value _ _ _ _ _ Top Br V) in Body.
set (entry:=set_var (strlit "br") (ValWord br) s) in Body.
destruct (normal_decl _ _ _ _ _ _ Body) as (idx & z & I & Updates & ->).
assert (TopE:has_word entry top_key root).
{ unfold entry,has_word,top_key;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top. }
destruct Chain as (nz & low & up & [bound [kind cursor]] & rest).
pose proof (frame_load_value entry root 32 _ _ TopE cursor I) as ->.
set (start:=set_var (strlit "i") (ValWord(n2w slot)) entry) in Updates.
assert (Ready:has_word start top_key root /\ has_word start (strlit "i") (n2w slot) /\
has_word start (strlit "br") br /\ has_word start (strlit "result") rv).
{ unfold start,entry,has_word,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Ready as (T & Id & B & R).
destruct (branch_updates_advance start z br root rv lo hi slot fs free Small T Id B R Room Cap
(conj nz (conj low (conj up (conj (conj bound (conj kind cursor)) rest)))) Updates)
as (FinalTop & Slot & Mode & G & C & Smaller).
repeat first [assumption|split|apply leave_word;[discriminate|]].
Qed.
End Qz93.

Module Qz94.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz60 Qz62 Qz65 Qz1 Qz4a Qz50 Qz51 Qz1c Qz64.
Open Scope N_scope.

Import Qz3e.
Import Qz91.

Import Qz92 Qz8b Qz93 Qz47 Qz5 Qz8c.
Import panProps.
Definition branch_value_key:=strlit "bv".
Definition occupancy_key:=strlit "occ".
Definition branch_node_key:=strlit "br".

(** Operations performed before finishing the last child of a branch may
    update its value pointer and length, and the local occupancy counter. *)
Record branch_value_effect {F} (s t:state 64 F) (node:word 64) : Prop := {
value_locals:forall k,k<>occupancy_key -> FLOOKUP(locals t) k=FLOOKUP(locals s) k;
value_globals:globals t=globals s;
value_memory:forall x,w2n node+176<=w2n x -> memory t x=memory s x
}.
Lemma value_effect_refl {F} (s:state 64 F) node : branch_value_effect s s node.
Proof. constructor;auto. Qed.
Lemma value_effect_trans {F} (s u t:state 64 F) node :
branch_value_effect s u node -> branch_value_effect u t node -> branch_value_effect s t node.
Proof. intros [L G M] [L' G' M'];constructor;intros;congruence || (rewrite L',L by assumption;reflexivity) ||
(rewrite M',M by assumption;reflexivity). Qed.

Definition bv_bindings {F} (s:state 64 F) node ptr len tag total :=
has_word s branch_node_key node /\ FLOOKUP(locals s) branch_value_key=Some(panSem.RStruct
[tag;ValWord ptr;ValWord len;total]).
Lemma value_bindings_preserved {F} (s t:state 64 F) node ptr len tag total :
branch_value_effect s t node -> bv_bindings s node ptr len tag total -> bv_bindings t node ptr len tag total.
Proof.
intros [L G M] [B V];split;unfold has_word;rewrite L by discriminate;assumption.
Qed.

Inductive value_prefix : prog 64 -> Prop :=
| value_prefix_skip : value_prefix panLang.Skip
| value_prefix_assign e : value_prefix (Assign Local occupancy_key e)
| value_prefix_store offset field : offset<176 -> (field=1 \/ field=2) ->
value_prefix (Store (increment branch_node_key (n2w offset)) (RField field (Var Local branch_value_key)))
| value_prefix_seq a b : value_prefix a -> value_prefix b -> value_prefix (Seq a b)
| value_prefix_if g a b : value_prefix a -> value_prefix b -> value_prefix (If g a b).

Lemma value_prefix_sound {F} p (shape:value_prefix p) : forall (s t:state 64 F) node ptr len tag total,
w2n node+176<=dimword 64 -> bv_bindings s node ptr len tag total ->
evaluate(p,s)=(None,t) -> branch_value_effect s t node.
Proof.
induction shape;intros s t node ptr len tag total fit bind E.
- rewrite evaluate_eqn in E;injection E as <-;apply value_effect_refl.
- destruct (assignment_state _ _ _ _ E) as (v & _ & ->);constructor;try reflexivity.
intros k diff;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
- destruct bind as (B & V).
assert (W:exists w,eval s (RField field (Var Local branch_value_key))=Some(ValWord w)).
{ destruct H0 as [->| ->];cbn [eval];rewrite V;[exists ptr|exists len];reflexivity. }
destruct W as [w W];destruct (stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ B) W E) as (_ & _ & Same).
destruct (store_keeps_bindings _ _ _ _ E) as (L & G);constructor;[now rewrite L|exact G|].
intros x X;apply Same;intros ->;rewrite frame_slot_offset in X by lia;lia.
- destruct (seq_done _ _ _ _ E) as (u & A & B);pose proof (IHshape1 s u _ _ _ _ _ fit bind A) as first.
eapply value_effect_trans;[exact first|eapply IHshape2;[exact fit|eapply value_bindings_preserved;[exact first|exact bind]|exact B]].
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval s g) as [[[v]| | ]|];try discriminate E.
destruct (negb _);[eapply IHshape1|eapply IHshape2];eassumption.
Qed.

Definition last_value_updates := match advance_branch with
| Seq _ (If _ _ (Dec _ _ _ (DecCall _ _ _ _ (Dec _ _ _ (Seq p _)))))=>p
| _=>panLang.Skip end.
Lemma guest_last_value_updates : value_prefix last_value_updates.
Proof.
unfold last_value_updates,advance_branch;cbv [witness_loop snd Qz3.function_body Ast.guestFn__decode_witness_node_body body].
apply value_prefix_if;[apply value_prefix_seq;[apply (value_prefix_store 160 1)|apply value_prefix_seq;
[apply (value_prefix_store 168 2)|apply value_prefix_if]]|];try apply value_prefix_skip;try apply value_prefix_assign;lia.
Qed.

Lemma mpt_fail_lookup : FLOOKUP guest_table (strlit "mpt_fail")=
Some ([(strlit "code",One)],(Qz3.function_body Ast.guestFn_mpt_fail,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
Lemma mpt_fail_guard {F} g args (s t:state 64 F) : code s=guest_table ->
evaluate(If g (Call (Some(None,None)) (strlit "mpt_fail") args) panLang.Skip,s)=(None,t) -> t=s.
Proof.
intros C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]| | ]|];try discriminate E.
destruct (negb _);[|rewrite evaluate_eqn in E;now injection E].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _);[|discriminate E];rewrite C in E;unfold lookup_code in E.
rewrite mpt_fail_lookup in E;destruct (_ && _)%bool;[|discriminate E].
destruct (clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct (evaluate _) as [[r|] z] eqn:B;[destruct r|];try discriminate E.
exfalso;eapply raise_no_return;exact B.
Qed.

Definition last_branch_tail := match advance_branch with
| Seq _ (If _ _ (Dec _ _ _ (DecCall _ _ _ _ tail)))=>tail | _=>panLang.Skip end.

Theorem finish_last_branch {F} (s t:state 64 F) br root lo hi fs free ptr len tag total :
code s=guest_table -> has_word s top_key root -> has_word s empty_mode (n2w 0) ->
bv_bindings s br ptr len tag total -> w2n br+176<=lo -> hi<=dimword 64 ->
witness_chain (memory s) lo hi root (BranchFrame 15::fs) ->
evaluate(last_branch_tail,s)=(None,t) ->
exists parent,has_word t top_key parent /\ has_word t (strlit "result") br /\
has_word t empty_mode (n2w 0) /\ globals t=globals s /\ witness_chain (memory t) lo hi parent fs /\
decoder_rank free fs 0<decoder_rank free (BranchFrame 15::fs) 0.
Proof.
intros Code Top Mode Bind Room Cap Chain E.
destruct (Qz40.normal_decl _ _ _ _ _ _ E) as (occ & z & Read & Body & ->).
set (start:=set_var occupancy_key occ s) in *.
destruct (seq_done _ _ _ _ Body) as (u & Update & Rest).
destruct (seq_done _ _ _ _ Rest) as (v & Guard & Save).
assert (Le:lo<=hi) by (destruct Chain as (_ & A & B & _);lia).
assert (Tmp:branch_value_effect s start br).
{ constructor;try reflexivity;intros k Ne;unfold start;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. }
assert (B':bv_bindings start br ptr len tag total) by (apply (value_bindings_preserved s start);assumption).
pose proof (value_prefix_sound last_value_updates guest_last_value_updates start u br ptr len tag total ltac:(lia) B' Update) as Effect.
pose proof (value_effect_trans s start u br Tmp Effect) as [L G Other].
assert (CodeU:code u=guest_table) by (rewrite (evaluate_code_invariant _ _ _ _ Update);exact Code).
pose proof (mpt_fail_guard _ _ u v CodeU Guard) as ->.
assert (Copy:witness_chain (memory u) lo hi root (BranchFrame 15::fs)).
{ apply (witness_chain_protected _ (memory s) _ lo);try assumption;try lia;intros a A;apply Other;lia. }
assert (Key:forall name w,name<>occupancy_key -> has_word s name w -> has_word u name w).
{ intros name w D;unfold has_word;rewrite L by exact D;auto. }
destruct (finish_node_fields_state branch_node_key u z root br lo hi (BranchFrame 15) fs free
ltac:(discriminate) (Key branch_node_key br ltac:(discriminate) (proj1 Bind)) (Key top_key root ltac:(discriminate) Top)
(Key empty_mode (n2w 0) ltac:(discriminate) Mode) ltac:(lia) Cap Copy Save)
as (prev & T & R & M & Gz & Tail & Decrease).
exists prev;rewrite G in Gz.
repeat first [assumption|split|apply Qz40.leave_word;[discriminate|]].
Qed.
End Qz94.

Module Qz95.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz63 Qz74 Qz70 Qz75 Qz8e Qz4d Qz67 Qz1.
Open Scope N_scope.
Import Qz8f Qz55 Qz56 Qz62.
Local Opaque guest_table evaluate.

Import Qz90 Qz6b Qz47 Qz94 Qz8b Qz60 Qz65 Qz4a Qz3e Qz40 Qz48.

Lemma returned_item_words {F} (args:list (panSem.v 64)) pc ls rt (s t:state 64 F) value :
lookup_code guest_table (strlit "rlp_item") args=Some(pc,(ls,rt)) ->
code s=guest_table -> evaluate(pc,s)=(Some(panSem.Return value),t) ->
exists tag ptr len total:word 64,value=panSem.RStruct [ValWord tag;ValWord ptr;ValWord len;ValWord total].
Proof.
intros L C E. unfold lookup_code in L. rewrite item_lookup in L. destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
pose proof E as B. unfold function_body in B. cbn [guestFn_rlp_item body] in B.
destruct (after_rlp_guard _ _ _ _ _ _ C B) as (Guard & Next).
destruct (returned_decl _ _ _ _ _ _ _ Next) as (byte0 & u & Read & _).
cbn [eval] in Guard,Read.
destruct (FLOOKUP (locals s) (strlit "len")) as [[[len]| | ]|] eqn:L;try discriminate Guard.
destruct (FLOOKUP (locals s) (strlit "p")) as [[[p]| | ]|] eqn:P;try discriminate Read.
destruct (item_slice_body s p len C P L _ _ E) as (h & n & tag & -> & _).
eauto 8.
Qed.

Definition last_slot := match advance_branch with Seq _ (If _ _ p)=>p | _=>panLang.Skip end.
Theorem last_slot_pops {F} (s t:state 64 F) hp fp sp hi br root fs free :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s branch_node_key br -> has_word s top_key root -> has_word s empty_mode (n2w 0) ->
w2n br+176<=w2n sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (BranchFrame 15::fs) ->
evaluate(last_slot,s)=(None,t) ->
exists parent,has_word t top_key parent /\ has_word t (strlit "result") br /\
has_word t empty_mode (n2w 0) /\ arena_pointers t hp fp sp /\
witness_chain (memory t) (w2n sp) hi parent fs /\
decoder_rank free fs 0<decoder_rank free (BranchFrame 15::fs) 0.
Proof.
intros M P O Br T Mode Room Bound Chain E.
destruct (normal_decl _ _ _ _ _ _ E) as (arr & u & Read & B & ->).
set (start:=set_var (strlit "arr2") arr s) in *.
destruct (normal_bind _ _ _ _ _ _ _ B) as (args & pc & ls & rt & value & z & y & A & L & Run & Rest & ->).
assert (C:code start=guest_table) by exact (proj1 M);change (lookup_code (code start) (strlit "rlp_item") args=Some(pc,(ls,rt))) in L;rewrite C in L.
set (entry:=set_locals ls (dec_clock start)) in *.
destruct (returned_item_words _ _ _ _ entry z _ L C Run) as (tag & ptr & len & total & ->).
destruct (item_keeps_witness _ _ _ _ entry z hp fp sp hi root _ _ L M P O Bound Chain Run) as ((Ptrs & _ & _) & Frames).
set (after:=set_var branch_value_key (panSem.RStruct [ValWord tag;ValWord ptr;ValWord len;ValWord total]) (set_locals (locals start) z)) in *.
assert (Local:forall key w,key<>branch_value_key -> key<>strlit "arr2" -> has_word s key w -> has_word after key w).
{ intros key w D D' H;unfold after,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct (decide _);congruence. }
assert (Bind:bv_bindings after br ptr len (ValWord tag) (ValWord total)).
{ split;[exact (Local branch_node_key br ltac:(discriminate) ltac:(discriminate) Br)|unfold after;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]. }
assert (Cz:code after=guest_table) by (exact (eq_trans (evaluate_code_invariant _ _ _ _ Run) C)).
change (evaluate(last_branch_tail,after)=(None,y)) in Rest.
destruct (finish_last_branch after y br root (w2n sp) hi fs free ptr len _ _ Cz
(Local top_key root ltac:(discriminate) ltac:(discriminate) T) (Local empty_mode (n2w 0) ltac:(discriminate) ltac:(discriminate) Mode)
Bind Room Bound Frames Rest) as (parent & Top & Res & Mode' & Globals & Final & Dec).
exists parent;assert (PtrY:arena_pointers y hp fp sp) by (unfold arena_pointers;rewrite Globals;exact Ptrs).
split;[apply leave_word;[discriminate|apply leave_word;[discriminate|exact Top]]|].
split;[apply leave_word;[discriminate|apply leave_word;[discriminate|exact Res]]|].
split;[apply leave_word;[discriminate|apply leave_word;[discriminate|exact Mode']] |].
split;[exact PtrY|split;assumption].
Qed.
End Qz95.

Module Qz96.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz63 Qz74 Qz70 Qz75 Qz8e Qz4d Qz67 Qz1.
Open Scope N_scope.
Import Qz8f Qz55 Qz56 Qz62.
Local Opaque guest_table evaluate.

Import Qz90 Qz6b Qz47 Qz94 Qz8b Qz60 Qz65 Qz4a Qz3e Qz40 Qz48.

Lemma leaf_search_break {F} : @preserves_data F panLang.Break.
Proof. intros s t r C E;rewrite evaluate_eqn in E;injection E as <- <-;reflexivity. Qed.
Ltac lookup_frame_leaf :=
first [apply frame_read;apply (read_only_sound _ no_reads_sound);reflexivity
|apply frame_read;exact leaf_search_break
|apply frame_dec;lookup_frame_leaf|apply frame_seq;lookup_frame_leaf
|apply frame_if;lookup_frame_leaf|apply frame_while;lookup_frame_leaf].
Lemma find_leaf_frame {F} : @frame_call F (strlit "htab_find_leaf").
Proof.
apply (frame_entry _ [(strlit "t",One);(strlit "key",One)] (function_body guestFn_htab_find_leaf) One).
- vm_compute;reflexivity.
- unfold function_body;cbn [guestFn_htab_find_leaf body];lookup_frame_leaf.
Qed.
Lemma memeq_frame {F} : @frame_call F (strlit "memeq").
Proof.
apply (frame_entry _ [(strlit "a",One);(strlit "b",One);(strlit "n",One)] (function_body guestFn_memeq) One).
- vm_compute;reflexivity.
- apply frame_read;apply (read_only_sound _ no_reads_sound);reflexivity.
Qed.
Ltac lookup_frame_calls callee :=
first [lookup_frame_leaf
|apply frame_bind_read;[first [exact callee|exact memeq_frame]|lookup_frame_calls callee]
|apply frame_dec;lookup_frame_calls callee|apply frame_seq;lookup_frame_calls callee
|apply frame_if;lookup_frame_calls callee].
Lemma get_leaf_frame {F} : @frame_call F (strlit "htab_get").
Proof.
apply (frame_entry _ [(strlit "t",One);(strlit "key",One)] (function_body guestFn_htab_get) (Comb [One;One])).
- vm_compute;reflexivity.
- unfold function_body;cbn [guestFn_htab_get body];lookup_frame_calls (@find_leaf_frame F).
Qed.
Theorem database_lookup_frame {F} : @frame_call F (strlit "nodedb_lookup").
Proof.
apply (frame_entry _ [(strlit "db",One);(strlit "hash",One)] (function_body guestFn_nodedb_lookup) (Comb [One;One;One])).
- vm_compute;reflexivity.
- unfold function_body;cbn [guestFn_nodedb_lookup body];lookup_frame_calls (@get_leaf_frame F).
Qed.
End Qz96.

Module Qz97.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz63 Qz74 Qz70 Qz75 Qz8e Qz4d Qz67 Qz1.
Open Scope N_scope.
Import Qz8f Qz55 Qz56 Qz62.
Local Opaque guest_table evaluate.

Import Qz90 Qz6b Qz47 Qz94 Qz8b Qz60 Qz65 Qz4a Qz3e Qz40 Qz48.

Import Qz1c Qz51 Qz50 Qz93 Qz95 Qz64 Qz68.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Definition popped_branch {F} (t:state 64 F) hp fp sp hi br fs :=
exists parent,has_word t top_key parent /\ has_word t (strlit "result") br /\
has_word t empty_mode (n2w 0) /\ arena_pointers t hp fp sp /\ witness_chain (memory t) (w2n sp) hi parent fs.

Lemma advance_last_cursor {F} (s t:state 64 F) hp fp sp hi br root fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "i") (n2w 15) ->
has_word s branch_node_key br -> has_word s empty_mode (n2w 0) ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain (memory s) (w2n sp) hi root (BranchFrame 15::fs) ->
evaluate(advance_branch,s)=(None,t) -> popped_branch t hp fp sp hi br fs.
Proof.
intros M P O Top Idx Br Mode Room Cap Chain E.
destruct (seq_done _ _ _ _ E) as (u & Inc & Test).
destruct (assignment_state _ _ _ _ Inc) as (i & I & ->).
pose proof (increment_eval s _ _ (n2w 1) Idx) as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as <-.
set (start:=set_var (strlit "i") (ValWord(n2w 16)) s) in *.
rewrite evaluate_eqn in Test;cbn [evaluate_body eval] in Test.
assert (IU:has_word start (strlit "i") (n2w 16)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change (15+1) with 16 in Test;fold start in Test;rewrite IU in Test.
change (evaluate(last_slot,start)=(None,t)) in Test.
assert (Words:has_word start top_key root /\ has_word start branch_node_key br /\ has_word start empty_mode (n2w 0)).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption. }
destruct Words as [T [B Md]].
destruct (last_slot_pops start t hp fp sp hi br root fs 0 M P O B T Md Room Cap Chain Test)
as (parent & H & R & Q & Ptr & Ch & _);exists parent;auto 6.
Qed.

Lemma final_branch_updates {F} (s t:state 64 F) hp fp sp hi br root rv fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "i") (n2w 15) ->
has_word s branch_node_key br -> has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain (memory s) (w2n sp) hi root (BranchFrame 15::fs) ->
evaluate(branch_updates,s)=(None,t) -> popped_branch t hp fp sp hi br fs.
Proof.
intros M P O Top Idx Br Rv Mode Room Cap Chain E.
destruct (seq_done _ _ _ _ E) as (u & Child & Tail).
destruct (seq_done _ _ _ _ Tail) as (v & Occupancy & Cursor).
destruct (stored_word s u child_address (Var Local (strlit "result")) _ _
(child_address_eval s br 15 Br Idx) Rv Child) as (_ & _ & Other).
destruct (store_keeps_bindings _ _ _ _ Child) as [L G].
assert (Cu:witness_chain (memory u) (w2n sp) hi root (BranchFrame 15::fs)).
{ apply (witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia.
intros a A;apply Other;intros ->;rewrite frame_slot_offset in A by lia;lia. }
assert (Tu:has_word u top_key root) by (unfold has_word;rewrite L;exact Top).
destruct (update_occupancy u v root (w2n sp) hi _ _ _ Tu Cap Cu Occupancy) as (Lv & Gv & Cv).
apply (advance_last_cursor v t hp fp sp hi br root fs);try assumption.
{ eapply mapped_preserved;[exact Occupancy|eapply mapped_preserved;[exact Child|exact M]]. }
{ unfold arena_pointers;rewrite Gv,G;exact P. }
all: unfold has_word;rewrite Lv,L;assumption.
Qed.

Lemma final_branch_resume {F} (s t:state 64 F) hp fp sp hi br root rv fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
memory s (root+n2w 16)%w=panSem.Word br -> w2n br+176<=w2n sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (BranchFrame 15::fs) ->
evaluate(resume_branch,s)=(None,t) -> popped_branch t hp fp sp hi br fs.
Proof.
intros M P O Top Rv Mode Payload Room Cap Chain E.
destruct (normal_decl _ _ _ _ _ _ E) as (b & u & Loaded & B & ->).
rewrite (frame_load_value _ _ _ _ _ Top Payload Loaded) in B.
set (start:=set_var (strlit "br") (ValWord br) s) in B.
destruct (normal_decl _ _ _ _ _ _ B) as (i & v & Read & Updates & ->).
assert (T:has_word start top_key root) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
pose proof (proj2 (proj2 (proj1 (proj2 (proj2 (proj2 Chain)))))) as Cursor.
rewrite (frame_load_value start root 32 _ _ T Cursor Read) in Updates.
set (entry:=set_var (strlit "i") (ValWord(n2w 15)) start) in Updates.
assert (Words:has_word entry top_key root /\ has_word entry (strlit "i") (n2w 15) /\
has_word entry branch_node_key br /\ has_word entry (strlit "result") rv /\ has_word entry empty_mode (n2w 0)).
{ unfold entry,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Words as (T' & I & Br & R & Md).
destruct (final_branch_updates entry v hp fp sp hi br root rv fs M P O T' I Br R Md Room Cap Chain Updates)
as (parent & Top' & Result & Mode' & Ptr & Ch).
exists parent;split;[apply leave_word;[discriminate|apply leave_word;[discriminate|exact Top']]|].
split;[apply leave_word;[discriminate|apply leave_word;[discriminate|exact Result]]|].
split;[apply leave_word;[discriminate|apply leave_word;[discriminate|exact Mode']]|].
split;assumption.
Qed.

Theorem resume_branch_decreases {F} (s t:state 64 F) hp fp sp hi br root rv slot fs free :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
memory s (root+n2w 16)%w=panSem.Word br -> w2n br+176<=w2n sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (BranchFrame slot::fs) ->
evaluate(resume_branch,s)=(None,t) ->
exists top frames mode,has_word t top_key top /\ has_word t empty_mode (n2w mode) /\
arena_pointers t hp fp sp /\ witness_chain (memory t) (w2n sp) hi top frames /\
decoder_rank free frames mode<decoder_rank free (BranchFrame slot::fs) 0 /\
((slot<15 /\ has_word t (strlit "slot") (n2w(slot+1)) /\ frames=BranchFrame(slot+1)::fs /\ mode=2) \/
(slot=15 /\ has_word t (strlit "result") br /\ frames=fs /\ mode=0)).
Proof.
intros M P O Top Rv Md Br Room Cap Chain E.
destruct (N.lt_ge_cases slot 15) as [Lt|Last].
- destruct (resume_witness_branch s t br root rv (w2n sp) hi slot fs free Lt Top Rv Br Room Cap Chain E)
as (T & S & Mode & G & Ch & Rank).
exists root,(BranchFrame(slot+1)::fs),2;split;[exact T|split;[exact Mode|split]].
+ unfold arena_pointers;rewrite G;exact P.
+ split;[exact Ch|split;[exact Rank|left;auto 6]].
- assert (Lim:slot<16) by exact (proj1 (proj1 (proj2 (proj2 (proj2 Chain))))).
assert (slot=15) by lia;subst slot.
destruct (final_branch_resume s t hp fp sp hi br root rv fs M P O Top Rv Md Br Room Cap Chain E)
as (parent & T & Res & Mode & Ptr & Ch).
exists parent,fs,0;split;[exact T|split;[exact Mode|split;[exact Ptr|split;[exact Ch|split]]]].
+ apply decoder_pop.
+ right;auto.
Qed.
End Qz97.

Module Qz98.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz63 Qz74 Qz70 Qz75 Qz8e Qz4d Qz67 Qz1.
Open Scope N_scope.
Import Qz8f Qz55 Qz56 Qz62.
Local Opaque guest_table evaluate.

Import Qz90 Qz6b Qz47 Qz94 Qz8b Qz60 Qz65 Qz4a Qz3e Qz40 Qz48.

Import Qz1c Qz51 Qz50 Qz93 Qz95 Qz64 Qz68.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Import Qz97 Qz3a.
Definition resume_nonempty := match snd witness_loop with If _ _ (If _ _ (If _ _ p))=>p|_=>panLang.Skip end.
Definition write_hash := match resume_nonempty with Dec _ _ _ (Seq p _)=>p|_=>panLang.Skip end.
Lemma enter_resume {F} (s:state 64 F) root :
has_word s empty_mode (n2w 0) -> has_word s top_key root -> root<>n2w 0 ->
evaluate(snd witness_loop,s)=evaluate(resume_nonempty,s).
Proof.
intros M T NZ;cbv [witness_loop snd function_body guestFn__decode_witness_node_body body resume_nonempty].
etransitivity;[apply take_false;rewrite (branch_guard _ _ _ _ M);reflexivity|].
etransitivity;[apply take_false;rewrite (branch_guard _ _ _ _ M);reflexivity|].
apply take_false;rewrite (branch_guard _ _ _ _ T);destruct (bool_decide (root=n2w 0)) eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity].
Qed.

Lemma hash_store_effect {F} (s t:state 64 F) rv (sp:word 64) :
has_word s (strlit "result") rv -> w2n rv+32<=w2n sp ->
evaluate(write_hash,s)=(None,t) ->
globals t=globals s /\ locals t=locals s /\ unchanged_above s t (w2n sp).
Proof.
intros R Room E;cbv [write_hash resume_nonempty witness_loop snd function_body guestFn__decode_witness_node_body body] in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
match type of E with context [eval s ?g]=>destruct (eval s g) as [[[w]| | ]|] eqn:G end;try discriminate E.
destruct (negb _).
- cbn [eval extra.OPT_MMAP] in G;destruct (FLOOKUP (locals s) (strlit "hash")) as [[[h]| | ]|] eqn:H;try discriminate G.
destruct (stored_word s t (increment (strlit "result") (n2w 24)) (Var Local (strlit "hash")) _ h (increment_eval s _ rv (n2w 24) R) H E) as (_ & _ & Other).
destruct (store_keeps_bindings _ _ _ _ E) as [L Gl];split;[exact Gl|split;[exact L|]].
intros a Above;apply Other;intros ->;rewrite frame_slot_offset in Above by (pose proof (w2n_lt sp);lia);lia.
- rewrite evaluate_eqn in E;injection E as <-;split;[reflexivity|split;[reflexivity|unfold unchanged_above;intros;reflexivity]].
Qed.

Lemma branch_kind_dispatch {F} (s t:state 64 F) root p q :
has_word s top_key root -> memory s (root+n2w 8)%w=Word(n2w 2) ->
evaluate(If (Cmp Equal (panLang.Load One (increment top_key (n2w 8))) (panLang.Const(n2w 1))) p q,s)=(None,t) ->
evaluate(q,s)=(None,t).
Proof.
intros Top Kind E;rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E.
rewrite (increment_eval s _ _ (n2w 8) Top) in E;cbn [ValWord mem_load mem_load_f] in E.
destruct (classical_dec _);[rewrite Kind in E;exact E|discriminate E].
Qed.

Theorem branch_iteration_decreases {F} (s t:state 64 F) hp fp sp hi br root rv slot fs free :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
memory s (root+n2w 16)%w=panSem.Word br -> w2n br+176<=w2n sp -> w2n rv+32<=w2n sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (BranchFrame slot::fs) ->
evaluate(snd witness_loop,s)=(None,t) ->
exists top frames mode,has_word t top_key top /\ has_word t empty_mode (n2w mode) /\
arena_pointers t hp fp sp /\ witness_chain (memory t) (w2n sp) hi top frames /\
decoder_rank free frames mode<decoder_rank free (BranchFrame slot::fs) 0 /\
((slot<15 /\ has_word t (strlit "slot") (n2w(slot+1)) /\ frames=BranchFrame(slot+1)::fs /\ mode=2) \/
(slot=15 /\ has_word t (strlit "result") br /\ frames=fs /\ mode=0)).
Proof.
intros M Ptr O Top R Md Br Room Safe Cap Chain E.
rewrite (enter_resume s root Md Top (proj1 Chain)) in E.
destruct (normal_decl _ _ _ _ _ _ E) as (hash & u & Read & Body & ->).
set (start:=set_var (strlit "hash") hash s) in Body.
destruct (seq_done _ _ _ _ Body) as (z & Update & Dispatch).
assert (Local:forall key w,key<>strlit "hash" -> has_word s key w -> has_word start key w).
{ intros key w D V;unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. }
destruct (hash_store_effect start z rv sp (Local (strlit "result") rv ltac:(discriminate) R) Safe Update) as (G & L & Above).
assert (Copy:forall i,i<88 -> memory z (root+n2w i)%w=memory s (root+n2w i)%w).
{ intros i I;apply Above;destruct Chain as (_ & Low & High & _);rewrite frame_slot_offset by lia;lia. }
assert (Words:forall key w,key<>strlit "hash" -> has_word s key w -> has_word z key w)
by (intros key w D V;unfold has_word;rewrite L;apply Local;assumption).
assert (Tz:has_word z top_key root) by (apply Words;[discriminate|exact Top]).
assert (K:memory z (root+n2w 8)%w=Word(n2w 2)).
{ rewrite Copy by lia;exact (proj1 (proj2 (proj1 (proj2 (proj2 (proj2 Chain)))))). }
pose proof (branch_kind_dispatch z u root _ _ Tz K Dispatch) as Run.
assert (Cz:witness_chain (memory z) (w2n sp) hi root (BranchFrame slot::fs)).
{ apply (witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia.
intros a [Low _];exact (Above a Low). }
assert (Pz:arena_pointers z hp fp sp) by (unfold arena_pointers;rewrite G;exact Ptr).
destruct (resume_branch_decreases z u hp fp sp hi br root rv slot fs free
(mapped_preserved _ _ _ _ Update M) Pz O Tz (Words (strlit "result") rv ltac:(discriminate) R)
(Words empty_mode (n2w 0) ltac:(discriminate) Md) ltac:(rewrite Copy by lia;exact Br) Room Cap Cz Run)
as (newtop & frames & mode & T & Mode & P & C & Rank & Next).
exists newtop,frames,mode;split;[apply leave_word;[discriminate|exact T]|split;[apply leave_word;[discriminate|exact Mode]|]].
split;[exact P|split;[exact C|split;[exact Rank|]]].
destruct Next as [(Lt & Slot & Fs & Md2)|(Last & Result & Fs & Md0)].
- left;split;[exact Lt|split;[apply leave_word;[discriminate|exact Slot]|auto]].
- right;split;[exact Last|split;[apply leave_word;[discriminate|exact Result]|auto]].
Qed.
End Qz98.

Module Qz99.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz63 Qz74 Qz70 Qz75 Qz8e Qz4d Qz67 Qz1.
Open Scope N_scope.
Import Qz8f Qz55 Qz56 Qz62.
Local Opaque guest_table evaluate.

Import Qz90 Qz6b Qz47 Qz94 Qz8b Qz60 Qz65 Qz4a Qz3e Qz40 Qz48.

Import Qz1c Qz51 Qz50 Qz93 Qz95 Qz64 Qz68.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qz4f Qz92 Qz98.
Definition extension_args := [(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)].
Lemma ext_lookup : FLOOKUP guest_table (strlit "node_new_ext")=
Some(extension_args,(function_body guestFn_node_new_ext,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma extension_call_fresh {F} (args:list (panSem.v 64)) pc ls rt (s t:state 64 F) hp fp sp v :
lookup_code guest_table (strlit "node_new_ext") args=Some(pc,(ls,rt)) ->
code s=guest_table -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) -> fresh_node s t hp 56 v.
Proof.
intros L C Ptr Ord E;unfold lookup_code in L;rewrite ext_lookup in L.
destruct (_ && _)%bool eqn:B;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in B as [_ R];apply bool_decide_spec in R.
unfold extension_args in R.
inversion R as [|? a ? tail A R1];subst;clear R.
inversion R1 as [|? b ? rest B R2];subst;clear R1.
inversion R2 as [|? c ? last D R3];subst;clear R2.
inversion R3;subst;clear R3.
destruct a as [a| | ],b as [b| | ],c as [c| | ];try discriminate A;try discriminate B;try discriminate D.
eapply extension_fresh in E;[exact E|exact C|exact (proj1 Ptr)|exact (proj1 (proj2 Ord))|].
intros key K;cbn [List.map List.In] in K;destruct K as [<-|[<-|[<-|[]]]];
cbn [set_locals locals extension_args];repeat rewrite FLOOKUP_UPDATE;eexists;reflexivity.
Qed.

Lemma fresh_node_arenas {F} (s t:state 64 F) hp fp sp size v :
arena_pointers s hp fp sp -> ordered_arenas hp fp sp -> fresh_node s t hp size v ->
arena_pointers t (heap_next hp (n2w size)) fp sp /\ ordered_arenas (heap_next hp (n2w size)) fp sp.
Proof.
intros (_ & Fp & Sp) (L & H & FpL & Order & Cap & Ah & Af & As0) (_ & Room & Ceiling & G & _).
split.
- unfold arena_pointers;rewrite G,!FLOOKUP_UPDATE;repeat split;assumption || reflexivity.
- change (w2n heap_limit) with scratchStart in Ceiling.
unfold ordered_arenas;repeat split;try assumption;try lia;apply aligned_align.
Qed.

Definition resume_extension := match resume_nonempty with Dec _ _ _ (Seq _ (If _ p _))=>p|_=>panLang.Skip end.

Theorem extension_resume_pops {F} (s t:state 64 F) hp fp sp root hi fs free :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s empty_mode (n2w 0) -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (ExtensionFrame::fs) ->
evaluate(resume_extension,s)=(None,t) ->
exists prev,has_word t top_key prev /\ has_word t (strlit "result") hp /\ has_word t empty_mode (n2w 0) /\
arena_pointers t (heap_next hp (n2w 56)) fp sp /\ ordered_arenas (heap_next hp (n2w 56)) fp sp /\
w2n hp+56<=w2n(heap_next hp (n2w 56)) /\ witness_chain (memory t) (w2n sp) hi prev fs /\
decoder_rank free fs 0<decoder_rank free (ExtensionFrame::fs) 0.
Proof.
intros M Ptr O Top Mode Cap Chain E.
destruct (seq_done _ _ _ _ E) as (u & Guard & Rest).
pose proof (mpt_fail_guard _ _ s u (proj1 M) Guard) as ->.
destruct (normal_decl _ _ _ _ _ _ Rest) as (ck & z & Read & B & ->).
set (start:=set_var (strlit "ck") ck s) in B.
destruct (seq_done _ _ _ _ B) as (v & Guard2 & Build).
pose proof (mpt_fail_guard _ _ start v (proj1 M) Guard2) as ->.
destruct (normal_bind _ _ _ _ _ _ _ Build) as (args & pc & ls & rt & value & alloc & y & A & L & Run & Tail & ->).
assert (C:code start=guest_table) by exact (proj1 M);change (lookup_code (code start) (strlit "node_new_ext") args=Some(pc,(ls,rt))) in L;rewrite C in L.
pose proof (extension_call_fresh _ _ _ _ (dec_clock start) alloc hp fp sp value L C Ptr O Run) as Fresh.
destruct (fresh_node_arenas _ _ _ _ _ _ _ Ptr O Fresh) as (NewPtr & NewOrder).
assert (Floor:w2n heap_limit<=w2n sp).
{ change (w2n heap_limit) with scratchStart;destruct O as (_ & _ & low & ok & _);lia. }
pose proof (fresh_node_keeps_witness_chain (dec_clock start) alloc hp 56 value (w2n sp) hi root _ Fresh Floor Cap Chain) as Live.
destruct Fresh as (-> & Room & Ceiling & Globals & Outside).
set (entry:=set_var (strlit "ex") (ValWord hp) (set_locals (locals start) alloc)) in Tail.
assert (Ready:has_word entry (strlit "ex") hp /\ has_word entry top_key root /\ has_word entry empty_mode (n2w 0)).
{ unfold has_word,entry,start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Ready as (Ex & T & Md).
change (evaluate(finish_node_fields (strlit "ex"),entry)=(None,y)) in Tail.
destruct (finish_node_fields_state (strlit "ex") entry y root hp (w2n sp) hi ExtensionFrame fs free
ltac:(discriminate) Ex T Md ltac:(clear -Room Ceiling Floor;lia) Cap Live Tail) as (prev & EndT & Res & EndM & G & Ch & Rank).
exists prev;assert (PtrY:arena_pointers y (heap_next hp (n2w 56)) fp sp) by (unfold arena_pointers;rewrite G;exact NewPtr).
split;[apply leave_word;[discriminate|apply leave_word;[discriminate|exact EndT]]|].
split;[apply leave_word;[discriminate|apply leave_word;[discriminate|exact Res]]|].
split;[apply leave_word;[discriminate|apply leave_word;[discriminate|exact EndM]]|].
split;[exact PtrY|split;[exact NewOrder|split;[exact Room|split;assumption]]].
Qed.

Lemma extension_kind_dispatch {F} (s t:state 64 F) root p q :
has_word s top_key root -> memory s (root+n2w 8)%w=Word(n2w 1) ->
evaluate(If (Cmp Equal (panLang.Load One (increment top_key (n2w 8))) (panLang.Const(n2w 1))) p q,s)=(None,t) ->
evaluate(p,s)=(None,t).
Proof.
intros Top Kind E;rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E.
rewrite (increment_eval s _ _ (n2w 8) Top) in E;cbn [ValWord mem_load mem_load_f] in E.
destruct (classical_dec _);[rewrite Kind in E;exact E|discriminate E].
Qed.
Theorem extension_iteration_decreases {F} (s t:state 64 F) hp fp sp hi root rv fs free :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
w2n rv+32<=w2n sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (ExtensionFrame::fs) ->
evaluate(snd witness_loop,s)=(None,t) ->
exists prev,has_word t top_key prev /\ has_word t (strlit "result") hp /\ has_word t empty_mode (n2w 0) /\
arena_pointers t (heap_next hp (n2w 56)) fp sp /\ ordered_arenas (heap_next hp (n2w 56)) fp sp /\
w2n hp+56<=w2n(heap_next hp (n2w 56)) /\ witness_chain (memory t) (w2n sp) hi prev fs /\
decoder_rank free fs 0<decoder_rank free (ExtensionFrame::fs) 0.
Proof.
intros M Ptr O Top R Md Safe Cap Chain E.
rewrite (enter_resume s root Md Top (proj1 Chain)) in E.
destruct (normal_decl _ _ _ _ _ _ E) as (hash & u & Read & Body & ->).
set (start:=set_var (strlit "hash") hash s) in Body.
destruct (seq_done _ _ _ _ Body) as (z & Update & Dispatch).
assert (Local:forall key w,key<>strlit "hash" -> has_word s key w -> has_word start key w).
{ intros key w D V;unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. }
destruct (hash_store_effect start z rv sp (Local (strlit "result") rv ltac:(discriminate) R) Safe Update) as (G & L & Above).
assert (Copy:forall i,i<88 -> memory z (root+n2w i)%w=memory s (root+n2w i)%w).
{ intros i I;apply Above;destruct Chain as (_ & Low & High & _);rewrite frame_slot_offset by lia;lia. }
assert (Words:forall key w,key<>strlit "hash" -> has_word s key w -> has_word z key w)
by (intros key w D V;unfold has_word;rewrite L;apply Local;assumption).
assert (Tz:has_word z top_key root) by (apply Words;[discriminate|exact Top]).
assert (K:memory z (root+n2w 8)%w=Word(n2w 1)).
{ rewrite Copy by lia;exact (proj1 (proj2 (proj2 (proj2 Chain)))). }
pose proof (extension_kind_dispatch z u root _ _ Tz K Dispatch) as Run.
assert (Cz:witness_chain (memory z) (w2n sp) hi root (ExtensionFrame::fs)).
{ apply (witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia.
intros a [Low _];exact (Above a Low). }
assert (Pz:arena_pointers z hp fp sp) by (unfold arena_pointers;rewrite G;exact Ptr).
destruct (extension_resume_pops z u hp fp sp root hi fs free (mapped_preserved _ _ _ _ Update M)
Pz O Tz (Words empty_mode (n2w 0) ltac:(discriminate) Md) Cap Cz Run)
as (prev & T & Res & Mode & P & Ord & Room & C & Rank).
exists prev;split;[apply leave_word;[discriminate|exact T]|].
split;[apply leave_word;[discriminate|exact Res]|].
split;[apply leave_word;[discriminate|exact Mode]|].
split;[exact P|split;[exact Ord|split;[exact Room|split;assumption]]].
Qed.
End Qz99.

Module Qz9a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz63 Qz74 Qz70 Qz75 Qz8e Qz4d Qz67 Qz1.
Open Scope N_scope.
Import Qz8f Qz55 Qz56 Qz62.
Local Opaque guest_table evaluate.

Import Qz90 Qz6b Qz47 Qz94 Qz8b Qz60 Qz65 Qz4a Qz3e Qz40 Qz48.

Import Qz95 Qz96 Qz4f Qz99.
Definition catch_rlp dst f args := Call (Some(Some(Local,dst),Some(strlit "RlpErr",(strlit "e",
Call (Some(None,None)) (strlit "mpt_fail") [panLang.Const(n2w 3)])))) f args : prog 64.
Lemma mpt_fail_cannot_finish {F} (s t:state 64 F) args r :
code s=guest_table -> evaluate(Call (Some(None,None)) (strlit "mpt_fail") args,s)=(r,t) ->
normal_or_return r -> False.
Proof.
intros C E Good;destruct (ordinary_call_exit _ _ _ _ _ E Good) as (vs & pc & ls & rt & v & z & _ & L & Run & _).
unfold lookup_code in L;rewrite C,mpt_fail_lookup in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
eapply raise_no_return;exact Run.
Qed.

Lemma after_caught_rlp {F} dst f args tail (s t:state 64 F) out :
code s=guest_table ->
evaluate(Seq (catch_rlp dst f args) tail,s)=(Some(panSem.Return out),t) ->
exists vs pc ls rt v z, extra.OPT_MMAP (eval s) args=Some vs /\
lookup_code guest_table f vs=Some(pc,(ls,rt)) /\
evaluate(pc,set_locals ls (dec_clock s))=(Some(panSem.Return v),z) /\
evaluate(tail,set_var dst v (set_locals (locals s) z))=(Some(panSem.Return out),t).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
unfold catch_rlp in E;rewrite (evaluate_eqn (Call _ _ _)) in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A;[|discriminate E].
rewrite C in E;destruct (lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|discriminate E].
destruct (clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[res|] z] eqn:R;[destruct res|];try discriminate E.
- destruct (negb _);[discriminate E|];destruct (is_valid_value _ _ _ _);[|discriminate E].
exists vs,pc,ls,rt,v,z;auto.
- destruct (bool_decide _);[destruct (FLOOKUP _ _)|];try discriminate E.
destruct (_ && _)%bool;[|discriminate E].
match type of E with context [evaluate(Call _ _ _,?entry)]=>set (handler:=entry) in * end.
destruct (evaluate(Call _ _ _,handler)) as [[r|] u] eqn:H;[injection E as -> ->|].
all:exfalso;exact (mpt_fail_cannot_finish handler _ _ _ (eq_trans (evaluate_code_invariant _ _ _ _ R) C) H I).
Qed.

Fixpoint ends_path (p:prog 64) :=
match p with
| panLang.Return _ | Raise _ _=>true
| Seq _ q | Dec _ _ _ q | DecCall _ _ _ _ q=>ends_path q
| If _ p q=>ends_path p && ends_path q
| _=>false end.
Lemma ends_path_sound {F} p : ends_path p=true -> forall (s t:state 64 F),evaluate(p,s)<>(None,t).
Proof.
induction p;intros Good st t E;try discriminate Good.
- destruct (normal_decl _ _ _ _ _ _ E) as (? & ? & _ & B & _);eapply IHp;eassumption.
- destruct (Qz1c.seq_done _ _ _ _ E) as (? & _ & B);eapply IHp2;eassumption.
- apply Bool.andb_true_iff in Good as [L R];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval st e) as [[[w]| | ]|];try discriminate E;destruct (negb _);[eapply IHp1|eapply IHp2];eassumption.
- destruct (normal_bind _ _ _ _ _ _ _ E) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & B & _);eapply IHp;eassumption.
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (FLOOKUP _ _),(eval st e);try discriminate E;destruct (_ && _)%bool;discriminate E.
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval st e);try discriminate E;destruct (_<=?_);discriminate E.
Qed.
Lemma return_path_split {F} g p q (s t:state 64 F) out :
ends_path p=true ->
evaluate(Seq (If g p panLang.Skip) q,s)=(Some(panSem.Return out),t) ->
evaluate(p,s)=(Some(panSem.Return out),t) \/ evaluate(q,s)=(Some(panSem.Return out),t).
Proof.
intros End E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]| | ]|];try discriminate E;destruct (negb _);[|rewrite evaluate_eqn in E;right;exact E].
destruct (evaluate(p,s)) as [[r|] u] eqn:P;[injection E as -> ->;left;reflexivity|exfalso;exact (ends_path_sound p End s u P)].
Qed.
Lemma after_mpt_guard {F} g args tail (s t:state 64 F) out :
code s=guest_table -> evaluate(Seq (If g (Call (Some(None,None)) (strlit "mpt_fail") args) panLang.Skip) tail,s)=(Some(panSem.Return out),t) ->
evaluate(tail,s)=(Some(panSem.Return out),t).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]| | ]|];try discriminate E;destruct (negb _);[|rewrite evaluate_eqn in E;exact E].
destruct (evaluate(Call _ _ _,s)) as [[r|] u] eqn:H;[injection E as -> ->|];exfalso;exact (mpt_fail_cannot_finish s _ _ _ C H I).
Qed.
End Qz9a.

Module Qz9b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz63 Qz74 Qz70 Qz75 Qz8e Qz4d Qz67 Qz1.
Open Scope N_scope.
Import Qz8f Qz55 Qz56 Qz62.
Local Opaque guest_table evaluate.

Import Qz90 Qz6b Qz47 Qz94 Qz8b Qz60 Qz65 Qz4a Qz3e Qz40 Qz48.

Import Qz95 Qz96 Qz4f Qz99.
Import Qz9a.
Import Parameters.
Lemma return_four {F} a b c d (s t:state 64 F) value :
evaluate(panLang.Return (panLang.RStruct [a;b;c;d]),s)=(Some(panSem.Return value),t) ->
exists w x y z,eval s a=Some w /\ eval s b=Some x /\ eval s c=Some y /\ eval s d=Some z /\
value=panSem.RStruct [w;x;y;z] /\ t=empty_locals s.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body eval extra.OPT_MMAP];
destruct (eval s a),(eval s b),(eval s c),(eval s d);try discriminate.
cbn [option.OPTION_BIND]; destruct (_<=?_);[intros [= <- <-];eauto 12|discriminate].
Qed.
Lemma hashed_call_fresh {F} hash pc ls rt (s t:state 64 F) hp fp sp v :
lookup_code guest_table (strlit "node_new_hashed") [ValWord hash]=Some(pc,(ls,rt)) ->
code s=guest_table -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) -> fresh_node s t hp 32 v.
Proof.
assert (D:FLOOKUP guest_table (strlit "node_new_hashed")=
Some ([(strlit "hash",One)],(function_body guestFn_node_new_hashed,One))) by (vm_compute;reflexivity).
intros L C Ptr O E. unfold lookup_code in L. rewrite D in L. destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
eapply hashed_fresh in E;[exact E|exact C|exact (proj1 Ptr)|exact (proj1 (proj2 O))|].
intros key [<-|[]];cbn [set_locals locals];eexists;reflexivity.
Qed.

Definition resolved_child (v:panSem.v 64) (hp:word 64) :=
(exists ptr,v=panSem.RStruct [ValWord(n2w 0);ValWord ptr;ValWord(n2w 0);ValWord(n2w 0)] /\ w2n ptr+32<=w2n hp) \/
(exists data size (hash:word 64),v=panSem.RStruct [ValWord(n2w 1);data;size;ValWord hash]).
Definition resolve_post {F} (s t:state 64 F) (hp fp sp:word 64) v :=
exists hp', w2n hp<=w2n hp' /\ ordered_arenas hp' fp sp /\ arena_pointers t hp' fp sp /\
unchanged_above s t (w2n sp) /\ resolved_child v hp'.

Theorem resolve_step_post {F} (s t:state 64 F) hp fp sp out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(function_body guestFn__resolve_step,s)=(Some(panSem.Return out),t) ->
resolve_post s t hp fp sp out.
Proof.
intros M Ptr O E;unfold function_body in E;cbn [guestFn__resolve_step body] in E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (it & u & _ & A & ->).
destruct (returned_decl _ _ _ _ _ _ _ A) as (err & y & _ & B & ->).
match type of B with evaluate(_,?entry)=_=>set (start:=entry) in * end.
destruct (after_caught_rlp _ _ _ _ start y out (proj1 M) B) as (args & pc & ls & rt & v & z & _ & L & Run & Rest).
set (input:=set_locals ls (dec_clock start)) in *.
assert (Pre:framed s input hp fp sp) by (split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;reflexivity]]]).
pose proof (item_framed _ _ _ _ L s input z hp fp sp v Pre Run) as Post.
destruct (returned_item_words _ _ _ _ input z v L (proj1 M) Run) as (tag & hash & len & total & ->).
match type of Rest with evaluate(_,?st)=_=>set (parsed:=st) in * end.
assert (It:FLOOKUP (locals parsed) (strlit "it")=Some(panSem.RStruct [ValWord tag;ValWord hash;ValWord len;ValWord total]))
by (unfold parsed;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply return_path_split in Rest;[|reflexivity];destruct Rest as [Bytes|Inline].
2:{ destruct (return_four _ _ _ _ _ _ _ Inline) as (w & x & sz & h & [= <-] & _ & _ & [= <-] & -> & ->).
destruct Post as (_ & _ & P & _ & High);exists hp;split;[lia|split;[exact O|split;[exact P|split;[exact High|right;eauto 6]]]]. }
apply return_path_split in Bytes;[|reflexivity];destruct Bytes as [Empty|Lookup].
{ destruct (return_four _ _ _ _ _ _ _ Empty) as (w & x & sz & h & [= <-] & [= <-] & [= <-] & [= <-] & -> & ->).
destruct Post as (_ & _ & P & _ & High);exists hp;split;[lia|split;[exact O|split;[exact P|split;[exact High|left;exists(n2w 0);split;[reflexivity|]]]]].
change (32<=w2n hp);destruct O as [Low _];change (2701131776<=w2n hp) in Low;lia. }
assert (C:code parsed=guest_table) by exact (proj1 (proj1 Post)).
pose proof (after_mpt_guard _ _ _ parsed y out C Lookup) as DB.
destruct (returned_bind_state _ _ _ _ _ _ _ _ DB) as (vs & b & locals0 & sh & val0 & looked & a & _ & DBL & DBR & Cont & ->).
rewrite C in DBL;pose proof (database_lookup_frame _ _ _ _ DBL s (set_locals locals0 (dec_clock parsed)) looked hp fp sp val0 Post DBR) as PostDB.
match type of Cont with evaluate(_,?st)=_=>set (found:=st) in * end.
assert (IF:FLOOKUP (locals found) (strlit "it")=Some(panSem.RStruct [ValWord tag;ValWord hash;ValWord len;ValWord total])).
{ unfold found;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact It. }
apply return_path_split in Cont;[|reflexivity];destruct Cont as [Miss|Hit].
2:{ destruct (return_four _ _ _ _ _ _ _ Hit) as (w & x & sz & h & [= <-] & _ & _ & H & -> & ->).
cbn [eval] in H;rewrite IF in H;injection H as <-.
destruct PostDB as (_ & _ & P & _ & High);exists hp;split;[lia|split;[exact O|split;[exact P|split;[exact High|right;eauto 6]]]]. }
destruct (returned_bind_state _ _ _ _ _ _ _ _ Miss) as (argsH & pcH & lsH & rtH & node & alloc & final & Hargs & LH & Alloc & Ret & ->).
cbn [extra.OPT_MMAP eval] in Hargs;rewrite IF in Hargs;injection Hargs as <-.
destruct PostDB as (Map & _ & P & _ & High).
assert (Code:code found=guest_table) by exact (proj1 Map);rewrite Code in LH.
pose proof (hashed_call_fresh hash pcH lsH rtH (dec_clock found) alloc hp fp sp node LH Code P O Alloc) as Fresh.
destruct (fresh_node_arenas _ _ _ _ _ _ _ P O Fresh) as [NewP NewO].
destruct Fresh as (-> & Room & Limit & _ & Outside).
destruct (return_four _ _ _ _ _ _ _ Ret) as (w & x & sz & h & [= <-] & X & [= <-] & [= <-] & -> & ->).
cbn [eval set_var set_locals locals] in X;rewrite FLOOKUP_UPDATE in X;injection X as <-.
exists (heap_next hp (n2w 32));split;[clear -Room;lia|split;[exact NewO|split;[exact NewP|split]]].
- intros addr Above;change (memory alloc addr=memory s addr);rewrite Outside.
+ exact (High addr Above).
+ right;destruct O as (_ & _ & Low & Order & _);change (w2n heap_limit) with scratchStart in Limit;clear -Room Limit Above Low Order;lia.
- left;exists hp;auto.
Qed.
End Qz9b.

Module Qz9c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz63 Qz74 Qz70 Qz75 Qz8e Qz4d Qz67 Qz1.
Open Scope N_scope.
Import Qz8f Qz55 Qz56 Qz62.
Local Opaque guest_table evaluate.

Import Qz90 Qz6b Qz47 Qz94 Qz8b Qz60 Qz65 Qz4a Qz3e Qz40 Qz48.

Import Qz95 Qz96 Qz4f Qz99.
Import Qz6a Qz69 Qz73 Qz9a Qz9b Qz42 Qz5c Qz1c Qz41.
Import asm.
Import lemmas.
Import Qz5e Qz26 Qz2 Qz5f Qz16 Qz20.
Import SourceSemantics.
Definition nibble_four_body := match function_body guestFn_key_to_nibbles with Dec _ _ _ (Seq (While _ p) _)=>p|_=>panLang.Skip end.
Definition nibble_four_loop := While (chunk_guard (strlit "i") (strlit "n") 4 true) nibble_four_body.
Fixpoint byte_assign_block (p:prog 64) :=
match p with Dec _ _ _ q=>byte_assign_block q | Seq a b=>byte_assign_block a && byte_assign_block b
| StoreByte _ _ | Assign Local _ _=>true | _=>false end.
Lemma byte_assign_exit {F} p : byte_assign_block p=true -> forall (s t:state 64 F) r,
evaluate(p,s)=(r,t) -> ordinary_exit r.
Proof.
induction p;intros Good st u r E;try discriminate Good;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct (eval st e);[destruct (bool_decide _)|];try (injection E as <- <-;exact I).
destruct (evaluate(p,_)) as [o t] eqn:P;injection E as <- <-;exact (IHp Good _ _ _ P).
- destruct v;[|discriminate Good];destruct (eval st e);[destruct (is_valid_value _ _ _ _)|];injection E as <- <-;exact I.
- destruct (eval st e) as [[[w]| | ]|],(eval st e0) as [[[v]| | ]|];try (injection E as <- <-;exact I).
destruct (mem_store_byte _ _ _ _ _);injection E as <- <-;exact I.
- destruct (evaluate(p1,st)) as [[z|] t] eqn:L;apply Bool.andb_true_iff in Good as [A B].
+ injection E as <- <-;exact (IHp1 A _ _ _ L).
+ exact (IHp2 B _ _ _ E).
Qed.

Lemma wide_nibble_consumption {F} (s t:state 64 F) i n :
has_word s (strlit "i") i -> has_word s (strlit "n") n ->
evaluate(nibble_four_loop,s)=(None,t) ->
w2n n<w2n i+4*(clock s-clock t)+4.
Proof.
remember (clock s) as fuel;revert s i Heqfuel.
induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s i -> I N E;unfold nibble_four_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body chunk_guard eval] in E.
rewrite N,(increment_eval s _ i (n2w 4) I) in E;cbn [ValWord word_cmp] in E.
change (word_hs n (i+n2w 4)%w) with (negb(word_lo n (i+n2w 4)%w)) in E;rewrite word_lo_w2n in E.
assert (Bound:w2n(i+n2w 4)%w<=w2n i+4).
{ unfold word_add;rewrite w2n_n2w;change (w2n(n2w 4:word 64)) with 4;apply N.Div0.mod_le. }
destruct (N.ltb_spec (w2n n) (w2n(i+n2w 4)%w)) as [Stop|Go].
- injection E as <-;lia.
- destruct (clock s=?0) eqn:Z;[discriminate E|apply N.eqb_neq in Z];rewrite fix_clock_evaluate in E.
destruct (evaluate(nibble_four_body,dec_clock s)) as [[z|] u] eqn:B.
{ pose proof (byte_assign_exit nibble_four_body eq_refl _ _ _ B) as K;destruct z;contradiction || discriminate E. }
pose proof (nested_stride_sound (strlit "i") nibble_four_body 4 eq_refl (dec_clock s) i I) as Inc;rewrite B in Inc.
pose proof (nested_stride_sound (strlit "n") nibble_four_body 0 eq_refl (dec_clock s) n N) as Keep;rewrite B,(proj1 WORD_ADD_0) in Keep.
pose proof (evaluate_clock _ _ _ _ B) as T;cbn [clock dec_clock set_clock] in T.
specialize (IH (clock u) ltac:(lia) u _ eq_refl Inc Keep E).
pose proof (evaluate_clock _ _ _ _ E);lia.
Qed.

Lemma byte_loop_no_return {F} g p (s t:state 64 F) value :
byte_assign_block p=true -> evaluate(While g p,s)<>(Some(panSem.Return value),t).
Proof.
intro Shape;remember (clock s) as fuel;revert s Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]| | ]|];try discriminate E;destruct (negb _);[|discriminate E].
destruct (clock s=?0) eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct (evaluate(p,dec_clock s)) as [[r|] u] eqn:B.
- destruct r;try discriminate E;pose proof (byte_assign_exit p Shape _ _ _ B);contradiction.
- pose proof (evaluate_clock _ _ _ _ B) as K;cbn [clock dec_clock set_clock] in K;exact (IH (clock u) ltac:(lia) u eq_refl E).
Qed.
Lemma nibble_four_price {F} : @terminating_budget F nibble_four_loop (window_budget 4).
Proof.
change (window_budget 4) with ((1+0)*window_budget (4*1)).
apply (indexed_window _ _ (strlit "key") (strlit "i") 1 4 true 0);try reflexivity;try solve [split;reflexivity || discriminate].
intros st r t M E _;pose proof (Qz0.source_cost_sound nibble_four_body 0 eq_refl st) as B;rewrite E in B;exact B.
Qed.
Theorem completed_nibble_input {F} (s t:state 64 F) n value :
mapped s -> has_word s (strlit "n") n ->
evaluate(function_body guestFn_key_to_nibbles,s)=(Some(panSem.Return value),t) ->
w2n n<4*window_budget 4+4.
Proof.
intros M N E;destruct (returned_decl _ _ _ _ _ _ _ E) as (i & done0 & [= <-] & B & _).
set (entry:=set_var (strlit "i") (ValWord(n2w 0)) s) in B.
destruct (seq_return_after _ _ _ _ _ (fun s0 t0 v=>byte_loop_no_return _ nibble_four_body s0 t0 v eq_refl) B) as (u & Loop & _).
pose proof (nibble_four_price entry None u M Loop ltac:(discriminate)) as Price.
assert (I:has_word entry (strlit "i") (n2w 0)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert (N':has_word entry (strlit "n") n) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
pose proof (wide_nibble_consumption entry u (n2w 0) n I N' Loop) as Work;change (w2n(n2w 0:word 64)) with 0 in Work;lia.
Qed.

Lemma nibble_argument_limit {F} key n dst pc ls sh (s t:state 64 F) v :
mapped s -> lookup_code guest_table (strlit "key_to_nibbles") [key;ValWord n;dst]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) -> w2n n<4*window_budget 4+4.
Proof.
assert (D:FLOOKUP guest_table (strlit "key_to_nibbles")=
Some ([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_key_to_nibbles,One))) by (vm_compute;reflexivity).
intros M L E;unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
eapply completed_nibble_input;[| |exact E];[exact M|].
unfold has_word;cbn [set_locals locals];change (FLOOKUP (FEMPTY |+ (strlit "key",key) |+ (strlit "n",ValWord n) |+ (strlit "out",dst)) (strlit "n")=Some(ValWord n));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Corollary compact_allocation_nonwrapping {F} key (n:word 64) dst pc ls sh (s t:state 64 F) v :
mapped s -> lookup_code guest_table (strlit "key_to_nibbles") [key;ValWord(n-n2w 1)%w;dst]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->
0<w2n n /\ 2*w2n n+8<dimword 64 /\ w2n(n2w 2*n)%w=2*w2n n.
Proof.
intros M L E;pose proof (nibble_argument_limit _ _ _ _ _ _ s t v M L E) as K.
change (4*window_budget 4+4) with 31104957936 in K.
destruct (N.eq_dec (w2n n) 0) as [Z|NZ].
- assert (n=n2w 0) by (apply word_eq_w2n;exact Z);subst n;vm_compute in K;discriminate.
- rewrite word_sub_w2n in K by (apply WORD_LS;change (1<=w2n n);lia).
change (w2n(n2w 1:word 64)) with 1 in K;change (dimword 64) with 18446744073709551616.
split;[lia|split;[lia|unfold word_mul;rewrite w2n_n2w;change (w2n(n2w 2:word 64)) with 2;apply N.mod_small;change (2*w2n n<18446744073709551616);lia]].
Qed.
End Qz9c.

Module Qz9d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz63 Qz74 Qz70 Qz75 Qz8e Qz4d Qz67 Qz1.
Open Scope N_scope.
Import Qz8f Qz55 Qz56 Qz62.
Local Opaque guest_table evaluate.

Import Qz90 Qz6b Qz47 Qz94 Qz8b Qz60 Qz65 Qz4a Qz3e Qz40 Qz48.

Import Qz95 Qz96 Qz4f Qz99.
Import Qz6a Qz69 Qz73 Qz9a Qz9b Qz42 Qz5c Qz1c Qz41.
Import asm.
Import lemmas.
Import Qz5e Qz26 Qz2 Qz5f Qz16 Qz20.
Import SourceSemantics.
Import alignment.
Import Qz9c Qz64.
Definition unchanged_around_bytes {F} (s t:state 64 F) (start len:N) :=
forall a,w2n a+8<=start \/ start+len<=w2n a -> memory t a=memory s a.

Lemma byte_write_range {F} dst src (s t:state 64 F) addr start len :
eval s dst=Some(ValWord addr) -> start<=w2n addr<start+len ->
evaluate(StoreByte dst src,s)=(None,t) ->
locals t=locals s /\ globals t=globals s /\ unchanged_around_bytes s t start len.
Proof.
intros A In E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A in E.
destruct (eval s src) as [[[w]| | ]|];try discriminate E.
cbn [ValWord] in E;unfold mem_store_byte in E;destruct (memory s (byte_align addr));destruct (classical_dec _);[injection E as <-|discriminate E].
split;[reflexivity|split;[reflexivity|]];intros a Range;cbn [memory set_memory];rewrite combin.APPLY_UPDATE_THM.
destruct (decide _) as [Eq|];[subst a|reflexivity];unfold byte_align in Range;rewrite w2n_align in Range.
change (w2n addr/8*8+8<=start \/ start+len<=w2n addr/8*8) in Range;lia.
Qed.

Definition scaled_index : exp 64 := Panop Mul [panLang.Const(n2w 2);Var Local (strlit "i")].
Definition nibble_address (offset:N) : exp 64 :=
Op Add ([Var Local (strlit "out");scaled_index] ++ if offset=?0 then [] else [panLang.Const(n2w offset)]).
Lemma nibble_address_eval {F} (s:state 64 F) dst x offset :
has_word s (strlit "out") dst -> has_word s (strlit "i") (n2w x) ->
eval s (nibble_address offset)=Some(ValWord(dst+n2w(2*x+offset))%w).
Proof.
intros D X;unfold nibble_address;destruct (N.eqb_spec offset 0) as [->|NZ];cbn [scaled_index eval extra.OPT_MMAP app];
rewrite D,X.
- change (Some(ValWord(dst+(n2w 2*n2w x+n2w 0))%w)=Some(ValWord(dst+n2w(2*x+0))%w));rewrite (proj1 WORD_ADD_0),word_mul_n2w,N.add_0_r;reflexivity.
- change (Some(ValWord(dst+(n2w 2*n2w x+(n2w offset+n2w 0)))%w)=Some(ValWord(dst+n2w(2*x+offset))%w));rewrite (proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.

Inductive nibble_chunk (d:N) : prog 64 -> Prop :=
| nibble_increment : nibble_chunk d (Assign Local (strlit "i") (increment (strlit "i") (n2w d)))
| nibble_decl key sh e p : key<>strlit "out" -> key<>strlit "i" -> nibble_chunk d p -> nibble_chunk d (Dec key sh e p)
| nibble_byte k e p : k<2*d -> nibble_chunk d p ->
nibble_chunk d (Seq (StoreByte (nibble_address k) e) p).
Definition nibble_one_body := match function_body guestFn_key_to_nibbles with Dec _ _ _ (Seq _ (Seq (While _ p) _))=>p|_=>panLang.Skip end.
Ltac nibble_shape :=
first [apply nibble_increment |apply nibble_decl;[discriminate|discriminate|nibble_shape]
| lazymatch goal with |- nibble_chunk _ (Seq (StoreByte (Op _ [_;_;panLang.Const(n2w ?k)]) _) _)=>apply (nibble_byte _ k);[lia|nibble_shape]
| |- nibble_chunk _ (Seq (StoreByte (Op _ [_;_]) _) _)=>apply (nibble_byte _ 0);[lia|nibble_shape] end].
Lemma nibble_chunks_checked : nibble_chunk 4 nibble_four_body /\ nibble_chunk 1 nibble_one_body.
Proof. split;cbv [nibble_four_body nibble_one_body function_body guestFn_key_to_nibbles body];nibble_shape. Qed.

Lemma chunk_writes {F} d p : nibble_chunk d p -> forall (s t:state 64 F) dst x size,
has_word s (strlit "out") dst -> has_word s (strlit "i") (n2w x) ->
x+d<=size -> w2n dst+2*size<=dimword 64 -> evaluate(p,s)=(None,t) ->
globals t=globals s /\ unchanged_around_bytes s t (w2n dst) (2*size).
Proof.
induction 1;intros s t dst x size D X Fit Cap E.
- destruct (assignment_state _ _ _ _ E) as (? & _ & ->);split;[reflexivity|intros a Range;reflexivity].
- destruct (normal_decl _ _ _ _ _ _ E) as (v & z & _ & B & ->).
apply (IHnibble_chunk (set_var key v s) z dst x size);[| |exact Fit|exact Cap|exact B];
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
- destruct (seq_done _ _ _ _ E) as (u & W & Tail).
pose proof (nibble_address_eval s dst x k D X) as A.
assert (Bound:w2n dst<=w2n(dst+n2w(2*x+k))%w<w2n dst+2*size) by (rewrite frame_slot_offset by lia;lia).
destruct (byte_write_range _ _ s u _ _ _ A Bound W) as (Loc & G & Outside).
assert (Du:has_word u (strlit "out") dst) by (unfold has_word;rewrite Loc;exact D).
assert (Xu:has_word u (strlit "i") (n2w x)) by (unfold has_word;rewrite Loc;exact X).
destruct (IHnibble_chunk _ _ _ _ _ Du Xu Fit Cap Tail) as (Gt & Ot).
split;[congruence|intros a R;rewrite Ot,Outside by exact R;reflexivity].
Qed.

Lemma nibble_loop_writes {F} full d p size dst :
nibble_chunk d p -> byte_assign_block p=true -> nested_stride (strlit "i") p=Some d ->
nested_stride (strlit "out") p=Some 0 -> nested_stride (strlit "n") p=Some 0 ->
0<d -> (full=false -> d=1) -> size+d<dimword 64 -> w2n dst+2*size<=dimword 64 ->
forall x (s t:state 64 F),x<=size -> cursor s (strlit "i") (strlit "n") x size -> has_word s (strlit "out") dst ->
evaluate(While (chunk_guard (strlit "i") (strlit "n") d full) p,s)=(None,t) ->
exists y,y<=size /\ cursor t (strlit "i") (strlit "n") y size /\ has_word t (strlit "out") dst /\
globals t=globals s /\ unchanged_around_bytes s t (w2n dst) (2*size).
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Cap x;remember (size-x) as rem;revert x Heqrem.
induction rem as [rem IH] using (well_founded_induction N.lt_wf_0).
intros x -> s t Bound Cur D E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite (chunk_guard_eval _ _ _ _ full x size Cur Bound Fits Unit) in E.
destruct (N.leb_spec (x+d) size) as [Go|Done].
2:{ injection E as <-;exists x;split;[exact Bound|split;[exact Cur|split;[exact D|split;[reflexivity|intros a R;reflexivity]]]]. }
destruct (clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct (evaluate(p,dec_clock s)) as [[r|] u] eqn:B.
{ pose proof (byte_assign_exit p Ordinary _ _ _ B);destruct r;contradiction || discriminate E. }
destruct Cur as [I Narg];destruct (chunk_writes d p Shape (dec_clock s) u dst x size D I Go Cap B) as (G & Mem).
pose proof (nested_stride_sound _ _ _ Step (dec_clock s) _ I) as I';rewrite B,word_add_n2w in I'.
pose proof (nested_stride_sound _ _ _ Out (dec_clock s) _ D) as D';rewrite B,(proj1 WORD_ADD_0) in D'.
pose proof (nested_stride_sound _ _ _ Len (dec_clock s) _ Narg) as N';rewrite B,(proj1 WORD_ADD_0) in N'.
destruct (IH (size-(x+d)) ltac:(lia) (x+d) eq_refl u t Go (conj I' N') D' E) as (y & End & C & Dt & Gt & Mt).
exists y;split;[exact End|split;[exact C|split;[exact Dt|split;[exact (eq_trans Gt G)|]]]].
intros a H;rewrite Mt by exact H;exact (Mem a H).
Qed.

Theorem nibble_output_range {F} (s t:state 64 F) dst n v :
has_word s (strlit "out") dst -> has_word s (strlit "n") n ->
w2n n+4<dimword 64 -> w2n dst+2*w2n n<=dimword 64 ->
evaluate(function_body guestFn_key_to_nibbles,s)=(Some(panSem.Return v),t) ->
globals t=globals s /\ unchanged_around_bytes s t (w2n dst) (2*w2n n).
Proof.
intros D Narg Fits Cap E;destruct (returned_decl _ _ _ _ _ _ _ E) as (zero & final & [= <-] & Run & ->).
set (start:=set_var (strlit "i") (ValWord(n2w 0)) s) in Run.
destruct (seq_return_after _ _ _ _ _ (fun a b w=>byte_loop_no_return _ nibble_four_body a b w eq_refl) Run) as (u & Wide & Tail).
destruct (seq_return_after _ _ _ _ _ (fun a b w=>byte_loop_no_return _ nibble_one_body a b w eq_refl) Tail) as (z & Narrow & Ret).
assert (DS:has_word start (strlit "out") dst) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert (Cur:cursor start (strlit "i") (strlit "n") 0 (w2n n)) by (unfold cursor,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,n2w_w2n;auto).
destruct (nibble_loop_writes true 4 nibble_four_body (w2n n) dst (proj1 nibble_chunks_checked) eq_refl eq_refl eq_refl eq_refl ltac:(lia) ltac:(discriminate) Fits Cap 0 start u ltac:(lia) Cur DS Wide) as (x & Small & C & Du & G & M).
destruct (nibble_loop_writes false 1 nibble_one_body (w2n n) dst (proj2 nibble_chunks_checked) eq_refl eq_refl eq_refl eq_refl ltac:(lia) ltac:(auto) ltac:(lia) Cap x u z Small C Du Narrow) as (_ & _ & _ & _ & G' & M').
pose proof (return_zero_state _ _ _ Ret) as ->.
split;[exact (eq_trans G' G)|intros a A;change (memory z a=memory s a);rewrite M' by exact A;exact (M a A)].
Qed.
End Qz9d.

Module Qz9e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz63 Qz74 Qz70 Qz75 Qz8e Qz4d Qz67 Qz1.
Open Scope N_scope.
Import Qz8f Qz55 Qz56 Qz62.
Local Opaque guest_table evaluate.

Import Qz90 Qz6b Qz47 Qz94 Qz8b Qz60 Qz65 Qz4a Qz3e Qz40 Qz48.

Import Qz95 Qz96 Qz4f Qz99.
Import Qz6a Qz69 Qz73 Qz9a Qz9b Qz42 Qz5c Qz1c Qz41.
Import asm.
Import lemmas.
Lemma op_returns_word {F} (s:state 64 F) op args value : eval s (Op op args)=Some value ->
exists w,value=ValWord w.
Proof.
cbn [eval];destruct (extra.OPT_MMAP _ _);[destruct (list.EVERY _ _)|];try discriminate.
destruct (wordLang.word_op _ _);[intros [= <-];eauto|discriminate].
Qed.
Lemma unchecked_word {F} (args:list(panSem.v 64)) pc ls rt (s t:state 64 F) v :
lookup_code guest_table (strlit "rlp_item_total_unchecked") args=Some(pc,(ls,rt)) ->
evaluate(pc,s)=(Some(panSem.Return v),t) -> exists w,v=ValWord w.
Proof.
intros L E;unfold lookup_code in L;rewrite unchecked_lookup in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
assert (Done:checks s (function_body guestFn_rlp_item_total_unchecked) (fun _=>False) (fun val=>exists w,val=ValWord w)).
{ unfold function_body;cbn [guestFn_rlp_item_total_unchecked body].
Ltac scalar_path :=
cbv beta;lazymatch goal with
| |- checks _ (Dec _ _ _ _) _ _ => apply checks_dec;intros ? ?;scalar_path
| |- checks _ (DecCall _ _ _ _ _) _ _=>apply checks_bind;intros ? ? ?;scalar_path
| |- checks _ (Seq _ _) _ _=>apply checks_seq;scalar_path
| |- checks _ (If _ _ _) _ _=>apply checks_if;[intros ? ? ?|intro];scalar_path
| |- checks _ panLang.Skip _ _=>apply checks_skip;scalar_path
| |- checks _ (panLang.Return _) _ _=>apply checks_ret;intros val V;first [eapply op_returns_word;exact V|injection V as <-;eauto]
end.
scalar_path. }
exact (Done _ _ E).
Qed.

Lemma descriptor_step_write {F} (s t:state 64 F) arr i :
code s=guest_table -> has_word s (strlit "arr") arr -> has_word s (strlit "i") i ->
evaluate(slice_iteration,s)=(None,t) ->
globals t=globals s /\ has_word t (strlit "i") (i+n2w 1)%w /\
forall a,a<>slice_address arr i -> a<>(slice_address arr i+n2w 8)%w -> memory t a=memory s a.
Proof.
intros C Arr Id E;destruct (normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & z & u & Args & Look & Run & Write & ->).
change (extra.OPT_MMAP (eval s) [Op Add [Var Local (strlit "p");Var Local (strlit "off")]]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;destruct (eval s (Op Add [Var Local (strlit "p");Var Local (strlit "off")])) as [addr|] eqn:Sum;[|discriminate Args].
destruct (addition_inputs _ _ _ _ Sum) as (p & off & P & O & _).
rewrite C in Look;set (entry:=set_locals ls (dec_clock s)) in Run.
pose proof (unchecked_preserves _ _ _ _ Look entry z _ C Run) as MG.
destruct (unchecked_word _ _ _ _ entry z val Look Run) as [len ->].
set (dest:=set_var (strlit "total") (ValWord len) (set_locals (locals s) z)) in *.
assert (Local:forall k w,k<>strlit "total" -> has_word s k w -> has_word dest k w).
{ unfold dest,has_word;cbn [set_var set_locals locals];intros;rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. }
assert (Len:has_word dest (strlit "total") len) by (unfold dest,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct (slice_write_body_effect dest u arr i p off len (Local (strlit "arr") arr ltac:(discriminate) Arr)
(Local (strlit "i") i ltac:(discriminate) Id) (Local (strlit "p") p ltac:(discriminate) P)
(Local (strlit "off") off ltac:(discriminate) O) Len Write) as (_ & _ & Idx & G & Outside).
unfold memory_globals in MG;injection MG as Mem Glob.
split;[exact (eq_trans G Glob)|split;[apply leave_word;[discriminate|exact Idx]|]].
intros a D1 D2;change (memory u a=memory s a);rewrite (Outside _ D1 D2);change (memory z a=memory s a);rewrite Mem;reflexivity.
Qed.

Theorem descriptor_array_writes {F} (s t:state 64 F) arr count idx :
code s=guest_table -> has_word s (strlit "arr") arr ->
has_word s (strlit "count") (n2w count) -> has_word s (strlit "i") (n2w idx) ->
idx<=count -> count<dimword 64 -> w2n arr+count*16<=dimword 64 ->
evaluate(slices_loop,s)=(None,t) -> globals t=globals s /\
forall a,outside_allocation arr (count*16) a -> memory t a=memory s a.
Proof.
remember (count-idx) as fuel eqn:F0;revert s idx F0.
induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s idx -> C Arr Count I Less Bnd Cap E;unfold slices_loop in E.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite Count,I in E;cbn [ValWord word_cmp] in E;rewrite word_lo_w2n,!w2n_n2w,!N.mod_small in E by lia.
destruct (N.ltb_spec idx count) as [More|Done].
2:{ injection E as <-;split;[reflexivity|intros;reflexivity]. }
destruct (clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct (evaluate(slice_iteration,dec_clock s)) as [[r|] u] eqn:Step.
{ pose proof (ordinary_code_sound slice_iteration eq_refl _ _ _ Step) as Ord.
destruct r;try contradiction;discriminate E. }
destruct (descriptor_step_write (dec_clock s) u arr (n2w idx) C Arr I Step) as (G & Next & Outside).
rewrite word_add_n2w in Next.
assert (Stable:forall k,framed k slice_iteration=true -> FLOOKUP (locals u) k=FLOOKUP (locals s) k)
by (intros k Ok;exact (framed_sound k _ Ok _ _ _ Step Logic.I)).
assert (Arr':has_word u (strlit "arr") arr) by (unfold has_word;rewrite Stable by reflexivity;exact Arr).
assert (Count':has_word u (strlit "count") (n2w count)) by (unfold has_word;rewrite Stable by reflexivity;exact Count).
destruct (IH (count-(idx+1)) ltac:(lia) u (idx+1) eq_refl (eq_trans (evaluate_code_invariant _ _ _ _ Step) C)
Arr' Count' Next ltac:(lia) Bnd Cap E) as (Gt & Final).
split;[exact (eq_trans Gt G)|intros a Bounds;rewrite Final by exact Bounds;apply Outside].
- intro Eq;subst a;unfold outside_allocation in Bounds;rewrite (proj1 (descriptor_offset arr idx 8)) in Bounds.
assert (A:w2n(arr+n2w(idx*16))%w=w2n arr+idx*16) by (apply Qz4a.frame_slot_offset;lia).
rewrite A in Bounds;lia.
- intro Eq;subst a;unfold outside_allocation in Bounds;rewrite (proj2 (descriptor_offset arr idx 8)) in Bounds.
assert (A:w2n(arr+n2w(idx*16+8))%w=w2n arr+(idx*16+8)) by (apply Qz4a.frame_slot_offset;lia).
rewrite A in Bounds;lia.
Qed.
End Qz9e.

Module Qz9f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz63 Qz74 Qz70 Qz75 Qz8e Qz4d Qz67 Qz1.
Open Scope N_scope.
Import Qz8f Qz55 Qz56 Qz62.
Local Opaque guest_table evaluate.

Import Qz90 Qz6b Qz47 Qz94 Qz8b Qz60 Qz65 Qz4a Qz3e Qz40 Qz48.

Import Qz95 Qz96 Qz4f Qz99.
Import Qz6a Qz69 Qz73 Qz9a Qz9b Qz42 Qz5c Qz1c Qz41.
Import asm.
Import lemmas.
Import Qz9e Qz4f Qz99.
Import Parameters.
Lemma alloc_array_call {F} size pc ls rt (s t:state 64 F) hp fp sp val :
code s=guest_table -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
lookup_code guest_table (strlit "alloc") [ValWord size]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return val),t) ->
val=ValWord hp /\ w2n hp+w2n size<=w2n(heap_next hp size) /\
arena_pointers t (heap_next hp size) fp sp /\ ordered_arenas (heap_next hp size) fp sp /\ memory t=memory s.
Proof.
intros C P O L E;unfold lookup_code in L;rewrite alloc_lookup_fields in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
apply (heap_alloc_return _ _ size _) in E;[|exact C|unfold has_word;change (FLOOKUP (FEMPTY |+ (strlit "n",ValWord size)) (strlit "n")=Some(ValWord size));rewrite FLOOKUP_UPDATE;reflexivity].
destruct E as (base & At & Room & Lim & -> & Mem & G).
change (FLOOKUP (globals s) (strlit "heap_ptr")=Some(ValWord base)) in At;rewrite (proj1 P) in At;injection At as <-.
specialize (Room (proj1 (proj2 O))).
assert (Fresh:fresh_node s t hp (w2n size) (ValWord hp)).
{ unfold fresh_node;rewrite n2w_w2n;repeat first [reflexivity|assumption|split];intros;rewrite Mem;reflexivity. }
destruct (fresh_node_arenas s t hp fp sp (w2n size) _ P O Fresh) as [Pt Ot];rewrite n2w_w2n in Pt,Ot;auto 7.
Qed.

Definition slices_frame {F} (s t:state 64 F) hp fp sp count :=
let limit:=heap_next hp (n2w(count*16)) in
w2n hp+count*16<=w2n limit /\ arena_pointers t limit fp sp /\ ordered_arenas limit fp sp /\
unchanged_below s t (w2n hp) /\ unchanged_above s t (w2n sp).
Theorem slices_return_frame {F} (s t:state 64 F) hp fp sp out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(function_body guestFn_rlp_list_to_slices,s)=(Some(panSem.Return out),t) ->
exists count,out=panSem.RStruct [ValWord hp;ValWord count] /\
(w2n count*16<dimword 64 -> slices_frame s t hp fp sp (w2n count)).
Proof.
intros M Ptr O E;destruct (evaluate_invariants _ _ _ _ E) as (Dom & _ & Endian & _).
unfold function_body in E;cbn [guestFn_rlp_list_to_slices body] in E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & val & counted & u & Arg & L & Run & Allocate & ->).
rewrite (proj1 M) in L;set (input:=set_locals ls (dec_clock s)) in Run.
assert (Pre:Qz90.framed s input hp fp sp) by (split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;reflexivity]]]).
destruct (list_count_framed _ _ _ _ L s input counted hp fp sp val Pre Run) as (Map & _ & P & Below & High).
set (start:=set_var (strlit "count") val (set_locals (locals s) counted)) in Allocate.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Allocate) as (vs & b & l & sh & arr & allocated & y & Size & Lookup & Build & Init & ->).
cbn [extra.OPT_MMAP eval start set_var set_locals locals] in Size;rewrite FLOOKUP_UPDATE in Size.
destruct val as [[count] | | ];try discriminate Size.
change (Some [ValWord(count*n2w 16)%w]=Some vs) in Size;injection Size as <-.
assert (C:code start=guest_table) by exact (proj1 Map);rewrite C in Lookup.
destruct (alloc_array_call _ _ _ _ (dec_clock start) allocated hp fp sp arr C P O Lookup Build)
as (-> & Room & Ptr' & Ord & Mem).
set (array:=set_var (strlit "arr") (ValWord hp) (set_locals (locals start) allocated)) in Init.
destruct (returned_decl _ _ _ _ _ _ _ Init) as (i & z & [= <-] & Init2 & ->).
destruct (returned_decl _ _ _ _ _ _ _ Init2) as (off & v & [= <-] & Finish & ->).
match type of Finish with evaluate(_,?st)=_=>set (entry:=st) in * end.
change (evaluate(Seq slices_loop (panLang.Return (panLang.RStruct [Var Local (strlit "arr");Var Local (strlit "count")])),entry)=(Some(panSem.Return out),v)) in Finish.
destruct (seq_return_after _ _ _ _ _ (while_without_return _ slice_iteration eq_refl) Finish) as (done0 & Loop & Ret).
assert (Id:has_word entry (strlit "i") (n2w 0) /\ has_word entry (strlit "arr") hp /\ has_word entry (strlit "count") count).
{ unfold entry,array,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Id as (I & A & N).
assert (A':has_word done0 (strlit "arr") hp) by (unfold has_word;rewrite (framed_sound (strlit "arr") slices_loop eq_refl _ _ _ Loop Logic.I);exact A).
assert (N':has_word done0 (strlit "count") count) by (unfold has_word;rewrite (framed_sound (strlit "count") slices_loop eq_refl _ _ _ Loop Logic.I);exact N).
rewrite evaluate_eqn in Ret;cbn [evaluate_body eval extra.OPT_MMAP] in Ret;rewrite A',N' in Ret;cbn [option.OPTION_BIND] in Ret.
destruct (_<=?_);[injection Ret as <- <-|discriminate Ret].
exists count;split;[reflexivity|intros Fits].
replace (count*n2w 16)%w with (n2w(w2n count*16):word 64) in * by (rewrite <-word_mul_n2w,n2w_w2n;reflexivity).
rewrite w2n_n2w,N.mod_small in Room by exact Fits.
assert (Count:has_word entry (strlit "count") (n2w(w2n count))) by (rewrite n2w_w2n;exact N).
assert (Ce:code entry=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ Build) C).
destruct (descriptor_array_writes entry done0 hp (w2n count) 0 Ce A Count I ltac:(lia) (w2n_lt count)
ltac:(pose proof (w2n_lt (heap_next hp (n2w(w2n count*16))));clear -Room H;lia) Loop) as (G & Other).
split;[exact Room|split;[change (arena_pointers done0 (heap_next hp (n2w (w2n count*16))) fp sp);unfold arena_pointers;rewrite G;exact Ptr'|split;[exact Ord|split]]].
- split;[exact Dom|split;[exact Endian|]];intros addr Low;change (memory done0 addr=memory s addr);rewrite Other by (left;exact Low).
change (memory allocated addr=memory s addr);rewrite Mem;apply (proj2 (proj2 Below));destruct O as (_ & H & Fp & _);lia.
- intros addr Above;change (memory done0 addr=memory s addr);rewrite Other;[change (memory allocated addr=memory s addr);rewrite Mem;exact (High addr Above)|].
right;destruct Ord as (_ & Limit & Fp & Le & _);clear -Room Limit Fp Le Above;lia.
Qed.
End Qz9f.
