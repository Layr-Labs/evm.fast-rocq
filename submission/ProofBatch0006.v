From Candidate Require Import ProofBatch0000 ProofBatch0001 ProofBatch0002 ProofBatch0005 ProofBatch0003 ProofBatch0004.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From InitE.Guest Require Ast.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.backend Require backend_common.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.

Module Qzc0.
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
Import Qzbe Qzbf.
Definition zw : panSem.v 64 := ValWord(n2w 0).
Definition zero256 : panSem.v 64 := panSem.RStruct [zw;zw;zw;zw].
Definition zero512 : panSem.v 64 := panSem.RStruct [zw;zw;zw;zw;zw;zw;zw;zw].
Lemma return_expr {F} e (s t:state 64 F) v :
evaluate(panLang.Return e,s)=(Some(panSem.Return v),t) -> eval s e=Some v.
Proof. rewrite evaluate_eqn;cbn [evaluate_body];destruct (eval s e);[|discriminate];destruct (_<=?_);[intros [= ->];reflexivity|discriminate]. Qed.
Lemma first_return {F} g e p (s t:state 64 F) v :
eval s g=Some(ValWord(n2w 1)) ->
evaluate(Seq (If g (panLang.Return e) panLang.Skip) p,s)=(Some(panSem.Return v),t) ->
eval s e=Some v.
Proof.
intros G;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
rewrite (evaluate_eqn (If _ _ _));cbn [evaluate_body];rewrite G.
change (negb (bool_decide ((n2w 1:word 64)=n2w 0))) with true.
rewrite (evaluate_eqn (panLang.Return e));cbn [evaluate_body];destruct (eval s e);[|discriminate].
destruct (_<=?_);[intros [= -> _];reflexivity|discriminate].
Qed.
Lemma from_word_zero {F} (s t:state 64 F) v : has_word s (strlit "w") (n2w 0) ->
evaluate(function_body guestFn_u256_from_word,s)=(Some(panSem.Return v),t) -> v=zero256.
Proof.
intros W E;apply return_expr in E;cbn [eval extra.OPT_MMAP] in E;rewrite W in E;injection E as <-;reflexivity.
Qed.
Lemma is_zero_zero {F} (s t:state 64 F) v : FLOOKUP (locals s) (strlit "a")=Some zero256 ->
evaluate(function_body guestFn_u256_is_zero,s)=(Some(panSem.Return v),t) -> v=ValWord(n2w 1).
Proof.
intros W E;eapply first_return in E;[injection E as <-;reflexivity|cbn [eval extra.OPT_MMAP];rewrite W;reflexivity].
Qed.
Lemma divmod_zero_divisor {F} (s t:state 64 F) v : FLOOKUP (locals s) (strlit "b")=Some zero256 ->
evaluate(function_body guestFn_u256_divmod,s)=(Some(panSem.Return v),t) -> v=zero512.
Proof.
intros W E;eapply first_return in E;[injection E as <-;reflexivity|cbn [eval extra.OPT_MMAP];rewrite W;reflexivity].
Qed.

Lemma returned_bind {F} name sh f es p (s t:state 64 F) out :
evaluate(DecCall name sh f es p,s)=(Some(panSem.Return out),t) ->
exists vs b ls rt val z u, extra.OPT_MMAP (eval s) es=Some vs /\
lookup_code (code s) f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls (dec_clock s))=(Some(panSem.Return val),z) /\
evaluate(p,set_var name val (set_locals (locals s) z))=(Some(panSem.Return out),u).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body].
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate].
destruct (lookup_code _ _ _) as [[b [ls rt]]|] eqn:Look;[|discriminate].
destruct (clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct (evaluate(b,_)) as [[r|] z] eqn:B;[destruct r|];try discriminate.
destruct (_ && _)%bool;[|discriminate]. destruct (evaluate(p,_)) as [r u] eqn:U.
intros [= -> _];exists vs,b,ls,rt,v,z,u;repeat split;assumption || reflexivity.
Qed.
Lemma divmod_lookup : FLOOKUP guest_table (strlit "u256_divmod")=
Some ([(strlit "a",Comb [One;One;One;One]);(strlit "b",Comb [One;One;One;One])],
(function_body guestFn_u256_divmod,Comb [One;One;One;One;One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
Lemma divide_zero_divisor {F} (s t:state 64 F) v : code s=guest_table ->
FLOOKUP (locals s) (strlit "b")=Some zero256 ->
evaluate(function_body guestFn_u256_div,s)=(Some(panSem.Return v),t) -> v=zero256.
Proof.
intros C W E;destruct (returned_bind _ _ _ _ _ _ _ _ E) as (vs & b & ls & rt & val & z & u & args & L & calc & ret).
cbn [extra.OPT_MMAP eval] in args;rewrite W in args.
destruct (FLOOKUP (locals s) (strlit "a")) as [a|];[|discriminate];injection args as <-.
unfold lookup_code in L;rewrite C,divmod_lookup in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
apply divmod_zero_divisor in calc;[subst val|change (FLOOKUP (FEMPTY |+ (strlit "a",a) |+ (strlit "b",zero256)) (strlit "b")=Some zero256);rewrite FLOOKUP_UPDATE;reflexivity].
apply return_expr in ret;cbn [eval extra.OPT_MMAP set_var set_locals locals] in ret;rewrite FLOOKUP_UPDATE in ret;injection ret as <-;reflexivity.
Qed.
End Qzc0.

Module Qzc1.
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
Import Qzc0 Qz4d.
Definition zero128 : panSem.v 64 := panSem.RStruct [zw;zw].
Lemma return_after_primitive {F} dst op es p (s t:state 64 F) out :
evaluate(Seq (Primitive dst op es) p,s)=(Some(panSem.Return out),t) ->
exists vs v,extra.OPT_MMAP (eval s) es=Some vs /\ pan_primop op vs=Some v /\ evaluate(p,set_var dst v s)=(Some(panSem.Return out),t).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
rewrite (evaluate_eqn (Primitive _ _ _));cbn [evaluate_body].
destruct (extra.OPT_MMAP _ _) as [vs|];[|discriminate];destruct (pan_primop _ _) as [v|] eqn:P;[|discriminate].
destruct (is_valid_value _ _ _ _);[intro E;exists vs,v;repeat split;assumption || reflexivity|discriminate].
Qed.
Lemma mul_zero_word (w:word 64) : (n2w 0*w)%w=n2w 0.
Proof. exact (proj1 (WORD_MULT_CLAUSES w w)). Qed.
Lemma mul_word_zero {F} (s t:state 64 F) b v :
has_word s (strlit "a") (n2w 0) -> has_word s (strlit "b") b ->
evaluate(function_body guestFn_mul64x64,s)=(Some(panSem.Return v),t) -> v=zero128.
Proof.
intros A B E;unfold function_body in E;cbn [guestFn_mul64x64 body] in E;unfold has_word in A,B.
Ltac mul_eval H A B :=
cbn [eval extra.OPT_MMAP set_var set_locals locals] in H;
repeat rewrite FLOOKUP_UPDATE in H;
repeat match type of H with context [if decide ?p then ?x else ?y] =>
let q:=constr:(if decide p then x else y) in first [change q with x in H|change q with y in H] end;
rewrite ?A,?B in H.
repeat lazymatch type of E with
| evaluate (Dec _ _ _ _,_)=_ =>
let D:=fresh "D" in let v':=fresh "v" in let u:=fresh "u" in
destruct (returned_decl _ _ _ _ _ _ _ E) as (v' & u & D & E' & _);clear E;rename E' into E;
mul_eval D A B;injection D as <-
| evaluate (Seq (Primitive _ _ _) _,_)=_ =>
let D:=fresh "D" in let vs:=fresh "vs" in let v':=fresh "v" in
destruct (return_after_primitive _ _ _ _ _ _ _ E) as (vs & v' & D & P & E');clear E;rename E' into E;
mul_eval D A B;injection D as <-;injection P as <-
end.
apply return_expr in E;mul_eval E A B;injection E as <-.
change ((n2w 0:word 64) >>> (32 mod dimword 64))%w with (n2w 0:word 64).
repeat rewrite mul_zero_word;reflexivity.
Qed.



Lemma mul64_lookup : FLOOKUP guest_table (strlit "mul64x64")=
Some ([(strlit "a",One);(strlit "b",One)],(function_body guestFn_mul64x64,Comb [One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
End Qzc1.

Module Qzc2.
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
Import Qzc0 Qzc1 Qz4d.
Local Opaque guest_table.
Lemma mul64_has_rhs {F} (s t:state 64 F) v :
evaluate(function_body guestFn_mul64x64,s)=(Some(panSem.Return v),t) -> exists w,has_word s (strlit "b") w.
Proof.
intros E;unfold function_body in E;cbn [guestFn_mul64x64 body] in E.
do 2 (destruct (returned_decl _ _ _ _ _ _ _ E) as (? & ? & L & E' & _);clear E;rename E' into E;try clear L).
destruct (returned_decl _ _ _ _ _ _ _ E) as (z & u & D & _).
cbn [eval extra.OPT_MMAP set_var set_locals locals] in D;rewrite !FLOOKUP_UPDATE in D.
destruct (FLOOKUP (locals s) (strlit "b")) as [[[w]|fs|nm fs]|] eqn:W;try discriminate;exists w;exact W.
Qed.
Lemma mul64_any_rhs {F} (s t:state 64 F) pc ls sh b v :
lookup_code guest_table (strlit "mul64x64") [zw;b]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) -> v=zero128.
Proof.
intros L E;unfold lookup_code in L;rewrite mul64_lookup in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
destruct (mul64_has_rhs _ _ _ E) as [w W];eapply mul_word_zero;[|exact W|exact E].
unfold has_word;change (FLOOKUP (FEMPTY |+ (strlit "a",zw) |+ (strlit "b",b)) (strlit "a")=Some zw);
rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Lemma zero_mul_bind {F} dst sh a b p (s t:state 64 F) out :
code s=guest_table -> eval s a=Some zw ->
evaluate(DecCall dst sh (strlit "mul64x64") [a;b] p,s)=(Some(panSem.Return out),t) ->
exists z u:state 64 F,code z=guest_table /\ evaluate(p,set_var dst zero128 (set_locals (locals s) z))=(Some(panSem.Return out),u).
Proof.
intros C A E;destruct (returned_bind _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & value & z & u & args & L & calc & R).
cbn [extra.OPT_MMAP] in args;rewrite A in args;destruct (eval s b);[injection args as <-|discriminate].
rewrite C in L;pose proof (mul64_any_rhs (dec_clock s) z _ _ _ _ _ L calc) as ->.
exists z,u;split;[rewrite (evaluate_code_invariant _ _ _ _ calc);exact C|exact R].
Qed.
Lemma after_assignment {F} dst e p (s t:state 64 F) out :
evaluate(Seq (Assign Local dst e) p,s)=(Some(panSem.Return out),t) ->
exists v,eval s e=Some v /\ evaluate(p,set_var dst v s)=(Some(panSem.Return out),t).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
rewrite (evaluate_eqn (Assign _ _ _));cbn [evaluate_body];destruct (eval s e);[|discriminate].
destruct (is_valid_value _ _ _ _);[eauto|discriminate].
Qed.
Definition mul_paths := match function_body guestFn_u256_mul with
|Seq (If _ fast _) slow=>(fast,slow)|_=>(panLang.Skip,panLang.Skip) end.
Definition only_zero {F} (s:state 64 F) e := forall v,eval s e=Some v -> v=zw.
Lemma mul_only_zero {F} (s:state 64 F) a b : eval s a=Some zw -> only_zero s (Panop Mul [a;b]).
Proof. unfold only_zero;intros A v;cbn [eval extra.OPT_MMAP];rewrite A;destruct (eval s b) as [[[w]|fs|nm fs]|];try discriminate.
change (Some(ValWord(n2w 0*w)%w)=Some v -> v=zw);rewrite mul_zero_word;intros [= <-];reflexivity.
Qed.
Lemma add8_only_zero {F} (s:state 64 F) a b c d e f g h :
only_zero s a -> only_zero s b -> only_zero s c -> only_zero s d -> only_zero s e -> only_zero s f -> only_zero s g -> only_zero s h -> only_zero s (Op Add [a;b;c;d;e;f;g;h]).
Proof.
intros A B C D E Fz G H v;cbn [eval extra.OPT_MMAP].
destruct (eval s a) as [x|] eqn:L;[pose proof (A x L) as ->;clear L|discriminate].
destruct (eval s b) as [x|] eqn:L;[pose proof (B x L) as ->;clear L|discriminate].
destruct (eval s c) as [x|] eqn:L;[pose proof (C x L) as ->;clear L|discriminate].
destruct (eval s d) as [x|] eqn:L;[pose proof (D x L) as ->;clear L|discriminate].
destruct (eval s e) as [x|] eqn:L;[pose proof (E x L) as ->;clear L|discriminate].
destruct (eval s f) as [x|] eqn:L;[pose proof (Fz x L) as ->;clear L|discriminate].
destruct (eval s g) as [x|] eqn:L;[pose proof (G x L) as ->;clear L|discriminate].
destruct (eval s h) as [x|] eqn:L;[pose proof (H x L) as ->;clear L|discriminate].
intros [= <-];reflexivity.
Qed.
Lemma mul_paths_zero {F} (s t:state 64 F) v (fast:bool) :
code s=guest_table -> FLOOKUP (locals s) (strlit "a")=Some zero256 ->
evaluate((if fast then fst mul_paths else snd mul_paths),s)=(Some(panSem.Return v),t) -> v=zero256.
Proof.
intros C A E;destruct fast;cbn [mul_paths function_body guestFn_u256_mul body fst snd] in E.
Ltac local_rhs H :=
cbn [eval extra.OPT_MMAP set_var set_locals locals] in H;
repeat rewrite FLOOKUP_UPDATE in H;
repeat match type of H with context [if decide ?p then ?x else ?y] =>
let q:=constr:(if decide p then x else y) in first [change q with x in H|change q with y in H] end.
Ltac known_zero A :=
cbn [eval set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;
repeat match goal with |- context [if decide ?p then ?x else ?y] =>
let q:=constr:(if decide p then x else y) in first [change q with x|change q with y] end;rewrite A;reflexivity.
all: repeat lazymatch type of E with
| evaluate(DecCall _ _ _ [?a;_] _,?st)=_ =>
let AZ:=fresh "AZ" in assert (AZ:eval st a=Some zw) by (known_zero A);
let z:=fresh "z" in let u:=fresh "u" in let Cz:=fresh "Cz" in
destruct (zero_mul_bind _ _ _ _ _ st _ _ ltac:(cbn [set_var set_locals code];assumption) AZ E) as (z & u & Cz & E');clear E AZ;rename E' into E
| evaluate(Dec _ _ (Op Add [_;_;_;_;_;_;_;_]) _ ,?st)=_ =>
destruct (returned_decl _ _ _ _ _ _ _ E) as (v' & ? & D & E' & _);clear E;rename E' into E;
assert (Z:v'=zw) by (eapply add8_only_zero;[| | | | | | | |exact D];
first [apply mul_only_zero;known_zero A|intros value H;local_rhs H;injection H as <-;reflexivity]);subst v'
| evaluate(Dec _ _ _ _,_)=_ =>
destruct (returned_decl _ _ _ _ _ _ _ E) as (? & ? & D & E' & _);clear E;rename E' into E;local_rhs D;try (change (Some zw=Some _) in D);injection D as <-
| evaluate(Seq (Assign _ _ _) _,_)=_ =>
destruct (after_assignment _ _ _ _ _ _ E) as (? & D & E');clear E;rename E' into E;local_rhs D;injection D as <-
| evaluate(Seq (Primitive _ _ _) _,_)=_ =>
destruct (return_after_primitive _ _ _ _ _ _ _ E) as (? & ? & D & P & E');clear E;rename E' into E;local_rhs D;injection D as <-;try (change (Some zero128=Some _) in P);injection P as <-
end.
all:apply return_expr in E;local_rhs E;injection E as <-;reflexivity.
Qed.

Lemma branch_paths {F} g a b (s t:state 64 F) v :
(forall u,evaluate(a,s)<>(None,u)) ->
evaluate(Seq (If g a panLang.Skip) b,s)=(Some(panSem.Return v),t) ->
evaluate(a,s)=(Some(panSem.Return v),t) \/ evaluate(b,s)=(Some(panSem.Return v),t).
Proof.
intros nofall;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
rewrite (evaluate_eqn (If _ _ _));cbn [evaluate_body].
destruct (eval s g) as [[[w]|fs|nm fs]|];try discriminate;destruct (negb _).
- destruct (evaluate(a,s)) as [[r|] u] eqn:R;[intros [= -> ->];auto|exfalso;exact (nofall _ eq_refl)].
- rewrite (evaluate_eqn panLang.Skip);auto.
Qed.
Lemma mul_zero_any {F} (s t:state 64 F) v :
code s=guest_table -> FLOOKUP (locals s) (strlit "a")=Some zero256 ->
evaluate(function_body guestFn_u256_mul,s)=(Some(panSem.Return v),t) -> v=zero256.
Proof.
intros C A E;eapply branch_paths in E;[destruct E as [U|U];[exact (mul_paths_zero s t v true C A U)|exact (mul_paths_zero s t v false C A U)]|].
intros u U;destruct (normal_bind _ _ _ _ _ _ _ U) as (vs & pc & ls & sh & value & z & q & args & L & calc & R & _).
rewrite evaluate_eqn in R;cbn [evaluate_body] in R;match type of R with context [eval ?st ?expr]=>destruct (eval st expr) end;[match type of R with context [if ?c then _ else _]=>destruct c end|];discriminate.
Qed.
End Qzc2.

Module Qzc3.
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
Import Qzc1 Qzc0 Qzbf Qzbe Qzc2.
Definition returns_on {F} name args value := forall pc ls sh (s t:state 64 F) v,
code s=guest_table -> lookup_code guest_table name args=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) -> v=value.
Lemma from_lookup : FLOOKUP guest_table (strlit "u256_from_word")=
Some ([(strlit "w",One)],(function_body guestFn_u256_from_word,Comb [One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma iszero_lookup : FLOOKUP guest_table (strlit "u256_is_zero")=
Some ([(strlit "a",Comb [One;One;One;One])],(function_body guestFn_u256_is_zero,One)).
Proof. vm_compute;reflexivity. Qed.
Definition binary_args := [(strlit "a",Comb [One;One;One;One]);(strlit "b",Comb [One;One;One;One])].
Lemma product_lookup : FLOOKUP guest_table (strlit "u256_mul")=Some(binary_args,(function_body guestFn_u256_mul,Comb [One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma quotient_lookup : FLOOKUP guest_table (strlit "u256_div")=Some(binary_args,(function_body guestFn_u256_div,Comb [One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
Ltac guest_entry L tab :=
unfold lookup_code in L;rewrite tab in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
Lemma from_zero_call {F} : @returns_on F (strlit "u256_from_word") [zw] zero256.
Proof.
intros pc ls sh s t v C L E;guest_entry L from_lookup;eapply from_word_zero;[|exact E]. unfold has_word;change (FLOOKUP (FEMPTY |+ (strlit "w",zw)) (strlit "w")=Some zw);rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma iszero_call {F} : @returns_on F (strlit "u256_is_zero") [zero256] (ValWord(n2w 1)).
Proof.
intros pc ls sh s t v C L E;guest_entry L iszero_lookup;eapply is_zero_zero;[|exact E].
change (FLOOKUP (FEMPTY |+ (strlit "a",zero256)) (strlit "a")=Some zero256);rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma product_zero_call {F} b : @returns_on F (strlit "u256_mul") [zero256;b] zero256.
Proof.
intros pc ls sh s t v C L E;guest_entry L product_lookup;eapply mul_zero_any;[| |exact E];[exact C|].
change (FLOOKUP (FEMPTY |+ (strlit "a",zero256) |+ (strlit "b",b)) (strlit "a")=Some zero256);rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma quotient_zero_call {F} a : @returns_on F (strlit "u256_div") [a;zero256] zero256.
Proof.
intros pc ls sh s t v C L E;guest_entry L quotient_lookup;eapply divide_zero_divisor;[| |exact E];[exact C|].
change (FLOOKUP (FEMPTY |+ (strlit "a",a) |+ (strlit "b",zero256)) (strlit "b")=Some zero256);rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma assignment_call {F} dst f args (s t:state 64 F) :
evaluate(Call (Some(Some(Local,dst),None)) f args,s)=(None,t) ->
exists vs pc ls sh val u,extra.OPT_MMAP (eval s) args=Some vs /\ lookup_code (code s) f vs=Some(pc,(ls,sh)) /\
evaluate(pc,set_locals ls (dec_clock s))=(Some(panSem.Return val),u) /\ t=set_var dst val (set_locals (locals s) u).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct (extra.OPT_MMAP _ _) as [vs|];[|discriminate].
destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|discriminate];destruct (clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct (evaluate(pc,_)) as [[res|] u] eqn:U;[destruct res|];try discriminate.
destruct (negb _);[discriminate|];destruct (is_valid_value _ _ _ _);[intros [= <-];exists vs,pc,ls,sh,v,u;repeat split;assumption || reflexivity|discriminate].
Qed.
End Qzc3.

Module Qzc4.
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
Import Qzc3 Qzc0 Qzc1 Qzc2 Qzbf Qzbe.
Local Opaque guest_table.
Ltac clean_slots H :=
cbn [extra.OPT_MMAP eval set_var set_locals locals leave_local] in H;
repeat rewrite FLOOKUP_UPDATE in H;
repeat match type of H with context [if decide ?p then ?x else ?y] =>
let q:=constr:(if decide p then x else y) in first [change q with x in H|change q with y in H] end.
Lemma frame_normal {F} p (s t:state 64 F) key : evaluate(p,s)=(None,t) -> framed key p=true -> FLOOKUP (locals t) key=FLOOKUP (locals s) key.
Proof. intros E H;exact (framed_sound _ _ H s t None E Logic.I). Qed.
Lemma taylor_clears {F} (s t:state 64 F) : mapped s -> has_word s (strlit "i") (n2w 0) ->
evaluate(taylor_step,s)=(None,t) -> eval t taylor_guard=Some zw.
Proof.
intros M I E;cbv [taylor_step taylor_body first_loop function_body guestFn_taylor_exponential body] in E.
destruct (seq_done _ _ _ _ E) as (s1 & call_out & tail).
assert (I1:has_word s1 (strlit "i") (n2w 0)) by
(unfold has_word;rewrite (frame_normal _ s s1 (strlit "i") call_out eq_refl);exact I).
destruct (normal_bind _ _ _ _ _ _ _ tail) as (vs & pc & ls & sh & val & z & u & args & L & calc & R & ->).
set (prod:=set_var _ _ _) in R.
assert (Ip:has_word prod (strlit "i") (n2w 0)) by
(unfold has_word,prod;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I1).
assert (Cp:code prod=guest_table) by (unfold prod;cbn [set_var set_locals code];rewrite (evaluate_code_invariant _ _ _ _ calc);cbn [dec_clock set_locals set_clock code];rewrite (evaluate_code_invariant _ _ _ _ call_out);exact (proj1 M)).
destruct (seq_done _ _ _ _ R) as (s2 & guard & rest).
assert (I2:has_word s2 (strlit "i") (n2w 0)) by (unfold has_word;rewrite (frame_normal _ prod s2 (strlit "i") guard eq_refl);exact Ip).
assert (C2:code s2=guest_table) by (rewrite (evaluate_code_invariant _ _ _ _ guard);exact Cp).
destruct (normal_decl _ _ _ _ _ _ rest) as (pv & u2 & P & D & ->).
set (st:=set_var _ _ _) in D.
destruct (normal_bind _ _ _ _ _ _ _ D) as (va & pc2 & ls2 & sh2 & di & z2 & u3 & vaeq & L2 & calc2 & tail2 & ->).
unfold st in vaeq;clean_slots vaeq;rewrite I2 in vaeq;injection vaeq as <-.
assert (Cst:code st=guest_table) by exact C2;rewrite Cst in L2.
pose proof (@from_zero_call F _ _ _ (dec_clock st) z2 di Cst L2 calc2) as ->.
set (d:=set_var _ _ _) in tail2.
assert (Dcode:code d=guest_table) by (unfold d;cbn [set_var set_locals code];rewrite (evaluate_code_invariant _ _ _ _ calc2);exact Cst).
destruct (seq_done _ _ _ _ tail2) as (s3 & mul & tail3).
destruct (assignment_call _ _ _ _ _ mul) as (xs & pc3 & ls3 & sh3 & vd & z3 & xsE & L3 & calc3 & ->).
unfold d in xsE;clean_slots xsE;destruct (FLOOKUP (locals st) (strlit "den"));[injection xsE as <-|discriminate].
rewrite Dcode in L3;pose proof (@product_zero_call F _ _ _ _ (dec_clock d) z3 _ Dcode L3 calc3) as ->.
set (den:=set_var _ _ _) in tail3.
assert (Cden:code den=guest_table) by (unfold den;cbn [set_var set_locals code];rewrite (evaluate_code_invariant _ _ _ _ calc3);exact Dcode).
destruct (seq_done _ _ _ _ tail3) as (s4 & div & tail4).
destruct (assignment_call _ _ _ _ _ div) as (ys & pc4 & ls4 & sh4 & acc & z4 & ysE & L4 & calc4 & ->).
unfold den in ysE;clean_slots ysE;destruct (FLOOKUP (locals d) (strlit "p"));[injection ysE as <-|discriminate].
rewrite Cden in L4;pose proof (@quotient_zero_call F _ _ _ _ (dec_clock den) z4 _ Cden L4 calc4) as ->.
set (ac:=set_var _ _ _) in tail4.
assert (Cac:code ac=guest_table) by (unfold ac;cbn [set_var set_locals code];rewrite (evaluate_code_invariant _ _ _ _ calc4);exact Cden).
destruct (seq_done _ _ _ _ tail4) as (s5 & incremented & test).
assert (Acc:FLOOKUP (locals s5) (strlit "acc")=Some zero256).
{ rewrite (frame_normal _ ac s5 (strlit "acc") incremented eq_refl);unfold ac;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert (C5:code s5=guest_table) by (rewrite (evaluate_code_invariant _ _ _ _ incremented);exact Cac).
destruct (assignment_call _ _ _ _ _ test) as (zs & pc5 & ls5 & sh5 & nz & z5 & zsE & L5 & calc5 & ->).
clean_slots zsE;rewrite Acc in zsE;injection zsE as <-;rewrite C5 in L5;pose proof (@iszero_call F _ _ _ (dec_clock s5) z5 _ C5 L5 calc5) as ->.
cbn [taylor_guard leave_local eval set_var set_locals locals];repeat rewrite FLOOKUP_pan_res_var_thm;rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qzc4.

Module Qzc5.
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
Import Qzc3 Qzc0 Qzc1 Qzc2 Qzbf Qzbe.

Import Qzb3 Qzc4 Qz64 Qz7f Qz10 Qzc Qz80.
Local Opaque guest_table.
Lemma taylor_next_word {F} (s t:state 64 F) :
evaluate(taylor_step,s)=(None,t) -> exists w,has_word t (strlit "i") w.
Proof.
intro E;cbv [taylor_step taylor_body first_loop function_body guestFn_taylor_exponential body] in E.
destruct (seq_done _ _ _ _ E) as (s1 & first & tail).
destruct (normal_bind _ _ _ _ _ _ _ tail) as (vs & pc & ls & sh & val & z & u & args & L & calc & R & ->).
destruct (seq_done _ _ _ _ R) as (s2 & guard & rest).
destruct (normal_decl _ _ _ _ _ _ rest) as (pv & u2 & P & D & ->).
destruct (normal_bind _ _ _ _ _ _ _ D) as (va & pc2 & ls2 & sh2 & di & z2 & u3 & vaeq & L2 & calc2 & tail2 & ->).
destruct (seq_done _ _ _ _ tail2) as (s3 & mul & tail3).
destruct (seq_done _ _ _ _ tail3) as (s4 & div & tail4).
destruct (seq_done _ _ _ _ tail4) as (s5 & inc & test).
destruct (assignment_state _ _ _ _ inc) as (v & valof & ->).
cbn [eval extra.OPT_MMAP] in valof.
destruct (FLOOKUP (locals s4) (strlit "i")) as [[[w]|fs|nm fs]|] eqn:I;try discriminate valof.
injection valof as <-.
unfold has_word;cbn [leave_local locals set_var set_locals];repeat rewrite FLOOKUP_pan_res_var_thm.
rewrite (frame_normal _ _ _ (strlit "i") test eq_refl);cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;eexists;reflexivity.
Qed.

Lemma until_zero_cap w : until_zero w<=dimword 64.
Proof. unfold until_zero;destruct (N.eqb_spec (w2n w) 0);change (dimword 64) with 18446744073709551616;lia. Qed.

Definition taylor_loop_extra callee (_:exp 64) (_:prog 64) :=
option_map (fun n=>(statement_steps (While taylor_guard taylor_step)+n)*(1+dimword 64))
(normal_quote callee taylor_step).
Lemma taylor_loop_fine {F} price : @fine_budget F statement_steps taylor_step price ->
let p:=While taylor_guard taylor_step in
@fine_budget F statement_steps p (statement_steps p+(statement_steps p+price)*(1+dimword 64)).
Proof.
intros paid p s r t k M E ok W.
set (inv:=fun (st:state 64 F) j=>mapped st /\
(j=1+dimword 64 \/ (j=0 /\ eval st taylor_guard=Some(ValWord(n2w 0))) \/
exists w,has_word st (strlit "i") w /\ j=until_zero w)).
eapply (ranked_fine_work statement_steps taylor_guard taylor_step inv price);
[|exact (conj M (or_introl eq_refl))|exact E|exact ok|exact W].
intros st j v res u [Map rank] G nz fuel run good;split.
- intros h H;exact (paid (dec_clock st) res u h Map run good H).
- destruct rank as [->|[[-> off]|[x [X ->]]]].
+ destruct res as [res|];[destruct res|];try solve [change (0<1+dimword 64);lia].
* exfalso;exact (no_continue_checked taylor_step eq_refl _ _ run).
* destruct (taylor_next_word _ _ run) as (w & V);exists (until_zero w);split;
[pose proof (until_zero_cap w);lia|split;[exact (mapped_preserved _ _ _ _ run Map)|right;right;eauto]].
+ rewrite off in G;injection G as <-;contradiction.
+ pose proof (nested_stride_sound (strlit "i") taylor_step 1 eq_refl (dec_clock st) x X) as step;rewrite run in step.
destruct res as [res|];[destruct res|];try solve [apply until_zero_positive|contradiction].
destruct (N.eqb_spec (w2n x) 0) as [z|pos].
* assert (x=n2w 0) by (apply word_eq_w2n;exact z);subst x.
exists 0;split;[apply until_zero_positive|split;[exact (mapped_preserved _ _ _ _ run Map)|right;left;split;[reflexivity|exact (taylor_clears (dec_clock st) u Map X run)]]].
* exists (until_zero (x+n2w 1)%w);split;[apply until_zero_next,pos|split;[exact (mapped_preserved _ _ _ _ run Map)|right;right;eauto]].
Qed.
Lemma taylor_loop_checked {F} callee : @normal_env F callee ->
@loop_obligations (taylor_loop_extra callee) F taylor_body.
Proof.
intros env;cbn [taylor_body function_body guestFn_taylor_exponential body loop_obligations];repeat split.
intros extra P;unfold taylor_loop_extra in P;destruct (normal_quote callee taylor_step) as [price|] eqn:Q in P;[|discriminate].
injection P as <-;exact (taylor_loop_fine price (normal_quote_sound _ env _ _ Q)).
Qed.
End Qzc5.

Module Qzc6.
Import Base.
Import words.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz7 Qz2f Qz16 Qz1c Qz7f Qz10 Qzc Qz18 Qz80 Qz85.
Open Scope N_scope.

Definition hash_iteration_work := 4754648284998636942772.
Example hash_iteration_checked :
normal_quote (cached_price (guest_prices 3)) hash_step = Some hash_iteration_work.
Proof. vm_compute;reflexivity. Qed.

Lemma hash_iteration_bound {F} : @fine_budget F statement_steps hash_step hash_iteration_work.
Proof.
eapply normal_quote_sound;[|exact hash_iteration_checked].
intros f args p sh n L Q s r t k M E ok W.
exact (guest_prices_sound 3 _ _ _ _ _ L Q s k M W).
Qed.

Definition hash_loop_extra (_:exp 64) (_:prog 64) :=
Some ((statement_steps full_block_loop+hash_iteration_work)*window_budget 136).
Lemma hash_loop_bound {F} :
@fine_budget F statement_steps full_block_loop
(statement_steps full_block_loop+(statement_steps full_block_loop+hash_iteration_work)*window_budget 136).
Proof.
intros s r t k M E ok W.
assert (cap:1+hash_rank s<=window_budget 136).
{ unfold window_budget;apply N.add_le_mono_l. unfold hash_rank.
destruct (eval s hash_ptr) as [[[w]|fs|nm fs]|];try lia;unfold arena_rank;apply N.Div0.div_le_mono;lia. }
eapply N.le_trans;[|apply N.add_le_mono_l;apply N.mul_le_mono_l;exact cap].
unfold full_block_loop;fold hash_step.
eapply (ranked_fine_work statement_steps _ hash_step (fun st j=>mapped st /\ j=1+hash_rank st) hash_iteration_work);
[|exact (conj M eq_refl)|exact E|exact ok|exact W].
intros st j v res u [S ->] G NZ Pos run good;split.
- intros h H. exact (hash_iteration_bound (dec_clock st) res u h S run good H).
- destruct res as [res|];[destruct res|];try lia.
+ exfalso;exact (no_continue hash_step eq_refl _ _ run).
+ exists (1+hash_rank u);split.
* pose proof (hash_step_progress (dec_clock st) u S run) as P.
change (hash_rank (dec_clock st)) with (hash_rank st) in P;lia.
* split;[exact (mapped_preserved _ _ _ _ run S)|reflexivity].
Qed.
Lemma hash_loop_checked {F} : @loop_obligations hash_loop_extra F hash_body.
Proof.
cbn [hash_body function_body guestFn_keccak256 body loop_obligations];repeat split;
intros extra H;injection H as <-;exact hash_loop_bound.
Qed.
End Qzc6.

Module Qzc7.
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
Import Qz24 Qz3 Qz80 Qz12 Qz2d Qz25 Qz20 Qz7f Qz85.

Definition from_ticks p ticks := match loop_prices statement_steps p with
| Some(base,rate)=>Some(base+rate*ticks) | None=>None end.
Lemma from_ticks_sound {F} p ticks n : from_ticks p ticks=Some n ->
@terminating_budget F p ticks -> @fine_budget F statement_steps p n.
Proof.
unfold from_ticks;destruct (loop_prices _ p) as [[base rate]|] eqn:P;[|discriminate].
intros [= <-] bound s r t k M E ok W.
pose proof (reflected_loop_work _ _ _ _ s k P W) as K;rewrite E in K;cbn [snd] in K.
pose proof (bound _ _ _ M E ok);nia.
Qed.

Definition trie_seed f :=
if bool_decide (f=strlit "htab_find_leaf") then from_ticks (function_body guestFn_htab_find_leaf) leaf_ticks else
if bool_decide (f=strlit "htab_first_diff") then from_ticks (function_body guestFn_htab_first_diff) diff_ticks else
if bool_decide (f=strlit "memeq") then from_ticks memeq 39853227350 else memory_fine_price f.
Local Opaque guest_table guest_prices.
Lemma trie_seed_sound {F} : @normal_env F trie_seed.
Proof.
intros name args p ret n L Q;unfold trie_seed in Q. destruct (bool_decide _) eqn:A in Q.
- apply bool_decide_spec in A;subst.
assert (decl:FLOOKUP guest_table (strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One)))
by (vm_compute;reflexivity).
rewrite decl in L;injection L as _ <- _. exact (from_ticks_sound _ _ _ Q leaf_budget).
- destruct (bool_decide _) eqn:A' in Q.
+ apply bool_decide_spec in A';subst.
assert (decl:FLOOKUP guest_table (strlit "htab_first_diff")=Some([(strlit "a",One);(strlit "b",One);(strlit "key_len",One)],(function_body guestFn_htab_first_diff,One)))
by (vm_compute;reflexivity).
rewrite decl in L;injection L as _ <- _. apply (from_ticks_sound _ _ _ Q),terminating_of_mapped,first_diff_cost.
+ destruct (bool_decide _) eqn:Eq in Q.
* apply bool_decide_spec in Eq;subst;rewrite memeq_decl in L;injection L as _ <- _.
apply (from_ticks_sound _ _ _ Q),terminating_of_mapped;exact (compare_tree_sound _ _ memeq_checks memeq_price).
* intros s r t k M _ _ W;exact (memory_fine_sound _ _ _ _ _ L Q s k M W).
Qed.

Import Qzbc Qzbd Qz13 Qz43.
Definition normal_seed f :=
if bool_decide(f=strlit "udivmod") then Some 2297 else
if bool_decide(f=strlit "divmnu") then division_work else
if bool_decide(f=strlit "digits_len") then from_ticks (function_body guestFn_digits_len) (dimword 64-1)
else trie_seed f.
Lemma normal_seed_sound {F} : @normal_env F normal_seed.
Proof.
intros f args p ret n D Q;unfold normal_seed in Q.
destruct (bool_decide (f=strlit "udivmod")) eqn:U in Q.
{ apply bool_decide_spec in U;subst f;rewrite div_decl in D;injection D as _ <- _;injection Q as <-.
exact (scalar_work_sound _ scalar_work_checked). }
destruct (bool_decide (f=strlit "divmnu")) eqn:A in Q.
- apply bool_decide_spec in A;subst f.
assert (L:FLOOKUP guest_table (strlit "divmnu")=Some
([(strlit "q",One);(strlit "r",One);(strlit "u",One);(strlit "m",One);(strlit "v",One);(strlit "n",One)],(function_body guestFn_divmnu,One))) by (vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _. exact (division_work_sound _ Q).
- destruct (bool_decide (f=strlit "digits_len")) eqn:B in Q;[|exact (trie_seed_sound _ _ _ _ _ D Q)].
apply bool_decide_spec in B;subst f.
assert (L:FLOOKUP guest_table (strlit "digits_len")=Some ([(strlit "p",One);(strlit "n",One)],(function_body guestFn_digits_len,One))) by (vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _. apply (from_ticks_sound _ _ _ Q).
eapply (digits_len_callee [ValWord(n2w 0);ValWord(n2w 0)]).
unfold lookup_code;rewrite L.
match goal with |- context [bool_decide ?P] => assert (B0:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B0 end.
reflexivity.
Qed.

Definition normal_lookup (m:summary_map) f :=
match FLOOKUP m f with Some n=>Some n|None=>normal_seed f end.
Import Qz32 Qz34.
Definition set_loop_extra (_:exp 64) (_:prog 64) := Some(46*insert_ticks).
Lemma set_loop_checked {F} : @loop_obligations set_loop_extra F (function_body guestFn_htab_set).
Proof.
cbn [function_body guestFn_htab_set body loop_obligations];repeat split;intros extra H;injection H as <-.
change (@fine_budget F statement_steps insert_loop (4+46*insert_ticks)).
intros s r t k M E ok W.
destruct (insert_loop_steps s r t M E ok) as (j & run & bound).
pose proof (source_work_loop _ _ _ _ _ run) as exact_work.
change (source_work statement_steps insert_loop s=Some j) in exact_work;congruence || (assert (k=j) by congruence;lia).
Qed.
Import Qzc5 Qzbe Qzc6 Qz2f Qz7.
Definition named_quote f callee p :=
if bool_decide (f=strlit "taylor_exponential") then normal_quote_using (taylor_loop_extra callee) callee p else
if bool_decide (f=strlit "htab_set") then normal_quote_using set_loop_extra callee p else
if bool_decide (f=strlit "keccak256") then normal_quote_using hash_loop_extra callee p else normal_quote callee p.
Lemma named_quote_sound {F} f args p ret callee n : @normal_env F callee ->
FLOOKUP guest_table f=Some(args,(p,ret)) -> named_quote f callee p=Some n ->
@fine_budget F statement_steps p n.
Proof.
intros S L;unfold named_quote;destruct (bool_decide (f=strlit "taylor_exponential")) eqn:T.
{ apply bool_decide_spec in T;subst f.
assert (D:FLOOKUP guest_table (strlit "taylor_exponential")=Some ([(strlit "factor",One);(strlit "numerator",One);(strlit "denominator",One)],(taylor_body,Comb [One;One;One;One]))) by (vm_compute;reflexivity).
rewrite D in L;injection L as _ <- _. apply normal_quote_using_sound;[exact S|apply taylor_loop_checked,S]. }
destruct (bool_decide (f=strlit "htab_set")) eqn:C.
2: { destruct (bool_decide (f=strlit "keccak256")) eqn:H;[|apply normal_quote_sound,S].
apply bool_decide_spec in H;subst;rewrite keccak_decl in L;injection L as _ <- _.
apply normal_quote_using_sound;[exact S|apply hash_loop_checked]. }
apply bool_decide_spec in C;subst;rewrite (proj1 (proj2 database_declarations)) in L;injection L as _ <- _.
apply normal_quote_using_sound;[exact S|apply set_loop_checked].
Qed.
Definition add_normal m f :=
match normal_lookup m f with Some _=>m |None=>
match FLOOKUP guest_table f with Some(_, (p,_))=>
match named_quote f (normal_lookup m) p with Some n=>m |+ (f,n)|None=>m end
|None=>m end end.
Definition normal_pass m (ds:list(decl 64)) := List.fold_left (fun a d=>match d with
| Function f=>add_normal a (name f)|_=>a end) ds m.
Fixpoint normal_prices (n:nat) :=match n with O=>guest_prices 3|S d=>normal_pass (normal_prices d) guestAst end.
Lemma add_normal_sound {F} m f :
@normal_env F (normal_lookup m) -> @normal_env F (normal_lookup (add_normal m f)).
Proof.
intro S. unfold add_normal;destruct (normal_lookup m f);[exact S|].
destruct (FLOOKUP guest_table f) as [[args [p ret]]|] eqn:L;[|exact S].
destruct (named_quote f (normal_lookup m) p) as [n|] eqn:Q;[|exact S].
intros name params q sh price found P;unfold normal_lookup in P;rewrite FLOOKUP_UPDATE in P.
destruct (decide _) as [same|diff];[subst name;rewrite L in found;injection found as _ <- _;injection P as <-;exact (named_quote_sound _ _ _ _ _ _ S L Q)|exact (S _ _ _ _ _ found P)].
Qed.
Lemma normal_table_sound {F} d : @normal_env F (normal_lookup (normal_prices d)).
Proof.
induction d.
- intros name args p ret n L Q;unfold normal_lookup in Q;cbn [normal_prices] in Q.
destruct (FLOOKUP (guest_prices 3) name) as [price|] eqn:A in Q;[|exact (normal_seed_sound _ _ _ _ _ L Q)].
injection Q as <-. intros s r t k M _ _ W.
apply (guest_prices_sound 3 _ _ _ _ _ L) with (s:=s);[unfold cached_price;rewrite A;reflexivity|exact M|exact W].
-
assert (pass:forall ds m,@normal_env F (normal_lookup m)->@normal_env F (normal_lookup (normal_pass m ds))).
{ induction ds as [|decl ds IH];intros m S;[exact S|apply IH;destruct decl;try exact S;apply add_normal_sound,S]. }
apply pass,IHd.
Qed.

Definition normal_dispatch_price m op :=
match dispatch_route (n2w op) dispatcher with Some(j,Some p)=>prefix_grade j (normal_quote (normal_lookup m) p)|_=>None end.





Definition pending_normal_bytes : list nat :=
[49;59;60;63;71;84;85;240;241;242;244;245;250;255]%nat.
Definition normal_opcode_cap := 130668428897640370113433071407011505053101.
Definition normal_byte_cap (op:N) :=
if op=?74 then 803469022129495138740445509528334983873955396634265171994966 else normal_opcode_cap.
End Qzc7.

Module Qzc8.
Import Base.
Import words.
Import finite_map.
Import list.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzb6 Qzc Qzb7 Qzb8 Qzc7 Qz85 Qzb Qz5 Qz80 Qz7f Qz20 Qz27 Qz5f Qz8f Qz3d Qzb5 Qz45 Qz79 Qz36.
Import string.
Open Scope N_scope.

Fixpoint shape_argument (sh:shape) : panSem.v 64 :=
match sh with One=>ValWord(n2w 0) | Comb fields=>panSem.RStruct (List.map shape_argument fields)
| Named name=>panSem.NStruct name [] end.


Lemma shape_argument_ok sh : shape_of (shape_argument sh)=sh.
Proof.
revert sh;fix IH 1;intros [|fields|name];try reflexivity.
cbn [shape_of shape_argument];f_equal;induction fields as [|h tl tail];[reflexivity|].
cbn [List.map MAP];rewrite IH,tail;reflexivity.
Qed.
Definition source_tick_table : summary_map :=
FEMPTY |+ (strlit "key_to_nibbles",nibble_ticks) |+ (strlit "rlp_be_len",8)
|+ (strlit "rlp_put_be",dimword 64-1)
|+ (strlit "nibble_list_to_compact",compact_ticks).
Lemma certified_ticks_sound {F} : @term_sound F source_tick_table.
Proof.
unfold source_tick_table;repeat apply put_term.
- intros f n L;discriminate L.
- apply key_to_nibbles_budget.
- apply (@byte_seed_sound F (strlit "rlp_be_len") 8);reflexivity.
- apply (@byte_seed_sound F (strlit "rlp_put_be") (dimword 64-1));reflexivity.
- apply compact_price.
Qed.
Local Opaque affine_quote guest_table source_tick_table.
Definition quote_with_ticks f (args:list (mlstring*shape)) callee p :=
match FLOOKUP source_tick_table f with Some ticks=>
if ALL_DISTINCT (List.map fst args) then affine_quote callee p ticks else None |None=>None end.
Lemma quote_with_ticks_sound {F} f args p ret callee n :
@normal_env F callee -> FLOOKUP guest_table f=Some(args,(p,ret)) ->
quote_with_ticks f args callee p=Some n -> @fine_budget F statement_steps p n.
Proof.
intros env D;unfold quote_with_ticks.
destruct (FLOOKUP source_tick_table f) as [ticks|] eqn:T;[|discriminate].
destruct (ALL_DISTINCT _) eqn:distinct;[|discriminate].
set (vs:=List.map (fun arg:mlstring*shape=>shape_argument (snd arg)) args).
assert (L:lookup_code guest_table f vs=Some(p,(FEMPTY |++ ZIP (List.map fst args,vs),ret))).
{ unfold lookup_code;rewrite D,distinct.
match goal with |- context [bool_decide ?P]=> assert (ok:bool_decide P=true) by
(apply bool_decide_spec;unfold vs;clear;induction args;constructor;auto;symmetry;apply shape_argument_ok);rewrite ok end;reflexivity. }
intros Q;exact (affine_quote_sound callee p ticks n env (@certified_ticks_sound F f ticks T vs _ _ _ L) Q).
Qed.
Definition traversal_quote f args callee p :=
if bool_decide (f=strlit "trie_walk") then option_map lookup_work_cap (normal_quote callee walk_body) else
if bool_decide (f=strlit "_rlp_validate_items_body") then option_map parser_fine_cap (normal_quote callee (snd validator_loop)) else
if bool_decide (f=strlit "rlp_list_count") then normal_quote_using (count_extra callee) callee p else
match counted_quote callee 2 p with Some n=>Some n|None=>quote_with_ticks f args callee p end.
Lemma traversal_quote_sound {F} f args p ret callee n :
@normal_env F callee -> FLOOKUP guest_table f=Some(args,(p,ret)) ->
traversal_quote f args callee p=Some n -> @fine_budget F statement_steps p n.
Proof.
intros env D;unfold traversal_quote;destruct (bool_decide (f=strlit "trie_walk")) eqn:Tr.
{ apply bool_decide_spec in Tr;subst f.
assert (L:FLOOKUP guest_table (strlit "trie_walk")=Some ([(strlit "node",One);(strlit "nibs",One);(strlit "nlen",One)],(Qz3.function_body guestFn_trie_walk,Comb [One;One;One]))) by (vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _. destruct (normal_quote callee walk_body) as [b|] eqn:B;[|discriminate].
intros [= <-];apply trie_lookup_fine;exact (normal_quote_sound _ env _ _ B). }
destruct (bool_decide (f=strlit "_rlp_validate_items_body")) eqn:A.
- apply bool_decide_spec in A;subst f;rewrite validate_lookup in D;injection D as _ <- _.
destruct (normal_quote callee (snd validator_loop)) as [b|] eqn:B;[|discriminate].
intros [= <-];apply parser_entry_fine;exact (normal_quote_sound _ env _ _ B).
- destruct (bool_decide (f=strlit "rlp_list_count")) eqn:C.
2:{ destruct (counted_quote callee 2 p) as [price|] eqn:R;[intros [= <-];exact (counted_quote_sound _ _ env p price R)|apply (quote_with_ticks_sound _ _ _ _ _ _ env D)]. }
apply bool_decide_spec in C;subst f.
assert (L:FLOOKUP guest_table (strlit "rlp_list_count")=Some ([(strlit "p",One);(strlit "len",One)],(Qz3.function_body guestFn_rlp_list_count,One))) by (vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _. apply normal_quote_using_sound;[exact env|apply count_loop_checked,env].
Qed.
Local Opaque normal_lookup named_quote traversal_quote.
Definition add_with_ticks (m:summary_map) (f:mlstring) : summary_map :=
match normal_lookup m f return summary_map with Some _=>m|None=>
match FLOOKUP guest_table f return summary_map with Some(args,(p,_))=>
match named_quote f (normal_lookup m) p return summary_map with Some price=>m |+ (f,price)
|None=>match traversal_quote f args (normal_lookup m) p return summary_map with Some price=>m |+ (f,price)|None=>m end end
|None=>m end end.
Local Transparent normal_lookup.
Lemma add_with_ticks_sound {F} m f : @normal_env F (normal_lookup m) -> @normal_env F (normal_lookup (add_with_ticks m f)).
Proof.
intros S;unfold add_with_ticks;destruct (normal_lookup m f);[exact S|].
destruct (FLOOKUP guest_table f) as [[args [p ret]]|] eqn:D;[|exact S].
assert (put:forall n,@fine_budget F statement_steps p n -> @normal_env F (normal_lookup (m |+ (f,n)))).
{ intros n cost name params q sh price found P;unfold normal_lookup in P;rewrite FLOOKUP_UPDATE in P.
destruct (decide _) as [same|diff];[subst name;rewrite D in found;injection found as _ <- _;injection P as <-;exact cost|exact (S _ _ _ _ _ found P)]. }
destruct (named_quote f (normal_lookup m) p) as [n|] eqn:Q;[apply put;exact (named_quote_sound _ _ _ _ _ _ S D Q)|].
destruct (traversal_quote f args (normal_lookup m) p) as [n|] eqn:A;[apply put;exact (traversal_quote_sound _ _ _ _ _ _ S D A)|exact S].
Qed.

Definition affine_pass m (ds:list(decl 64)) := List.fold_left (fun a d=>match d with Function f=>add_with_ticks a (name f)|_=>a end) ds m.
Fixpoint affine_prices d := match d with O=>normal_prices 2|S k=>affine_pass (affine_prices k) guestAst end.
Lemma affine_prices_sound {F} d : @normal_env F (normal_lookup (affine_prices d)).
Proof.
induction d;[exact (@normal_table_sound F 2)|].
assert (pass:forall ds m,@normal_env F (normal_lookup m)->@normal_env F (normal_lookup (affine_pass m ds))).
{ induction ds as [|decl ds IH];intros m S;[exact S|apply IH;destruct decl;try exact S;apply add_with_ticks_sound,S]. }
apply pass,IHd.
Qed.


(** The account decoder uses these four routines. Price the parser and count
    loops by cursor progress before lifting their callers. *)
End Qzc8.

Module Qzc9.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qzb Qz1 Qz2 Qz26 Qz6 Qz29 Qz2a Qz7f Qz18 Qz80 Qz10 Qzc Qz12.
Open Scope N_scope.
Import mlstring.
Import finite_map.
Import string.
Import Qz13 Qzc8 Qzc7 Qz5 Qz3.
Import Ast.
Open Scope N_scope.
Import Qz42.
Definition positive_guard key := Cmp Lower (panLang.Const (n2w 0)) (Var Local key) : exp 64.
Lemma positive_guard_taken {F} key (s:state 64 F) v :
eval s (positive_guard key)=Some(ValWord v) -> v<>n2w 0 -> exists w,has_word s key w /\ 0<w2n w.
Proof.
unfold positive_guard;cbn [eval];destruct (FLOOKUP (locals s) key) as [[[w]| | ]|] eqn:W;try discriminate.
cbn [ValWord word_cmp];rewrite word_lo_w2n;change (w2n (n2w 0:word 64)) with 0.
destruct (N.ltb_spec 0 (w2n w));intros [= <-] NZ;[exists w;auto|contradiction].
Qed.
Lemma decrement_then_frame {F} key rest (s t:state 64 F) w r :
has_word s key w -> framed key rest=true ->
evaluate(Seq (subtract_one key) rest,s)=(r,t) -> resumes r -> has_word t key (w-n2w 1)%w.
Proof.
intros V keep E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (subtract_one key)) in E;cbn [subtract_one evaluate_body] in E.
assert (A:eval s (Op Sub [Var Local key;panLang.Const (n2w 1)])=Some(ValWord(w-n2w 1)%w)) by (cbn [eval extra.OPT_MMAP];rewrite V;reflexivity).
rewrite A in E;destruct (is_valid_value _ _ _ _);[|injection E as <- _;contradiction].
change (FLOOKUP (locals t) key=Some(ValWord(w-n2w 1)%w)).
rewrite (framed_sound _ _ keep _ _ _ E ok);cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
Qed.
Lemma countdown_fine {F} key rest b : framed key rest=true ->
let body:=Seq (subtract_one key) rest in @fine_budget F statement_steps body b ->
let p:=While (positive_guard key) body in forall (s:state 64 F) r t k,mapped s ->
evaluate(p,s)=(r,t) -> r<>Some TimeOut -> source_work statement_steps p s=Some k ->
k<=statement_steps p+(statement_steps p+b)*ordered_index w2n s key.
Proof.
intros keep body paid p s r t k M E good W.
eapply (ranked_fine_work statement_steps _ _ (fun st j=>mapped st /\ j=ordered_index w2n st key) b);
[|exact (conj M eq_refl)|exact E|exact good|exact W].
intros st j v res u [Map ->] G nz _ run ok;split.
- intros h H;exact (paid (dec_clock st) res u h Map run ok H).
- destruct (positive_guard_taken _ _ _ G nz) as (w & local & pos).
rewrite (ordered_index_word _ _ _ _ local).
assert (pred:w2n (w-n2w 1)%w=w2n w-1) by (rewrite word_sub_w2n;[reflexivity|rewrite word_ls_w2n;change ((1<=?w2n w)=true);apply N.leb_le;lia]).
destruct res as [exit|];[destruct exit|];try exact pos.
all:pose proof (decrement_then_frame key rest (dec_clock st) u w _ local keep run I) as step;
exists (w2n w-1);split;[lia|split;[exact (mapped_preserved _ _ _ _ run Map)|rewrite (ordered_index_word _ _ _ _ step);lia]].
Qed.

Definition guard_key (g:exp 64) :=
match g with Cmp Lower (panLang.Const w) (Var Local k)=>if decide (w=n2w 0) then Some k else None|_=>None end.
Definition down_head (key:mlstring) (p:prog 64) :=
match p with Assign Local dst (Op Sub [Var Local src;panLang.Const w])=>
bool_decide (dst=key /\ src=key /\ w=n2w 1) | _=>false end.
Lemma guard_key_sound g k : guard_key g=Some k -> g=positive_guard k.
Proof.
unfold guard_key;repeat match goal with |- context [match ?x with _=>_ end] => destruct x;try discriminate end;intros [= <-];subst;reflexivity.
Qed.
Lemma down_head_sound k p : down_head k p=true -> p=subtract_one k.
Proof.
unfold down_head;repeat match goal with |- context [match ?x with _=>_ end] => destruct x;try discriminate end.
intros H;apply bool_decide_spec in H as [-> [-> ->]];reflexivity.
Qed.
Definition down_extra callee (g:exp 64) (p:prog 64) : option N :=
match guard_key g,p with
| Some k,Seq head rest=>if down_head k head then
if framed k rest then option_map (fun b=>(statement_steps (While g p)+b)*(dimword 64-1)) (normal_quote callee p) else None else None
| _,_=>None end.
Local Opaque framed normal_quote guard_key down_head.
Lemma down_extra_sound {F} callee : @normal_env F callee -> forall g p n,
down_extra callee g p=Some n -> @fine_budget F statement_steps (While g p) (statement_steps (While g p)+n).
Proof.
intros env g p n;unfold down_extra;destruct (guard_key g) as [k|] eqn:G;[|discriminate].
destruct p;try discriminate;destruct (down_head k p1) eqn:D;[|discriminate].
destruct (framed k p2) eqn:C;[|discriminate].
apply guard_key_sound in G;apply down_head_sound in D;subst.
destruct (normal_quote _ _) as [b|] eqn:B;[|discriminate].
intros [= <-] s r t j M E good W.
pose proof (countdown_fine k p2 b C (normal_quote_sound _ env _ _ B) s r t j M E good W) as Pay.
apply (N.le_trans _ _ _ Pay);apply N.add_le_mono_l,N.mul_le_mono_l;unfold ordered_index.
destruct (FLOOKUP _ _) as [[[w]| | ]|];try apply N.le_0_l;pose proof (w2n_lt w) as LT;change (w2n w<18446744073709551616) in LT;lia.
Qed.
Definition down_quote callee := normal_quote_using (down_extra callee) callee.
Lemma down_quote_sound {F} callee : @normal_env F callee -> forall p n,down_quote callee p=Some n -> @fine_budget F statement_steps p n.
Proof.
intros env p n;apply normal_quote_using_sound;[exact env|].
revert p;fix IH 1;intros p;destruct p;cbn [loop_obligations];try exact I;try solve [split;apply IH|apply IH].
- apply down_extra_sound,env.
- destruct o as [[dst [[tag [key h]]|]]|];try exact I;apply IH.
Qed.

Definition crypto_down_names := List.map strlit ["fp_pow";"bls_fp_pow";"fp2_pow";"fp12_pow_absx";"g1_mul";"g2_mul";"pair_miller_loop";"fq_mul_small"].
Definition quote_down_name table name := match FLOOKUP guest_table name with Some(_,(p,_))=>down_quote (normal_lookup table) p | None=>None end.





Definition add_down table name := match quote_down_name table name return summary_map with
|Some n=>table |+ (name,n)|None=>table end.
Local Opaque guest_table down_quote.
Lemma add_down_sound {F} m name : @normal_env F (normal_lookup m) -> @normal_env F (normal_lookup (add_down m name)).
Proof.
intros env;unfold add_down,quote_down_name;destruct (FLOOKUP guest_table name) as [[args [p sh]]|] eqn:L;[|exact env].
destruct (down_quote (normal_lookup m) p) as [n|] eqn:Q;[|exact env].
intros f ps body ret price D C;unfold normal_lookup in C;rewrite FLOOKUP_UPDATE in C;destruct (decide _) as [->|diff].
- rewrite L in D;injection D as _ <- _;injection C as <-;exact (down_quote_sound _ env _ _ Q).
- exact (env _ _ _ _ _ D C).
Qed.
Import Qz76.
Local Opaque affine_prices add_down.
Definition crypto_prices := List.fold_left add_down crypto_down_names (affine_prices 2).
Lemma crypto_prices_sound {F} : @normal_env F (normal_lookup crypto_prices).
Proof.
exact (fold_property add_down (fun m=>@normal_env F (normal_lookup m)) (@add_down_sound F) crypto_down_names (affine_prices 2) (affine_prices_sound 2)).
Qed.
End Qzc9.

Module Qzca.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz5 Qz1 Qz18 Qz63 Qz4f Qz67 Qz95 Qz9a Qz8f Qz8e Qz90 Qza2 Qza3.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qz3 Qza4 Qz8c Qz4a Qz51 Qz50 Qz99 Qza5 Qz62.
Import Ast.
Import Parameters.
Import Qz4d Qzaa Qza9 Qz6c.
Import Qz98 Qz64 Qzac Qzb1 Qzad Qza7 Qz65 Qz66 Qz60 Qza8 Qz28 Qz61 Qz1c Qz73.
Import Qzb2 Qz7f Qzc Qz10 Qzc8 Qz80 Qzc7.
Definition witness_body_quote := normal_quote (normal_lookup (affine_prices 2)) (snd witness_loop).
Definition witness_body_cost := match witness_body_quote with Some n=>n|None=>0 end.
Example witness_body_priced : witness_body_quote=Some witness_body_cost.
Proof. vm_compute;reflexivity. Qed.
Local Opaque witness_body_cost affine_prices normal_quote.
Lemma witness_iteration_work {F} : @fine_budget F statement_steps (snd witness_loop) witness_body_cost.
Proof. exact (normal_quote_sound (normal_lookup (affine_prices 2)) (affine_prices_sound 2) (snd witness_loop) witness_body_cost witness_body_priced). Qed.
Local Opaque witness_body_cost.
Definition witness_scan_cost n := statement_steps witness_scan + (statement_steps witness_scan+witness_body_cost)*n.

Theorem witness_scan_rank_work {F} (s:state 64 F) rank :
witness_ranked s rank -> forall r t k,evaluate(witness_scan,s)=(r,t) -> r<>Some TimeOut ->
source_work statement_steps witness_scan s=Some k -> k<=witness_scan_cost rank.
Proof.
intros Start r t k E Nt W. refine (ranked_fine_work statement_steps _ _ witness_ranked witness_body_cost _ rank s r t Start E Nt k W).
intros z n v res u I Guard NZ Clock Body Good.
destruct I as [(-> & Stopped)|(hp & fp & sp & root & frames & mode & Config & ->)].
- change (eval z (Cmp NotEqual (Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v)) in Guard.
cbn [eval] in Guard;rewrite Stopped in Guard;injection Guard as <-;contradiction.
- split.
+ intros j J. exact (witness_iteration_work (dec_clock z) res u j (proj1 Config) Body Good J).
+ destruct res as [exit|].
* destruct exit;try (unfold decoder_rank;lia);exfalso;exact (witness_no_continue _ _ Body).
* exact (witness_body_progress (dec_clock z) u hp fp sp root frames mode Config Body).
Qed.
Theorem ordered_witness_source_work {F} (s:state 64 F) hp fp sp :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
after_declarations s (function_body guestFn__decode_witness_node_body) (fun u=>forall r t k,evaluate(witness_scan,u)=(r,t) -> r<>Some TimeOut -> source_work statement_steps witness_scan u=Some k -> k<=witness_scan_cost (scratchEnd-scratchStart+2)).
Proof.
intros M P O;cbn [function_body guestFn__decode_witness_node_body body after_declarations].
intros top [= <-] result [= <-] curp Pval curn Nval mode [= <-] slot [= <-] go [= <-].
match goal with |- forall _ _ _,evaluate(_,?st)=_ -> _ => set (entry:=st) end.
assert (Rank:witness_ranked entry (decoder_rank (w2n sp-w2n fp) [] 1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold witness_configuration;split;[exact M|split;[exact P|split;[exact O|]]].
assert (Keys:has_word entry top_key (n2w 0) /\ has_word entry empty_mode (n2w 1)).
{ unfold has_word,entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact (proj1 Keys)|split;[exact (proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros r t k E Nt W;pose proof (witness_scan_rank_work entry _ Rank r t k E Nt W) as Price.
assert (Bound:decoder_rank (w2n sp-w2n fp) [] 1 <= scratchEnd-scratchStart+2).
{ unfold decoder_rank;cbn [chain_work];destruct O as (_ & _ & Low & Ord & High & _);lia. }
eapply N.le_trans;[exact Price|];unfold witness_scan_cost;apply N.add_le_mono_l,N.mul_le_mono_l,Bound.
Qed.
End Qzca.

Module Qzcb.
Import Base.
Import string.
Import panLang.
Import panSem.
Import mlstring.
Import Ast.
Import Parameters.
Import Qz3 Qz18 Qz63 Qz61 Qzca Qzc Qz10 Qzb5 Qzb6.
Open Scope N_scope.

Definition work_at {F} (s:state 64 F) p n := forall r t k,
evaluate(p,s)=(r,t) -> r<>Some TimeOut -> source_work statement_steps p s=Some k -> k<=n.

Fixpoint declaration_work (p:prog 64) n :=
match p with Dec _ _ e q=>(1+operand_steps e)+declaration_work q n | _=>n end.

Lemma declaration_work_sound {F} p (s:state 64 F) n :
after_declarations s p (fun u=>work_at u (drop_declarations p) n) ->
work_at s p (declaration_work p n).
Proof.
revert p s;fix IH 1;intros p s;destruct p;try exact (fun H=>H).
cbn [after_declarations drop_declarations declaration_work];intros H r t k E ok W.
eapply fine_decl_at;[|exact E|exact ok|exact W].
intros v V u o h;exact (IH p _ (H v V) o u h).
Qed.

Definition decoder_work := declaration_work (function_body guestFn__decode_witness_node_body)
(1+witness_scan_cost (scratchEnd-scratchStart+2)+(1+operand_steps (Var Local (strlit "result")))).
Theorem ordered_decoder_work {F} (s:state 64 F) hp fp sp :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
work_at s (function_body guestFn__decode_witness_node_body) decoder_work.
Proof.
intros M P O. apply declaration_work_sound.
eapply after_declarations_mono;[|exact (ordered_witness_source_work s hp fp sp M P O)].
intros u bound r t k;exact (fine_then_return witness_scan (Var Local (strlit "result")) u t r k _ bound).
Qed.
End Qzcb.

Module Qzcc.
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

Import Qz63 Qzcb Qz80.
Lemma handled_call_work {F} dst tag key h f args price handler (s:state 64 F) :
mapped s ->
(forall params p ret ls, FLOOKUP guest_table f=Some(params,(p,ret)) ->
work_at (set_locals ls (dec_clock s)) p price) ->
@fine_budget F statement_steps h handler ->
work_at s (panLang.Call (Some(dst,Some(tag,(key,h)))) f args)
(statement_steps (panLang.Call (Some(dst,Some(tag,(key,h)))) f args)+(price+handler)).
Proof.
intros M paid catch r t k E good W;rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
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
pose proof (paid ps body ret _ eq_refl res u j R ok J) as body_bound;
pose proof (mapped_preserved _ _ _ _ R (M:mapped entry)) as mid end.
destruct res as [res|];[destruct res|];cbn beta iota in W;try solve [injection W as <-;lia].
destruct (bool_decide (m=tag));[destruct (FLOOKUP (eshapes s) m) as [sh|];[destruct (bool_decide (shape_of v=sh) && is_valid_value s Local key v)|]|];try solve [injection W as <-;lia].
match type of W with context [source_work _ h ?entry] =>
destruct (source_work_total statement_steps h entry) as [z H];rewrite H in W;
pose proof (catch entry _ _ _ mid E good H) end. injection W as <-;lia.
Qed.

Import Ast.
Import Qzb6 Qzb5 Qzc7.
Definition release_handler (err:mlstring) : prog 64 :=
Seq (panLang.Call (Some(None,None)) (strlit "scratch_release") [Var Local (strlit "mark")])
(Raise err (Var Local (strlit "e"))).
Definition release_table := add_normal FEMPTY (strlit "scratch_release").
Lemma release_table_sound {F} : @normal_env F (normal_lookup release_table).
Proof. apply add_normal_sound;exact normal_seed_sound. Qed.
Definition mpt_handler_work := 10.
Lemma handler_quote : normal_quote (normal_lookup release_table) (release_handler (strlit "MptErr"))=Some mpt_handler_work.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote mpt_handler_work decoder_work.
Definition mpt_work := 2+(2+(1+(4+(decoder_work+mpt_handler_work))+2)).
Lemma ordered_mpt_work {F} (s:state 64 F) hp fp sp :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
work_at s (function_body guestFn__decode_witness_node_mpt) mpt_work.
Proof.
intros M P O r t k E ok W;unfold mpt_work.
refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ E ok W);intros e V u o h U G H.
refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ U G H);intros nd V' z res j Z G' J.
refine (fine_then_return _ _ _ _ _ _ _ _ Z G' J).
intros res' z' j';apply handled_call_work.
- exact M.
- intros ps p sh ls L.
assert (D:FLOOKUP guest_table (strlit "_decode_witness_node_body")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_witness_node_body,One))) by (vm_compute;reflexivity).
rewrite D in L;injection L as _ <- _. match goal with |- work_at ?entry _ _ => exact (ordered_decoder_work entry hp fp sp M P O) end.
- exact (normal_quote_sound (normal_lookup release_table) release_table_sound (release_handler (strlit "MptErr")) mpt_handler_work handler_quote).
Qed.
End Qzcc.

Module Qzcd.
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

Import Qz63 Qzcb Qz80.
Import Qzcc.
Lemma sequence_work_at {F} p q a b (s:state 64 F) :
mapped s -> work_at s p a -> @fine_budget F statement_steps q b ->
work_at s (Seq p q) (1+(a+b)).
Proof.
intros M left right r t k E good W.
rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p,s)) as [[z|] u] eqn:L;rewrite <-?source_work_unfold in W;
destruct (source_work_total statement_steps p s) as [j J];rewrite J in W.
- injection E as <- <-;pose proof (left _ _ _ L good J);injection W as <-;change (1+j<=1+(a+b));lia.
- destruct (source_work_total statement_steps q u) as [h H];rewrite H in W.
pose proof (left _ _ _ L ltac:(discriminate) J).
pose proof (right u _ _ _ (mapped_preserved _ _ _ _ L M) E good H).
injection W as <-;change (1+(j+h)<=1+(a+b));lia.
Qed.

Lemma declaration_call_work_at {F} key sh f args tail a b (s:state 64 F) (post:state 64 F -> Prop) :
mapped s ->
(forall params body ret ls, FLOOKUP guest_table f=Some(params,(body,ret)) ->
let entry:=set_locals ls (dec_clock s) in work_at entry body a /\
forall v u,evaluate(body,entry)=(Some(panSem.Return v),u) -> post u) ->
(forall (u:state 64 F) ls, mapped u -> post u -> work_at (set_locals ls u) tail b) ->
work_at s (DecCall key sh f args tail) (statement_steps (DecCall key sh f args tail)+(a+b)).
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

Import Ast.
Import Qzc7 Qzb5.
Definition release_return : prog 64 :=
Seq (panLang.Call (Some(None,None)) (strlit "scratch_release") [Var Local (strlit "mark")])
(panLang.Return (Var Local (strlit "nd"))).
Definition node_work := 1+(2+(2+(2+(1+((5+(mpt_work+10))+10))))).
Local Opaque decoder_work mpt_work.
Lemma ordered_node_work {F} (s:state 64 F) : mapped s -> guest_arenas s ->
work_at s (function_body guestFn__decode_witness_node) node_work.
Proof.
intros M A. unfold node_work.
cbn [function_body guestFn__decode_witness_node body].
match goal with |- work_at _ (DecCall ?key ?sh ?f ?args ?q) _ => refine (declaration_call_work_at key sh f args q 2 (2+(2+(1+((5+(mpt_work+10))+10)))) s (@guest_arenas F) _ _ _) end;[exact M| |].
- intros ps p ret ls L.
assert (D:FLOOKUP guest_table (strlit "scratch_mark")=Some([], (function_body guestFn_scratch_mark,One))) by (vm_compute;reflexivity).
rewrite D in L;injection L as _ <- _;cbn zeta;split.
+ intros r t k;exact (normal_quote_sound (normal_lookup release_table) release_table_sound (function_body guestFn_scratch_mark) 2 eq_refl (set_locals ls (dec_clock s)) r t k M).
+ intros v u E;rewrite evaluate_eqn in E;cbn [function_body guestFn_scratch_mark body evaluate_body] in E.
destruct (eval _ _);[destruct (_<=?_)|];injection E as _ <-;exact A.
- intros u ls Mu (hp & fp & sp & P & O) r t k E ok W.
refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ E ok W);intros e V z o h U G H.
refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ U G H);intros nd V' z' o' j Z G' J.
lazymatch type of Z with evaluate (Seq ?p ?q,?entry)=_ => eapply (sequence_work_at p q (5+(mpt_work+10)) 10 entry) end;[exact Mu| | |exact Z|exact G'|exact J].
+ apply handled_call_work;[exact Mu| |].
* intros ps p sh ls' L.
assert (D:FLOOKUP guest_table (strlit "_decode_witness_node_mpt")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(function_body guestFn__decode_witness_node_mpt,One))) by (vm_compute;reflexivity).
rewrite D in L;injection L as _ <- _. match goal with |- work_at ?entry _ _ => exact (ordered_mpt_work entry hp fp sp Mu P O) end.
* apply (normal_quote_sound (normal_lookup release_table) release_table_sound (release_handler (strlit "RlpErr")) 10);vm_compute;reflexivity.
+ apply (normal_quote_sound (normal_lookup release_table) release_table_sound release_return 10);vm_compute;reflexivity.
Qed.
End Qzcd.

Module Qzce.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qzb Qz1 Qz2 Qz26 Qz6 Qz29 Qz2a Qz7f Qz18 Qz80 Qz10 Qzc Qz12.
Open Scope N_scope.
Import mlstring.
Import finite_map.
Import string.
Import Qz13 Qzc8 Qzc7 Qz5 Qz3.
Import Ast.
Open Scope N_scope.
Import Qzc9 Qzb5 Qzcd Qz42.
Lemma literal_down_work {F} key sh w rest tail b c :
framed key rest=true ->
let body:=Seq (subtract_one key) rest in let loop:=While (positive_guard key) body in
@fine_budget F statement_steps body b -> @fine_budget F statement_steps tail c ->
@fine_budget F statement_steps (Dec key sh (panLang.Const w) (Seq loop tail)) (2+(1+((4+(4+b)*w2n w)+c))).
Proof.
intros frame body loop paid after s r t k M E good W.
refine (fine_decl_at key sh (panLang.Const w) (Seq loop tail) s t r k (1+((4+(4+b)*w2n w)+c)) _ E good W);intros v [= <-] u o h.
set (entry:=set_var key (ValWord w) s).
apply (sequence_work_at loop tail (4+(4+b)*w2n w) c entry M);[|exact after].
intros result final j R nt J.
pose proof (countdown_fine key rest b frame paid entry result final j M R nt J) as Cost.
assert (local:has_word entry key w) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence).
rewrite (ordered_index_word _ _ _ _ local) in Cost;exact Cost.
Qed.
Definition fp_power_body := match function_body guestFn_fp_pow with
| Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (While _ b) _)))=>b|_=>panLang.Skip end.
Lemma fp_iteration_cost : normal_quote (normal_lookup (affine_prices 2)) fp_power_body=Some 4189.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote affine_prices.
Theorem fp_power_256 {F} : @fine_budget F statement_steps (function_body guestFn_fp_pow) 1073425.
Proof.
intros s r t k M E good W.
change 1073425 with (6+(2+(2+(1+((4+(4+4189)*256)+2))))).
refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ E good W);intros acc Init u o h U ok H.
refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ U ok H);intros start Start z res j Run good' J.
match type of Run with evaluate(Dec ?key ?sh (panLang.Const ?w) (Seq (While _ (Seq _ ?rest)) ?tail),?entry)=_ =>
refine (literal_down_work key sh w rest tail 4189 2 _ _ _ entry res z j M Run good' J) end.
- vm_compute;reflexivity.
- exact (normal_quote_sound (normal_lookup (affine_prices 2)) (affine_prices_sound 2) fp_power_body 4189 fp_iteration_cost).
- apply (normal_quote_sound (normal_lookup (affine_prices 2)) (affine_prices_sound 2));vm_compute;reflexivity.
Qed.
End Qzce.

Module Qzcf.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qzb Qz1 Qz2 Qz26 Qz6 Qz29 Qz2a Qz7f Qz18 Qz80 Qz10 Qzc Qz12.
Open Scope N_scope.
Import mlstring.
Import finite_map.
Import string.
Import Qz13 Qzc8 Qzc7 Qz5 Qz3.
Import Ast.
Open Scope N_scope.
Import Qzc9 Qzb5 Qzcd Qz42.
Import Qzce Qzbb Qz76.
Local Opaque guest_table.
Lemma put_body_bound {F} table f args p sh n :
@normal_env F (normal_lookup table) -> FLOOKUP guest_table f=Some(args,(p,sh)) -> @fine_budget F statement_steps p n ->
@normal_env F (normal_lookup (table |+ (f,n))).
Proof.
intros env found paid g params body ret k D C;unfold normal_lookup in C;rewrite FLOOKUP_UPDATE in C.
destruct (decide _) as [->|diff];[rewrite found in D;injection D as _ <- _;injection C as <-;exact paid|exact (env _ _ _ _ _ D C)].
Qed.
Definition crypto_seed := crypto_prices |+ (strlit "div64by32",1135) |+ (strlit "fp_pow",1073425).
Lemma crypto_seed_sound {F} : @normal_env F (normal_lookup crypto_seed).
Proof.
unfold crypto_seed;apply (put_body_bound _ _ [(strlit "a",Comb [One;One;One;One]);(strlit "e",Comb [One;One;One;One])] (function_body guestFn_fp_pow) (Comb [One;One;One;One]) _).
- apply (put_body_bound _ _ [(strlit "hi",One);(strlit "lo",One);(strlit "d",One)] (function_body guestFn_div64by32) (Comb [One;One]) _);[exact crypto_prices_sound|vm_compute;reflexivity|].
apply (div_digit_seed_sound (strlit "div64by32") [(strlit "hi",One);(strlit "lo",One);(strlit "d",One)] _ (Comb [One;One]) 1135);vm_compute;reflexivity.
- vm_compute;reflexivity.
- exact fp_power_256.
Qed.
Definition crypto_callers := List.map strlit ["fp_sqrt";"secp256k1_decompress_r";"fp12_exp_x";"g1_subgroup_check";"g2_subgroup_check"].
Definition crypto_caller_prices := List.fold_left add_with_ticks crypto_callers crypto_seed.
Lemma crypto_callers_sound {F} : @normal_env F (normal_lookup crypto_caller_prices).
Proof.
exact (fold_property add_with_ticks (fun t=>@normal_env F (normal_lookup t)) (@add_with_ticks_sound F) crypto_callers crypto_seed crypto_seed_sound).
Qed.
End Qzcf.

Module Qzd0.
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
Local Opaque evaluate guest_table.
Lemma returned_expression {F} (s t:state 64 F) e v :
evaluate(panLang.Return e,s)=(Some(panSem.Return v),t) -> eval s e=Some v.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct (eval s e);[destruct (_<=?_)|];intro E;try discriminate E;injection E as -> _;reflexivity.
Qed.
Lemma guard_return {F} (s t:state 64 F) g e p w v :
eval s g=Some(ValWord w) -> evaluate(Seq (If g (panLang.Return e) panLang.Skip) p,s)=(Some(panSem.Return v),t) ->
if bool_decide (w=n2w 0) then evaluate(p,s)=(Some(panSem.Return v),t) else eval s e=Some v.
Proof.
intros G E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E;rewrite G in E;cbn [ValWord] in E.
destruct (bool_decide _);[rewrite (evaluate_eqn panLang.Skip) in E;exact E|].
rewrite (evaluate_eqn (panLang.Return _)) in E;cbn [evaluate_body] in E;destruct (eval s e);[destruct (_<=?_)|];try discriminate E;injection E as -> _;reflexivity.
Qed.
Lemma sat_lower {F} (s t:state 64 F) x out : has_word s (strlit "a") x ->
evaluate(function_body guestFn_add_sat,s)=(Some(panSem.Return out),t) ->
exists z,out=ValWord z /\ w2n x<=w2n z.
Proof.
intros X E;destruct (returned_decl _ _ _ _ _ _ _ E) as (sum & u & Val & Run & _).
destruct (addition_inputs _ _ _ _ Val) as (a & b & V & _ & ->).
change (FLOOKUP (locals s) (strlit "a")=Some(ValWord a)) in V;rewrite X in V;injection V as <-.
set (st:=set_var (strlit "s") (ValWord(x+b)%w) s) in *.
assert (A:has_word st (strlit "a") x) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert (S:has_word st (strlit "s") (x+b)%w) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert (G:eval st (Cmp Lower (Var Local (strlit "s")) (Var Local (strlit "a")))=
Some(ValWord(if w2n (x+b)%w <? w2n x then n2w 1 else n2w 0))) by
(cbn [eval];rewrite S,A;cbn [ValWord word_cmp];rewrite word_lo_w2n;reflexivity).
pose proof (guard_return _ _ _ _ _ _ _ G Run) as branch;destruct (N.ltb_spec (w2n(x+b)%w) (w2n x)).
- change (Some(ValWord(n2w 18446744073709551615))=Some out) in branch;injection branch as <-.
eexists;split;[reflexivity|pose proof (w2n_lt x) as Bound;change (w2n x<18446744073709551616) in Bound;change (w2n x<=18446744073709551615);lia].
- change (evaluate(panLang.Return (Var Local (strlit "s")),st)=(Some(panSem.Return out),u)) in branch.
apply returned_expression in branch;change (FLOOKUP (locals st) (strlit "s")=Some out) in branch;rewrite S in branch;injection branch as <-;eauto.
Qed.

Lemma ceil32_lower {F} (s t:state 64 F) x out : code s=guest_table -> has_word s (strlit "v") x ->
evaluate(function_body guestFn_ceil32,s)=(Some(panSem.Return out),t) ->
exists z,out=ValWord z /\ w2n x<=w2n z.
Proof.
intros C X E;destruct (returned_decl _ _ _ _ _ _ _ E) as (rem & u & Val & Run & _).
cbn [eval extra.OPT_MMAP] in Val;rewrite X in Val;injection Val as <-.
match type of Run with evaluate(_,?entry)=_=>set (st:=entry) in * end.
assert (A:has_word st (strlit "v") x) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert (R:exists w,has_word st (strlit "r") w) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;eexists;reflexivity).
destruct R as [w R]. assert (G:eval st (Cmp Equal (Var Local (strlit "r")) (panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(w=n2w 0) then n2w 1 else n2w 0)))
by (cbn [eval];rewrite R;reflexivity).
pose proof (guard_return _ _ _ _ _ _ _ G Run) as tail;destruct (bool_decide (w=n2w 0)).
- change (FLOOKUP (locals st) (strlit "v")=Some out) in tail;rewrite A in tail;injection tail as <-;exists x;split;reflexivity.
- cbn [bool_decide] in tail.
destruct (returned_bind_state _ _ _ _ _ _ _ _ tail) as (args & pc & ls & rt & val & mid & z & Args & L & Call & Return & _).
cbn [extra.OPT_MMAP eval] in Args;rewrite A,R in Args;injection Args as <-.
assert (D:FLOOKUP guest_table (strlit "add_sat")=Some ([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change (code st) with (code s) in L;rewrite C,D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Call with evaluate(_,?entry)=_=>destruct (sat_lower entry mid x val ltac:(unfold has_word;vm_compute;reflexivity) Call) as (next & -> & bound) end.
apply returned_expression in Return;cbn [eval set_var set_locals locals] in Return;rewrite FLOOKUP_UPDATE in Return;injection Return as <-;eauto.
Qed.
Lemma words_length {F} (s t:state 64 F) x out : code s=guest_table -> has_word s (strlit "n") x ->
evaluate(function_body guestFn_words_of,s)=(Some(panSem.Return out),t) ->
exists w,out=ValWord w /\ w2n x<=32*w2n w+31 /\ w2n w<=576460752303423487.
Proof.
intros C X E;destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & val & mid & z & Args & L & Call & Return & _).
cbn [extra.OPT_MMAP eval] in Args;rewrite X in Args;injection Args as <-.
assert (D:FLOOKUP guest_table (strlit "ceil32")=Some ([(strlit "v",One)],(function_body guestFn_ceil32,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Call with evaluate(_,?entry)=_=>destruct (ceil32_lower entry mid x val C ltac:(unfold has_word;vm_compute;reflexivity) Call) as (ceil & -> & bound) end.
apply returned_expression in Return;cbn [eval set_var set_locals locals] in Return;rewrite FLOOKUP_UPDATE in Return.
change (Some(ValWord(word_lsr ceil 5))=Some out) in Return;injection Return as <-.
exists (word_lsr ceil 5);split;[reflexivity|];rewrite w2n_lsr;change (2^5) with 32.
pose proof (N.div_mod (w2n ceil) 32 ltac:(discriminate));pose proof (N.mod_lt (w2n ceil) 32 ltac:(discriminate)).
pose proof (w2n_lt ceil) as top;change (w2n ceil<18446744073709551616) in top;lia.
Qed.
End Qzd0.

Module Qzd1.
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
Local Opaque evaluate.
Lemma sum_of_loads {F} (s:state 64 F) x y a b :
eval s x=Some(ValWord a) -> eval s y=Some(ValWord b) ->
eval s (Op Add [x;y])=Some(ValWord(a+b)%w).
Proof.
intros X Y;cbn [eval extra.OPT_MMAP];rewrite X,Y.
change (Some(ValWord(a+(b+n2w 0))%w)=Some(ValWord(a+b)%w));rewrite (proj1 WORD_ADD_0);reflexivity.
Qed.
Ltac frame_offsets := let H:=fresh "same_offset" in intro H;lazymatch type of H with (?p+n2w ?x)%w=(?p+n2w ?y)%w=>let B:=fresh "bad" in pose proof (proj1 (offset_equal p x y ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) H) as B;discriminate B end.
Theorem frame_halt_balance {F} (s t:state 64 F) ev spent left err ret :
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) -> has_word s (strlit "err") err ->
eval s (gas_load (strlit "ev") 184)=Some(ValWord spent) ->
eval s (gas_load (strlit "ev") 64)=Some(ValWord left) ->
evaluate(function_body guestFn_frame_halt,s)=(Some(panSem.Return ret),t) ->
memory t (ev+n2w 64)%w=panSem.Word(n2w 0) /\
memory t (ev+n2w 184)%w=panSem.Word(spent+left)%w /\
memory t (ev+n2w 160)%w=panSem.Word err.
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
change (memory z (ev+n2w 64)%w=panSem.Word(n2w 0) /\ memory z (ev+n2w 184)%w=panSem.Word(spent+left)%w /\ memory z (ev+n2w 160)%w=panSem.Word err).
split;[rewrite Rest;[exact Zero|frame_offsets]|split;[rewrite Rest,Other;[exact Charged|frame_offsets|frame_offsets]|exact Error]].
Qed.
End Qzd1.

Module Qzd2.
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
Definition child_gas_load offset : exp 64 := panLang.Load One (Op Add [Var Local (strlit "child");panLang.Const(n2w offset)]).
Lemma sum_store_frame {F} (s t:state 64 F) e a b addr :
eval s e=Some(ValWord addr) -> evaluate(Store e (Op Add [a;b]),s)=(None,t) ->
forall x,x<>addr -> memory t x=memory s x.
Proof.
intros A E;destruct (stored_value _ _ _ _ E) as (v & V).
destruct (addition_inputs _ _ _ _ V) as (l & r & _ & _ & ->).
exact (proj2 (proj2 (stored_word _ _ _ _ _ _ A V E))).
Qed.
End Qzd2.

Module Qzd3.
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


Definition repay_key := strlit "rep".
Definition frame_slot := gas_load (strlit "ev").
Definition repay_value : exp 64 := Var Local repay_key.
Definition adjust_slot offset op : prog 64 :=
Store (gas_addr (strlit "ev") offset) (Op op [frame_slot offset;repay_value]).
Definition repay_stores (tail:prog 64) :=
Seq (adjust_slot 64 Add) (Seq (adjust_slot 72 Sub) (Seq (adjust_slot 192 Sub) tail)).
Definition repay_region tail : prog 64 :=
Dec repay_key One (frame_slot 72)
(Seq (If (Cmp Lower (frame_slot 192) repay_value)
(Assign Local repay_key (frame_slot 192)) panLang.Skip) (repay_stores tail)).
Definition after_repayment :=
match function_body guestFn_incorporate_child_on_success with
| Seq _ (Seq _ (Dec _ _ _ (Seq _ (Seq _ (Seq _ (Seq _ tail))))))=>tail
| _=>panLang.Skip end.



Lemma other_slot_load {F} (s t:state 64 F) ev a e target offset w :
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) ->
eval s a=Some(ValWord target) -> eval s (frame_slot offset)=Some(ValWord w) ->
evaluate(Store a e,s)=(None,t) -> (ev+n2w offset)%w<>target ->
(exists v,eval s e=Some(ValWord v)) ->
eval t (frame_slot offset)=Some(ValWord w).
Proof.
intros Ev A ReadSlot Store Dist (v & V).
pose proof (proj2 (proj2 (stored_word _ _ _ _ _ _ A V Store)) _ Dist) as Same.
destruct (store_keeps_bindings _ _ _ _ Store) as (_ & Gl).
assert (Et:FLOOKUP (globals t) (strlit "ev")=Some(ValWord ev)) by (rewrite Gl;exact Ev).
unfold frame_slot,gas_load in *;cbn [eval] in ReadSlot |- *.
rewrite (gas_address_eval s _ _ _ Ev) in ReadSlot;rewrite (gas_address_eval t _ _ _ Et).
rewrite evaluate_eqn in Store;cbn [evaluate_body] in Store;rewrite A,V in Store.
cbn [ValWord] in Store;lazymatch type of Store with context [mem_stores ?a ?b ?c ?d]=>destruct (mem_stores a b c d) as [m|] end;try discriminate Store;cbn [ValWord] in Store;injection Store as <-.
cbn [set_memory structs memaddrs memory] in Same |- *.
unfold mem_load in ReadSlot |- *;cbn [ValWord mem_load_f set_memory structs memaddrs memory] in ReadSlot |- *;rewrite Same;exact ReadSlot.
Qed.
End Qzd3.

Module Qzd4.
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

Definition gas_cell {F} (s:state 64 F) base offset := memory s (base+n2w offset)%w.
Definition merge_slot offset :=
Store (gas_addr (strlit "ev") offset) (Op Add [frame_slot offset;child_gas_load offset]).
Lemma read_cell_word {F} (s:state 64 F) addr p w :
eval s addr=Some(ValWord p) -> eval s (panLang.Load One addr)=Some(ValWord w) ->
memory s p=panSem.Word w.
Proof.
intros A E;cbn [eval] in E;rewrite A in E;cbn [ValWord mem_load mem_load_f] in E.
destruct (is_wf_shape _ _) in E;try discriminate E;destruct (classical_dec _) in E;try discriminate E.
injection E;auto.
Qed.
Lemma merge_slot_effect {F} (s t:state 64 F) ev child offset :
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) -> has_word s (strlit "child") child ->
evaluate(merge_slot offset,s)=(None,t) ->
exists a b,gas_cell s ev offset=panSem.Word a /\ gas_cell s child offset=panSem.Word b /\
gas_cell t ev offset=panSem.Word(a+b)%w /\
(forall x,x<>(ev+n2w offset)%w -> memory t x=memory s x).
Proof.
intros Ev Child Run.
pose proof (gas_address_eval s _ ev offset Ev) as P.
pose proof (Qz1.increment_eval s _ _ (n2w offset) Child) as Q.
destruct (stored_value _ _ _ _ Run) as (v & V).
destruct (addition_inputs _ _ _ _ V) as (a & b & A & B & ->).
exists a,b;split;[exact (read_cell_word _ _ _ _ P A)|].
split;[exact (read_cell_word _ _ _ _ Q B)|].
exact (proj2 (stored_word _ _ _ _ _ _ P V Run)).
Qed.

Definition merge_offsets : list N := [64;72;184].
Definition separate_child (ev child:word 64) :=
forall i j,List.In i merge_offsets -> List.In j merge_offsets ->
(child+n2w i)%w<>(ev+n2w j)%w.

Theorem child_return_cells {F} (s t:state 64 F) ev child ret :
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) -> has_word s (strlit "child") child ->
separate_child ev child ->
evaluate(function_body guestFn_incorporate_child_on_error,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\
(forall i,List.In i merge_offsets -> exists a b,
gas_cell s ev i=panSem.Word a /\ gas_cell s child i=panSem.Word b /\
gas_cell t ev i=panSem.Word(a+b)%w) /\
(forall x,(forall i,List.In i merge_offsets -> x<>(ev+n2w i)%w) -> memory t x=memory s x).
Proof.
intros Ev Child Sep Run.
destruct (return_after_store _ _ _ _ _ _ Run) as (u & R & Tail).
destruct (return_after_store _ _ _ _ _ _ Tail) as (v & B & Tail').
destruct (return_after_store _ _ _ _ _ _ Tail') as (z & A & End).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_);[injection End as <- <-|discriminate End].
destruct (store_keeps_bindings _ _ _ _ R) as (Lu & Gu).
destruct (store_keeps_bindings _ _ _ _ B) as (Lv & Gv).
assert (Eu:FLOOKUP (globals u) (strlit "ev")=Some(ValWord ev)) by (rewrite Gu;exact Ev).
assert (Cu:has_word u (strlit "child") child) by (unfold has_word;rewrite Lu;exact Child).
assert (Ev':FLOOKUP (globals v) (strlit "ev")=Some(ValWord ev)) by (rewrite Gv;exact Eu).
assert (Cv:has_word v (strlit "child") child) by (unfold has_word;rewrite Lv;exact Cu).
destruct (merge_slot_effect _ _ _ _ 64 Ev Child R) as (r & r' & R0 & R1 & R2 & O0).
destruct (merge_slot_effect _ _ _ _ 72 Eu Cu B) as (b & b' & B0 & B1 & B2 & O1).
destruct (merge_slot_effect _ _ _ _ 184 Ev' Cv A) as (a & a' & A0 & A1 & A2 & O2).
change (memory (empty_locals z)) with (memory z).
destruct (store_keeps_bindings _ _ _ _ A) as (_ & Gz).
split;[change (globals z=globals s);congruence|].
unfold gas_cell in *;cbn [empty_locals memory set_locals].
split.
- intros i [<-|[<-|[<-|[]]]].
+ exists r,r';rewrite O2,O1 by frame_offsets;auto.
+ exists b,b';rewrite O0 in B0 by frame_offsets;rewrite O0 in B1 by (apply Sep;cbn;auto).
rewrite O2 by frame_offsets;auto.
+ exists a,a';rewrite O1,O0 in A0 by frame_offsets;rewrite O1,O0 in A1 by (apply Sep;cbn;auto);auto.
- intros x Outside;rewrite O2,O1,O0 by (apply Outside;cbn;auto);reflexivity.
Qed.

Definition child_merge_call : prog 64 :=
Call (Some(None,None)) (strlit "incorporate_child_on_error") [Var Local (strlit "child")].
Example success_merge_site : function_body guestFn_incorporate_child_on_success=
Seq child_merge_call (Seq (merge_slot 192) (repay_region after_repayment)).
Proof. reflexivity. Qed.
End Qzd4.

Module Qzd5.
Import Base.
Open Scope N_scope.

(** Both binary inverse routines halve even operands until both are odd,
    then subtract the smaller from the larger. The low bit pays for an
    odd subtraction even if the difference has the same bit length. *)
Definition inverse_operand_rank (x:N) := 2*N.log2 x + (if N.odd x then 1 else 0).
Definition inverse_rank u v := inverse_operand_rank u + inverse_operand_rank v.

Lemma positive_even_half x : 0<x -> N.even x=true ->
inverse_operand_rank (N.div2 x)<inverse_operand_rank x.
Proof.
intros P E;destruct x as [|[p|p|]];try discriminate;try lia.
change (inverse_operand_rank (N.pos p)<inverse_operand_rank (2*N.pos p)).
unfold inverse_operand_rank;rewrite N.log2_double by lia.
destruct (N.odd (N.pos p)),(N.odd (2*N.pos p));lia.
Qed.

Lemma odd_difference_rank x y : y<=x -> N.odd x=true -> N.odd y=true ->
inverse_operand_rank (x-y)<inverse_operand_rank x.
Proof.
intros Le X Y. unfold inverse_operand_rank.
rewrite N.odd_sub by exact Le. rewrite X,Y;cbn [xorb].
pose proof (N.log2_le_mono (x-y) x ltac:(lia));lia.
Qed.

Inductive inverse_step : (N*N)%type -> (N*N)%type -> Prop :=
| half_left u v : 0<u -> N.even u=true -> inverse_step (u,v) (N.div2 u,v)
| half_right u v : 0<v -> N.even v=true -> inverse_step (u,v) (u,N.div2 v)
| subtract_left u v : v<=u -> N.odd u=true -> N.odd v=true -> inverse_step (u,v) (u-v,v)
| subtract_right u v : u<v -> N.odd u=true -> N.odd v=true -> inverse_step (u,v) (u,v-u).




Lemma inverse_width_rank bits u v : 0<bits -> u<2^bits -> v<2^bits ->
inverse_rank u v <= 4*bits-2.
Proof.
intros P U V.
assert (B:forall x,x<2^bits -> N.log2 x<bits).
{ intros [|p] H;[exact P|apply N.log2_lt_pow2;lia]. }
pose proof (B u U) as A. assert (C:N.log2 v<bits) by (apply B;exact V).
unfold inverse_rank,inverse_operand_rank;destruct (N.odd u),(N.odd v);lia.
Qed.

Inductive inverse_trace : (N*N)%type -> N -> (N*N)%type -> Prop :=
| inverse_stop a : inverse_trace a 0 a
| inverse_more a b c n : inverse_step a b -> inverse_trace b n c -> inverse_trace a (N.succ n) c.
End Qzd5.

Module Qzd6.
Import Base.
Import words.
Import lemmas.
Open Scope N_scope.

Lemma join_shifted_bits low high bits : low<2^bits ->
N.lor low (high*2^bits)=low+high*2^bits.
Proof.
intro L;assert (D:N.land low (high*2^bits)=0).
{ apply N.bits_inj;intro i;rewrite N.land_spec,N.bits_0.
destruct (N.lt_ge_cases i bits) as [I|I].
- rewrite N.mul_pow2_bits_low by exact I;apply Bool.andb_false_r.
- rewrite <-(N.mod_small low (2^bits) L) at 1.
rewrite N.mod_pow2_bits_high by exact I;reflexivity. }
rewrite <-N.lxor_lor by exact D;symmetry;apply N.add_nocarry_lxor,D.
Qed.
Definition half_word (lo hi:word 64) := word_or (word_lsr lo 1) (word_lsl hi 63).
Lemma half_word_value lo hi : w2n (half_word lo hi)=w2n lo/2 + (w2n hi mod 2)*2^63.
Proof.
unfold half_word,word_or;rewrite w2n_n2w,w2n_lsr.
assert (H:w2n (word_lsl hi 63)=(w2n hi mod 2)*2^63).
{ change (w2n (n2w (w2n hi * 2^63):word 64)=(w2n hi mod 2)*2^63);rewrite w2n_n2w.
change ((w2n hi*2^63) mod (2*2^63)=(w2n hi mod 2)*2^63);apply N.mul_mod_distr_r;discriminate. }
rewrite H;change (N.lor (w2n lo/2) ((w2n hi mod 2)*2^63) mod (2^64)=w2n lo/2+(w2n hi mod 2)*2^63).
assert (S:w2n lo/2<2^63) by (apply N.div_lt_upper_bound;[discriminate|exact (w2n_lt lo)]).
rewrite join_shifted_bits by exact S;apply N.mod_small.
pose proof (N.mod_lt (w2n hi) 2 ltac:(discriminate)).
change (w2n lo/2<9223372036854775808) in S.
change (w2n lo/2 + w2n hi mod 2 * 9223372036854775808 < 18446744073709551616);lia.
Qed.

Fixpoint limbs_value (xs:list (word 64)) : N :=
match xs with []=>0 | x::rest=>w2n x+18446744073709551616*limbs_value rest end.
Fixpoint half_limbs (xs:list (word 64)) : list (word 64) :=
match xs with
| []=>[]
| x::rest=>(match rest with []=>word_lsr x 1 | y::_=>half_word x y end)::half_limbs rest
end.
Lemma half_limbs_value xs : limbs_value (half_limbs xs)=N.div2 (limbs_value xs).
Proof.
rewrite N.div2_div;induction xs as [|x xs IH];[reflexivity|].
destruct xs as [|y ys].
- change (w2n (word_lsr x 1)+0=(w2n x+0)/2);rewrite w2n_lsr,!N.add_0_r;reflexivity.
- change (w2n (half_word x y)+18446744073709551616*limbs_value(half_limbs (y::ys))=
(w2n x+18446744073709551616*limbs_value (y::ys))/2).
rewrite IH,half_word_value.
set (z:=limbs_value (y::ys)).
assert (R:z mod 2=w2n y mod 2).
{ unfold z;cbn [limbs_value];replace (18446744073709551616*limbs_value ys) with
((9223372036854775808*limbs_value ys)*2) by ring;apply N.mod_add;discriminate. }
rewrite <-R.
replace (18446744073709551616*z) with ((9223372036854775808*z)*2) by ring.
rewrite N.div_add by discriminate. pose proof (N.div_mod z 2 ltac:(discriminate)).
change (w2n x/2 + z mod 2*9223372036854775808 + 18446744073709551616*(z/2)=
w2n x/2+9223372036854775808*z);lia.
Qed.

Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3.
Definition bls_shift_expression : exp 64 :=
match function_body guestFn_bls_fp_shr1 with panLang.Return e=>e|_=>panLang.Const(n2w 0) end.
Lemma or_zero_64 (w:word 64) : word_or w (n2w 0)=w.
Proof. unfold word_or;change (n2w (N.lor (w2n w) 0)=w);rewrite N.lor_0_r,n2w_w2n;reflexivity. Qed.
Lemma shifted_pair x y : word_or (word_lsr x 1) (word_or (word_lsl y 63) (n2w 0))=half_word x y.
Proof. rewrite or_zero_64;reflexivity. Qed.
Lemma guest_bls_shift {F} (s:state 64 F) a b c d e f :
FLOOKUP (locals s) (strlit "x")=Some(panSem.RStruct (List.map ValWord [a;b;c;d;e;f])) ->
eval s bls_shift_expression=Some(panSem.RStruct (List.map ValWord (half_limbs [a;b;c;d;e;f]))).
Proof.
intro X;cbn [bls_shift_expression function_body guestFn_bls_fp_shr1 body eval extra.OPT_MMAP];rewrite X.
change (Some(panSem.RStruct (List.map ValWord [word_or (word_lsr a 1) (word_or (word_lsl b 63) (n2w 0));word_or (word_lsr b 1) (word_or (word_lsl c 63) (n2w 0));word_or (word_lsr c 1) (word_or (word_lsl d 63) (n2w 0));word_or (word_lsr d 1) (word_or (word_lsl e 63) (n2w 0));word_or (word_lsr e 1) (word_or (word_lsl f 63) (n2w 0));word_lsr f 1]))=Some(panSem.RStruct (List.map ValWord (half_limbs [a;b;c;d;e;f])))).
rewrite !shifted_pair;reflexivity.
Qed.

Import Qzd5.
End Qzd6.

Module Qzd7.
Import Base.
Import words.
Import backend_common.
Import Qzd6 Qzd5.
Open Scope N_scope.
Definition radix : N := 18446744073709551616.
Definition complement_limb (y:word 64) := word_xor y (word_sub (n2w 0) (n2w 1)).
Lemma complement_value y : w2n (complement_limb y)=radix-1-w2n y.
Proof.
unfold complement_limb,word_xor;rewrite w2n_n2w.
change ((N.lnot (w2n y) 64) mod radix=radix-1-w2n y).
assert (L:N.log2 (w2n y)<64).
{ destruct (N.eq_dec (w2n y) 0) as [->|P];[reflexivity|].
apply N.log2_lt_pow2;[lia|exact (w2n_lt y)]. }
rewrite N.lnot_sub_low by exact L.
change ((radix-1-w2n y) mod radix=radix-1-w2n y);apply N.mod_small;unfold radix;lia.
Qed.
Definition subtract_limb (a b c:word 64) :=word_add_carry a (complement_limb b) c.
Lemma subtract_limb_balance a b c r k : w2n c<=1 -> subtract_limb a b c=(r,k) ->
w2n k<=1 /\ w2n r+radix*w2n k+w2n b+1=w2n a+radix+w2n c.
Proof.
intros small;unfold subtract_limb,word_add_carry;rewrite complement_value.
assert (cin:(if decide(c=n2w 0) then 0 else 1)=w2n c).
{ destruct (decide(c=n2w 0)) as [->|D];[reflexivity|].
assert (w2n c<>0) by (intro Z;apply D;apply word_eq_w2n;exact Z);lia. }
rewrite cin. set (s:=w2n a+(radix-1-w2n b)+w2n c).
assert (A:w2n a<radix) by exact (w2n_lt a).
assert (B:w2n b<radix) by exact (w2n_lt b).
change (dimword 64) with radix.
destruct (radix<=?s) eqn:D;intros [= <- <-].
- apply N.leb_le in D;change (1<=1 /\ w2n (n2w s:word 64)+radix*1+w2n b+1=w2n a+radix+w2n c).
rewrite w2n_n2w;change (dimword 64) with radix.
replace (s mod radix) with (s-radix).
+ unfold s in *;split;lia.
+ apply N.mod_unique with (q:=1);unfold s,radix in *;lia.
- apply N.leb_gt in D;change (0<=1 /\ w2n (n2w s:word 64)+radix*0+w2n b+1=w2n a+radix+w2n c).
rewrite w2n_n2w,N.mod_small by exact D;unfold s in *;split;lia.
Qed.

Inductive subtraction_chain : list (word 64) -> list (word 64) -> word 64 ->
list (word 64) -> word 64 -> Prop :=
| chain_end c : subtraction_chain [] [] c [] c
| chain_limb a b c r k xs ys rs final :
subtract_limb a b c=(r,k) -> subtraction_chain xs ys k rs final ->
subtraction_chain (a::xs) (b::ys) c (r::rs) final.
Fixpoint limb_modulus (xs:list (word 64)) := match xs with []=>1 | _::rest=>radix*limb_modulus rest end.
Lemma limbs_below_modulus xs : limbs_value xs<limb_modulus xs.
Proof.
induction xs as [|x xs IH];[reflexivity|].
change (w2n x+radix*limbs_value xs<radix*limb_modulus xs).
pose proof (w2n_lt x) as X;change (w2n x<radix) in X;unfold radix in *;lia.
Qed.
Lemma chain_balance xs ys c rs f : subtraction_chain xs ys c rs f -> w2n c<=1 ->
w2n f<=1 /\ limb_modulus rs=limb_modulus xs /\
limbs_value rs+limb_modulus xs*w2n f+limbs_value ys+1=limbs_value xs+limb_modulus xs+w2n c.
Proof.
intro run;induction run;intro C.
- cbn [limbs_value limb_modulus];repeat split;lia.
- destruct (subtract_limb_balance _ _ _ _ _ C H) as [K L].
destruct (IHrun K) as [F [M T]];split;[exact F|];split;[cbn [limb_modulus];rewrite M;reflexivity|].
cbn [limbs_value limb_modulus];change 18446744073709551616 with radix.
pose proof (f_equal (N.mul radix) T) as S;rewrite !N.mul_add_distr_l in S.
rewrite N.mul_assoc in S;lia.
Qed.
Theorem ordered_subtraction xs ys rs f :
subtraction_chain xs ys (n2w 1) rs f -> limbs_value ys<=limbs_value xs ->
limbs_value rs=limbs_value xs-limbs_value ys /\ w2n f=1.
Proof.
intros Run Le;destruct (chain_balance _ _ _ _ _ Run ltac:(reflexivity)) as [F [M Eq]].
change (w2n (n2w 1:word 64)) with 1 in Eq.
pose proof (limbs_below_modulus rs);rewrite M in H.
destruct (N.eq_dec (w2n f) 0) as [Z|Z];[rewrite Z,N.mul_0_r in Eq;lia|].
assert (w2n f=1) as O by lia;rewrite O,N.mul_1_r in Eq;split;lia.
Qed.
End Qzd7.

Module Qzd8.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import Qz3 Qzd6 Qzd7.
Open Scope N_scope.

(** Arithmetic primitives in these routines have a fresh local destination
    and tail position under its declaration. Only the return value escapes
    the local scopes. *)
Fixpoint row_result {F} (p:prog 64) (s:state 64 F) : option (v 64) :=
match p with
| Dec x _ initial (Seq (Primitive y op es) rest) =>
match eval s initial with
| None=>None
| Some init=>
let entry:=set_var x init s in
match extra.OPT_MMAP (eval entry) es with
| None=>None
| Some args=>match pan_primop op args with
| None=>None | Some out=>row_result rest (set_var y out entry) end
end
end
| panLang.Return e=>eval s e
| _=>None
end.
(** Require exactly the statement shapes interpreted above. *)
Fixpoint row_program (p:prog 64) := match p with
| Dec _ _ _ (Seq (Primitive _ _ _) rest)=>row_program rest
| panLang.Return _=>true | _=>false end.
Lemma row_result_sound {F} p : row_program p=true ->
forall (s t:state 64 F) w,evaluate(p,s)=(Some(panSem.Return w),t) ->
row_result p s=Some w.
Proof.
revert p;fix IH 1;intro p;destruct p;try discriminate;intros Rows st t w E.
- destruct p;try discriminate Rows;destruct p1;try discriminate Rows.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval st e) as [init|] eqn:I;[|discriminate E].
destruct (bool_decide _) eqn:Sh;[|discriminate E].
set (entry:=set_var m init st).
change (set_locals (locals st |+ (m,init)) st) with entry in E.
destruct (evaluate (Seq (Primitive m0 p l) p2,entry)) as [r u] eqn:R in E;injection E as Rw _;subst r.
rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite fix_clock_evaluate in R.
rewrite (evaluate_eqn (Primitive _ _ _)) in R;cbn [evaluate_body] in R.
destruct (extra.OPT_MMAP (eval entry) _) as [args|] eqn:A;[|discriminate R].
destruct (pan_primop _ args) as [out|] eqn:O;[|discriminate R].
destruct (is_valid_value _ _ _ _) eqn:Valid;[|discriminate R].
cbn [row_result];rewrite I;fold entry;rewrite A,O.
exact (IH p2 Rows _ _ _ R).
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval st e) as [v0|] eqn:V;[|discriminate E].
destruct (_<=?_) in E;[injection E as <- _;exact V|discriminate E].
Qed.

Import asm.
Definition zero_pair : exp 64 :=panLang.RStruct [panLang.Const (n2w 0);panLang.Const(n2w 0)].
Definition word_pair (a b:word 64) :=panSem.RStruct [ValWord a;ValWord b].
Definition row_post {F} (s:state 64 F) key r k :=
set_var key (word_pair r k) (set_var key (word_pair (n2w 0) (n2w 0)) s).
Definition flip_word (e:exp 64) := Op Xor [e;Op Sub [panLang.Const(n2w 0);panLang.Const(n2w 1)]].
Lemma xor_zero_64 (w:word 64) : word_xor w (n2w 0)=w.
Proof. unfold word_xor;change (n2w (N.lxor (w2n w) 0)=w);rewrite N.lxor_0_r,n2w_w2n;reflexivity. Qed.
Lemma eval_flip {F} (s:state 64 F) e w : eval s e=Some(ValWord w) ->
eval s (flip_word e)=Some(ValWord(complement_limb w)).
Proof.
intro W;cbn [flip_word eval extra.OPT_MMAP];rewrite W.
change (Some(ValWord(word_xor w (word_xor (word_sub (n2w 0) (n2w 1)) (n2w 0))))=Some(ValWord(complement_limb w))).
rewrite xor_zero_64;reflexivity.
Qed.
Lemma reflect_row {F} (s:state 64 F) key a b ci rest x y c r k :
let entry:=set_var key (word_pair (n2w 0) (n2w 0)) s in
eval entry a=Some(ValWord x) -> eval entry b=Some(ValWord y) ->
eval entry ci=Some(ValWord c) -> subtract_limb x y c=(r,k) ->
row_result (Dec key (Comb [One;One]) zero_pair
(Seq (Primitive key panLang.AddCarry [a;flip_word b;ci]) rest)) s=
row_result rest (row_post s key r k).
Proof.
intros entry A B C D;cbn [row_result].
change (eval s zero_pair) with (Some (word_pair (n2w 0) (n2w 0))).
cbn iota;fold entry;cbn [extra.OPT_MMAP];rewrite A,(eval_flip _ _ _ B),C.
destruct (subtract_limb x y c) as [u v] eqn:V;injection D as <- <-.
unfold subtract_limb in V.
change (match (let '(lo,hi):=word_add_carry x (complement_limb y) c in Some (word_pair lo hi)) with
| Some z=>row_result rest (set_var key z entry)|None=>None end=row_result rest (row_post s key u v)).
rewrite V;reflexivity.
Qed.

Ltac row_field :=
cbn [eval row_post set_var set_locals locals];
rewrite ?FLOOKUP_UPDATE; repeat match goal with
| H:FLOOKUP (locals _) _=Some _ |- _=>progress rewrite ?H
end; reflexivity.

Theorem u256_sub_chain {F} (s t:state 64 F) a0 a1 a2 a3 b0 b1 b2 b3 w :
FLOOKUP (locals s) (strlit "a")=Some(panSem.RStruct(List.map ValWord [a0;a1;a2;a3])) ->
FLOOKUP (locals s) (strlit "b")=Some(panSem.RStruct(List.map ValWord [b0;b1;b2;b3])) ->
evaluate(function_body guestFn_u256_sub,s)=(Some(panSem.Return w),t) ->
exists rs k,subtraction_chain [a0;a1;a2;a3] [b0;b1;b2;b3] (n2w 1) rs k /\
w=panSem.RStruct(List.map ValWord rs).
Proof.
intros A B E;pose proof (row_result_sound (function_body guestFn_u256_sub) eq_refl s t w E) as Q.
destruct (subtract_limb a0 b0 (n2w 1)) as [r0 k0] eqn:L0.
destruct (subtract_limb a1 b1 k0) as [r1 k1] eqn:L1.
destruct (subtract_limb a2 b2 k1) as [r2 k2] eqn:L2.
destruct (subtract_limb a3 b3 k2) as [r3 k3] eqn:L3.
exists [r0;r1;r2;r3],k3;split.
- repeat first [apply chain_end|eapply chain_limb;[eassumption|]].
- cbn [function_body guestFn_u256_sub body] in Q;fold zero_pair in Q.
fold (flip_word (RField 0 (Var Local (strlit "b")))) in Q.
fold (flip_word (RField 1 (Var Local (strlit "b")))) in Q.
fold (flip_word (RField 2 (Var Local (strlit "b")))) in Q.
fold (flip_word (RField 3 (Var Local (strlit "b")))) in Q.
erewrite (reflect_row _ _ _ _ _ _ a0 b0 (n2w 1) r0 k0) in Q;[|row_field|row_field|row_field|exact L0].
erewrite (reflect_row _ _ _ _ _ _ a1 b1 k0 r1 k1) in Q;[|row_field|row_field|row_field|exact L1].
erewrite (reflect_row _ _ _ _ _ _ a2 b2 k1 r2 k2) in Q;[|row_field|row_field|row_field|exact L2].
erewrite (reflect_row _ _ _ _ _ _ a3 b3 k2 r3 k3) in Q;[|row_field|row_field|row_field|exact L3].
cbn [row_result eval extra.OPT_MMAP row_post set_var set_locals locals] in Q;
rewrite !FLOOKUP_UPDATE in Q;injection Q as <-;reflexivity.
Qed.

Theorem bls_fp_sub_raw_chain {F} (s t:state 64 F) a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 w :
FLOOKUP (locals s) (strlit "a")=Some(panSem.RStruct(List.map ValWord [a0;a1;a2;a3;a4;a5])) ->
FLOOKUP (locals s) (strlit "b")=Some(panSem.RStruct(List.map ValWord [b0;b1;b2;b3;b4;b5])) ->
evaluate(function_body guestFn_bls_fp_sub_raw,s)=(Some(panSem.Return w),t) ->
exists rs k,subtraction_chain [a0;a1;a2;a3;a4;a5] [b0;b1;b2;b3;b4;b5] (n2w 1) rs k /\
w=panSem.RStruct(List.map ValWord (rs++[k])).
Proof.
intros A B E;pose proof (row_result_sound (function_body guestFn_bls_fp_sub_raw) eq_refl s t w E) as Q.
destruct (subtract_limb a0 b0 (n2w 1)) as [r0 k0] eqn:L0.
destruct (subtract_limb a1 b1 k0) as [r1 k1] eqn:L1.
destruct (subtract_limb a2 b2 k1) as [r2 k2] eqn:L2.
destruct (subtract_limb a3 b3 k2) as [r3 k3] eqn:L3.
destruct (subtract_limb a4 b4 k3) as [r4 k4] eqn:L4.
destruct (subtract_limb a5 b5 k4) as [r5 k5] eqn:L5.
exists [r0;r1;r2;r3;r4;r5],k5;split.
- repeat first [apply chain_end|eapply chain_limb;[eassumption|]].
- cbn [function_body guestFn_bls_fp_sub_raw body] in Q;fold zero_pair in Q.
fold (flip_word (RField 0 (Var Local (strlit "b")))) in Q.
fold (flip_word (RField 1 (Var Local (strlit "b")))) in Q.
fold (flip_word (RField 2 (Var Local (strlit "b")))) in Q.
fold (flip_word (RField 3 (Var Local (strlit "b")))) in Q.
fold (flip_word (RField 4 (Var Local (strlit "b")))) in Q.
fold (flip_word (RField 5 (Var Local (strlit "b")))) in Q.
erewrite (reflect_row _ _ _ _ _ _ a0 b0 (n2w 1) r0 k0) in Q;[|row_field|row_field|row_field|exact L0].
erewrite (reflect_row _ _ _ _ _ _ a1 b1 k0 r1 k1) in Q;[|row_field|row_field|row_field|exact L1].
erewrite (reflect_row _ _ _ _ _ _ a2 b2 k1 r2 k2) in Q;[|row_field|row_field|row_field|exact L2].
erewrite (reflect_row _ _ _ _ _ _ a3 b3 k2 r3 k3) in Q;[|row_field|row_field|row_field|exact L3].
erewrite (reflect_row _ _ _ _ _ _ a4 b4 k3 r4 k4) in Q;[|row_field|row_field|row_field|exact L4].
erewrite (reflect_row _ _ _ _ _ _ a5 b5 k4 r5 k5) in Q;[|row_field|row_field|row_field|exact L5].
cbn [row_result eval extra.OPT_MMAP row_post set_var set_locals locals] in Q;
rewrite !FLOOKUP_UPDATE in Q;injection Q as <-;reflexivity.
Qed.

Theorem u256_sub_ordered {F} (s t:state 64 F) a0 a1 a2 a3 b0 b1 b2 b3 w :
let xs:=[a0;a1;a2;a3] in let ys:=[b0;b1;b2;b3] in
FLOOKUP (locals s) (strlit "a")=Some(panSem.RStruct(List.map ValWord xs)) ->
FLOOKUP (locals s) (strlit "b")=Some(panSem.RStruct(List.map ValWord ys)) ->
evaluate(function_body guestFn_u256_sub,s)=(Some(panSem.Return w),t) ->
limbs_value ys<=limbs_value xs -> exists rs,
w=panSem.RStruct(List.map ValWord rs) /\ limbs_value rs=limbs_value xs-limbs_value ys.
Proof.
intros xs ys A B E order;destruct (u256_sub_chain s t a0 a1 a2 a3 b0 b1 b2 b3 w A B E)
as (rs & k & chain & out).
destruct (ordered_subtraction _ _ _ _ chain order) as [diff carry].

exists rs;split;assumption.
Qed.
End Qzd8.

Module Qzd9.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import Qz3 Qzd6 Qzd7.
Open Scope N_scope.


Import asm.
Import Qzd5 Qz7f Qz10 Qzc Qz18 Qz1c Qz76 Qz19 Qz7c Qz80 Qzc7 Qzcb.
Definition digit_expr key n : exp 64 :=RField n (Var Local key).
Definition shr_digit key n : exp 64 :=panLang.Shift ast.Lsr (digit_expr key n) (panLang.Const(n2w 1)).
Definition mixed_digit key n : exp 64 := Op Or [shr_digit key n;
panLang.Shift ast.Lsl (digit_expr key (N.succ n)) (panLang.Const(n2w 63))].
Definition shift_four key :=panLang.RStruct [mixed_digit key 0;mixed_digit key 1;mixed_digit key 2;shr_digit key 3].
Definition half_guard key : exp 64 :=Cmp Equal (Op And [digit_expr key 0;panLang.Const(n2w 1)]) (panLang.Const(n2w 0)).
Definition half_body key aux :=Seq (Assign Local key (shift_four key))
(panLang.Call (Some(Some(Local,aux),None)) (strlit "mod_half") [Var Local aux;Var Local (strlit "m")]).




Definition holds_limbs {F} (s:state 64 F) key xs := FLOOKUP (locals s) key=Some(panSem.RStruct(List.map ValWord xs)).
Lemma shift_four_value {F} (s:state 64 F) key a b c d :
holds_limbs s key [a;b;c;d] ->
eval s (shift_four key)=Some(panSem.RStruct(List.map ValWord (half_limbs [a;b;c;d]))).
Proof.
unfold holds_limbs;intro H;cbn [shift_four mixed_digit shr_digit digit_expr eval extra.OPT_MMAP];rewrite H.
change (Some(panSem.RStruct(List.map ValWord [word_or (word_lsr a 1) (word_or (word_lsl b 63) (n2w 0));
word_or (word_lsr b 1) (word_or (word_lsl c 63) (n2w 0));word_or (word_lsr c 1) (word_or (word_lsl d 63) (n2w 0));word_lsr d 1]))=
Some(panSem.RStruct(List.map ValWord(half_limbs [a;b;c;d])))).
rewrite !shifted_pair;reflexivity.
Qed.
Lemma active_not_one {F} (s:state 64 F) key a b c d w :
holds_limbs s key [a;b;c;d] -> eval s (half_guard key)=Some(ValWord w) -> w<>n2w 0 ->
limbs_value [a;b;c;d]<>1.
Proof.
intros H G NZ One;change (w2n a+radix*limbs_value [b;c;d]=1) in One.
assert (U:w2n a=1) by (unfold radix in One;lia).
assert (a=n2w 1) as -> by (apply word_eq_w2n;exact U).
unfold holds_limbs in H;cbn [half_guard digit_expr eval extra.OPT_MMAP] in G;rewrite H in G.
change (Some(ValWord(n2w 0))=Some(ValWord w)) in G;injection G as Eq;apply NZ;symmetry;exact Eq.
Qed.
Local Opaque evaluate.
Lemma call_preserves_limbs {F} (s t:state 64 F) key dst xs fn es r : key<>dst ->
holds_limbs s key xs -> evaluate(panLang.Call (Some(Some(Local,dst),None)) fn es,s)=(r,t) ->
r=None \/ r=Some panSem.Continue -> holds_limbs t key xs /\ r=None.
Proof.
intros D H E [->| ->];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct (extra.OPT_MMAP _ _);try discriminate E;destruct (lookup_code _ _ _) as [[p [ls sh]]|];try discriminate E;
destruct (clock s=?0);try discriminate E;rewrite fix_clock_evaluate in E;
destruct (evaluate(p,_)) as [[r|] u];try destruct r;try discriminate E;
destruct (negb _) eqn:Check;try discriminate E;destruct (is_valid_value _ _ _ _) eqn:Valid;try discriminate E.
injection E as <-;split;[|reflexivity];unfold holds_limbs;cbn [set_kvar set_var set_locals locals];
rewrite FLOOKUP_UPDATE;destruct (decide _);congruence || exact H.
Qed.
Lemma half_back {F} (s t:state 64 F) key aux a b c d r :
key<>aux -> holds_limbs s key [a;b;c;d] -> evaluate(half_body key aux,s)=(r,t) ->
r=None \/ r=Some panSem.Continue -> holds_limbs t key (half_limbs [a;b;c;d]).
Proof.
intros D H E back;unfold half_body in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (Assign _ _ _)) in E;cbn [evaluate_body] in E.
rewrite (shift_four_value _ _ _ _ _ _ H) in E.
destruct (is_valid_value _ _ _ _) eqn:V;[|destruct back as [->| ->];discriminate E].
eapply (fun K=>proj1 (call_preserves_limbs _ _ _ _ _ _ _ _ D K E back)).
unfold holds_limbs;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
Qed.
Lemma half_log_decreases x : 1<x -> 0<N.div2 x /\ N.log2 (N.div2 x)<N.log2 x.
Proof.
destruct x as [|[p|p|]];intros P;try solve [inversion P].
- change (0<N.pos p /\ N.log2 (N.pos p)<N.log2 (2*N.pos p+1)).
rewrite N.log2_succ_double by lia;lia.
- change (0<N.pos p /\ N.log2 (N.pos p)<N.log2 (2*N.pos p)).
rewrite N.log2_double by lia;lia.
Qed.
Definition shift_inv {F} key (s:state 64 F) n := mapped s /\
exists a b c d,holds_limbs s key [a;b;c;d] /\ 0<limbs_value [a;b;c;d] /\
n=N.log2(limbs_value [a;b;c;d]).
Definition half_loop key aux :=While (half_guard key) (half_body key aux).
Lemma shift_positive_work {F} key aux price : key<>aux ->
@fine_budget F statement_steps (half_body key aux) price ->
forall (s:state 64 F) r t k n,shift_inv key s n -> evaluate(half_loop key aux,s)=(r,t) -> r<>Some TimeOut ->
source_work statement_steps (half_loop key aux) s=Some k ->
k<=statement_steps (half_loop key aux)+(statement_steps (half_loop key aux)+price)*n.
Proof.
intros D Cost s r t k n I E nt W.
apply (ranked_fine_work statement_steps (half_guard key) (half_body key aux) (@shift_inv F key) price)
with (s:=s)(r:=r)(t:=t);try assumption.
intros st z v o u (M & a & b & c & d & A & P & ->) G NZ Clock B ok.
split;[intros j J;exact (Cost (dec_clock st) _ _ _ M B ok J)|].
pose proof (active_not_one _ _ _ _ _ _ _ A G NZ) as NotOne.
destruct (half_log_decreases (limbs_value [a;b;c;d]) ltac:(lia)) as [Pos Less].
assert (step:o=None \/ o=Some panSem.Continue ->
exists n,n<N.log2(limbs_value [a;b;c;d]) /\ shift_inv key u n).
{ intro back;pose proof (half_back (dec_clock st) u key aux a b c d o D A B back) as post.
exists (N.log2 (N.div2 (limbs_value [a;b;c;d])));split;[lia|].
split;[exact (mapped_preserved _ _ _ _ B M)|].
exists (half_word a b),(half_word b c),(half_word c d),(word_lsr d 1).
split;[exact post|].
change (0<limbs_value(half_limbs [a;b;c;d]) /\
N.log2 (N.div2(limbs_value [a;b;c;d]))=N.log2(limbs_value(half_limbs [a;b;c;d]))).
rewrite half_limbs_value;auto. }
destruct o as [o|];[destruct o|];try (apply step;auto);lia.
Qed.

Import Qzc8.
Definition half_helpers := [strlit "u256_add_carry";strlit "mod_half"].
Definition half_table := List.fold_left add_with_ticks half_helpers FEMPTY.
Lemma half_table_sound {F} : @normal_env F (normal_lookup half_table).
Proof.
apply (fold_property add_with_ticks (fun t=>@normal_env F (normal_lookup t)) (@add_with_ticks_sound F)).
intros f args p ret n L Q;unfold normal_lookup in Q;rewrite FLOOKUP_EMPTY in Q;exact (@normal_seed_sound F _ _ _ _ _ L Q).
Qed.
Local Opaque half_table.
Definition half_quote key aux :=
option_map (fun body=>let g:=statement_steps (half_loop key aux) in g+(g+body)*255)
(normal_quote (normal_lookup half_table) (half_body key aux)).
Theorem half_quote_sound {F} key aux price : key<>aux -> half_quote key aux=Some price ->
forall (s:state 64 F) a b c d,mapped s -> holds_limbs s key [a;b;c;d] ->
0<limbs_value [a;b;c;d] -> work_at s (half_loop key aux) price.
Proof.
intros D Q s a b c d M A P r t k E nt W;unfold half_quote in Q.
destruct (normal_quote _ _) as [cost|] eqn:C;[|discriminate Q];injection Q as <-.
pose proof (limbs_below_modulus [a;b;c;d]) as V;change (limbs_value [a;b;c;d]<2^256) in V.
apply (proj1 (N.log2_lt_pow2 _ _ P)) in V.
apply N.le_trans with (m:=statement_steps (half_loop key aux)+
(statement_steps (half_loop key aux)+cost)*(N.log2(limbs_value [a;b;c;d]))).
- eapply (@shift_positive_work F _ _ _ D (@normal_quote_sound F _ half_table_sound _ _ C) s r t k);try assumption.
split;[exact M|];exists a,b,c,d;auto.
- set (g:=statement_steps (half_loop key aux)).
change (g+(g+cost)*(N.log2(limbs_value [a;b;c;d]))<=g+(g+cost)*255).
apply N.add_le_mono_l,N.mul_le_mono_l;lia.
Qed.
End Qzd9.

Module Qzda.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import Qz3 Qzd6 Qzd7.
Open Scope N_scope.

Import Qzd8 Qzd9.
Definition packed (xs:list (word 64)) :=panSem.RStruct(List.map ValWord xs).
Local Opaque evaluate.
Lemma add_row {F} (s:state 64 F) key a b ci rest x y c r k :
let entry:=set_var key (word_pair (n2w 0) (n2w 0)) s in
eval entry a=Some(ValWord x) -> eval entry b=Some(ValWord y) -> eval entry ci=Some(ValWord c) ->
word_add_carry x y c=(r,k) ->
fst(evaluate(Dec key (Comb [One;One]) zero_pair
(Seq (Primitive key panLang.AddCarry [a;b;ci]) rest),s))=
fst(evaluate(rest,row_post s key r k)).
Proof.
intros entry A B C D;rewrite evaluate_eqn;cbn [evaluate_body].
change (eval s zero_pair) with (Some (word_pair (n2w 0) (n2w 0))).
cbn iota;match goal with |- context [bool_decide ?P]=>assert (Sh:bool_decide P=true) by (apply bool_decide_spec;reflexivity);rewrite Sh end.
change (set_locals (locals s |+ (key,word_pair (n2w 0)(n2w 0))) s) with entry.
rewrite (evaluate_eqn (Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate.
rewrite (evaluate_eqn (Primitive _ _ _));cbn [evaluate_body extra.OPT_MMAP];rewrite A,B,C;cbn [option.OPTION_BIND].
change (pan_primop panLang.AddCarry [ValWord x;ValWord y;ValWord c]) with
(let '(lo,hi):=word_add_carry x y c in Some(word_pair lo hi));rewrite D.
assert (V:is_valid_value entry Local key (word_pair r k)=true).
{ unfold entry,is_valid_value;cbn [lookup_kvar set_var set_locals locals];
rewrite FLOOKUP_UPDATE;destruct (decide _);[apply bool_decide_spec;reflexivity|contradiction]. }
rewrite V;change (set_var key (word_pair r k) entry) with (row_post s key r k).
destruct (evaluate(rest,row_post s key r k));reflexivity.
Qed.
Theorem add_carry_returns {F} (s:state 64 F) a0 a1 a2 a3 b0 b1 b2 b3 :
holds_limbs s (strlit "a") [a0;a1;a2;a3] -> holds_limbs s (strlit "b") [b0;b1;b2;b3] ->
exists r0 r1 r2 r3 k,fst(evaluate(function_body guestFn_u256_add_carry,s))=
Some(panSem.Return(packed [r0;r1;r2;r3;k])).
Proof.
unfold holds_limbs;intros A B.
destruct (word_add_carry a0 b0 (n2w 0)) as [r0 k0] eqn:L0.
destruct (word_add_carry a1 b1 k0) as [r1 k1] eqn:L1.
destruct (word_add_carry a2 b2 k1) as [r2 k2] eqn:L2.
destruct (word_add_carry a3 b3 k2) as [r3 k3] eqn:L3.
exists r0,r1,r2,r3,k3;cbn [function_body guestFn_u256_add_carry body];fold zero_pair.
erewrite (add_row _ _ _ _ _ _ a0 b0 (n2w 0) r0 k0);[|row_field|row_field|row_field|exact L0].
erewrite (add_row _ _ _ _ _ _ a1 b1 k0 r1 k1);[|row_field|row_field|row_field|exact L1].
erewrite (add_row _ _ _ _ _ _ a2 b2 k1 r2 k2);[|row_field|row_field|row_field|exact L2].
erewrite (add_row _ _ _ _ _ _ a3 b3 k2 r3 k3);[|row_field|row_field|row_field|exact L3].
rewrite evaluate_eqn;cbn [evaluate_body eval extra.OPT_MMAP row_post set_var set_locals locals];
rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qzda.

Module Qzdb.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import SourceSemantics.
Import Qz3 Qzd6 Qzd7.
Open Scope N_scope.

Import asm.
Import Qzd8 Qzd9 Qzda Qz5 Qz18.
Definition quad a b c d:=packed [a;b;c;d].
Definition quad_shape :=Comb [One;One;One;One].
Definition five_shape :=Comb [One;One;One;One;One].
Definition pair_args (x y:mlstring) (a b:v 64) := FEMPTY |+ (x,a) |+ (y,b).
Local Opaque guest_table evaluate.
Lemma lookup_quads progname x y p sh a b c d e f g h : x<>y ->
FLOOKUP guest_table progname=Some([(x,quad_shape);(y,quad_shape)],(p,sh)) ->
lookup_code guest_table progname [quad a b c d;quad e f g h]=
Some(p,(pair_args x y (quad a b c d)(quad e f g h),sh)).
Proof.
intros D L;unfold lookup_code;rewrite L.
match goal with |- context [bool_decide ?P]=>assert (Q:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite Q end.
destruct (list.ALL_DISTINCT _) eqn:T;[reflexivity|].
exfalso;cbn [list.ALL_DISTINCT list.MAP List.map fst list.MEM] in T.
assert (Q0:bool_decide(x=y)=false) by (unfold bool_decide;destruct (decide _);congruence).
rewrite Q0 in T;discriminate.
Qed.
Definition five_shift key :=panLang.RStruct [mixed_digit key 0;mixed_digit key 1;mixed_digit key 2;mixed_digit key 3].
Lemma five_shift_value {F} (s:state 64 F) key a b c d k :
holds_limbs s key [a;b;c;d;k] -> eval s (five_shift key)=
Some(quad (half_word a b)(half_word b c)(half_word c d)(half_word d k)).
Proof.
unfold holds_limbs;intro H;cbn [five_shift mixed_digit shr_digit digit_expr eval extra.OPT_MMAP];rewrite H.
change (Some(quad (word_or (word_lsr a 1)(word_or (word_lsl b 63)(n2w 0)))
(word_or (word_lsr b 1)(word_or (word_lsl c 63)(n2w 0)))
(word_or (word_lsr c 1)(word_or (word_lsl d 63)(n2w 0)))
(word_or (word_lsr d 1)(word_or (word_lsl k 63)(n2w 0))))=
Some(quad (half_word a b)(half_word b c)(half_word c d)(half_word d k))).
rewrite !shifted_pair;reflexivity.
Qed.
Definition quad_or_timeout (res:option (result 64)) :=
res=Some TimeOut \/ exists a b c d,res=Some(panSem.Return(quad a b c d)).
Definition half_tail:=match function_body guestFn_mod_half with Seq _ tail=>tail|_=>panLang.Skip end.
Lemma add_carry_decl : FLOOKUP guest_table (strlit "u256_add_carry")=
Some([(strlit "a",quad_shape);(strlit "b",quad_shape)],(function_body guestFn_u256_add_carry,five_shape)).
Proof. vm_compute;reflexivity. Qed.

Lemma half_tail_total {F} (s:state 64 F) a b c d e f g h :
code s=guest_table -> holds_limbs s (strlit "x") [a;b;c;d] ->
holds_limbs s (strlit "m") [e;f;g;h] ->
quad_or_timeout (fst(evaluate(half_tail,s))).
Proof.
intros C X M;unfold holds_limbs in X,M.
change (FLOOKUP (locals s) (strlit "x")=Some(quad a b c d)) in X;
change (FLOOKUP (locals s) (strlit "m")=Some(quad e f g h)) in M.
unfold half_tail;cbn [function_body guestFn_mod_half body];fold (five_shift (strlit "s")).
rewrite evaluate_eqn;cbn [evaluate_body eval extra.OPT_MMAP];rewrite X,M,C.
cbn [option.OPTION_BIND];rewrite (lookup_quads (strlit "u256_add_carry") (strlit "a") (strlit "b") (function_body guestFn_u256_add_carry) five_shape a b c d e f g h ltac:(discriminate) add_carry_decl).
destruct (clock s=?0);[left;reflexivity|];rewrite fix_clock_evaluate.
set (entry:=set_locals (pair_args (strlit "a") (strlit "b") (quad a b c d) (quad e f g h)) (dec_clock s)).
assert (A:holds_limbs entry (strlit "a") [a;b;c;d]) by
(unfold entry,holds_limbs,pair_args;cbn [locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert (B:holds_limbs entry (strlit "b") [e;f;g;h]) by
(unfold entry,holds_limbs,pair_args;cbn [locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct (add_carry_returns entry _ _ _ _ _ _ _ _ A B) as (r0 & r1 & r2 & r3 & k & R).
destruct (evaluate(function_body guestFn_u256_add_carry,entry)) as [ret u];cbn [fst] in R;subst ret.
match goal with |- context[andb ?x ?y]=>change x with (bool_decide(five_shape=five_shape));
change y with (bool_decide(five_shape=five_shape)) end.
assert (Shape:bool_decide(five_shape=five_shape)=true) by (apply bool_decide_spec;reflexivity).
rewrite Shape;cbn [andb].
set (st:=set_var (strlit "s") (packed [r0;r1;r2;r3;k]) (set_locals (locals s) u)).
assert (S:holds_limbs st (strlit "s") [r0;r1;r2;r3;k]) by
(unfold holds_limbs,st;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite (evaluate_eqn (panLang.Return _));cbn [evaluate_body];match goal with |- context[eval st ?body]=>change body with (five_shift (strlit "s")) end;
rewrite (five_shift_value _ _ _ _ _ _ _ S).
right;eexists _,_,_,_;reflexivity.
Qed.

Theorem mod_half_total {F} (s:state 64 F) a b c d e f g h :
code s=guest_table -> holds_limbs s (strlit "x") [a;b;c;d] ->
holds_limbs s (strlit "m") [e;f;g;h] ->
quad_or_timeout (fst(evaluate(function_body guestFn_mod_half,s))).
Proof.
intros C X M.
change (quad_or_timeout (fst(evaluate(Seq
(If (half_guard(strlit "x")) (panLang.Return(shift_four(strlit "x"))) panLang.Skip) half_tail,s)))).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
rewrite (evaluate_eqn (If _ _ _));cbn [evaluate_body].
assert (G:exists w,eval s (half_guard(strlit "x"))=Some(ValWord w)).
{ unfold holds_limbs in X;cbn [half_guard digit_expr eval extra.OPT_MMAP];rewrite X;eexists;reflexivity. }
destruct G as [w G];rewrite G;cbn [ValWord].
destruct (negb _) eqn:T.
- rewrite (evaluate_eqn (panLang.Return _));cbn [evaluate_body];rewrite (shift_four_value _ _ _ _ _ _ X).
right;eexists _,_,_,_;reflexivity.
- rewrite (evaluate_eqn panLang.Skip);exact (half_tail_total s _ _ _ _ _ _ _ _ C X M).
Qed.
End Qzdb.

Module Qzdc.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import SourceSemantics.
Import Qz3 Qzd6 Qzd7.
Open Scope N_scope.

Import asm.
Import Qzd8 Qzd9 Qzda Qz5 Qz18.
Import Qzdb Qzcb.
Definition has_quad {F} (s:state 64 F) k:=exists a b c d,holds_limbs s k [a;b;c;d].
Definition zero_words:list(word 64) := [n2w 0;n2w 0;n2w 0;n2w 0].
Definition zero_halving {F} (s:state 64 F) key aux := code s=guest_table /\ holds_limbs s key zero_words /\
has_quad s aux /\ has_quad s (strlit "m").
Definition set_half aux : prog 64 := panLang.Call (Some(Some(Local,aux),None)) (strlit "mod_half")
[Var Local aux;Var Local(strlit "m")].
Lemma half_decl : FLOOKUP guest_table (strlit "mod_half")=Some([(strlit "x",quad_shape);(strlit "m",quad_shape)],
(function_body guestFn_mod_half,quad_shape)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
Lemma set_half_normal {F} (s:state 64 F) aux r t :
code s=guest_table -> has_quad s aux -> has_quad s (strlit "m") ->
evaluate(set_half aux,s)=(r,t) -> r<>Some TimeOut ->
r=None /\ has_quad t aux /\ (forall name,name<>aux -> FLOOKUP (locals t) name=FLOOKUP (locals s) name).
Proof.
intros C (a & b & c & d & A) (e & f & g & h & M) E ok.
unfold holds_limbs in A,M;change (FLOOKUP (locals s) aux=Some(quad a b c d)) in A;
change (FLOOKUP (locals s)(strlit "m")=Some(quad e f g h)) in M.
unfold set_half in E;rewrite evaluate_eqn in E;cbn [evaluate_body eval extra.OPT_MMAP] in E;rewrite A,M,C in E.
cbn [option.OPTION_BIND] in E;rewrite (lookup_quads (strlit "mod_half") (strlit "x") (strlit "m")
(function_body guestFn_mod_half) quad_shape a b c d e f g h ltac:(discriminate) half_decl) in E.
destruct (clock s=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
set (entry:=set_locals (pair_args (strlit "x") (strlit "m") (quad a b c d) (quad e f g h)) (dec_clock s)) in *.
assert (X:holds_limbs entry (strlit "x") [a;b;c;d]) by
(unfold entry,holds_limbs,pair_args;cbn [locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert (Y:holds_limbs entry (strlit "m") [e;f;g;h]) by
(unfold entry,holds_limbs,pair_args;cbn [locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof (mod_half_total entry _ _ _ _ _ _ _ _ C X Y) as T.
destruct (evaluate(function_body guestFn_mod_half,entry)) as [out u];cbn [fst] in T.
destruct T as [->|(i & j & k & l & ->)];[injection E as <- <-;contradiction|].
assert (Sh:bool_decide(shape_of (quad i j k l)=quad_shape)=true) by (apply bool_decide_spec;reflexivity).
assert (V:is_valid_value s Local aux (quad i j k l)=true).
{ unfold is_valid_value;cbn [lookup_kvar];rewrite A;apply bool_decide_spec;reflexivity. }
rewrite Sh,V in E;injection E as <- <-;split;[reflexivity|];split.
- exists i,j,k,l;unfold holds_limbs;cbn [locals set_kvar set_var set_locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence || reflexivity.
- intros name D;cbn [locals set_kvar set_var set_locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
Qed.

Lemma zero_guard {F} (s:state 64 F) key : holds_limbs s key zero_words ->
eval s (half_guard key)=Some(ValWord(n2w 1)).
Proof. unfold holds_limbs;intro Z;cbn [half_guard digit_expr eval extra.OPT_MMAP];rewrite Z;reflexivity. Qed.
Lemma zero_shift {F} (s:state 64 F) key : holds_limbs s key zero_words ->
evaluate(Assign Local key (shift_four key),s)=(None,s).
Proof.
intro Z;rewrite evaluate_eqn;cbn [evaluate_body];rewrite (shift_four_value _ _ _ _ _ _ Z).
change (half_limbs zero_words) with zero_words.
assert (V:is_valid_value s Local key (packed zero_words)=true).
{ unfold is_valid_value;cbn [lookup_kvar];unfold holds_limbs in Z;rewrite Z;apply bool_decide_spec;reflexivity. }
change ((if is_valid_value s Local key (packed zero_words) then (None,set_var key (packed zero_words) s)
else (Some (@Error 64),s))=(None,s)).
rewrite V;unfold set_var.
assert (L:locals s |+ (key,packed zero_words)=locals s).
{ apply fmap_ext;intro x;rewrite FLOOKUP_UPDATE;destruct (decide _) as [->|D];[symmetry;exact Z|reflexivity]. }
rewrite L;destruct s;reflexivity.
Qed.
Lemma zero_body_keeps {F} (s t:state 64 F) key aux r : key<>aux -> strlit "m"<>aux ->
zero_halving s key aux -> evaluate(half_body key aux,s)=(r,t) -> r<>Some TimeOut ->
r=None /\ zero_halving t key aux.
Proof.
intros D DM (C & Z & A & M) E nt;pose proof (evaluate_code_invariant _ _ _ _ E) as Code.
unfold half_body in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(zero_shift _ _ Z) in E.
destruct (set_half_normal s aux r t C A M E nt) as [-> [A' Keep]].
split;[reflexivity|];split;[congruence|];split.
- unfold holds_limbs;rewrite Keep by exact D;exact Z.
- split;[exact A'|];destruct M as (a & b & c & d & M);exists a,b,c,d;unfold holds_limbs;rewrite Keep by exact DM;exact M.
Qed.
Theorem zero_loop_timeout {F} key aux (s:state 64 F) : key<>aux -> strlit "m"<>aux ->
zero_halving s key aux -> fst(evaluate(half_loop key aux,s))=Some TimeOut.
Proof.
intros D DM;remember (clock s) as n eqn:N;revert s N.
induction n as [n IH] using (well_founded_induction N.lt_wf_0);intros s Eq I.
unfold half_loop;rewrite evaluate_eqn;cbn [evaluate_body];rewrite (zero_guard _ _ (proj1(proj2 I))).
cbn [ValWord bool_decide negb];destruct (clock s=?0) eqn:Clock;[reflexivity|].
apply N.eqb_neq in Clock;rewrite fix_clock_evaluate.
destruct (evaluate(half_body key aux,dec_clock s)) as [r u] eqn:Body.
destruct (classical_dec (r=Some TimeOut)) as [->|nt];[reflexivity|].
destruct (zero_body_keeps (dec_clock s) u _ _ r D DM I Body nt) as [-> J].
pose proof (evaluate_clock _ _ _ _ Body) as Bound;cbn [dec_clock set_clock clock] in Bound.
apply (IH (clock u) ltac:(lia) u eq_refl J).
Qed.

Lemma zero_quad_digits (a b c d:word 64) : limbs_value [a;b;c;d]=0 -> [a;b;c;d]=zero_words.
Proof.
cbn [limbs_value];intro Z;unfold zero_words;repeat f_equal;apply word_eq_w2n;match goal with |- w2n ?w = _ => change (w2n w=0);lia end.
Qed.
Theorem typed_half_quote_sound {F} key aux price : key<>aux -> strlit "m"<>aux ->
half_quote key aux=Some price -> forall (s:state 64 F),mapped s -> has_quad s key ->
has_quad s aux -> has_quad s (strlit "m") -> work_at s (half_loop key aux) price.
Proof.
intros D DM Q s M (a & b & c & d & H) A Mod.
destruct (N.eq_dec (limbs_value [a;b;c;d]) 0) as [Z|P].
- rewrite (zero_quad_digits _ _ _ _ Z) in H.
pose proof (zero_loop_timeout key aux s D DM (conj (proj1 M) (conj H (conj A Mod)))) as Timeout.
intros r t k E nt _;rewrite E in Timeout;contradiction.
- exact (@half_quote_sound F key aux price D Q s a b c d M H ltac:(lia)).
Qed.
End Qzdc.

Module Qzdd.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import SourceSemantics.
Import Qz3 Qzd6 Qzd7.
Open Scope N_scope.

Import asm.
Import Qzd8 Qzd9 Qzda Qz5 Qz18.
Import Qzdb Qzdc.
Definition is_quad (v0:v 64):=exists a b c d,v0=quad a b c d.
Local Opaque evaluate guest_table.
Lemma returned_row {F} (s:state 64 F) name es rest w :
row_result (Dec name (Comb [One;One]) zero_pair (Seq (Primitive name panLang.AddCarry es) rest)) s=Some w ->
exists lo hi,row_result rest (row_post s name lo hi)=Some w.
Proof.
cbn [row_result];change (eval s zero_pair) with (Some (word_pair (n2w 0)(n2w 0)));cbn iota.
destruct (extra.OPT_MMAP _ es) as [args|];[|discriminate].
cbn [pan_primop];destruct (_ && _)%bool;[|discriminate].
destruct (word_add_carry _ _ _) as [lo hi];intros R;exists lo,hi;exact R.
Qed.
Ltac quad_rows d s t w E :=
let Q:=fresh "Q" in pose proof (row_result_sound (function_body d) eq_refl s t w E) as Q;
cbn [function_body d body] in Q;fold zero_pair in Q;
do 4 (let lo:=fresh "lo" in let hi:=fresh "hi" in apply returned_row in Q;destruct Q as (lo & hi & Q));
cbn [row_result eval extra.OPT_MMAP row_post set_var set_locals locals] in Q;
rewrite !FLOOKUP_UPDATE in Q;injection Q as <-;eexists _,_,_,_;reflexivity.
Lemma add_returns_quad {F} (s t:state 64 F) w : evaluate(function_body guestFn_u256_add,s)=(Some(panSem.Return w),t) -> is_quad w.
Proof. intro E;quad_rows guestFn_u256_add s t w E. Qed.
Lemma sub_returns_quad {F} (s t:state 64 F) w : evaluate(function_body guestFn_u256_sub,s)=(Some(panSem.Return w),t) -> is_quad w.
Proof. intro E;quad_rows guestFn_u256_sub s t w E. Qed.

Definition returns_quad {F} fn :=forall (args:list(v 64)) p ls sh,
lookup_code guest_table fn args=Some(p,(ls,sh)) ->
forall (s t:state 64 F) w,code s=guest_table ->
evaluate(p,s)=(Some(panSem.Return w),t) -> is_quad w.
Lemma locate_quad {F} fn params p sh : FLOOKUP guest_table fn=Some(params,(p,sh)) ->
(forall (s t:state 64 F) w,code s=guest_table -> evaluate(p,s)=(Some(panSem.Return w),t) -> is_quad w) ->
@returns_quad F fn.
Proof.
intros D P args q ls ret L;unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool in L;[injection L as <- _ <-;exact P|discriminate L].
Qed.
Lemma add_quad {F} : @returns_quad F (strlit "u256_add").
Proof.
eapply locate_quad with (p:=function_body guestFn_u256_add)(params:=[(strlit "a",quad_shape);(strlit "b",quad_shape)])(sh:=quad_shape);
[vm_compute;reflexivity|intros; eapply add_returns_quad;eassumption].
Qed.
Lemma sub_quad {F} : @returns_quad F (strlit "u256_sub").
Proof.
eapply locate_quad with (p:=function_body guestFn_u256_sub)(params:=[(strlit "a",quad_shape);(strlit "b",quad_shape)])(sh:=quad_shape);
[vm_compute;reflexivity|intros; eapply sub_returns_quad;eassumption].
Qed.

Lemma updated_local {F} (s t:state 64 F) key f es :
evaluate(panLang.Call (Some(Some(Local,key),None)) f es,s)=(None,t) ->
exists args p ls sh ret u,extra.OPT_MMAP (eval s) es=Some args /\
lookup_code (code s) f args=Some(p,(ls,sh)) /\
evaluate(p,set_locals ls (dec_clock s))=(Some(panSem.Return ret),u) /\
locals t=(locals s |+ (key,ret)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ es) as [args|] eqn:A;[|discriminate E].
destruct (lookup_code _ _ _) as [[p [ls sh]]|] eqn:L;[|discriminate E].
destruct (clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct (evaluate(p,_)) as [[r|] u] eqn:B;[destruct r|];try discriminate E.
destruct (negb _);[discriminate E|];destruct (is_valid_value _ _ _ _);[|discriminate E].
injection E as <-;do 6 eexists;repeat split;eassumption || reflexivity.
Qed.
Lemma quad_assigned {F} (s t:state 64 F) key fn es : @returns_quad F fn -> code s=guest_table ->
evaluate(panLang.Call (Some(Some(Local,key),None)) fn es,s)=(None,t) -> has_quad t key.
Proof.
intros P C E;destruct (updated_local _ _ _ _ _ E) as (args & p & ls & sh & ret & u & A & L & B & Loc).
rewrite C in L;destruct (P _ _ _ _ L (set_locals ls (dec_clock s)) u ret C B) as (a & b & c & d & ->).
exists a,b,c,d;unfold holds_limbs;rewrite Loc,FLOOKUP_UPDATE;destruct (decide _);congruence || reflexivity.
Qed.
Lemma scoped_call {F} (s t:state 64 F) key shape f es tail r :
r=None \/ (exists w,r=Some(panSem.Return w)) ->
evaluate(DecCall key shape f es tail,s)=(r,t) ->
exists args p ls sh ret u v,extra.OPT_MMAP (eval s) es=Some args /\
lookup_code (code s) f args=Some(p,(ls,sh)) /\
evaluate(p,set_locals ls (dec_clock s))=(Some(panSem.Return ret),u) /\
evaluate(tail,set_var key ret (set_locals (locals s) u))=(r,v) /\
locals t=res_var (locals v) (key,FLOOKUP (locals s) key).
Proof.
intros R E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
Ltac wrong R E := destruct R as [->|[? ->]];discriminate E.
destruct (extra.OPT_MMAP _ es) as [args|] eqn:A;[|wrong R E].
destruct (lookup_code _ _ _) as [[p [ls sh]]|] eqn:L;[|wrong R E].
destruct (clock s=?0);[wrong R E|];rewrite fix_clock_evaluate in E.
destruct (evaluate(p,_)) as [[res|] u] eqn:B;[destruct res|];try solve [wrong R E].
destruct (_ && _)%bool;[|wrong R E];destruct (evaluate(tail,_)) as [out last] eqn:T;
injection E as -> <-;do 7 eexists;repeat split;eassumption || reflexivity.
Qed.

Lemma assigned_no_control {F} (s t:state 64 F) dst fn es r :
evaluate(panLang.Call(Some(Some(Local,dst),None))fn es,s)=(Some r,t) ->
match r with panSem.Return _|panSem.Break|panSem.Continue=>False|_=>True end.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body].
destruct (extra.OPT_MMAP _ _);[destruct (lookup_code _ _ _) as [[p [ls sh]]|]|];
try (intros [= <- _];exact I).
destruct (clock s=?0);[intros [= <- _];exact I|];rewrite fix_clock_evaluate.
destruct (evaluate(p,_)) as [[out|] u];try destruct out;try (intros [= <- _];exact I).
destruct (negb _);[intros [= <- _];exact I|];destruct (is_valid_value _ _ _ _);[discriminate|intros [= <- _];exact I].
Qed.
Lemma mod_sub_quad {F} : @returns_quad F (strlit "mod_sub").
Proof.
eapply locate_quad with (p:=function_body guestFn_mod_sub)
(params:=[(strlit "x",quad_shape);(strlit "y",quad_shape);(strlit "m",quad_shape)])(sh:=quad_shape).
{ vm_compute;reflexivity. }
intros s t w Code Run;cbn [function_body guestFn_mod_sub body] in Run.
destruct (scoped_call _ _ _ _ _ _ _ _ (or_intror (ex_intro _ w eq_refl)) Run)
as (args & cmp & ls & sh & lt0 & u & end0 & A & L & Compare & Tail & Loc).
pose proof (eq_trans (evaluate_code_invariant _ _ _ _ Compare) Code) as Cu.
destruct (scoped_call _ _ _ _ _ _ _ _ (or_intror (ex_intro _ w eq_refl)) Tail)
as (args2 & subp & ls2 & sh2 & diff & v0 & end2 & A2 & L2 & Sub & Finish & Loc2).
match type of Sub with evaluate(?p,set_locals ?ls (dec_clock ?st))=_ =>
match goal with L:lookup_code (code st) (strlit "u256_sub") _=Some(p,_) |- _ =>
change (code st) with (code u) in L;rewrite Cu in L;
destruct (@sub_quad F _ _ _ _ L (set_locals ls (dec_clock st)) _ _ Cu Sub)
as (a & b & c & d & ->) end end.
pose proof (eq_trans (evaluate_code_invariant _ _ _ _ Sub) Cu) as Cv.
rewrite evaluate_eqn in Finish;cbn [evaluate_body] in Finish;rewrite fix_clock_evaluate in Finish.
match type of Finish with context[evaluate(If _ _ _,?st)]=>set (entry:=st) in * end.
assert (D:has_quad entry (strlit "d")) by
(exists a,b,c,d;unfold holds_limbs,entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite (evaluate_eqn (If _ _ _)) in Finish;cbn [evaluate_body] in Finish.
destruct (eval entry _) as [[[z]|vs|nm vs]|];try discriminate Finish.
assert (Ret:forall st:state 64 F,has_quad st (strlit "d") ->
forall t,evaluate(panLang.Return(Var Local(strlit "d")),st)=(Some(panSem.Return w),t) -> is_quad w).
{ intros st (i & j & k & l & H) last E;rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;
unfold holds_limbs in H;rewrite H in E;destruct (_<=?_) in E;[injection E as <- _;eexists _,_,_,_;reflexivity|discriminate E]. }
destruct (negb _) eqn:G in Finish.
- destruct (evaluate(panLang.Call _ _ _,entry)) as [[r|] last] eqn:C.
+ injection Finish as -> _;exact (False_rect _ (assigned_no_control _ _ _ _ _ _ C)).
+ exact (Ret _ (quad_assigned entry last _ _ _ add_quad Cv C) _ Finish).
- rewrite (evaluate_eqn panLang.Skip) in Finish;exact (Ret entry D _ Finish).
Qed.
End Qzdd.

Module Qzde.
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

(** Check a straight-line frame constructor that returns one of its locals. *)
Definition frame_statement (p:prog 64) :=
match p with Assign Global _ _ | Store _ _ | Call (Some(_,None)) _ _=>true | _=>false end.
Fixpoint returns_binding key (p:prog 64) :=
match p with
| panLang.Return (Var Local x)=>bool_decide(x=key)
| Seq a b=>frame_statement a && framed key a && returns_binding key b
| DecCall x _ _ _ b=>negb(bool_decide(x=key)) && returns_binding key b
| _=>false end.
Lemma frame_statement_exit {F} p : frame_statement p=true -> forall (s t:state 64 F) v,
evaluate(p,s)<>(Some(panSem.Return v),t).
Proof.
destruct p;intros C st t ret E;try discriminate C.
- destruct v;try discriminate C;exact (ordinary_code_sound (Assign _ _ _) eq_refl _ _ _ E).
- exact (ordinary_code_sound (Store _ _) eq_refl _ _ _ E).
- destruct o as [[dst handler]|];try discriminate C.
destruct handler;try discriminate C.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) in E;try discriminate E;destruct (lookup_code _ _ _) as [[q [ls sh]]|] in E;try discriminate E.
destruct (clock st=?0) in E;try discriminate E;rewrite fix_clock_evaluate in E.
destruct (evaluate(q,_)) as [[r|] z] in E;try discriminate E;destruct r;try discriminate E;destruct (negb _) in E;try discriminate E.
destruct dst as [[k name]|];try discriminate E;destruct (is_valid_value _ _ _ _) in E;discriminate E.
Qed.
Lemma returns_binding_sound {F} key p : returns_binding key p=true -> forall (s t:state 64 F) w ret,
has_word s key w -> evaluate(p,s)=(Some(panSem.Return ret),t) -> ret=ValWord w.
Proof.
induction p;cbn [returns_binding];intros Check st t w ret K E;try discriminate Check.
- apply Bool.andb_true_iff in Check as [C Tail];apply Bool.andb_true_iff in C as [A Fr].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p1,st)) as [[r|] u] eqn:First.
+ injection E as -> ->;exfalso;exact (frame_statement_exit _ A _ _ _ First).
+ eapply IHp2;[exact Tail| |exact E];unfold has_word;rewrite (framed_sound _ _ Fr _ _ _ First Logic.I);exact K.
- apply Bool.andb_true_iff in Check as [Diff T].
destruct (scoped_call _ _ _ _ _ _ _ _ (or_intror(ex_intro _ ret eq_refl)) E)
as (vs & pc & ls & sh & val & u & z & _ & _ & _ & Body & _).
eapply IHp;[exact T| |exact Body];unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct (decide _) as [Eq|];[subst;match type of Diff with context [bool_decide ?P]=>assert (Yes:bool_decide P=true) by (apply bool_decide_spec;reflexivity);rewrite Yes in Diff end;discriminate|exact K].
- destruct e;try discriminate Check;destruct v;try discriminate Check.
apply bool_decide_spec in Check;subst;rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite K in E.
destruct (_<=?_) in E;[injection E as <-;reflexivity|discriminate E].
Qed.
Definition frame_constructor_tail :=
match function_body guestFn_frame_new with DecCall _ _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ tail))=>tail
| _=>panLang.Skip end.
Example frame_constructor_returns_allocation : returns_binding (strlit "e") frame_constructor_tail=true.
Proof. vm_compute;reflexivity. Qed.

Definition frame_record (p:word 64) :=
scratchStart<=w2n p /\ w2n p+280<=scratchEnd /\ aligned 3 p=true.
Lemma records_separate parent child : frame_record parent -> frame_record child ->
w2n child+280<=w2n parent -> separate_child parent child.
Proof.
intros (_ & Hi & _) (_ & Hc & _) Gap i j I J;intro Eq.
assert (i<280 /\ j<280) by (destruct I as [<-|[<-|[<-|[]]]];destruct J as [<-|[<-|[<-|[]]]];split;lia).
change (w2n parent+280<=2965299200) in Hi;change (w2n child+280<=2965299200) in Hc.
apply (f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by (change (dimword 64) with 18446744073709551616;lia);lia.
Qed.
Lemma mark_binding_return {F} name global pc ls sh (s t:state 64 F) ptr v :
FLOOKUP (code s) name=Some([],(panLang.Return(Var Global global),One)) ->
FLOOKUP (globals s) global=Some(ValWord ptr) ->
lookup_code (code s) name []=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls (dec_clock s))=(Some(panSem.Return v),t) ->
globals t=globals s /\ code t=code s /\ v=ValWord ptr.
Proof.
intros Fn G L E;unfold lookup_code in L;rewrite Fn in L;destruct (_ && _)%bool in L;[|discriminate L];injection L as <- <- <-.
rewrite evaluate_eqn in E;cbn [evaluate_body eval lookup_kvar set_locals globals dec_clock set_clock] in E;rewrite G in E.
destruct (_<=?_) in E;[injection E as <- <-;auto|discriminate E].
Qed.
Theorem frame_new_record {F} (s t:state 64 F) fp sp ret :
code s=guest_table ->
FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->
scratchStart<=w2n fp -> w2n fp<=w2n sp -> w2n sp<=scratchEnd ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\ frame_record child /\ w2n child+280<=w2n sp.
Proof.
intros C Fp Sp Low Order Hi E.
assert (SM:FLOOKUP guest_table (strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One))) by (vm_compute;reflexivity).
assert (FM:FLOOKUP guest_table (strlit "frame_mem_mark")=Some([],(panLang.Return(Var Global(strlit "frame_mem_ptr")),One))) by (vm_compute;reflexivity).
destruct (scoped_call _ _ _ _ _ _ _ _ (or_intror(ex_intro _ ret eq_refl)) E) as
(vs & pc & ls & sh & m & u & last & Args & Look & M & Tail & _).
injection Args as <-;rewrite <-C in SM.
destruct (mark_binding_return _ _ _ _ _ _ _ _ _ SM Sp Look M) as (Gu & Cu & ->).
destruct (scoped_call _ _ _ _ _ _ _ _ (or_intror(ex_intro _ ret eq_refl)) Tail) as
(vs & pc' & ls' & sh' & m & v & last' & Args & Look' & M' & Tail' & _).
injection Args as <-.

rewrite <-C,<-Cu in FM;rewrite <-Gu in Fp.
destruct (mark_binding_return _ _ _ _ _ _ _ _ _ FM Fp Look' M') as (Gv & Cv & ->).
destruct (scoped_call _ _ _ _ _ _ _ _ (or_intror(ex_intro _ ret eq_refl)) Tail') as
(vs & pc'' & ls'' & sh'' & e & z & last'' & Args & Look'' & Alloc & Rest & _).
injection Args as <-.
unfold lookup_code in Look'';change (code (set_var _ _ _)) with (code v) in Look'';rewrite Cv,Cu,C,scratch_lookup_sized in Look''.
destruct (_ && _)%bool in Look'';[|discriminate Look''];injection Look'' as <- <- <-.
apply (scratch_sized_return (n2w 280) _ _ _) in Alloc;[|exact (eq_trans Cv (eq_trans Cu C))|reflexivity].
destruct Alloc as (p & low & S0 & F0 & Above & Room & -> & _).
cbn [set_var set_locals globals dec_clock set_clock] in S0,F0;rewrite Gv,Gu in S0;rewrite Gv in F0;rewrite Sp in S0;rewrite Fp in F0;injection S0 as <-;injection F0 as <-.
specialize (Room Order);change (w2n(scratch_base (n2w 280) sp)+280<=w2n sp) in Room.
exists (scratch_base (n2w 280) sp);split.
- eapply (returns_binding_sound _ _ frame_constructor_returns_allocation);[|exact Rest].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- split;[|exact Room];split;[lia|split;[lia|]].
unfold scratch_base;change (n2w 0-n2w 8:word 64)%w with ((UINT_MAXw:word 64) << 3)%w;rewrite <-align_bitwise_and;apply aligned_align.
Qed.


Lemma frame_gas_slot_access {F} (s:state 64 F) parent :
mapped s -> frame_record parent ->
forall i,List.In i [64;72;192] -> memaddrs s (parent+n2w i)%w.
Proof.
intros [_ D] (Low & Hi & Al) i I;rewrite D.
assert (Bounds:i<=192 /\ i mod 8=0) by (destruct I as [<-|[<-|[<-|[]]]];split;vm_compute;congruence).
change (2952790016<=w2n parent) in Low;change (w2n parent+280<=2965299200) in Hi.
apply aligned_iff in Al;change (w2n parent mod 8=0) in Al.
pose proof (frame_slot_offset parent i ltac:(change (dimword 64) with 18446744073709551616;lia)) as Addr.
unfold ordinaryDomain;apply pan_globalsProof.in_addresses;exists ((w2n parent+i-sourceBase)/8);split.
- change ((parent+n2w i)%w=(n2w sourceBase+n2w ((w2n parent+i-sourceBase)/8)*n2w 8)%w).
rewrite word_mul_n2w,word_add_n2w;rewrite <-(n2w_w2n (parent+n2w i)%w) at 1;rewrite Addr;f_equal;unfold sourceBase;lia.
- change ((w2n parent+i-2701131776)/8<3888119741);lia.
Qed.

Definition frame_open_tail:=match function_body guestFn_frame_open with
| Dec _ _ _ (DecCall _ _ _ _ tail)=>tail | _=>panLang.Skip end.
Example checked_open_return:returns_binding (strlit "child") frame_open_tail=true.
Proof. vm_compute;reflexivity. Qed.
Theorem frame_open_separation {F} (s t:state 64 F) parent fp sp ret :
code s=guest_table -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) ->
FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->
scratchStart<=w2n fp -> w2n fp<=w2n sp -> w2n sp<=w2n parent ->
frame_record parent -> evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\ frame_record child /\ w2n child+280<=w2n sp /\ separate_child parent child.
Proof.
intros C Ev Fp Sp Low Order Live Parent E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (pv & last & P & Body & _).
change (FLOOKUP (globals s) (strlit "ev")=Some pv) in P;rewrite Ev in P;injection P as <-.
destruct (scoped_call _ _ _ _ _ _ _ _ (or_intror(ex_intro _ ret eq_refl)) Body)
as (vs & p & ls & sh & value & u & z & Args & Look & New & Tail & _).
assert (Fn:FLOOKUP guest_table (strlit "frame_new")=Some([(strlit "msg",One)],(function_body guestFn_frame_new,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;cbn [set_var set_locals code] in Look;rewrite C,Fn in Look;destruct (_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
assert (Hi:w2n sp<=scratchEnd) by (destruct Parent as (_ & Cap & _);lia).
lazymatch type of New with evaluate(_,?st)=_=>set (entry:=st) in New end.
destruct (frame_new_record entry u fp sp value C Fp Sp Low Order Hi New) as (child & -> & Record & Gap).
exists child;split.
- eapply (returns_binding_sound _ _ checked_open_return);[|exact Tail];unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- split;[exact Record|split;[exact Gap|apply records_separate;try assumption;lia]].
Qed.
End Qzde.

Module Qzdf.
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
Import Qz1 Qz3 Qz5 Qzd0 Qz67 Qz4d.
Import Qzde.
Open Scope N_scope.

(** Declarations and call bindings propagate only the continuation's return.
    A loop may return a value from any iteration. *)
Fixpoint all_returns (test:exp 64->bool) (p:prog 64) :=
match p with
| panLang.Return e=>test e
| Dec _ _ _ b|DecCall _ _ _ _ b|While _ b=>all_returns test b
| If _ a b|Seq a b=>all_returns test a && all_returns test b
| Assign _ _ _|Store _ _|Call (Some(_,None)) _ _|Raise _ _|Skip=>true
| _=>false end.
Definition return_spec {F} (post:panSem.v 64->Prop) (p:prog 64) :=
forall (s t:state 64 F) v,evaluate(p,s)=(Some(panSem.Return v),t) -> post v.
Lemma while_return_spec {F} post g b : @return_spec F post b -> @return_spec F post (While g b).
Proof.
intros Body st;remember (clock st) as fuel;revert st Heqfuel.
induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> t v E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]| | ]|];try discriminate E;destruct (negb _);[|discriminate E].
destruct (clock s=?0) eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct (evaluate(b,dec_clock s)) as [r u] eqn:B.
pose proof (evaluate_clock _ _ _ _ B) as K;cbn [clock dec_clock set_clock] in K.
destruct r as [[]|];try discriminate E;
first [exact (IH (clock u) ltac:(lia) u eq_refl t v E)|injection E as -> ->;eapply Body;exact B].
Qed.
Lemma all_returns_sound {F} test post :
(forall e,test e=true -> forall (s:state 64 F) v,eval s e=Some v -> post v) ->
forall p,all_returns test p=true -> @return_spec F post p.
Proof.
intros Good p;induction p;cbn [all_returns];intros Q;try discriminate Q;
try solve [apply while_return_spec,IHp,Q].
all:intros st t ret E.
- rewrite evaluate_eqn in E;discriminate.
- destruct (returned_decl _ _ _ _ _ _ _ E) as (val & u & _ & Body & _);eapply IHp; eassumption.
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval _ _) in E;try discriminate;destruct (is_valid_value _ _ _ _) in E;discriminate.
- exfalso;exact (frame_statement_exit (Store _ _) eq_refl _ _ _ E).
- apply Bool.andb_true_iff in Q as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p1,st)) as [[r|] u] eqn:L;[injection E as -> ->;eapply IHp1|eapply IHp2];eassumption.
- apply Bool.andb_true_iff in Q as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval st e) as [[[w]| | ]|];try discriminate;destruct (negb _) in E;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as [[dest [handler|]]|];try discriminate Q;exfalso;exact (frame_statement_exit (Call (Some(dest,None)) _ _) eq_refl _ _ _ E).
- destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & val & z & u & _ & _ & _ & Body & _);eapply IHp;eassumption.
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (FLOOKUP _ _),(eval st e);try discriminate;destruct (_ && _)%bool;discriminate.
- apply (Good _ Q st);apply returned_expression in E;exact E.
Qed.

Definition zero_middle e :=
match e:exp 64 with panLang.RStruct [_;Const w;_]=>bool_decide(w=n2w 0) | _=>false end.
Theorem intrinsic_state_zero {F} : @return_spec F
(fun v=>exists a b,v=panSem.RStruct [a;ValWord(n2w 0);b]) (function_body guestFn_calculate_intrinsic_cost).
Proof.
eapply (all_returns_sound zero_middle);[|reflexivity].
intros e Q s v E;destruct e;try discriminate Q.
destruct l as [|a l];[discriminate|];destruct l as [|m l];[discriminate|].
destruct m;try discriminate Q.
destruct l as [|b [|c rest]];try discriminate Q.
cbn [zero_middle] in Q;apply bool_decide_spec in Q;subst.
cbn [eval extra.OPT_MMAP] in E;destruct (eval s a),(eval s b);try discriminate;injection E as <-;eauto.
Qed.

Import Qz8c Qz4c Qz5c Qz89 Qz76 Qz56 Qz55.
Definition intrinsic_reads := fold_left read_grant (map strlit
["count_tokens_in_data";"u256_is_zero";"memeq";"calculate_intrinsic_cost"]) no_reads.
Lemma intrinsic_reads_sound {F} : @preserves_call F (strlit "calculate_intrinsic_cost").
Proof.
assert (Env:@read_env F intrinsic_reads) by
(exact (fold_property read_grant (@read_env F) (@read_grant_sound F) _ _ (@no_reads_sound F))).
apply Env;vm_compute;reflexivity.
Qed.
Lemma optional_guard {F} test g tag arg q (s t:state 64 F) v :
evaluate(Seq (If test (If g (Raise tag arg) Skip) Skip) q,s)=(Some(panSem.Return v),t) ->
evaluate(q,s)=(Some(panSem.Return v),t).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn (If test _ _));
cbn [evaluate_body];destruct (eval s test) as [[[x]| | ]|];try discriminate.
destruct (negb _);[|rewrite (evaluate_eqn Skip);auto].
rewrite (evaluate_eqn (If g _ _));cbn [evaluate_body];destruct (eval s g) as [[[y]| | ]|];try discriminate.
destruct (negb _);[|rewrite (evaluate_eqn Skip);auto].
rewrite (evaluate_eqn (Raise _ _));cbn [evaluate_body];destruct (FLOOKUP _ _),(eval s arg);try discriminate;destruct (_ && _)%bool;discriminate.
Qed.

Definition intrinsic_tuple (regular floor:word 64) :=
panSem.RStruct [ValWord regular;ValWord(n2w 0);ValWord floor].
Theorem validate_gas_terms {F} (s t:state 64 F) ret :
code s=guest_table ->
evaluate(function_body guestFn_validate_transaction,s)=(Some(panSem.Return ret),t) ->
exists gas regular floor,
eval s (panLang.Load One (increment (strlit "tx") (n2w 144)))=Some(ValWord gas) /\
ret=intrinsic_tuple regular floor /\ w2n gas<=4294967295 /\
w2n regular<=N.min (w2n gas) 16777216 /\ w2n floor<=N.min (w2n gas) 16777216.
Proof.
intros C E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & p & ls & sh & ic & z & last & _ & L & Call & Body & _).
assert (D:FLOOKUP guest_table (strlit "calculate_intrinsic_cost")=Some
([(strlit "tx",One);(strlit "sender",One)],(function_body guestFn_calculate_intrinsic_cost,Comb[One;One;One])))
by (vm_compute;reflexivity).
rewrite C in L;pose proof (intrinsic_reads_sound _ _ _ _ L (set_locals ls (dec_clock s)) _ _ C Call) as Frame;
unfold memory_globals in Frame;injection Frame as M _.
pose proof (proj1 (evaluate_invariants _ _ _ _ Call)) as Dom.
unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
destruct (intrinsic_state_zero _ _ _ Call) as (a & b & ->).
destruct (returned_decl _ _ _ _ _ _ _ Body) as (gv & last1 & Read & Guards & _).
destruct (after_raise_guard _ _ _ _ _ _ _ Guards) as (Gas & I).
destruct (after_raise_guard _ _ _ _ _ _ _ I) as (Intrinsic & J).
destruct (after_raise_guard _ _ _ _ _ _ _ J) as (Floor & K).
apply optional_guard in K.
destruct (after_raise_guard _ _ _ _ _ _ _ K) as (LimitI & K1).
destruct (after_raise_guard _ _ _ _ _ _ _ K1) as (LimitF & K2).
destruct (cmp_lower_false _ _ _ Gas) as (maxgas & gas & [= <-] & G & Bg).
destruct (cmp_lower_false _ _ _ LimitI) as (mi & regular & [= <-] & Reg & Br).
destruct (cmp_lower_false _ _ _ LimitF) as (mf & floor & [= <-] & Fl & Bf).
cbn [eval set_var set_locals locals] in G,Reg,Fl;rewrite !FLOOKUP_UPDATE in G,Reg,Fl.
injection G as ->;injection Reg as ->;injection Fl as ->.
destruct (cmp_lower_false _ _ _ Intrinsic) as (g1 & sum & G1 & Sum & SI).
destruct (cmp_lower_false _ _ _ Floor) as (g2 & fl & G2 & F2 & FI).
cbn [eval extra.OPT_MMAP set_var set_locals locals] in G1,Sum,G2,F2;
rewrite !FLOOKUP_UPDATE in G1,Sum,G2,F2;injection G1 as <-;injection G2 as <-;injection F2 as <-.
change (Some(ValWord(regular+(n2w 0+n2w 0))%w)=Some(ValWord sum)) in Sum.
rewrite !(proj1 WORD_ADD_0) in Sum;injection Sum as <-.
destruct (returned_decl _ _ _ _ _ _ _ K2) as (nonce & u & _ & N & _).
destruct (returned_bind_state _ _ _ _ _ _ _ _ N) as (vs & pc & lc & rt & fits & uz & endst & _ & _ & _ & Checks & _).
destruct (after_raise_guard _ _ _ _ _ _ _ Checks) as (_ & N1).
destruct (after_raise_guard _ _ _ _ _ _ _ N1) as (_ & End).
apply returned_expression in End;cbn [eval locals set_var set_locals] in End;rewrite !FLOOKUP_UPDATE in End;injection End as <-.
exists gas,regular,floor;split.
{ unfold increment;cbn [eval extra.OPT_MMAP set_var set_locals locals memory memaddrs structs mem_load mem_load_f is_wf_shape] in Read|-*.
rewrite FLOOKUP_UPDATE in Read;change (memaddrs z=memaddrs s) in Dom;rewrite Dom,M in Read;exact Read. }
change (w2n gas<=4294967295) in Bg;change (w2n regular<=16777216) in Br;change (w2n floor<=16777216) in Bf.
split;[reflexivity|lia].
Qed.
End Qzdf.
