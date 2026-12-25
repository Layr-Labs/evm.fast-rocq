From Candidate Require Import ProofBatch0000 ProofBatch0006 ProofBatch0009 ProofBatch0008 ProofBatch0003 ProofBatch0005 ProofBatch0004 ProofBatch0002 ProofBatch0001 ProofBatch0007.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words byte alignment.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.backend Require backend_common wordLang.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.semantics Require ast.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.semantics.proofs Require semanticsProps.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.

Module Qz140.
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
Import Qzda.
Local Opaque evaluate.
Import Qzdb Qz5 Qz13f.
Definition six a b c d e f:=packed [a;b;c;d;e;f].
Definition six_shape:=Comb [One;One;One;One;One;One].
Definition seven_shape:=Comb [One;One;One;One;One;One;One].
Definition bls_prime:=six (n2w 13402431016077863595) (n2w 2210141511517208575) (n2w 7435674573564081700)
(n2w 7239337960414712511) (n2w 5412103778470702295) (n2w 1873798617647539866).
Local Opaque guest_table.
Lemma lookup_sixes name body sh a b c d e f i j k l m n :
FLOOKUP guest_table name=Some([(strlit "a",six_shape);(strlit "b",six_shape)],(body,sh)) ->
lookup_code guest_table name [six a b c d e f;six i j k l m n]=
Some(body,(pair_args (strlit "a") (strlit "b") (six a b c d e f) (six i j k l m n),sh)).
Proof.
intro L;unfold lookup_code;rewrite L.
match goal with |- context[bool_decide ?P]=>assert (T:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite T end.
reflexivity.
Qed.
Definition six_or_timeout (res:option(result 64)):=res=Some TimeOut \/ exists a b c d e f,res=Some(panSem.Return(six a b c d e f)).
Definition seven_shift key:exp 64:=panLang.RStruct (List.map (mixed_digit key) [0;1;2;3;4;5]).
Lemma seven_shift_value {F} (s:state 64 F) key a b c d e f k :
holds_limbs s key [a;b;c;d;e;f;k] -> exists i j l m n o,eval s (seven_shift key)=Some(six i j l m n o).
Proof.
unfold holds_limbs;intro H;cbn [seven_shift List.map mixed_digit shr_digit digit_expr eval extra.OPT_MMAP];rewrite H;do 6 eexists;reflexivity.
Qed.
Definition bls_half_tail:=match function_body guestFn_bls_fp_half_can with Seq _ tail=>tail|_=>panLang.Skip end.
Lemma bls_half_odd_total {F} (s:state 64 F) a b c d e f :
code s=guest_table -> holds_limbs s (strlit "x") [a;b;c;d;e;f] ->
six_or_timeout (fst(evaluate(bls_half_tail,s))).
Proof.
intros C X;unfold holds_limbs in X;change (FLOOKUP (locals s) (strlit "x")=Some(six a b c d e f)) in X.
unfold bls_half_tail;cbn [function_body guestFn_bls_fp_half_can body].
rewrite evaluate_eqn;cbn [evaluate_body eval extra.OPT_MMAP];rewrite X,C.
assert (Decl:FLOOKUP guest_table (strlit "bls_fp_add_raw")=Some([(strlit "a",six_shape);(strlit "b",six_shape)],(function_body guestFn_bls_fp_add_raw,seven_shape))) by (vm_compute;reflexivity).
assert (Look:lookup_code guest_table (strlit "bls_fp_add_raw") [six a b c d e f;bls_prime]=Some(function_body guestFn_bls_fp_add_raw,(pair_args (strlit "a") (strlit "b") (six a b c d e f) bls_prime,seven_shape))) by (apply lookup_sixes,Decl).
cbn [option.OPTION_BIND];match goal with |- context[lookup_code guest_table _ ?vs]=>change vs with [six a b c d e f;bls_prime] end;rewrite Look.
destruct (clock s=?0);[left;reflexivity|];rewrite fix_clock_evaluate.
set (entry:=set_locals (pair_args (strlit "a") (strlit "b") (six a b c d e f) bls_prime) (dec_clock s)).
assert (A:holds_limbs entry (strlit "a") [a;b;c;d;e;f]) by
(unfold entry,holds_limbs,pair_args;cbn [locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert (B:FLOOKUP (locals entry) (strlit "b")=Some bls_prime) by (unfold entry,pair_args;cbn [locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct (bls_add_raw_returns entry _ _ _ _ _ _ _ _ _ _ _ _ A B) as (i & j & k & l & m & n & carry & R).
destruct (evaluate(function_body guestFn_bls_fp_add_raw,entry)) as [ret u] eqn:Run;cbn [fst] in R;subst ret.
match goal with |- context[andb ?x ?y]=>change x with (bool_decide(seven_shape=seven_shape));change y with (bool_decide(seven_shape=seven_shape)) end.
assert (Shape:bool_decide(seven_shape=seven_shape)=true) by (apply bool_decide_spec;reflexivity).
rewrite Shape;cbn [andb].
set (st:=set_var (strlit "s") (packed [i;j;k;l;m;n;carry]) (set_locals (locals s) u)).
assert (S:holds_limbs st (strlit "s") [i;j;k;l;m;n;carry]) by
(unfold holds_limbs,st;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite (evaluate_eqn (panLang.Return _));cbn [evaluate_body];match goal with |- context[eval st ?body]=>change body with (seven_shift (strlit "s")) end.
destruct (seven_shift_value _ _ _ _ _ _ _ _ _ S) as (u0 & u1 & u2 & u3 & u4 & u5 & Shift);rewrite Shift;right;do 6 eexists;reflexivity.
Qed.
Definition shift_six_call key:=panLang.Call None (strlit "bls_fp_shr1") [Var Local key]:prog 64.
Lemma shift_six_total {F} (s:state 64 F) key a b c d e f :
code s=guest_table -> holds_limbs s key [a;b;c;d;e;f] ->
let res:=fst(evaluate(shift_six_call key,s)) in
res=Some TimeOut \/ res=Some(panSem.Return(packed (half_limbs [a;b;c;d;e;f]))).
Proof.
intros C X;unfold shift_six_call;rewrite evaluate_eqn;cbn [evaluate_body eval extra.OPT_MMAP];unfold holds_limbs in X;rewrite X,C.
assert (D:FLOOKUP guest_table (strlit "bls_fp_shr1")=Some([(strlit "x",six_shape)],(function_body guestFn_bls_fp_shr1,six_shape))) by (vm_compute;reflexivity).
assert (L:lookup_code guest_table (strlit "bls_fp_shr1") [six a b c d e f]=Some(function_body guestFn_bls_fp_shr1,(FEMPTY |+ (strlit "x",six a b c d e f),six_shape))).
{ unfold lookup_code;rewrite D;match goal with |- context[bool_decide ?P]=>assert (T:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite T end;reflexivity. }
cbn [option.OPTION_BIND];change (panSem.RStruct(List.map ValWord [a;b;c;d;e;f])) with (six a b c d e f);rewrite L;destruct (clock s=?0);[left;reflexivity|];rewrite !fix_clock_evaluate.
set (st:=set_locals (FEMPTY |+ (strlit "x",six a b c d e f)) (dec_clock s)).
assert (V:holds_limbs st (strlit "x") [a;b;c;d;e;f]) by (unfold holds_limbs,st;cbn [locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
change (function_body guestFn_bls_fp_shr1) with (panLang.Return bls_shift_expression).
rewrite (evaluate_eqn (panLang.Return _));cbn [evaluate_body];rewrite (guest_bls_shift _ _ _ _ _ _ _ V).
change (shape_of (panSem.RStruct (List.map ValWord (half_limbs [a;b;c;d;e;f])))) with six_shape.
change (size_of_sh_with_ctxt (structs st) six_shape) with 6.
assert (Sh:bool_decide(six_shape=six_shape)=true) by (apply bool_decide_spec;reflexivity).
change (6<=?32) with true;cbn iota;change (shape_of (panSem.RStruct (List.map ValWord (half_limbs [a;b;c;d;e;f])))) with six_shape;rewrite Sh;right;reflexivity.
Qed.
Theorem bls_half_total {F} (s:state 64 F) a b c d e f :
code s=guest_table -> holds_limbs s (strlit "x") [a;b;c;d;e;f] ->
six_or_timeout (fst(evaluate(function_body guestFn_bls_fp_half_can,s))).
Proof.
intros C X;change (six_or_timeout(fst(evaluate(Seq (If (half_guard(strlit "x")) (shift_six_call(strlit "x")) panLang.Skip) bls_half_tail,s)))).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _));cbn [evaluate_body].
assert (G:exists w,eval s (half_guard(strlit "x"))=Some(ValWord w)).
{ unfold holds_limbs in X;cbn [half_guard digit_expr eval extra.OPT_MMAP];rewrite X;eexists;reflexivity. }
destruct G as [w G];rewrite G;cbn [ValWord];destruct (negb _).
- pose proof (shift_six_total s _ _ _ _ _ _ _ C X) as Half;destruct (evaluate(shift_six_call (strlit "x"),s)) as [res u];cbn [fst] in Half.
destruct Half as [->| ->];[left;reflexivity|right;do 6 eexists;reflexivity].
- rewrite (evaluate_eqn panLang.Skip);exact (bls_half_odd_total _ _ _ _ _ _ _ C X).
Qed.
End Qz140.

Module Qz141.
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
Import Qzda.
Local Opaque evaluate.
Import Qzdb Qz5 Qz13f.
Import Qz140.
Local Opaque guest_table evaluate.
Definition six_words (v0:v 64):=exists a b c d e f,v0=six a b c d e f.
Definition has_six {F} (s:state 64 F) key:=exists a b c d e f,holds_limbs s key [a;b;c;d;e;f].
Definition unary_update key fn:prog 64:=panLang.Call (Some(Some(Local,key),None)) fn [Var Local key].
Lemma unary_six_update {F} (s t:state 64 F) key fn p a b c d e f out (post:v 64->Prop) :
code s=guest_table -> FLOOKUP guest_table fn=Some([(strlit "x",six_shape)],(p,six_shape)) ->
holds_limbs s key [a;b;c;d;e;f] ->
(forall st:state 64 F,code st=guest_table -> holds_limbs st (strlit "x") [a;b;c;d;e;f] ->
let res:=fst(evaluate(p,st)) in res=Some TimeOut \/ exists v0,res=Some(panSem.Return v0) /\ six_words v0 /\ post v0) ->
evaluate(unary_update key fn,s)=(out,t) -> out<>Some TimeOut ->
out=None /\ exists v0,locals t=locals s |+ (key,v0) /\ post v0.
Proof.
intros Code D A spec E nt;unfold holds_limbs in A;change (FLOOKUP(locals s) key=Some(six a b c d e f)) in A.
unfold unary_update in E;rewrite evaluate_eqn in E;cbn [evaluate_body eval extra.OPT_MMAP] in E;rewrite A,Code in E.
assert (L:lookup_code guest_table fn [six a b c d e f]=Some(p,(FEMPTY |+ (strlit "x",six a b c d e f),six_shape))).
{ unfold lookup_code;rewrite D;match goal with |- context[bool_decide ?P]=>assert (T:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite T end;reflexivity. }
cbn [option.OPTION_BIND] in E;rewrite L in E.
destruct (clock s=?0);[injection E as <- _;contradiction|];rewrite fix_clock_evaluate in E.
set (st:=set_locals (FEMPTY |+ (strlit "x",six a b c d e f)) (dec_clock s)).
assert (X:holds_limbs st (strlit "x") [a;b;c;d;e;f]) by (unfold st,holds_limbs;cbn [locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
specialize (spec st Code X).
match type of E with context[evaluate(p,?entry)]=>change entry with st in E end.
destruct (evaluate(p,st)) as [r u];cbn [fst] in spec;destruct spec as [->|(v0 & -> & (i & j & k & l & m & n & ->) & Post)];[injection E as <- _;contradiction|].
assert (S:bool_decide(shape_of (six i j k l m n)=six_shape)=true) by (apply bool_decide_spec;reflexivity).
assert (V:is_valid_value s Local key (six i j k l m n)=true) by (unfold is_valid_value;cbn [lookup_kvar];rewrite A;apply bool_decide_spec;reflexivity).
rewrite S,V in E;injection E as <- <-;split;[reflexivity|exists (six i j k l m n);split;[reflexivity|exact Post]].
Qed.
Definition bls_half_body key aux:=Seq (unary_update key (strlit "bls_fp_shr1")) (unary_update aux (strlit "bls_fp_half_can")).
Lemma bls_half_iteration {F} (s t:state 64 F) key aux a b c d e f out :
key<>aux -> code s=guest_table -> holds_limbs s key [a;b;c;d;e;f] -> has_six s aux ->
evaluate(bls_half_body key aux,s)=(out,t) -> out<>Some TimeOut ->
out=None /\ holds_limbs t key (half_limbs [a;b;c;d;e;f]) /\ has_six t aux /\
forall z,z<>key -> z<>aux -> FLOOKUP(locals t) z=FLOOKUP(locals s) z.
Proof.
intros Diff Code X (i & j & k & l & m & n & Aux) E nt.
unfold bls_half_body in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(unary_update key (strlit "bls_fp_shr1"),s)) as [r u] eqn:Run.
assert (Nr:r<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
assert (D:FLOOKUP guest_table (strlit "bls_fp_shr1")=Some([(strlit "x",six_shape)],(function_body guestFn_bls_fp_shr1,six_shape))) by (vm_compute;reflexivity).
destruct (unary_six_update s u key _ _ a b c d e f r (fun v=>v=packed(half_limbs [a;b;c;d;e;f])) Code D X) as (-> & v & Lu & ->);[|exact Run|exact Nr|].
{ intros st Cs V;change (function_body guestFn_bls_fp_shr1) with (panLang.Return bls_shift_expression).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite (guest_bls_shift _ _ _ _ _ _ _ V).
right;eexists;split;[reflexivity|split;[do 6 eexists;reflexivity|reflexivity]]. }
assert (Cu:code u=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ Run) Code).
assert (Au:holds_limbs u aux [i;j;k;l;m;n]) by (unfold holds_limbs;rewrite Lu,FLOOKUP_UPDATE;destruct (decide _);congruence || exact Aux).
assert (H:FLOOKUP guest_table (strlit "bls_fp_half_can")=Some([(strlit "x",six_shape)],(function_body guestFn_bls_fp_half_can,six_shape))) by (vm_compute;reflexivity).
destruct (unary_six_update u t aux _ _ i j k l m n out six_words Cu H Au) as (-> & v & Lt & i' & j' & k' & l' & m' & n' & ->);[|exact E|exact nt|].
{ intros st Cs V;destruct (bls_half_total _ _ _ _ _ _ _ Cs V) as [Z|(p & q & h & g & x & y & Ret)];[left;exact Z|right;eexists;split;[exact Ret|split;do 6 eexists;reflexivity]]. }
split;[reflexivity|];split.
- unfold holds_limbs;rewrite Lt,Lu,!FLOOKUP_UPDATE;repeat destruct (decide _);congruence || reflexivity.
- split;[exists i',j',k',l',m',n';unfold holds_limbs;rewrite Lt,FLOOKUP_UPDATE;destruct (decide _);congruence || reflexivity|].
intros z K A;rewrite Lt,Lu,!FLOOKUP_UPDATE;destruct (decide _);[congruence|destruct (decide _);congruence].
Qed.
End Qz141.

Module Qz142.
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
Import Qzda.
Local Opaque evaluate.
Import Qzdb Qz5 Qz13f.
Import Qz140.
Local Opaque guest_table evaluate.
Import Qz141 Qzdd.
Definition seven_words (v0:v 64):=exists a b c d e f k,v0=packed[a;b;c;d;e;f;k].
Definition low_six key:exp 64:=panLang.RStruct(List.map (digit_expr key) [0;1;2;3;4;5]).
Lemma low_six_eval {F} (s:state 64 F) key a b c d e f k :
holds_limbs s key [a;b;c;d;e;f;k] -> eval s (low_six key)=Some(six a b c d e f).
Proof. unfold holds_limbs;intro H;cbn [eval low_six List.map extra.OPT_MMAP digit_expr];rewrite H;reflexivity. Qed.
Ltac seven_rows d st t w E :=
let Q:=fresh in pose proof (row_result_sound (function_body d) eq_refl st t w E) as Q;
cbn [function_body d body] in Q;fold zero_pair in Q;
do 6 (let lo:=fresh "lo" in let hi:=fresh "hi" in apply returned_row in Q;destruct Q as (lo & hi & Q));
cbn [row_result eval extra.OPT_MMAP row_post set_var set_locals locals] in Q;
rewrite !FLOOKUP_UPDATE in Q;injection Q as <-;do 7 eexists;reflexivity.
Lemma raw_seven {F} (s t:state 64 F) d w :
(d=guestFn_bls_fp_sub_raw \/ d=guestFn_bls_fp_add_raw) ->
evaluate(function_body d,s)=(Some(panSem.Return w),t) -> seven_words w.
Proof. intros [->| ->] E;[seven_rows guestFn_bls_fp_sub_raw s t w E|seven_rows guestFn_bls_fp_add_raw s t w E]. Qed.
Lemma lookup_actual table (f:mlstring) (args:list(v 64)) p (ls:fmap mlstring (v 64)) (sh:panLang.shape) params (body:prog 64) shape :
FLOOKUP table f=Some(params,(body,shape)) -> lookup_code table f args=Some(p,(ls,sh)) -> p=body.
Proof. intros D;unfold lookup_code;rewrite D;destruct (_ && _)%bool;[intros [= -> _ _];reflexivity|discriminate]. Qed.
Lemma guest_raw_seven {F} (s t:state 64 F) d f (args:list(v 64)) p ls sh w :
(d=guestFn_bls_fp_sub_raw /\ f=strlit "bls_fp_sub_raw" \/ d=guestFn_bls_fp_add_raw /\ f=strlit "bls_fp_add_raw") ->
lookup_code guest_table f args=Some(p,(ls,sh)) ->
evaluate(p,s)=(Some(panSem.Return w),t) -> seven_words w.
Proof.
intros Choice L E;assert (D:FLOOKUP guest_table f=Some([(strlit "a",six_shape);(strlit "b",six_shape)],(function_body d,seven_shape))) by (destruct Choice as [[-> ->]|[-> ->]];vm_compute;reflexivity).
rewrite (lookup_actual _ _ _ _ _ _ _ _ _ D L) in E;apply (raw_seven s t d w);[tauto|exact E].
Qed.
Lemma bls_sub_six {F} (s t:state 64 F) w : code s=guest_table ->
evaluate(function_body guestFn_bls_fp_sub,s)=(Some(panSem.Return w),t) -> six_words w.
Proof.
intros C Run;cbn [function_body guestFn_bls_fp_sub body] in Run.
destruct (scoped_call _ _ _ _ _ _ _ _ (or_intror (ex_intro _ w eq_refl)) Run)
as (args & p & ls & sh & raw & u & last & A & L & Sub & Tail & End).
rewrite C in L;destruct (guest_raw_seven _ _ _ _ _ _ _ _ _ (or_introl (conj eq_refl eq_refl)) L Sub)
as (a & b & c & d & e & f & k & ->).
set (entry:=set_var (strlit "d") (packed [a;b;c;d;e;f;k]) (set_locals (locals s) u)) in *.
assert (V:holds_limbs entry (strlit "d") [a;b;c;d;e;f;k]) by
(unfold entry,holds_limbs;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;match type of Tail with context[eval entry ?x]=>change x with (low_six (strlit "d")) in Tail end.
rewrite (low_six_eval _ _ _ _ _ _ _ _ _ V) in Tail;destruct (bool_decide _) in Tail;[|discriminate Tail].
match type of Tail with context[evaluate(Seq _ _,?st)]=>set (mid:=st) in * end.
match type of Tail with context[evaluate(?q,mid)]=>destruct (evaluate(q,mid)) as [res final] eqn:SeqRun end;injection Tail as -> _;rename SeqRun into Tail.
rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Tail;cbn [evaluate_body] in Tail.
destruct (eval mid _) as [[[z]| | ]|];try discriminate Tail.
destruct (negb _) in Tail.
- rewrite (evaluate_eqn (panLang.Return _)) in Tail;cbn [evaluate_body eval] in Tail.
assert (T:FLOOKUP(locals mid)(strlit "t")=Some(six a b c d e f)) by (unfold mid;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite T in Tail;destruct (_<=?_) in Tail;[injection Tail as <- _;do 6 eexists;reflexivity|discriminate Tail].
- rewrite (evaluate_eqn panLang.Skip) in Tail.
destruct (scoped_call _ _ _ _ _ _ _ _ (or_intror (ex_intro _ w eq_refl)) Tail)
as (args' & p' & ls' & sh' & sum & u' & last' & A' & L' & Add & Ret & End').
assert (Cm:code mid=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ Sub) C).
rewrite Cm in L';destruct (guest_raw_seven _ _ _ _ _ _ _ _ _ (or_intror (conj eq_refl eq_refl)) L' Add)
as (i & j & h & l & m & n & carry & ->).
set (exit_:=set_var (strlit "s") (packed[i;j;h;l;m;n;carry]) (set_locals (locals mid) u')) in *.
assert (S:holds_limbs exit_ (strlit "s") [i;j;h;l;m;n;carry]) by (unfold exit_,holds_limbs;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Ret;cbn [evaluate_body] in Ret;match type of Ret with context[eval exit_ ?x]=>change x with (low_six (strlit "s")) in Ret end.
rewrite (low_six_eval _ _ _ _ _ _ _ _ _ S) in Ret;destruct (_<=?_) in Ret;[injection Ret as <- _;do 6 eexists;reflexivity|discriminate Ret].
Qed.
End Qz142.

Module Qz143.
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
Import Qzdd Qz101 Qz108 Qzd5.
Import Qz109 Qz102.
Import Qz10a Qzc Qz7f Qzcb Qzb6 Qzd7.
Local Opaque evaluate guest_table.
Import Qz120 Qz13a Qzc8 Qzc7 Qz76.
Import Qzc9 Qzcf Qz80.
Import Qz13d.
Import Qz13e Qzb5 Qzcd Qzce Qz11 Qz42 Qz13.
Fixpoint prefix_length (p:prog 64) : nat := match p with
| Dec _ _ _ (Seq (While _ _) _) => O
| Dec _ _ _ q | DecCall _ _ _ _ q | Seq _ q => S (prefix_length q)
| _ => O end.
Fixpoint suffix_at depth (p:prog 64) := match depth with
| O=>p | S k=>match p with Dec _ _ _ q|DecCall _ _ _ _ q|Seq _ q=>suffix_at k q|_=>p end end.
Fixpoint prefix_price c depth (p:prog 64) : option N := match depth with
| O=>Some 0 | S k=>match p with
| Dec _ _ e q=>prefix_grade (1+operand_steps e) (prefix_price c k q)
| DecCall _ _ f _ q=>prefix_grade (statement_steps p) (sum_grades (c f) (prefix_price c k q))
| Seq a q=>prefix_grade 1 (sum_grades (normal_quote c a) (prefix_price c k q))
| _=>None end end.
Lemma prefix_price_sound {F} c : @normal_env F c -> forall depth p n,
prefix_price c depth p=Some n -> forall m,@fine_budget F statement_steps (suffix_at depth p) m ->
@fine_budget F statement_steps p (n+m).
Proof.
intros env depth;induction depth as [|depth IH];intros p n Q m tail;[injection Q as <-;exact tail|].
destruct p;cbn [prefix_price] in Q;try discriminate Q;cbn [suffix_at] in tail.
- destruct (prefix_price c depth p) as [j|] eqn:J;[|discriminate Q];injection Q as <-.
intros st r t k M E ok W.
eapply N.le_trans;[apply (fine_decl_at m0 s e p st t r k (j+m));[|exact E|exact ok|exact W]|change ((1+operand_steps e)+(j+m)<=(1+operand_steps e+j)+m);lia].
intros v V u o h;exact (IH p j J m tail (set_var m0 v st) o u h M).
- destruct (normal_quote c p1) as [a|] eqn:A,(prefix_price c depth p2) as [b|] eqn:B;try discriminate Q.
change (Some(1+(a+b))=Some n) in Q;injection Q as <-.
intros st r t k M E ok W;eapply N.le_trans;[refine (sequence_work_at p1 p2 a (b+m) st M _ (IH p2 b B m tail) r t k E ok W)|change (1+(a+(b+m))<=1+(a+b)+m);lia].
intros o u h;exact (normal_quote_sound c env _ _ A st o u h M).
- destruct (c _) as [a|] eqn:A,(prefix_price c depth p) as [b|] eqn:B;try discriminate Q.
injection Q as <-;intros st r t k M E ok W;eapply N.le_trans;[refine (declaration_call_work_at _ _ _ _ p a (b+m) st (fun _=>True) M _ _ r t k E ok W)|lia].
+ intros ps pc rt ls L;split;[|auto];intros o u h;exact (env _ _ _ _ _ L A (set_locals ls (dec_clock st)) o u h M).
+ intros u ls Mu _ o z h;exact (IH p b B m tail (set_locals ls u) o z h Mu).
Qed.
Definition miller_body:=function_body guestFn_bn254_miller_raw.
Definition miller_depth:=prefix_length miller_body.
Definition miller_region:=suffix_at miller_depth miller_body.
Definition miller_loop_parts:=match miller_region with
| Dec _ _ _ (Seq (While _ (Seq _ rest)) tail)=>(rest,tail)
| _=>(panLang.Skip,panLang.Skip) end.
Definition miller_key:=strlit "i".
Definition miller_prices:=let c:=normal_lookup miller_seed in
(prefix_price c miller_depth miller_body,normal_quote c (Seq (subtract_one miller_key) (fst miller_loop_parts)),normal_quote c (snd miller_loop_parts)).
Example checked_miller_prices : miller_prices=(Some 2490310462783528675460,Some 4087471791454312847289541034237381046874968,Some 1729314988692209284054435833330452422928999).
Proof. vm_compute;reflexivity. Qed.
Definition miller_literal_work:=263327509641768231510587552334985622951602674.
Local Opaque normal_quote prefix_price bn_table normal_lookup.
Theorem miller_literal_bound {F}: @fine_budget F statement_steps miller_body miller_literal_work.
Proof.
pose proof (f_equal (fun v:option N*option N*option N=>fst(fst v)) checked_miller_prices) as P.
pose proof (f_equal (fun v:option N*option N*option N=>snd(fst v)) checked_miller_prices) as B.
pose proof (f_equal (@snd (option N*option N) (option N)) checked_miller_prices) as T.
change (prefix_price (normal_lookup miller_seed) miller_depth miller_body=Some 2490310462783528675460) in P.
assert (env:@normal_env F (normal_lookup miller_seed)) by
(apply (fold_property add_with_ticks (fun t=>@normal_env F (normal_lookup t)) (@add_with_ticks_sound F)),bn_table_sound).
apply (@prefix_price_sound F _ env miller_depth miller_body _ P (2+(1+((4+(4+4087471791454312847289541034237381046874968)*64)+1729314988692209284054435833330452422928999)))).
change (@fine_budget F statement_steps
(Dec miller_key One (panLang.Const(n2w 64)) (Seq (While (positive_guard miller_key) (Seq (subtract_one miller_key) (fst miller_loop_parts))) (snd miller_loop_parts))) (2+(1+((4+(4+4087471791454312847289541034237381046874968)*64)+1729314988692209284054435833330452422928999)))).
apply (literal_down_work miller_key One (n2w 64) (fst miller_loop_parts) (snd miller_loop_parts) 4087471791454312847289541034237381046874968 1729314988692209284054435833330452422928999).
- vm_compute;reflexivity.
- exact (normal_quote_sound _ env _ _ B).
- exact (normal_quote_sound _ env _ _ T).
Qed.
Definition pairing_table:=miller_table |+ (strlit "bn254_miller_raw",miller_literal_work).
Local Opaque miller_table.
Theorem pairing_table_sound {F} : @normal_env F (normal_lookup pairing_table).
Proof.
apply (put_body_bound miller_table (strlit "bn254_miller_raw")
(List.map (fun k=>(strlit k,One)) ["fnum";"fden";"Q";"P"]) miller_body One miller_literal_work).
- exact miller_table_sound.
- unfold miller_body. vm_compute;reflexivity.
- exact miller_literal_bound.
Qed.
End Qz143.

Module Qz144.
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
Import Qz100 Qzda.
Local Opaque evaluate.
Import lemmas.
Import Qz109 Qz101 Qz10a Qz100 Qz10b Qzdd Qzdb Qz1.
Import SourceSemantics.
Import Qz5.
Local Opaque guest_table.
Import asm.

Import Qz10c Qz109 Qzdd.
Definition small_word v bound:=exists w:word 64,v=ValWord w /\ w2n w<=bound.
Lemma bit_lookup_range {F} (s t:state 64 F) args p ls sh v : code s=guest_table ->
lookup_code (code s) (strlit "bit_length64") args=Some(p,(ls,sh)) ->
evaluate(p,set_locals ls (dec_clock s))=(Some(panSem.Return v),t) -> small_word v 64.
Proof.
intros C L E;unfold lookup_code in L;rewrite C in L.
assert (D:FLOOKUP guest_table (strlit "bit_length64")=Some([(nx,One)],(function_body guestFn_bit_length64,One))) by (vm_compute;reflexivity).
rewrite D in L.
match type of L with context[if ?chk then _ else _]=>destruct chk eqn:Check in L end;[|discriminate L].
injection L as P LS Sh;subst p ls sh.
apply Bool.andb_true_iff in Check as [_ Check];apply bool_decide_spec in Check.
destruct args as [|x [|y more]];try solve [inversion Check|inversion Check;subst;match goal with H:list.LIST_REL _ [] (_::_) |- _ => inversion H end].
inversion Check as [|a b xs ys Fe R];subst;cbn in Fe;destruct x as [[x]| | ];try discriminate Fe.
refine (bit_length_range _ _ x _ _ E).
change (FLOOKUP (FEMPTY |+ (nx,ValWord x)) nx=Some(ValWord x));rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Definition length_add key offset:prog 64:=panLang.Return(Op Add [panLang.Const(n2w offset);Var Local key]).
Definition length_branch key e offset:=DecCall key One (strlit "bit_length64") [e] (length_add key offset).
Lemma length_branch_bound {F} key e offset (s t:state 64 F) r:code s=guest_table -> offset<=192 ->
evaluate(length_branch key e offset,s)=(r,t) -> r<>None /\ (forall v,r=Some(panSem.Return v) -> small_word v 256).
Proof.
intros C Cap E;split.
- intro Z;subst r;destruct (scoped_call _ _ _ _ _ _ _ _ (or_introl eq_refl) E) as (args & p & ls & sh & ret & u & last & A & L & Run & Tail & End).
unfold length_add in Tail;rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;destruct (eval _ _) in Tail;[destruct (_<=?_) in Tail|];discriminate.
- intros v ->;destruct (scoped_call _ _ _ _ _ _ _ _ (or_intror (ex_intro _ v eq_refl)) E) as (args & p & ls & sh & ret & u & last & A & L & Run & Tail & End).
destruct (bit_lookup_range _ _ _ _ _ _ _ C L Run) as (w & -> & Small).
unfold length_add in Tail;rewrite evaluate_eqn in Tail;cbn [evaluate_body eval extra.OPT_MMAP set_var set_locals locals] in Tail;rewrite FLOOKUP_UPDATE in Tail;destruct (decide (key=key));[|congruence].
change ((Some(panSem.Return(ValWord(n2w offset+(w+n2w 0))%w)),empty_locals (set_var key (ValWord w) (set_locals (locals s) u)))=(Some(panSem.Return v),last)) in Tail.
injection Tail as <- _;eexists;split;[reflexivity|rewrite (proj1 WORD_ADD_0);unfold word_add;rewrite !w2n_n2w;change (dimword 64) with 18446744073709551616;rewrite !N.mod_small by lia;lia].
Qed.
Definition length_case key e offset tail:=Seq (If (Cmp NotEqual e (panLang.Const(n2w 0))) (length_branch key e offset) panLang.Skip) tail.
Lemma length_case_bound {F} key e offset tail (s t:state 64 F) v :
code s=guest_table -> offset<=192 ->
(evaluate(tail,s)=(Some(panSem.Return v),t) -> small_word v 256) ->
evaluate(length_case key e offset tail,s)=(Some(panSem.Return v),t) -> small_word v 256.
Proof.
intros C Cap Next E;unfold length_case in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E.
destruct (eval s (Cmp NotEqual _ _)) as [[[w]| | ]|];try discriminate E;destruct (negb _) in E.
- destruct (evaluate(length_branch key e offset,s)) as [out u] eqn:B;destruct (length_branch_bound _ _ _ _ _ _ C Cap B) as [NZ Post].
destruct out as [r|];[injection E as -> _;exact (Post _ eq_refl)|contradiction].
- rewrite (evaluate_eqn panLang.Skip) in E;exact (Next E).
Qed.
Lemma tail_bit_bound {F} e (s t:state 64 F) v : code s=guest_table ->
evaluate(panLang.Call None (strlit "bit_length64") [e],s)=(Some(panSem.Return v),t) -> small_word v 256.
Proof.
intros C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (extra.OPT_MMAP _ _) as [args|];[|discriminate].
destruct (lookup_code _ _ _) as [[p [ls sh]]|] eqn:L;[|discriminate];destruct (clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct (evaluate(p,set_locals ls (dec_clock s))) as [[r|] u] eqn:Run;try destruct r;try discriminate E.
destruct (negb _) in E;[discriminate|];injection E as -> _.
destruct (bit_lookup_range s u args p ls sh v C L Run) as (w & -> & W);exists w;split;[reflexivity|lia].
Qed.
Theorem u256_bit_length_bound {F} (s t:state 64 F) v : code s=guest_table ->
evaluate(function_body guestFn_u256_bit_length,s)=(Some(panSem.Return v),t) -> small_word v 256.
Proof.
intro C;let field:=fun k=>constr:(digit_expr (strlit "a") k) in
let d3:=field constr:(3) in let d2:=field constr:(2) in let d1:=field constr:(1) in let d0:=field constr:(0) in
change (function_body guestFn_u256_bit_length) with (length_case (strlit "n3") d3 192
(length_case (strlit "n2") d2 128 (length_case (strlit "n1") d1 64 (panLang.Call None (strlit "bit_length64") [d0])))).
do 3 (apply length_case_bound;[exact C|lia|]);apply tail_bit_bound,C.
Qed.
End Qz144.

Module Qz145.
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
Import Qzdd Qz101 Qz108 Qzd5.
Import Qz109 Qz102.
Import Qz10a Qzc Qz7f Qzcb Qzb6 Qzd7.
Local Opaque evaluate guest_table.
Import Qz13a Qzc8 Qzc7 Qz76.
Import Qzc9 Qzcf Qz80.
Import Qz13d.
Import Qz13e Qzce Qz11 Qz42 Qz13.
Import Qz142 Qzdb Qz143 Qz144 Qz2 Qz26 Qz1 Qz7f Qzc Qz10 Qzb5 Qzcd Qz120 Qz18.
Import lemmas.
Import asm.
Definition scalar_guard:=Cmp Lower (Var Local(strlit "i")) (Var Local(strlit "len")):exp 64.
Definition mul_body:=function_body guestFn_ecp_mul.
Definition mul_region:=suffix_at 6 mul_body.
Definition mul_loop_parts:=match mul_region with DecCall _ _ _ _ (Dec _ _ _ (Seq (While _ b) tail))=>(b,tail)|_=>(panLang.Skip,panLang.Skip) end.
Definition mul_loop:=While scalar_guard (fst mul_loop_parts).
Lemma scalar_loop_budget {F} b price (len:word 64):
nested_stride (strlit "i") b=Some 1 -> nested_stride (strlit "len") b=Some 0 ->
@fine_budget F statement_steps b price -> w2n len<=256 ->
let loop:=While scalar_guard b in forall (s:state 64 F),mapped s ->has_word s (strlit "len") len ->
Qzcb.work_at s loop (statement_steps loop+(statement_steps loop+price)*256).
Proof.
intros I L Pay Cap loop s M H r t k E ok W.
set (rank:=fun st:state 64 F=>w2n len-ordered_index w2n st (strlit "i")).
eapply N.le_trans with (m:=statement_steps loop+(statement_steps loop+price)*rank s).
- eapply (ranked_fine_work statement_steps scalar_guard b (fun st j=>mapped st /\ has_word st (strlit "len") len /\ j=rank st) price);[|exact (conj M (conj H eq_refl))|exact E|exact ok|exact W].
intros st j v z u (Map & Len & ->) G NZ Clock Run nt;split;[intro h;exact (Pay (dec_clock st) _ _ h Map Run nt)|].
destruct (lower_true _ _ _ _ G NZ) as (w & upper & Wi & Lu & Lt).
change (eval st (Var Local(strlit "len"))=Some(ValWord upper)) in Lu;cbn [eval] in Lu;unfold has_word in Len;rewrite Len in Lu;injection Lu as <-.
assert (P:0<rank st) by (unfold rank;rewrite (ordered_index_word _ _ _ _ Wi);lia).
destruct z as [z|];[destruct z|];try exact P.
1:{ pose proof (nested_stride_sound _ _ _ I (dec_clock st) w Wi) as Bad;rewrite Run in Bad;contradiction. }
pose proof (nested_stride_sound _ _ _ I (dec_clock st) w Wi) as New;
pose proof (nested_stride_sound _ _ _ L (dec_clock st) len Len) as Keep;rewrite Run in New,Keep;rewrite (proj1 WORD_ADD_0) in Keep;
exists (rank u);split;[unfold rank;rewrite (ordered_index_word _ _ _ _ Wi),(ordered_index_word _ _ _ _ New);unfold word_add;rewrite w2n_n2w;change (w2n(n2w 1:word 64)) with 1;rewrite N.mod_small by (change (w2n w+1<18446744073709551616);lia);lia|split;[exact (mapped_preserved _ _ _ _ Run Map)|auto]].
- apply N.add_le_mono_l,N.mul_le_mono_l;unfold rank;lia.
Qed.
Definition mul_quotes c:=(prefix_price c 6 mul_body,c (strlit "u256_bit_length"),normal_quote c (fst mul_loop_parts),normal_quote c (snd mul_loop_parts)).
Definition mul_price c:=match mul_quotes c with (Some pre,Some call,Some each,Some tail)=>
let loop:=statement_steps mul_loop in Some(pre+(statement_steps mul_region+(call+(2+(1+((loop+(loop+each)*256)+tail))))))|_=>None end.
Lemma mul_price_sound {F} c n:@normal_env F c -> mul_price c=Some n -> @fine_budget F statement_steps mul_body n.
Proof.
intros env;unfold mul_price,mul_quotes;destruct (prefix_price c 6 mul_body) as [pre|] eqn:P;[|discriminate]. destruct (c (strlit "u256_bit_length")) as [call|] eqn:C;[|discriminate]. destruct (normal_quote c (fst mul_loop_parts)) as [each|] eqn:B;[|discriminate]. destruct (normal_quote c (snd mul_loop_parts)) as [tail|] eqn:T;[|discriminate].
intros [= <-];apply (@prefix_price_sound F _ env 6 mul_body _ P).
intros s r t k M;change (suffix_at 6 mul_body) with (DecCall (strlit "len") One (strlit "u256_bit_length") [Var Local(strlit "n")] (Dec (strlit "i") One (panLang.Const(n2w 0)) (Seq mul_loop (snd mul_loop_parts)))).
refine (scoped_cost s _ _ _ _ _ call _ M _ r t k).
intros args p ls sh A L entry;assert (D:FLOOKUP guest_table (strlit "u256_bit_length")=Some([(strlit "a",quad_shape)],(function_body guestFn_u256_bit_length,One))) by (vm_compute;reflexivity).
rewrite (proj1 M) in L;pose proof (lookup_actual _ _ _ _ _ _ _ _ _ D L) as Eq;subst p.
split;[intros o u h;exact (env _ _ _ _ _ D C entry o u h M)|].
intros v u Run;destruct (u256_bit_length_bound entry u v (proj1 M) Run) as (len & -> & Cap).
set (st:=set_var (strlit "len") (ValWord len) (set_locals (locals s) u)).
intros o z h U good H;refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ U good H);intros i Init last out j;injection Init as <-.
set (mid:=set_var (strlit "i") (ValWord(n2w 0)) st).
assert (Mm:mapped mid) by exact (mapped_preserved _ entry u _ Run M).
apply (sequence_work_at mul_loop (snd mul_loop_parts) _ tail mid Mm);[|exact (@normal_quote_sound F _ env _ _ T)].
apply (scalar_loop_budget (fst mul_loop_parts) each len eq_refl eq_refl (@normal_quote_sound F _ env _ _ B) Cap mid Mm).
unfold mid,st,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Definition scalar_mul_work:=523196389306152043533814837175263885871348626.
Example checked_scalar_work:mul_price (normal_lookup miller_seed)=Some scalar_mul_work.
Proof. vm_compute;reflexivity. Qed.
Definition scalar_table:=pairing_table |+ (strlit "ecp_mul",scalar_mul_work).
Local Opaque mul_price normal_quote normal_lookup bn_table miller_table.
Lemma scalar_table_sound {F}:@normal_env F (normal_lookup scalar_table).
Proof.
assert (D:FLOOKUP guest_table (strlit "ecp_mul")=Some([(strlit "fld",One);(strlit "out",One);(strlit "pt",One);(strlit "n",quad_shape)],(mul_body,One))) by (vm_compute;reflexivity).
assert (Env:@normal_env F (normal_lookup miller_seed)) by (apply (fold_property add_with_ticks (fun m=>@normal_env F (normal_lookup m)) (@add_with_ticks_sound F)),bn_table_sound).
exact (@put_body_bound F pairing_table _ _ _ _ _ pairing_table_sound D (@mul_price_sound F _ _ Env checked_scalar_work)).
Qed.
End Qz145.

Module Qz146.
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
Import Qz139 Qz145 Qzcf Qz80 Qz7f Qzc Qz10 Qzcb Qz18 Qzc7 Qzf0.





Definition division_context {F} (s:state 64 F) dst src qbase n lead inverse :=
mapped s /\ has_word s (strlit "r0") dst /\ has_word s (strlit "r1") src /\ has_word s (strlit "q") qbase /\
has_word s (strlit "d1") (n2w n) /\ FLOOKUP(locals s)(strlit "linv")=Some inverse /\
slot_number s src n lead /\ reduced_array s dst /\ reduced_array s src /\ accessible_coefficients s dst.
Definition division_index {F} (s:state 64 F) dst fuel :=
(fuel=0 /\ has_word s (strlit "d0") (n2w 0-n2w 1)%w) \/
exists d,d<13 /\ fuel=d+1 /\ has_word s (strlit "d0") (n2w d) /\ zero_suffix s dst (d+1).
Lemma division_guard_taken {F} (s:state 64 F) dst fuel n flag : n<13 -> division_index s dst fuel ->
has_word s (strlit "d1") (n2w n) -> eval s division_guard=Some(ValWord flag) -> flag<>n2w 0 ->
exists d, n<=d<13 /\ fuel=d+1 /\ has_word s (strlit "d0") (n2w d) /\ zero_suffix s dst (d+1).
Proof.
intros Nn Pos Nw G NZ;cbn [division_guard eval] in G;rewrite Nw in G.
destruct Pos as [(_ & Dw)|(d & D & Rank & Dw & High)];rewrite Dw in G;cbn [ValWord word_cmp] in G;rewrite word_lt_Zs in G.
- change (Zs (n2w 0-n2w 1:word 64)%w) with (-1)%Z in G.
unfold Zs in G;rewrite w2n_n2w,N.mod_small in G by (change (n<18446744073709551616);lia).
destruct (N.leb_spec (INT_MIN 64) n);[change (9223372036854775808<=n) in H;lia|].
destruct (Z.ltb_spec (-1) (Z.of_N n));[injection G as <-;contradiction|lia].
- unfold Zs in G;rewrite !w2n_n2w,!N.mod_small in G by (change (dimword 64) with 18446744073709551616;lia).
change (INT_MIN 64) with 9223372036854775808 in G;destruct (N.leb_spec 9223372036854775808 d);[lia|];destruct (N.leb_spec 9223372036854775808 n);[lia|].
destruct (Z.ltb_spec (Z.of_N d) (Z.of_N n));[injection G as <-;contradiction|exists d;repeat split;assumption || lia].
Qed.
End Qz146.

Module Qz147.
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
Import Qz139 Qz145 Qzcf Qz80 Qz7f Qzc Qz10 Qzcb Qz18 Qzc7 Qzf0.
Import Qz146 Qz12f Qzcd Qz11.
Import Qz123.
Definition submul_bounded_quote:=option_map (fun body=>let g:=statement_steps submul_while in
2+(1+((g+(g+body)*13)+2))) (normal_quote (normal_lookup fq_count_table) (snd submul_loop)).
Lemma bounded_submul_loop {F} (s:state 64 F) n body :
@fine_budget F statement_steps (snd submul_loop) body -> mapped s ->
has_word s (strlit "db") (n2w n) -> has_word s (strlit "i") (n2w 0) -> n<13 ->
Qzcb.work_at s submul_while
(statement_steps submul_while+(statement_steps submul_while+body)*13).
Proof.
intros Paid M Db I Cap r t k E Nt W.
set (P:=fun (st:state 64 F) fuel=>mapped st /\ has_word st (strlit "db") (n2w n) /\
exists i,i<=n+1 /\ has_word st (strlit "i") (n2w i) /\ fuel=n+1-i).
eapply N.le_trans with (m:=statement_steps submul_while+(statement_steps submul_while+body)*(n+1));[|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
eapply (ranked_fine_work statement_steps (fst submul_loop) (snd submul_loop) P body);[|split;[exact M|split;[exact Db|exists 0;repeat split;assumption || lia]]|exact E|exact Nt|exact W].
intros st fuel flag out u (Ms & D & i & Room & Id & ->) G NZ Live Run Good.
rewrite (submul_guard_value st n i D Id Cap ltac:(lia)) in G;destruct (N.leb_spec i n) as [Active|Over];[|injection G as <-;contradiction].
split;[intros h H;exact (Paid (dec_clock st) out u h Ms Run Good H)|].
destruct out as [res|];[destruct res;try lia;exfalso;exact (falls_through_sound (snd submul_loop) eq_refl (dec_clock st) u _ Run)|].
exists (n+1-(i+1));split;[lia|split;[exact(mapped_preserved _ _ _ _ Run Ms)|]].
split;[unfold has_word;rewrite (framed_sound (strlit "db") (snd submul_loop) eq_refl _ _ _ Run Logic.I);exact D|].
exists (i+1);split;[lia|split;[|reflexivity]].
pose proof(nested_stride_sound (strlit "i") (snd submul_loop) 1 eq_refl (dec_clock st) (n2w i) Id) as Next;rewrite Run in Next;rewrite <-word_add_n2w;exact Next.
Qed.
Theorem bounded_submul_work {F} (s:state 64 F) n price : submul_bounded_quote=Some price ->
mapped s -> has_word s (strlit "db") (n2w n) -> n<13 ->
Qzcb.work_at s (function_body guestFn_fq_poly_submul) price.
Proof.
unfold submul_bounded_quote;destruct (normal_quote _ _) as [b|] eqn:B;[|discriminate];intros [= <-] M Db Cap.
set (cost:=statement_steps submul_while+(statement_steps submul_while+b)*13).
refine (checked_declare (strlit "i") One (panLang.Const(n2w 0)) (Seq submul_while (panLang.Return(panLang.Const(n2w 0)))) s (1+(cost+2)) _).
intros v [= <-] _;apply sequence_work_at;[exact M| |].
- apply (bounded_submul_loop (set_var (strlit "i") (ValWord(n2w 0)) s) n b (@normal_quote_sound F _ fq_count_table_sound _ b B) M);[| |exact Cap];unfold has_word;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity.
- exact (@normal_quote_sound F no_prices empty_prices_sound (panLang.Return(panLang.Const(n2w 0))) 2 eq_refl).
Qed.
Example checked_bounded_submul:submul_bounded_quote=Some 44027.
Proof. vm_compute;reflexivity. Qed.
Lemma discard_call_work {F} (s:state 64 F) f args price :
(forall vs p ls sh,extra.OPT_MMAP(eval s) args=Some vs -> lookup_code (code s) f vs=Some(p,(ls,sh)) ->
Qzcb.work_at (set_locals ls (dec_clock s)) p price) ->
let call:prog 64:=panLang.Call(Some(None,None)) f args in Qzcb.work_at s call (statement_steps call+price).
Proof.
intros Bound call r t k E Nt W;unfold call in E,W;rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A;[|injection W as <-;change (statement_steps call+0<=statement_steps call+price);lia].
destruct (lookup_code _ _ _) as [[p [ls sh]]|] eqn:L;[|injection W as <-;change (statement_steps call+0<=statement_steps call+price);lia];destruct (clock s=?0);[injection W as <-;change (statement_steps call+0<=statement_steps call+price);lia|].
rewrite fix_clock_evaluate in E;set (entry:=set_locals ls (dec_clock s)) in *.
destruct (evaluate(p,entry)) as [out u] eqn:R;assert (Ok:out<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct (source_work_total statement_steps p entry) as [h H];rewrite H in W.
pose proof(Bound _ _ _ _ eq_refl L out u h R Ok H) as Cost.
destruct out as [res|];[destruct res|];injection W as <-;change (statement_steps call+(h+0)<=statement_steps call+price);lia.
Qed.
Lemma submul_site_work {F} (s:state 64 F) n : mapped s -> n<13 -> has_word s (strlit "d1") (n2w n) ->
Qzcb.work_at s poly_submul_call (statement_steps poly_submul_call+44027).
Proof.
intros M Cap D1;apply discard_call_work;intros vs p ls sh A L.
cbn [extra.OPT_MMAP] in A.
change (eval s (Var Local(strlit "d1"))) with (FLOOKUP(locals s)(strlit "d1")) in A;rewrite D1 in A.
destruct (eval s (Var Local(strlit "r0"))), (eval s (Var Local(strlit "r1"))), (eval s (Var Local(strlit "cf"))), (eval s (Op Sub [Var Local(strlit "d0");Var Local(strlit "d1")]));try discriminate A;injection A as <-.
assert (D:FLOOKUP guest_table (strlit "fq_poly_submul")=Some([(strlit "a",One);(strlit "b",One);(strlit "q",quad_shape);(strlit "s",One);(strlit "db",One)],(function_body guestFn_fq_poly_submul,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
apply (bounded_submul_work _ n _ checked_bounded_submul);[exact M|reflexivity|exact Cap].
Qed.
End Qz147.

Module Qz148.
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
Fixpoint drop_declarations (n:nat) (p:prog 64) :=
match n,p with S k,Dec _ _ _ q=>drop_declarations k q | _,_=>p end.
Definition finish_dispatch :=
match drop_declarations 11 (function_body guestFn_finish_child) with
| Seq _ (Seq _ (Seq _ q))=>q|_=>panLang.Skip end.
Definition read_record i:=panLang.Load One (Qz1.increment (strlit "rec") (n2w i)).
Lemma record_value {F} (s:state 64 F) rec i w v :
has_word s (strlit "rec") rec -> gas_cell s rec i=panSem.Word w ->
eval s (read_record i)=Some v -> v=ValWord w.
Proof.
intros R M E;unfold read_record in E;cbn [eval] in E;rewrite (Qz1.increment_eval s _ _ _ R) in E.
cbn [ValWord mem_load mem_load_f is_wf_shape] in E;destruct (classical_dec _) in E;try discriminate E.
unfold gas_cell in M;rewrite M in E;injection E as <-;reflexivity.
Qed.
Lemma decl_return_memory {F} key sh e q (s t:state 64 F) v :
evaluate(Dec key sh e q,s)=(Some(panSem.Return v),t) ->
exists x u,eval s e=Some x /\ evaluate(q,set_var key x s)=(Some(panSem.Return v),u) /\ memory t=memory u.
Proof. intro E;destruct (returned_decl _ _ _ _ _ _ _ E) as (x & u & X & B & ->);exists x,u;auto. Qed.
Theorem finish_message_restore_refund {F} (s t:state 64 F) child rec parent previous kind msg ret :
FLOOKUP (globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP (globals s) (strlit "ev")=Some(ValWord child) ->
frame_link s rec parent previous kind msg -> kind<>n2w 2 ->
evaluate(function_body guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F),FLOOKUP (globals u) (strlit "ev")=Some(ValWord parent) /\
FLOOKUP (globals u) (strlit "cur_cont")=Some(ValWord previous) /\
has_word u (strlit "child") child /\ has_word u (strlit "kind") kind /\
has_word u (strlit "msg") msg /\ memory u=memory s /\
evaluate(finish_dispatch,u)=(Some(panSem.Return ret),last) /\ memory last=memory t /\
code u=code s /\ memaddrs u=memaddrs s /\
(forall flag,gas_cell s rec 64=panSem.Word flag -> has_word u (strlit "new_account_charged") flag).
Proof.
intros Rec Child (Parent & Prev & Kind & Msg) NotCreate E.
destruct (decl_return_memory _ _ _ _ _ _ _ E) as (r & z & R & Body & M0);change (FLOOKUP (globals s) (strlit "cur_cont")=Some r) in R;rewrite Rec in R;injection R as <-.
destruct (decl_return_memory _ _ _ _ _ _ _ Body) as (c & z' & C & Body' & M1);change (FLOOKUP (globals s) (strlit "ev")=Some c) in C;rewrite Child in C;injection C as <-.
assert (P0:gas_cell s rec 0=panSem.Word parent) by (unfold gas_cell;rewrite (proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell :=
let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct (decl_return_memory _ _ _ _ _ _ _ E) as (val & z & V & T & Mem);
lazymatch type of V with eval ?st _=Some _=>
let H:=fresh "record" in assert (H:has_word st (strlit "rec") rec) by
(unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof (record_value st rec i _ val H cell V) as Eq;subst val;clear H V
end;clear E;rename T into E.
restore_binding rec Body' 0 P0. restore_binding rec Body' 16 Kind. restore_binding rec Body' 40 Msg.
destruct (decl_return_memory _ _ _ _ _ _ _ Body') as (refund & rz & ReadRefund & RefundBody & RM).
assert (Refund:forall flag,gas_cell s rec 64=panSem.Word flag -> refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>
apply (record_value st rec 64 flag refund);[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund] end. }
clear Body';rename RefundBody into Body'.
do 5 (let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct (decl_return_memory _ _ _ _ _ _ _ Body') as (val & z & _ & T & Mem);clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set (entry:=st) in Body' end.
assert (Words:has_word entry (strlit "rec") rec /\ has_word entry (strlit "child") child /\
has_word entry (strlit "kind") kind /\ has_word entry (strlit "msg") msg /\ has_word entry (strlit "parent") parent)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as (Re & Ch & K & M & P).
rewrite evaluate_eqn in Body';cbn [evaluate_body] in Body';rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body';cbn [evaluate_body] in Body'.
assert (Skip:eval entry (Cmp Equal (Var Local(strlit "kind")) (Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn [eval];rewrite K;cbn [ValWord word_cmp];unfold bool_decide;destruct (decide _);congruence || reflexivity. }
rewrite Skip in Body';change (negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in Body';cbn iota in Body';rewrite (evaluate_eqn panLang.Skip) in Body'.
apply (set_frame_global _ _ _ entry _ _ _ P) in Body'.
set (pstate:=set_global (strlit "ev") (ValWord parent) entry) in *.
rewrite evaluate_eqn in Body';cbn [evaluate_body] in Body';rewrite fix_clock_evaluate,(evaluate_eqn (Assign _ _ _)) in Body';cbn [evaluate_body] in Body'.

lazymatch type of Body' with context [eval ?a ?e]=>destruct (eval a e) as [v|] eqn:Read in Body' end;[|discriminate Body'].
pose proof (record_value pstate rec 8 previous v Re Prev Read) as ->.
destruct (is_valid_value _ _ _ _) in Body';[|discriminate Body'].
lazymatch type of Body' with evaluate(_,?st)=(_,?last)=>exists st,last end.
cbn [set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;try congruence.
intros flag W;unfold has_word;cbn [set_kvar set_global set_globals locals];unfold pstate,entry;cbn [set_global set_globals set_var set_locals locals];rewrite !FLOOKUP_UPDATE;rewrite (Refund flag W);reflexivity.
Qed.
End Qz148.

Module Qz149.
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

Lemma frame_slot_read {F} (s:state 64 F) ev offset w :
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) ->
memaddrs s (ev+n2w offset)%w -> gas_cell s ev offset=panSem.Word w ->
eval s (frame_slot offset)=Some(ValWord w).
Proof.
intros G D M;unfold gas_cell in M;unfold frame_slot,gas_load;cbn [eval];rewrite (gas_address_eval s _ _ _ G).
cbn [ValWord mem_load mem_load_f is_wf_shape];destruct (classical_dec _);[rewrite M;reflexivity|contradiction].
Qed.
End Qz149.

Module Qz14a.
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
Import Qza1 Qzf Qz10 Qz11 Qz55.
Definition table_arg (i:N):exp 64:=panLang.Load One (Qz1.increment (strlit "t") (n2w i)).
Definition truncate_loop:=match function_body guestFn_htab_truncate with
| Dec _ _ _ (Seq loop _) =>loop | _=>panLang.Skip end.
Definition truncate_guard:=Cmp Lower (Var Local(strlit "n")) (table_arg 24).
Definition truncate_body:=match truncate_loop with While _ b=>b|_=>panLang.Skip end.
Lemma table_count_read {F} (s:state 64 F) tab current :
has_word s (strlit "t") tab -> memaddrs s (tab+n2w 24)%w ->
gas_cell s tab 24=panSem.Word current -> eval s (table_arg 24)=Some(ValWord current).
Proof.
intros T D M;unfold gas_cell in M;unfold table_arg;cbn [eval];rewrite (increment_eval _ _ _ _ T).
cbn [mem_load mem_load_f ValWord is_wf_shape];destruct (classical_dec _);[rewrite M;reflexivity|contradiction].
Qed.



Definition trunc_call (table_field count_field:N):prog 64 :=
Call (Some(None,None)) (strlit "htab_truncate") [child_gas_load table_field;child_gas_load count_field].
Definition saved_table {F} (s:state 64 F) child ti ni :=
exists tab saved current,gas_cell s child ti=panSem.Word tab /\ gas_cell s child ni=panSem.Word saved /\
gas_cell s tab 24=panSem.Word current /\ memaddrs s (tab+n2w 24)%w /\ w2n current<=w2n saved.
Lemma transfer_saved_table {F} (s t:state 64 F) child ti ni :
memory t=memory s -> memaddrs t=memaddrs s -> saved_table s child ti ni -> saved_table t child ti ni.
Proof. intros M D;unfold saved_table,gas_cell;rewrite M,D;auto. Qed.
End Qz14a.

Module Qz14b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Definition preserves_frame {F} p:=@preserves_observation F _ (fun s=>s) p.
Lemma frame_dec_read {F} key sh e p : @preserves_frame F p -> @preserves_frame F (Dec key sh e p).
Proof.
intros P s t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s e) as [v|];[destruct (bool_decide _)|];try (injection E as <- <-;reflexivity).
destruct (evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;exact (P (set_var key v s) u o C B).
Qed.
Lemma frame_seq_read {F} p q : @preserves_frame F p -> @preserves_frame F q -> @preserves_frame F (Seq p q).
Proof.
intros A B s t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p,s)) as [[out|] u] eqn:P;[injection E as <- <-;exact (A _ _ _ C P)|].
exact (eq_trans (B _ _ _ (eq_trans (evaluate_code_invariant _ _ _ _ P) C) E) (A _ _ _ C P)).
Qed.
Lemma frame_if_read {F} e p q : @preserves_frame F p -> @preserves_frame F q -> @preserves_frame F (If e p q).
Proof.
intros A B s t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s e) as [[[w]|xs|nm xs]|];try (injection E as <- <-;reflexivity).
destruct (negb _) in E;[exact (A _ _ _ C E)|exact (B _ _ _ C E)].
Qed.
Lemma frame_break_read {F}:@preserves_frame F panLang.Break.
Proof. intros s t r C E;rewrite evaluate_eqn in E;injection E as <- <-;reflexivity. Qed.
Lemma pure_frame {F} p:read_only (fun _=>false) p=true -> @preserves_frame F p.
Proof. intro Q;exact (@read_only_observation F (state 64 F) (fun s=>s) (fun _=>false) (fun _ bad=>False_rect _ (Bool.diff_false_true bad)) p Q). Qed.
Lemma leaf_preserves_frame {F}:@preserves_frame F (function_body guestFn_htab_find_leaf).
Proof. apply frame_dec_read,frame_dec_read,frame_dec_read,frame_seq_read;[|apply pure_frame;reflexivity].
refine (@while_preserves_observation F (state 64 F) (fun s=>s) _ _ _);apply frame_dec_read,frame_seq_read;[apply frame_if_read;[apply frame_break_read|]|];apply pure_frame;reflexivity. Qed.
Lemma comparison_preserves_frame {F}:@preserves_frame F (function_body guestFn_memeq).
Proof. apply pure_frame;reflexivity. Qed.
Fixpoint one_return (q:prog 64):bool:=match q with
| Seq a b | If _ a b=>one_return a && one_return b
| Dec _ _ _ b =>one_return b
| Store _ _ | Assign Local _ _ | panLang.Skip=>true
| panLang.Return (panLang.Const w)=>bool_decide(w=n2w 1)
| _=>false end.
Lemma only_one_returns {F} p:one_return p=true -> forall (s t:state 64 F) v,
evaluate(p,s)=(Some(panSem.Return v),t) -> v=ValWord(n2w 1).
Proof.
induction p;intros Q s' t' rv E;cbn [one_return] in Q;try discriminate Q;
try solve [exfalso;exact (frame_statement_exit _ eq_refl _ _ _ E)].
- rewrite evaluate_eqn in E;discriminate E.
- destruct (returned_decl _ _ _ _ _ _ _ E) as (x & u & V & Run & _);eapply IHp;eassumption.
- destruct v;try discriminate Q;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct (eval _ _) in E;try discriminate E;destruct (is_valid_value _ _ _ _) in E;discriminate E.
- exfalso;exact (frame_statement_exit (Store e e0) eq_refl _ _ _ E).
- apply Bool.andb_true_iff in Q as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p1,s')) as [[out|] u] eqn:Run;[injection E as -> ->;eapply IHp1|eapply IHp2];eassumption.
- apply Bool.andb_true_iff in Q as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s' e) as [[[w]|xs|nm xs]|];try discriminate E;destruct (negb _) in E;[eapply IHp1|eapply IHp2];eassumption.
- destruct e;try discriminate Q;apply bool_decide_spec in Q;subst;apply returned_expression in E;injection E as <-;reflexivity.
Qed.

Definition miss_frame {F} (p:prog 64):=forall (s t:state 64 F) v,code s=guest_table ->
evaluate(p,s)=(Some(panSem.Return v),t) -> v<>ValWord(n2w 1) -> state_frame t=state_frame s.
Lemma miss_decl {F} k sh e p : @miss_frame F p -> @miss_frame F (Dec k sh e p).
Proof.
intros P s t v C E Miss;destruct (returned_decl _ _ _ _ _ _ _ E) as (x & u & _ & Run & ->).
exact (P (set_var k x s) u v C Run Miss).
Qed.
Lemma miss_bind {F} key sh f args tail params body rt :
FLOOKUP guest_table f=Some(params,(body,rt)) -> @preserves_frame F body ->
@miss_frame F tail -> @miss_frame F (DecCall key sh f args tail).
Proof.
intros D Pure P s t v C E Miss.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & shape & rv & u & last & _ & L & B & Tail & ->).
unfold lookup_code in L;rewrite C,D in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Tail with evaluate(_,?st)=_=>set (entry:=st) in Tail end.
exact (eq_trans (P entry last v (eq_trans (evaluate_code_invariant _ _ _ _ B) C) Tail Miss)
(Pure (set_locals _ (dec_clock s)) u _ C B)).
Qed.
Lemma miss_prefix {F} p q:@preserves_frame F p -> @miss_frame F q -> @miss_frame F (Seq p q).
Proof.
intros Pure Q s t v C E Miss;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p,s)) as [[r|] u] eqn:B;[injection E as -> ->;exact (Pure _ _ _ C B)|].
exact (eq_trans (Q u t v (eq_trans (evaluate_code_invariant _ _ _ _ B) C) E Miss) (Pure s u _ C B)).
Qed.
Theorem unsuccessful_deletion_preserves_frame {F}:@miss_frame F (function_body guestFn_htab_del).
Proof.
apply miss_decl,miss_decl.
eapply miss_bind;[|apply leaf_preserves_frame|];[vm_compute;reflexivity|].
apply miss_prefix;[apply pure_frame;reflexivity|apply miss_decl].
eapply miss_bind;[|apply comparison_preserves_frame|];[vm_compute;reflexivity|].
apply miss_prefix;[apply pure_frame;reflexivity|].
intros s t v C E Miss;exfalso;apply Miss;eapply only_one_returns;[|exact E];vm_compute;reflexivity.
Qed.

Lemma undo_binding {F} key v (s u:state 64 F):
locals u=locals (set_var key v s) -> locals (leave_local s u key)=locals s.
Proof.
intro Eq;unfold leave_local;cbn [locals set_locals];rewrite Eq;apply fmap_eq_flookup;intro k.
rewrite FLOOKUP_pan_res_var_thm;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
repeat destruct (decide _);congruence.
Qed.
Lemma recover_clock {F} (s t:state 64 F):locals t=locals s -> state_frame t=state_frame s -> t=set_clock (clock t) s.
Proof. destruct s,t;cbn [panSem.locals panSem.clock state_frame set_locals set_clock];intros L H;injection H;intros;subst;reflexivity. Qed.
Definition deletion_call_at {F} (s t:state 64 F) rv:=exists (args:list (panSem.v 64)) ls sh (entry last:state 64 F),
lookup_code (code s) (strlit "htab_del") args=Some(function_body guestFn_htab_del,(ls,sh)) /\
state_frame entry=state_frame s /\ locals entry=ls /\
evaluate(function_body guestFn_htab_del,entry)=(Some(panSem.Return rv),last) /\ state_frame t=state_frame last /\ (forall tab,has_word s (strlit "t") tab -> has_word entry (strlit "t") tab).
Lemma actual_truncate_deletion {F} (s t:state 64 F):code s=guest_table ->
evaluate(truncate_body,s)=(None,t) ->
locals t=locals s /\ exists rv,deletion_call_at s t rv /\ (rv<>ValWord(n2w 1) -> t=set_clock (clock t) s).
Proof.
intros C E;destruct (normal_decl _ _ _ _ _ _ E) as (pos & u & _ & Tail & ->).
destruct (normal_decl _ _ _ _ _ _ Tail) as (leaf & z & _ & Call & ->).
lazymatch type of Call with evaluate(_,?q)=_=>set (arg_state:=q) in * end.
rewrite evaluate_eqn in Call;cbn [evaluate_body] in Call.
destruct (extra.OPT_MMAP _ _) as [args|] eqn:A in Call;try discriminate Call.
destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L in Call;try discriminate Call.
assert (Fn:FLOOKUP guest_table (strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_del,One))) by (vm_compute;reflexivity).
assert (Code:code arg_state=guest_table) by exact C.
pose proof L as Lookup;unfold lookup_code in Lookup;rewrite Code,Fn in Lookup;destruct (_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
destruct (clock arg_state=?0) in Call;try discriminate Call;rewrite fix_clock_evaluate in Call.
lazymatch type of Call with context [evaluate(?p,?st)]=>set (entry:=st) in *;destruct (evaluate(p,entry)) as [[r|] last] eqn:B in Call end;try discriminate Call.
destruct r;try discriminate Call;destruct (negb _) in Call;try discriminate Call;injection Call as <-.
lazymatch goal with |- locals ?t=locals s /\ _=>set (finish:=t) end.
assert (Loc:locals finish=locals s).
{ unfold finish;apply undo_binding with (v:=pos);apply undo_binding with (v:=leaf);reflexivity. }
split;[exact Loc|exists v;split].
- exists args,(locals entry),One,entry,last;repeat split;try exact B;try reflexivity;try exact L.
intros tab H;cbn [extra.OPT_MMAP] in A.
assert (Ta:FLOOKUP (locals arg_state) (strlit "t")=Some(ValWord tab)).
{ unfold arg_state;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact H. }
change (FLOOKUP (locals arg_state) (strlit "t")) with (eval arg_state (Var Local (strlit "t"))) in Ta.
rewrite Ta in A;cbn [option.OPTION_BIND Basics.compose] in A.
lazymatch type of A with context [eval arg_state ?k]=>destruct (eval arg_state k) eqn:Key in A end;[|discriminate A].
cbn [option.OPTION_BIND Basics.compose] in A;injection A as <-;reflexivity.
- intro Miss;apply recover_clock;[exact Loc|exact (unsuccessful_deletion_preserves_frame entry last v C B Miss)].
Qed.
Theorem truncate_back_edge_deletes {F} (s u t:state 64 F) r:
code s=guest_table -> Qzf.enters_loop truncate_guard s=true ->
evaluate(truncate_body,dec_clock s)=(None,u) -> evaluate(truncate_loop,s)=(r,t) -> r<>Some TimeOut ->
deletion_call_at (dec_clock s) u (ValWord(n2w 1)).
Proof.
intros C Guard Body Run Good;destruct (actual_truncate_deletion (dec_clock s) u C Body) as (_ & val & Site & Failed).
destruct (decide (val=ValWord(n2w 1))) as [->|Miss];[exact Site|].
specialize (Failed Miss);exfalso;apply Good.
unfold Qzf.enters_loop in Guard;destruct (eval s truncate_guard) as [[[w]|fs|name fs]|] eqn:G;try discriminate Guard.
apply Bool.andb_true_iff in Guard as [Take Clock];apply Bool.negb_true_iff in Clock.
assert (Next:evaluate(truncate_loop,u)=(r,t)).
{ change (evaluate(While truncate_guard truncate_body,s)=(r,t)) in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite G,Take,Clock,fix_clock_evaluate,Body in Run;exact Run. }
assert (Sm:clock u<clock s).
{ pose proof (evaluate_clock _ _ _ _ Body) as B;cbn [dec_clock set_clock clock] in B;apply N.eqb_neq in Clock;lia. }
assert (U:u=set_clock (clock u) s) by (rewrite Failed at 1;destruct s;reflexivity).
apply (clock_cycle truncate_loop s (clock u) r t Sm Run);rewrite <-U;exact Next.
Qed.
End Qz14b.

Module Qz14c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Definition count_stage:=site [nested;nested;nested;right_seq;nested;nested;right_seq;nested;nested]
(function_body guestFn_htab_del).
Definition count_shuffle:=match count_stage with Dec _ _ _ (Seq shuffle _) =>shuffle|_=>panLang.Skip end.
Definition delete_links:=match count_stage with Dec _ _ _ (Seq _ (Seq _ tail)) =>tail|_=>panLang.Skip end.
Definition count_rhs:exp 64:=Op Sub [table_arg 24;panLang.Const(n2w 1)].
Lemma count_site_shape:count_stage=Dec (strlit "count") One count_rhs
(Seq count_shuffle (Seq (panLang.Store (increment (strlit "t") (n2w 24)) (Var Local (strlit "count"))) delete_links)).
Proof. reflexivity. Qed.










Lemma frame_memory_eq {F} (s t:state 64 F):state_frame t=state_frame s -> memory t=memory s.
Proof. intro H;exact (f_equal (@memory 64 F) H). Qed.
End Qz14c.

Module Qz14d.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Definition root_test := match delete_links with Seq (If g _ _) _ => g | _=>panLang.Const(n2w 0) end.
Definition freed_leaf := match delete_links with Seq _ (Seq (panLang.Store a _) _) => a | _=>panLang.Const(n2w 0) end.
Definition nonroot_repair := match delete_links with Seq (If _ _ no) _=>no|_=>panLang.Skip end.
Definition release_leaf := match delete_links with Seq _ tail=>tail|_=>panLang.Skip end.
Lemma release_leaf_memory {F} (s t:state 64 F) tab leaf slot value :
has_word s (strlit "t") tab -> has_word s (strlit "leaf") leaf ->
eval s freed_leaf=Some(ValWord slot) ->
evaluate(release_leaf,s)=(Some(panSem.Return value),t) ->
forall x,x<>slot -> x<>(tab+n2w 72)%w -> memory t x=memory s x.
Proof.
intros T L A E x D H.
destruct (return_after_store _ _ _ _ _ _ E) as (u & Copy & Tail).
destruct (store_keeps_bindings _ _ _ _ Copy) as [Lu Gu].
assert (Tu:has_word u (strlit "t") tab) by (unfold has_word;rewrite Lu;exact T).
assert (Le:eval u (Var Local (strlit "leaf"))=Some(ValWord leaf)) by (cbn [eval];rewrite Lu;exact L).
destruct (single_store_tail _ _ _ _ _ _ _ _ (increment_eval u _ _ (n2w 72) Tu) Le Tail) as (z & _ & _ & Other & End).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_) in End;[injection End as _ Z;subst t|discriminate End].
change (memory z x=memory s x);rewrite Other by exact H;eapply copy_slot_other;[exact A|exact Copy|exact D].
Qed.
Theorem root_repair_count {F} (s t:state 64 F) tab leaf slot test value :
has_word s (strlit "t") tab -> has_word s (strlit "leaf") leaf ->
eval s freed_leaf=Some(ValWord slot) -> (tab+n2w 24)%w<>slot ->
eval s root_test=Some(ValWord test) -> negb (bool_decide(test=n2w 0))=true ->
evaluate(delete_links,s)=(Some(panSem.Return value),t) ->
gas_cell t tab 24=gas_cell s tab 24.
Proof.
intros T L A D G Yes E.
change (evaluate(Seq (If root_test (panLang.Store (increment (strlit "t") (n2w 56)) (panLang.Const(n2w 0))) nonroot_repair) release_leaf,s)=(Some(panSem.Return value),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E;rewrite G in E.
cbn [ValWord] in E;rewrite Yes in E.
destruct (evaluate(panLang.Store (increment (strlit "t") (n2w 56)) (panLang.Const(n2w 0)),s)) as [[r|] u] eqn:Put in E.
{ injection E as -> ->;exact (False_ind _ (falls_through_sound (panLang.Store (increment (strlit "t") (n2w 56)) (panLang.Const(n2w 0))) eq_refl _ _ _ Put)). }
destruct (store_keeps_bindings _ _ _ _ Put) as [Lu Gu].
assert (Tu:has_word u (strlit "t") tab) by (unfold has_word;rewrite Lu;exact T).
assert (Le:has_word u (strlit "leaf") leaf) by (unfold has_word;rewrite Lu;exact L).
assert (Au:eval u freed_leaf=Some(ValWord slot)) by (unfold freed_leaf in *;change (eval u (Op Add [Var Local (strlit "nodes");Panop Mul [Var Local (strlit "leaf");panLang.Const(n2w 32)];panLang.Const(n2w 0)])=Some(ValWord slot)) ;cbn [eval extra.OPT_MMAP] in *;rewrite Lu;exact A).
unfold gas_cell;rewrite (release_leaf_memory _ _ _ _ _ _ Tu Le Au E _ D) by frame_offsets.
destruct (stored_word _ _ _ _ _ _ (increment_eval s _ _ (n2w 56) T) (eq_refl:eval s (panLang.Const(n2w 0))=_) Put) as (_ & _ & Other);apply Other;frame_offsets.
Qed.
End Qz14d.

Module Qz14e.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Definition node_field_address key off : exp 64 :=
Op Add [Var Local (strlit "nodes");Panop Mul [Var Local key;panLang.Const(n2w 32)];panLang.Const off].
Definition node_field_word (nodes i off:word 64) := (nodes+(i*n2w 32+off))%w.
Lemma node_field_eval {F} (s:state 64 F) key nodes i off :
has_word s (strlit "nodes") nodes -> has_word s key i ->
eval s (node_field_address key off)=Some(ValWord(node_field_word nodes i off)).
Proof.
intros B I;unfold node_field_address;cbn [eval extra.OPT_MMAP];rewrite B,I.
change (Some(ValWord(nodes+(i*n2w 32+(off+n2w 0)))%w)=Some(ValWord(node_field_word nodes i off)));rewrite (proj1 WORD_ADD_0);reflexivity.
Qed.
Definition nodes_separate (tab nodes:word 64) cap :=
w2n tab+88<=dimword 64 /\ w2n nodes+(cap+1)*32<=dimword 64 /\
(w2n tab+88<=w2n nodes \/ w2n nodes+(cap+1)*32<=w2n tab).
Lemma bounded_node_field nodes i off cap :
w2n (nodes:word 64)+(cap+1)*32<=dimword 64 -> w2n i<=cap -> w2n off<32 ->
w2n(node_field_word nodes i off)=w2n nodes+w2n i*32+w2n off.
Proof.
intros Room I O;unfold node_field_word,word_add,word_mul;rewrite !w2n_n2w.
change (w2n(n2w 32:word 64)) with 32.
change (dimword 64) with 18446744073709551616 in *;repeat rewrite N.mod_small by lia;apply N.add_assoc.
Qed.
Lemma count_outside_nodes tab nodes cap i off :
nodes_separate tab nodes cap -> w2n i<=cap -> w2n off<32 ->
(tab+n2w 24)%w<>node_field_word nodes i off.
Proof.
intros (T & N & D) I O Eq;apply (f_equal w2n) in Eq;rewrite (bounded_node_field _ _ _ _ N I O) in Eq.
unfold word_add in Eq;rewrite w2n_n2w in Eq;change (w2n(n2w 24:word 64)) with 24 in Eq;change (dimword 64) with 18446744073709551616 in *;rewrite N.mod_small in Eq by lia;lia.
Qed.
End Qz14e.

Module Qz14f.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qz0.
Open Scope N_scope.

Import Qz1.

Import Qz2.
Import Ast.
Import string.

Import panProps.
Import Qz3 Qz5 Qz6 Qz4.

Import Qz7.
Import Qz8.


Import Qza Qz9 Qzb.
Local Opaque guest_table guestAst.



Import Qz15 Qz18 Qz1d Qz1c.
Import Qz14 Qz1e.
Import SourceSemantics.
Import HostMemory.
Import Qz1f.
Import ffi.
Import semanticsProps.
Local Opaque guest_table guestAst main_body startup_tree.

Import Qz20.
Import Qzc Qzf Qz21.

Import Qz22 Qz23.

Import Parameters.
Import Qz2d Qz16 Qz7f Qzc7.
Import pan_globalsProof.
Definition load_step {F} key (s:state 64 F) r t:= clock t=clock s /\
(repeats_loop r=true -> exists addr,memaddrs s addr /\ t=set_var key (panSem.Val (memory s addr)) s).
Lemma loaded_assignment {F} key a (s t:state 64 F) r :
evaluate(Assign Local key (panLang.Load One a),s)=(r,t) -> load_step key s r t.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body eval].
destruct (eval s a) as [[[addr]|fs|nm fs]|];try solve [intros [= <- <-];split;[reflexivity|discriminate]].
cbn [ValWord mem_load mem_load_f];destruct (is_wf_shape _ _) in *;try solve [intros [= <- <-];split;[reflexivity|discriminate]].
destruct (classical_dec _) as [D|];try solve [intros [= <- <-];split;[reflexivity|discriminate]].
destruct (is_valid_value _ _ _ _);intros [= <- <-];split;try reflexivity;try discriminate;intros _;exists addr;auto.
Qed.
Lemma loaded_choice {F} key g l h (s t:state 64 F) r :
evaluate(If g (Assign Local key (panLang.Load One l)) (Assign Local key (panLang.Load One h)),s)=(r,t) ->
load_step key s r t.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct (eval s g) as [[[w]|fs|nm fs]|];try solve [intros [= <- <-];split;[reflexivity|discriminate]].
destruct (negb _);apply loaded_assignment.
Qed.
Lemma leaf_body_loaded {F} (s : state 64 F) r t : evaluate (leaf_body,s)=(r,t) ->
load_step (strlit "n") s r t.
Proof.
unfold leaf_body,function_body,guestFn_htab_find_leaf; cbn [panLang.body].
rewrite evaluate_eqn; cbn [evaluate_body].
match goal with |- context [match eval s ?e with _ => _ end] => destruct (eval s e) as [v|] end;
[|intros E; injection E as <- <-; split; [reflexivity|discriminate]].
destruct (bool_decide _); [|intros E; injection E as <- <-; split; [reflexivity|discriminate]].
match goal with |- context [evaluate (Seq ?first ?second,?st)] =>
set (inner := st); destruct (evaluate (Seq first second,inner)) as [o u] eqn:S end.
intros E; injection E as <- <-. rewrite evaluate_eqn in S; cbn [evaluate_body] in S; rewrite fix_clock_evaluate in S.
match type of S with context [evaluate (If ?g panLang.Break panLang.Skip,inner)] =>
rewrite (evaluate_eqn (If g panLang.Break panLang.Skip)) in S; cbn [evaluate_body] in S;
destruct (eval inner g) as [[[w]|xs|nm xs]|] end;
try solve [injection S as <- <-; split; [reflexivity|discriminate]].
destruct (negb _).
- rewrite evaluate_eqn in S; cbn [evaluate_body] in S; injection S as <- <-; split; [reflexivity|discriminate].
- rewrite (evaluate_eqn panLang.Skip) in S; cbn [evaluate_body] in S.
apply loaded_choice in S. destruct S as [C U]; split; [exact C|]. intro repeat.
destruct (U repeat) as (addr & D & ->). exists addr;split;[exact D|apply restore_after_assignment;discriminate].
Qed.


Lemma loaded_advance {F} (s:state 64 F) r t : evaluate(leaf_loop,s)=(r,t) ->
clock s<=1+clock t \/ exists addr,memaddrs s addr /\ 0<clock s /\
evaluate(leaf_loop,set_var (strlit "n") (panSem.Val(memory s addr)) (dec_clock s))=(r,t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [leaf_loop evaluate_body] in E.
destruct (eval s (cursor_guard (strlit "n"))) as [[[w]|fs|nm fs]|] eqn:G;try (injection E as <- <-;left;lia).
destruct (negb _) in E;[|injection E as <- <-;left;lia].
destruct (clock s=?0) eqn:C in E;[apply N.eqb_eq in C;left;lia|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in E;destruct (evaluate(leaf_body,dec_clock s)) as [res u] eqn:B in E.
destruct (leaf_body_loaded _ _ _ B) as (Cl & Next);cbn [clock dec_clock set_clock] in Cl.
destruct (repeats_loop res) eqn:Again.
- destruct (Next eq_refl) as (addr & Dom & ->);right;exists addr;split;[exact Dom|split;[lia|]].
destruct res as [res|];[destruct res|];try discriminate Again;exact E.
- destruct res as [res|];[destruct res|];try discriminate Again;injection E as <- <-;left;lia.
Qed.
Definition mapped_cells:N:=3888119741.
Definition mapped_cell i:word 64:=(n2w sourceBase+n2w i*n2w 8)%w.
Lemma mapped_index addr:ordinaryDomain addr -> exists i,i<mapped_cells /\ addr=mapped_cell i.
Proof. unfold ordinaryDomain;intro D;apply pan_globalsProof.in_addresses in D as (i & Eq & Bound);exists i;split;assumption. Qed.
Definition leaf_frame {F} (s:state 64 F) i:=if i=?0 then s else
set_var (strlit "n") (panSem.Val(memory s (mapped_cell (i-1)))) s.
Theorem mapped_leaf_loop {F}:@terminating_budget F leaf_loop (2+mapped_cells).
Proof.
intros s r t M Run Good.
assert (Advance:forall i k o u,i<1+mapped_cells -> evaluate(leaf_loop,set_clock k (leaf_frame s i))=(o,u) ->
o<>Some TimeOut -> k<=1+clock u \/ exists j,j<1+mapped_cells /\ 0<k /\ evaluate(leaf_loop,set_clock (k-1) (leaf_frame s j))=(o,u)).
{ intros i k o u _ E _;destruct (loaded_advance _ _ _ E) as [Stop|(addr & In & Pos & Next)];[left;exact Stop|].
assert (D:ordinaryDomain addr).
{ change (memaddrs (leaf_frame s i) addr) in In;unfold leaf_frame in In;destruct (i=?0);change (memaddrs s addr) in In;rewrite (proj2 M) in In;exact In. }
destruct (mapped_index _ D) as (j & Small & ->);right;exists (1+j);split;[lia|split;[exact Pos|]].
unfold leaf_frame in *;replace (1+j=?0) with false by (symmetry;apply N.eqb_neq;lia).
replace (1+j-1) with j by lia;destruct (i=?0);[exact Next|].
unfold set_var in Next;cbn [dec_clock set_clock clock set_locals locals memory] in Next;rewrite FUPDATE_EQ in Next;exact Next. }
eapply (indexed_walk_cost leaf_loop (leaf_frame s) (1+mapped_cells) Advance (clock s) 0);[unfold mapped_cells;lia| |exact Good].
change (evaluate(leaf_loop,set_clock (clock s) s)=(r,t));replace (set_clock (clock s) s) with s by (destruct s;reflexivity);exact Run.
Qed.
Theorem mapped_leaf_budget {F}:@terminating_budget F (function_body guestFn_htab_find_leaf) (2+mapped_cells).
Proof.
apply term_decl,term_decl,term_decl;replace (2+mapped_cells) with ((2+mapped_cells)+0) by lia.
apply term_seq;[apply mapped_leaf_loop|]. apply terminating_of_mapped,mapped_from_guest,free_body;reflexivity.
Qed.
Import Qz80 Qz14a.
Definition leaf_price:=from_ticks (function_body guestFn_htab_find_leaf) (2+mapped_cells).
Definition leaf_lookup f:=if bool_decide(f=strlit "htab_find_leaf") then leaf_price else trie_seed f.
Lemma leaf_lookup_sound {F}:@normal_env F leaf_lookup.
Proof.
intros f args p sh n D Q;unfold leaf_lookup in Q;destruct (bool_decide _) eqn:Leaf.
- apply bool_decide_spec in Leaf;subst f.
assert (Fn:FLOOKUP guest_table (strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
rewrite Fn in D;injection D as _ <- _;exact (from_ticks_sound _ _ _ Q mapped_leaf_budget).
- exact (trie_seed_sound _ _ _ _ _ D Q).
Qed.
Definition deletion_price:=normal_quote leaf_lookup (function_body guestFn_htab_del).
Definition deletion_lookup f:=if bool_decide(f=strlit "htab_del") then deletion_price else leaf_lookup f.
Lemma deletion_lookup_sound {F}:@normal_env F deletion_lookup.
Proof.
intros f args p sh n D Q;unfold deletion_lookup in Q;destruct (bool_decide _) eqn:Del.
- apply bool_decide_spec in Del;subst f.
assert (Fn:FLOOKUP guest_table (strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_del,One))) by (vm_compute;reflexivity).
rewrite Fn in D;injection D as _ <- _;exact (normal_quote_sound _ leaf_lookup_sound _ _ Q).
- exact (leaf_lookup_sound _ _ _ _ _ D Q).
Qed.
Definition deletion_pass_price:=normal_quote deletion_lookup truncate_body.
Example checked_access_prices :
(leaf_price,deletion_price,deletion_pass_price)=(Some 167189148973,Some 5268402250293,Some 5268402250320).
Proof. vm_compute;reflexivity. Qed.
Theorem deletion_pass_bound {F}:@fine_budget F statement_steps truncate_body 5268402250320.
Proof. exact (normal_quote_sound _ deletion_lookup_sound _ _ (f_equal snd checked_access_prices)). Qed.
End Qz14f.

Module Qz150.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Definition repair_writes:=match nonroot_repair with Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq _ q)))=>q|_=>panLang.Skip end.
Definition choose_sibling:=match nonroot_repair with Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq p _)))=>p|_=>panLang.Skip end.
Definition node_link {F} (s:state 64 F) nodes i off w :=
memory s (node_field_word nodes i (n2w off))=panSem.Word w.
Lemma loaded_link {F} (s:state 64 F) key nodes i off w v :
has_word s (strlit "nodes") nodes -> has_word s key i -> node_link s nodes i off w ->
eval s (panLang.Load One (node_field_address key (n2w off)))=Some v -> v=ValWord w.
Proof.
intros B I M E;cbn [eval] in E;rewrite (node_field_eval _ _ _ _ _ B I) in E;cbn [ValWord mem_load mem_load_f] in E.
destruct (classical_dec _) in E;[unfold node_link in M;rewrite M in E;now injection E|discriminate E].
Qed.
Lemma bind_same {F} (s:state 64 F) k w:has_word (set_var k (ValWord w) s) k w.
Proof. unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. Qed.
Lemma bind_other {F} (s:state 64 F) k v j w:k<>j -> has_word s j w -> has_word (set_var k v s) j w.
Proof. intros D H;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence || exact H. Qed.
Definition sibling_entry {F} (s:state 64 F) p g left :=
set_var (strlit "s") (ValWord left) (set_var (strlit "g") (ValWord g) (set_var (strlit "p") (ValWord p) s)).
Lemma repair_reads {F} (s t:state 64 F) nodes leaf p g left :
has_word s (strlit "nodes") nodes -> has_word s (strlit "leaf") leaf ->
node_link s nodes leaf 0 p -> node_link s nodes p 0 g -> node_link s nodes p 8 left ->
evaluate(nonroot_repair,s)=(None,t) ->
exists u,evaluate(Seq choose_sibling repair_writes,sibling_entry s p g left)=(None,u) /\ memory u=memory t.
Proof.
intros B L P G S E;destruct (normal_decl _ _ _ _ _ _ E) as (vp & a & Vp & Ea & ->).
pose proof (loaded_link _ _ _ _ _ _ _ B L P Vp) as ->.
set (one:=set_var (strlit "p") (ValWord p) s) in *.
assert (B1:has_word one (strlit "nodes") nodes) by (apply bind_other;[discriminate|exact B]).
assert (P1:has_word one (strlit "p") p) by apply bind_same.
destruct (normal_decl _ _ _ _ _ _ Ea) as (vg & b & Vg & Eb & ->).
pose proof (loaded_link one _ _ _ 0 g _ B1 P1 G Vg) as ->.
set (two:=set_var (strlit "g") (ValWord g) one) in *.
assert (B2:has_word two (strlit "nodes") nodes) by (apply bind_other;[discriminate|exact B1]).
assert (P2:has_word two (strlit "p") p) by (apply bind_other;[discriminate|exact P1]).
destruct (normal_decl _ _ _ _ _ _ Eb) as (vl & c & Vl & Ec & ->).
pose proof (loaded_link two _ _ _ 8 left _ B2 P2 S Vl) as ->.
exists c;split;[exact Ec|reflexivity].
Qed.
Theorem sibling_choice {F} (s t:state 64 F) nodes p leaf left right :
has_word s (strlit "nodes") nodes -> has_word s (strlit "p") p ->
has_word s (strlit "leaf") leaf -> has_word s (strlit "s") left ->
node_link s nodes p 16 right -> evaluate(choose_sibling,s)=(None,t) ->
t=if bool_decide(left=leaf) then set_var (strlit "s") (ValWord right) s else s.
Proof.
intros B P L S M E.
change (evaluate(If (Cmp Equal (Var Local (strlit "s")) (Var Local (strlit "leaf")))
(Assign Local (strlit "s") (panLang.Load One (node_field_address (strlit "p") (n2w 16)))) panLang.Skip,s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite S,L in E.
cbn [ValWord word_cmp] in E;destruct (bool_decide(left=leaf)) eqn:D.
- change (evaluate(Assign Local (strlit "s") (panLang.Load One (node_field_address (strlit "p") (n2w 16))),s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s (panLang.Load One (node_field_address (strlit "p") (n2w 16)))) as [v|] eqn:R;try discriminate E.
pose proof (loaded_link _ _ _ _ _ _ _ B P M R) as ->.
destruct (is_valid_value _ _ _ _) in E;[now injection E|discriminate E].
- change (evaluate(panLang.Skip,s)=(None,t)) in E;rewrite evaluate_eqn in E;now injection E.
Qed.
End Qz150.

Module Qz151.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz2d Qz14f Qz150 Qz7f Qzc7 Qzc Qzf.
Lemma take_child {F} key a (s t:state 64 F) v r :
eval s (panLang.Load One a)=Some(ValWord v) ->
evaluate(Assign Local key (panLang.Load One a),s)=(r,t) -> repeats_loop r=true -> t=set_var key (ValWord v) s.
Proof.
intros R E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite R in E.
destruct (is_valid_value _ _ _ _) in E;injection E as <- <-;[reflexivity|discriminate].
Qed.
Lemma node_read {F} (s:state 64 F) nodes i off key w :
has_word s (strlit "nodes") nodes -> has_word s key i -> node_link s nodes i off w ->
memaddrs s (node_field_word nodes i (n2w off)) ->
eval s (panLang.Load One (node_field_address key (n2w off)))=Some(ValWord w).
Proof.
intros B I V D;cbn [eval];rewrite (node_field_eval _ _ _ _ _ B I).
cbn [ValWord mem_load mem_load_f is_wf_shape];destruct (classical_dec _);[unfold node_link in V;rewrite V;reflexivity|contradiction].
Qed.
Definition valid_field {F} (s:state 64 F) nodes i off w:=
node_link s nodes i off w /\ memaddrs s (node_field_word nodes i (n2w off)).
Lemma leaf_child_step {F} (s t:state 64 F) nodes i bits b l h r :
has_word s (strlit "nodes") nodes -> has_word s (strlit "n") i -> has_word s (strlit "keybits") bits ->
valid_field s nodes i 24 b -> (b<>bits -> valid_field s nodes i 8 l /\ valid_field s nodes i 16 h) ->
evaluate(leaf_body,s)=(r,t) -> repeats_loop r=true ->
b<>bits /\ (t=set_var (strlit "n") (ValWord l) s \/ t=set_var (strlit "n") (ValWord h) s).
Proof.
intros B I Bits (Val & Dom) Links E Repeats.
pose proof (node_read s nodes i 24 _ b B I Val Dom) as Rb.
unfold leaf_body,function_body,guestFn_htab_find_leaf in E;cbn [panLang.body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;unfold node_field_address in Rb;rewrite Rb in E;cbn [shape_of ValWord] in E.
destruct (bool_decide _) in E;[|injection E as <- <-;discriminate Repeats].
set (u:=set_var (strlit "b") (ValWord b) s) in *.
lazymatch type of E with context [evaluate(Seq ?p ?q,?st)]=>destruct (evaluate(Seq p q,st)) as [res z] eqn:Body in E end.
injection E as -> <-;rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body;cbn [evaluate_body eval] in Body.
assert (Bu:has_word u (strlit "b") b) by apply bind_same.
assert (Ku:has_word u (strlit "keybits") bits) by (apply bind_other;[discriminate|exact Bits]).
change (set_locals (locals s |+ (strlit "b",ValWord b)) s) with u in Body;rewrite Bu,Ku in Body;cbn [ValWord word_cmp] in Body;destruct (bool_decide(b=bits)) eqn:Same.
- change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Body;rewrite (evaluate_eqn panLang.Break) in Body;cbn [evaluate_body] in Body.
injection Body as <- <-;discriminate Repeats.
- assert (Diff:b<>bits) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
split;[exact Diff|];destruct (Links Diff) as [(Vl & Dl) (Vh & Dh)].
change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in Body.
rewrite (evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body.
assert (N:has_word u (strlit "nodes") nodes) by (apply bind_other;[discriminate|exact B]).
assert (J:has_word u (strlit "n") i) by (apply bind_other;[discriminate|exact I]).
destruct (eval u _) as [[[v]|xs|nm xs]|] in Body;try (injection Body as <- <-;discriminate Repeats).
destruct (negb _) in Body.
+ left;pose proof (take_child _ _ u z _ r (node_read u nodes i 8 _ l N J Vl Dl) Body Repeats) as ->;apply restore_after_assignment;discriminate.
+ right;pose proof (take_child _ _ u z _ r (node_read u nodes i 16 _ h N J Vh Dh) Body Repeats) as ->;apply restore_after_assignment;discriminate.
Qed.
Import Qz10 Qz12f Qz80 Qz0 Qz18.
Definition leaf_body_price := normal_quote no_prices leaf_body.
Lemma checked_leaf_body : leaf_body_price=Some 39. Proof. vm_compute;reflexivity. Qed.
Definition ordered_nodes {F} (s:state 64 F) nodes bits (live:word 64->Prop) (tag:word 64->word 64) :=
forall i, live i -> valid_field s nodes i 24 (tag i) /\ w2n(tag i)<=w2n bits /\
(tag i<>bits -> exists l h,valid_field s nodes i 8 l /\ valid_field s nodes i 16 h /\
live l /\ live h /\ w2n(tag i)<w2n(tag l) /\ w2n(tag i)<w2n(tag h)).
Definition bit_rank (bits tag:word 64):=1+(w2n bits-w2n tag).
Lemma ordered_leaf_work {F} (s t:state 64 F) nodes bits live tag i r k :
mapped s -> ordered_nodes s nodes bits live tag -> live i ->
has_word s (strlit "nodes") nodes -> has_word s (strlit "keybits") bits -> has_word s (strlit "n") i ->
evaluate(leaf_loop,s)=(r,t) -> r<>Some TimeOut -> source_work statement_steps leaf_loop s=Some k ->
k<=4+43*bit_rank bits (tag i).
Proof.
intros M Order Live B K I Run Good Work.
set (inv:=fun (st:state 64 F) j=>mapped st /\ ordered_nodes st nodes bits live tag /\
has_word st (strlit "nodes") nodes /\ has_word st (strlit "keybits") bits /\
exists x,live x /\ has_word st (strlit "n") x /\ j=bit_rank bits (tag x)).
eapply (ranked_fine_work statement_steps (cursor_guard (strlit "n")) leaf_body inv 39);
[|unfold inv;split;[exact M|split;[exact Order|split;[exact B|split;[exact K|exists i;auto]]]]|exact Run|exact Good|exact Work].
intros st j v res u (Map & O & Nodes & Bits & x & Valid & X & ->) _ _ _ Body Nt;split.
- intros h H;exact (normal_quote_sound _ empty_prices_sound _ _ checked_leaf_body (dec_clock st) res u h Map Body Nt H).
- assert (Next:repeats_loop res=true -> exists m,m<bit_rank bits (tag x) /\ inv u m).
{ intro Repeat;destruct (O _ Valid) as (Tag & Le & Edges).
destruct (decide(tag x=bits)) as [Eq|Diff].
- destruct (leaf_child_step (dec_clock st) u nodes x bits (tag x) x x res Nodes X Bits Tag ltac:(contradiction) Body Repeat) as (Ne & _);contradiction.
- destruct (Edges Diff) as (l & h & L & H & VL & VH & LtL & LtH).
destruct (leaf_child_step (dec_clock st) u nodes x bits (tag x) l h res Nodes X Bits Tag ltac:(auto) Body Repeat) as (_ & [->| ->]).
all: lazymatch goal with |- context [set_var _ (ValWord ?child) _]=>exists (bit_rank bits (tag child));split;
[destruct (O child ltac:(assumption)) as (_ & bound & _);unfold bit_rank;lia|
unfold inv;split;[exact Map|split;[exact O|split;[apply bind_other;[discriminate|exact Nodes]|split;[apply bind_other;[discriminate|exact Bits]|exists child;split;[assumption|split;[apply bind_same|reflexivity]]]]]]] end. }
destruct res as [res|];[destruct res|];try (apply Next;reflexivity);unfold bit_rank;lia.
Qed.
Definition leaf_width_price width:=4+43*(1+width).
Corollary leaf_width_bound {F} (s t:state 64 F) nodes bits live tag i r k width :
mapped s -> ordered_nodes s nodes bits live tag -> live i ->
has_word s (strlit "nodes") nodes -> has_word s (strlit "keybits") bits -> has_word s (strlit "n") i ->
w2n bits<=width -> evaluate(leaf_loop,s)=(r,t) -> r<>Some TimeOut -> source_work statement_steps leaf_loop s=Some k ->
k<=leaf_width_price width.
Proof.
intros M O V B K I Cap E Good W;pose proof (ordered_leaf_work _ _ _ _ _ _ _ _ _ M O V B K I E Good W);
unfold bit_rank,leaf_width_price in *;lia.
Qed.
End Qz151.

Module Qz152.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz2d Qz14f Qz150 Qz7f Qzc7 Qzc Qzf.
Import Qz151 Qz18 Qz10 Qz11 Qzb5 Qzcb Qz107.
Definition read_key_bits:exp 64:=Panop Mul [table_arg 0;panLang.Const(n2w 8)].
Definition lookup_loop_price (root:word 64) width:=if bool_decide(root=n2w 0) then 4 else leaf_width_price width.
Definition lookup_table_price (root:word 64) width:=7+(5+(5+(1+(lookup_loop_price root width+2)))).
Lemma header_read_at {F} (s:state 64 F) tab off w:
has_word s (strlit "t") tab -> memaddrs s (tab+n2w off)%w -> gas_cell s tab off=panSem.Word w ->
eval s (table_arg off)=Some(ValWord w).
Proof.
intros T D Cell;unfold table_arg;cbn [eval];rewrite (increment_eval _ _ _ _ T).
cbn [ValWord mem_load mem_load_f is_wf_shape];destruct (classical_dec _);[unfold gas_cell in Cell;rewrite Cell;reflexivity|contradiction].
Qed.
Lemma lookup_loop_at {F} (s:state 64 F) nodes bits live tag root width:
mapped s -> (root<>n2w 0 -> ordered_nodes s nodes bits live tag /\ live root) ->
has_word s (strlit "nodes") nodes -> has_word s (strlit "keybits") bits -> has_word s (strlit "n") root ->
w2n bits<=width -> Qzcb.work_at s leaf_loop (lookup_loop_price root width).
Proof.
intros M Tree N B Root Cap;unfold lookup_loop_price;destruct (bool_decide(root=n2w 0)) eqn:Z.
- apply bool_decide_spec in Z;subst root;intros r t k E Good Work.
rewrite source_work_unfold in Work;cbn [leaf_loop work_layer] in Work.
unfold enters_loop,cursor_guard in Work;cbn [eval] in Work;rewrite Root in Work.
change (Some 4=Some k) in Work;now injection Work as <-.
- assert (Diff:root<>n2w 0) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct (Tree Diff) as [O L];intros r t k E Good Work.
exact(leaf_width_bound s t nodes bits live tag root r k width M O L N B Root Cap E Good Work).
Qed.
Theorem lookup_table_at {F} (s:state 64 F) tab bytes nodes root live tag width :
mapped s -> has_word s (strlit "t") tab ->
(forall off w,(off,w)=(0,bytes) \/ (off,w)=(40,nodes) \/ (off,w)=(56,root) ->
memaddrs s (tab+n2w off)%w /\ gas_cell s tab off=panSem.Word w) ->
(root<>n2w 0 -> ordered_nodes s nodes (bytes*n2w 8)%w live tag /\ live root) ->
w2n bytes*8<=width -> Qzcb.work_at s (function_body guestFn_htab_find_leaf) (lookup_table_price root width).
Proof.
intros M T Header Tree Width r t k Run Good Work.
destruct (Header 0 bytes ltac:(auto)) as [D0 H0].
destruct (Header 40 nodes ltac:(auto)) as [D40 H40].
destruct (Header 56 root ltac:(auto)) as [D56 H56].
unfold lookup_table_price.
eapply (fine_decl_at (strlit "keybits") One read_key_bits _ s t r k _);[|exact Run|exact Good|exact Work].
intros bits Vbits u o h U Ok H;unfold read_key_bits in Vbits;cbn [eval extra.OPT_MMAP] in Vbits;rewrite (header_read_at _ _ _ _ T D0 H0) in Vbits.
change (Some(ValWord(bytes*n2w 8)%w)=Some bits) in Vbits;injection Vbits as <-.
set (s1:=set_var (strlit "keybits") (ValWord(bytes*n2w 8)%w) s) in *.
assert (T1:has_word s1 (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
eapply (fine_decl_at (strlit "nodes") One (table_arg 40) _ s1 u o h _);[|exact U|exact Ok|exact H].
intros nv Vn a b j A G J;rewrite (header_read_at s1 tab 40 nodes T1 D40 H40) in Vn;injection Vn as <-.
set (s2:=set_var (strlit "nodes") (ValWord nodes) s1) in *.
assert (T2:has_word s2 (strlit "t") tab) by (apply bind_other;[discriminate|exact T1]).
eapply (fine_decl_at (strlit "n") One (table_arg 56) _ s2 a b j _);[|exact A|exact G|exact J].
intros rv Vr c d z C Nt Z;rewrite (header_read_at s2 tab 56 root T2 D56 H56) in Vr;injection Vr as <-.
set (entry:=set_var (strlit "n") (ValWord root) s2) in *.
refine ((seq_after_work entry leaf_loop (panLang.Return (Var Local (strlit "n"))) (lookup_loop_price root width) 2 _ _) d c z C Nt Z).
- apply (lookup_loop_at entry nodes (bytes*n2w 8)%w live tag root width);[exact M|exact Tree| | |apply bind_same|].
+ apply bind_other;[discriminate|apply bind_same].
+ apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]].
+ unfold word_mul;rewrite w2n_n2w;change (w2n(n2w 8:word 64)) with 8.
eapply N.le_trans;[apply N.Div0.mod_le;discriminate|exact Width].
- intros mid _ res endst total _ _ W;rewrite source_work_unfold in W;injection W as <-;reflexivity.
Qed.
End Qz152.

Module Qz153.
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
Import Qz3 Qz1 Qz8c Qz14a Qz14e Qz150 Qz151 Qz152 Qz50 Qz51 Qzd4.
Open Scope N_scope.
Definition leaf_mark_code : prog 64:=match function_body guestFn_htab_new_leaf with
| DecCall _ _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq _ (Dec _ _ _ (Seq _ (Seq _ (Dec _ _ _ (Seq _ q))))))))=>q
| _=>panLang.Skip end.
Definition key_bit_count:exp 64:=Panop Mul [Var Local(strlit "klen");Const(n2w 8)].
Definition order_address:exp 64:=Op Add [table_arg 48;Panop Mul [Var Local(strlit "pos");Const(n2w 8)]].
Definition order_slot (order pos:word 64):=(order+pos*n2w 8)%w.
Lemma leaf_mark_shape:leaf_mark_code=Seq (panLang.Store (node_field_address (strlit "n") (n2w 24)) key_bit_count)
(Seq (panLang.Store order_address (Var Local(strlit "n"))) (Seq (panLang.Store (increment (strlit "t") (n2w 24))
(increment (strlit "pos") (n2w 1))) (panLang.Return (Var Local(strlit "n"))))).
Proof. reflexivity. Qed.
Lemma order_address_eval {F} (s:state 64 F) order pos:
eval s (table_arg 48)=Some(ValWord order) -> has_word s (strlit "pos") pos ->
eval s order_address=Some(ValWord(order_slot order pos)).
Proof.
intros O P;unfold order_address;cbn [eval extra.OPT_MMAP];rewrite O,P.
change (Some(ValWord(order+((pos*n2w 8)+n2w 0))%w)=Some(ValWord(order_slot order pos)));rewrite (proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem leaf_mark_result {F} (s t:state 64 F) tab nodes idx bytes pos order ret :
has_word s (strlit "t") tab -> has_word s (strlit "nodes") nodes -> has_word s (strlit "n") idx ->
has_word s (strlit "klen") bytes -> has_word s (strlit "pos") pos ->
memaddrs s (tab+n2w 48)%w -> gas_cell s tab 48=panSem.Word order ->
let tag:=node_field_word nodes idx (n2w 24) in let ordinal:=order_slot order pos in
(tab+n2w 48)%w<>tag -> tag<>ordinal -> tag<>(tab+n2w 24)%w -> ordinal<>(tab+n2w 24)%w ->
evaluate(leaf_mark_code,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\ valid_field t nodes idx 24 (bytes*n2w 8)%w /\
memory t ordinal=panSem.Word idx /\ gas_cell t tab 24=panSem.Word(pos+n2w 1)%w.
Proof.
intros T B I K P Dom Old tag ordinal Sep0 Sep1 Sep2 Sep3 E;rewrite leaf_mark_shape in E.
destruct (return_after_store _ _ _ _ _ _ E) as (u & Mark & Tail).
assert (Bits:eval s key_bit_count=Some(ValWord(bytes*n2w 8)%w)) by (cbn [key_bit_count eval extra.OPT_MMAP];rewrite K;reflexivity).
destruct (stored_word _ _ _ _ _ _ (node_field_eval s _ _ _ (n2w 24) B I) Bits Mark) as (Mapped & Tag & Other).
destruct (store_keeps_bindings _ _ _ _ Mark) as (Lu & _).
pose proof (proj1(evaluate_invariants _ _ _ _ Mark)) as Du.
assert (Tab:has_word u (strlit "t") tab) by (unfold has_word;rewrite Lu;exact T).
assert (Ord:eval u (table_arg 48)=Some(ValWord order)).
{ apply (header_read_at _ _ _ _ Tab);[rewrite Du;exact Dom|unfold gas_cell;rewrite Other by exact Sep0;exact Old]. }
assert (Pu:has_word u (strlit "pos") pos) by (unfold has_word;rewrite Lu;exact P).
assert (Iu:has_word u (strlit "n") idx) by (unfold has_word;rewrite Lu;exact I).
destruct (return_after_store _ _ _ _ _ _ Tail) as (v & Index & Tail2).
destruct (stored_word _ _ _ (Var Local(strlit "n")) _ _ (order_address_eval _ _ _ Ord Pu) Iu Index) as (_ & At & NotAt).
destruct (store_keeps_bindings _ _ _ _ Index) as (Lv & _).
assert (Tv:has_word v (strlit "t") tab) by (unfold has_word;rewrite Lv;exact Tab).
assert (Pv:has_word v (strlit "pos") pos) by (unfold has_word;rewrite Lv;exact Pu).
destruct (return_after_store _ _ _ _ _ _ Tail2) as (z & Count & End).
destruct (stored_word _ _ _ _ _ _ (increment_eval v _ _ (n2w 24) Tv) (increment_eval v _ _ (n2w 1) Pv) Count) as (_ & New & NotCount).
destruct (store_keeps_bindings _ _ _ _ Count) as (Lz & _).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite Lz,Lv,Lu,I in End;destruct (_<=?_) in End;[injection End as <- <-|discriminate End].
split;[reflexivity|split;[split|split]].
- unfold node_link;change (memory z tag=panSem.Word(bytes*n2w 8)%w);rewrite NotCount,NotAt by assumption;exact Tag.
- change (memaddrs z tag);rewrite (proj1(evaluate_invariants _ _ _ _ Count)),(proj1(evaluate_invariants _ _ _ _ Index)),Du;exact Mapped.
- change (memory z ordinal=panSem.Word idx);rewrite NotCount by exact Sep3;exact At.
- exact New.
Qed.
Import Qz14b Qz4d Qz67 Qzde Qz42.


Definition publish_leaf:=Seq (panLang.Store (increment (strlit "t") (n2w 56)) (Var Local(strlit "nl"))) (panLang.Return(Const(n2w 0))).
Lemma publish_singleton {F} (s t:state 64 F) tab nodes idx bits ret :
has_word s (strlit "t") tab -> has_word s (strlit "nl") idx -> valid_field s nodes idx 24 bits ->
node_field_word nodes idx (n2w 24)<>(tab+n2w 56)%w ->
evaluate(publish_leaf,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 0) /\ gas_cell t tab 56=panSem.Word idx /\
ordered_nodes t nodes bits (fun i=>i=idx) (fun _=>bits).
Proof.
intros T I (Tag & Dom) Diff E;destruct (return_after_store _ _ _ _ _ _ E) as (u & Put & End).
destruct (stored_word _ _ _ (Var Local (strlit "nl")) _ _ (increment_eval _ _ _ (n2w 56) T) I Put) as (_ & Root & Other).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_) in End;[injection End as <- <-|discriminate End].
split;[reflexivity|split;[exact Root|]];intros i ->;split;[split|split].
- unfold node_link;change (memory u (node_field_word nodes idx (n2w 24))=panSem.Word bits);rewrite Other by exact Diff;exact Tag.
- change (memaddrs u (node_field_word nodes idx (n2w 24)));rewrite (proj1(evaluate_invariants _ _ _ _ Put));exact Dom.
- reflexivity.
- contradiction.
Qed.
Import Qz5.
Definition first_insert_arm:=match function_body guestFn_htab_set with
| Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ (Dec _ _ _ (Seq (If _ arm _) _))))=>arm|_=>panLang.Skip end.
End Qz153.

Module Qz154.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz1 Qz67 Qz4d Qz40 Qz8c Qz51 Qz68 Qzf0 Qzd4.
Open Scope N_scope.
Local Opaque evaluate.
Definition hfield off:=increment (strlit "t") (n2w off).
Definition write_field off (e:exp 64):=panLang.Store (hfield off) e.
Definition root_writes cap:field_writes:=[(56,n2w 0);(64,n2w 1);(72,n2w 0);(80,cap)].
Definition root_init:=Seq (write_field 56 (Const(n2w 0))) (Seq (write_field 64 (Const(n2w 1)))
(Seq (write_field 72 (Const(n2w 0))) (Seq (write_field 80 (Var Local(strlit "ncap"))) (panLang.Return(Var Local(strlit "t")))))).
Definition order_size_expr:exp 64:=Panop Mul [Op Add [Var Local(strlit "ncap");Const(n2w 1)];Const(n2w 8)].
Definition last_allocation f:=DecCall (strlit "order") One f [order_size_expr]
(Seq (write_field 48 (Var Local(strlit "order"))) root_init).
Lemma root_init_trace {F} (s:state 64 F) tab cap:has_word s (strlit "t") tab -> has_word s (strlit "ncap") cap ->
store_trace s tab (ValWord tab) (root_writes cap) root_init.
Proof.
unfold has_word;intros T C;cbv [root_init root_writes write_field store_trace hfield increment];
repeat (split;[trace_field|]);trace_field.
Qed.
Lemma store_implies_table {F} (s t:state 64 F) off v:evaluate(write_field off v,s)=(None,t) -> exists tab,has_word s (strlit "t") tab.
Proof.
unfold write_field,hfield;rewrite evaluate_eqn;cbn [evaluate_body increment eval extra.OPT_MMAP].
destruct (FLOOKUP (locals s) (strlit "t")) as [[[tab]|xs|nm xs]|] eqn:T;try discriminate;intro;exists tab;exact T.
Qed.
Lemma order_arg_capacity {F} (s:state 64 F) vs:extra.OPT_MMAP(eval s) [order_size_expr]=Some vs ->
exists cap,has_word s (strlit "ncap") cap.
Proof.
cbn [extra.OPT_MMAP order_size_expr eval];destruct (FLOOKUP (locals s) (strlit "ncap")) as [[[cap]|xs|nm xs]|] eqn:C;try discriminate;intro;exists cap;exact C.
Qed.
Definition initialized_root {F} (t:state 64 F) ret:=exists tab cap,ret=ValWord tab /\
gas_cell t tab 56=panSem.Word(n2w 0) /\ gas_cell t tab 64=panSem.Word(n2w 1) /\
gas_cell t tab 72=panSem.Word(n2w 0) /\ gas_cell t tab 80=panSem.Word cap.
Definition builds_root {F} p:=forall (s t:state 64 F) ret,evaluate(p,s)=(Some(panSem.Return ret),t) -> initialized_root t ret.
Lemma last_alloc_builds_root {F} f:@builds_root F (last_allocation f).
Proof.
intros s t ret E;destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & b & ls & sh & val & z & last & Args & _ & _ & Run & ->).
destruct (order_arg_capacity _ _ Args) as (cap & C).
lazymatch type of Run with evaluate(_,?st)=_=>set (entry:=st) in Run end.
destruct (return_after_store _ _ _ _ _ _ Run) as (u & Put & Tail).
destruct (store_implies_table _ _ 48 _ Put) as (tab & T).
destruct (store_keeps_bindings _ _ _ _ Put) as (Loc & _).
assert (Tu:has_word u (strlit "t") tab) by (unfold has_word;rewrite Loc;exact T).
assert (Cu:has_word u (strlit "ncap") cap) by (unfold has_word;rewrite Loc;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact C).
destruct (store_trace_sound u u last _ _ _ _ ret eq_refl (root_init_trace _ _ _ Tu Cu) Tail) as (-> & _ & M).
exists tab,cap;split;[reflexivity|];unfold gas_cell;change (memory (leave_local s last (strlit "order"))) with (memory last).
repeat split; (rewrite M,read_written_offset;[reflexivity|vm_compute;reflexivity|repeat constructor]).
Qed.
Lemma builds_root_decl {F} k sh e q : @builds_root F q -> @builds_root F (Dec k sh e q).
Proof.
intros H s t v E;destruct (returned_decl _ _ _ _ _ _ _ E) as (val & z & _ & R & ->);exact(H _ _ _ R).
Qed.
Lemma builds_root_bind {F} k sh f es q : @builds_root F q -> @builds_root F (DecCall k sh f es q).
Proof.
intros H s t v E;destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & b & ls & rt & val & z & u & _ & _ & _ & R & ->);exact(H _ _ _ R).
Qed.
Lemma builds_root_seq {F} p q:falls_through p=true -> @builds_root F q -> @builds_root F (Seq p q).
Proof.
intros Fall H s t v E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p,s)) as [[r|] u] eqn:L in E;[injection E as -> ->;exact(False_ind _ (falls_through_sound p Fall _ _ _ L))|exact(H _ _ _ E)].
Qed.
Ltac check_constructor_root :=
repeat first [apply last_alloc_builds_root |apply builds_root_bind|apply builds_root_decl|apply builds_root_seq;[reflexivity|]].
End Qz154.

Module Qz155.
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
Import Qz3 Qz1 Qz8c Qz14a Qz14e Qz150 Qz151 Qz152 Qz50 Qz51 Qzd4.
Open Scope N_scope.
Import Qz154 Qz4f Qz67 Qz40 Qz5 Qz68 Qz153.
Local Opaque evaluate guest_table.
Import Qz154.
Import Qz4d.
Definition free_node_test:exp 64:=Cmp NotEqual (Var Local(strlit "f")) (Const(n2w 0)).
Definition grow_node_test:exp 64:=Cmp Lower (table_arg 80) (Var Local(strlit "next")).
Lemma skipped_guard {F} (s t:state 64 F) e yes q r :
eval s e=Some(ValWord(n2w 0)) -> evaluate(Seq(If e yes panLang.Skip) q,s)=(r,t) -> evaluate(q,s)=(r,t).
Proof.
intro V;rewrite (evaluate_eqn (Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _));cbn [evaluate_body];rewrite V.
change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false;rewrite (evaluate_eqn panLang.Skip);exact (fun E=>E).
Qed.
Import Qzc Qz10.
Lemma word_decl_grade {F} (s:state 64 F) k e p w :
eval s e=Some(ValWord w) -> block_run statement_steps (Dec k One e p) s=
prefix_grade (1+operand_steps e) (block_run statement_steps p (set_var k (ValWord w) s)).
Proof. intro V;cbn [block_run];rewrite V.
assert (B:bool_decide (One=shape_of(ValWord w))=true) by (apply bool_decide_spec;reflexivity);rewrite B;reflexivity. Qed.
Lemma skipped_guard_grade {F} (s:state 64 F) e yes q :
eval s e=Some(ValWord(n2w 0)) -> block_run statement_steps (Seq (If e yes panLang.Skip) q) s=
prefix_grade 1 (sum_grades (Some(2+operand_steps e)) (block_run statement_steps q s)).
Proof.
intro V;cbn [block_run];rewrite (evaluate_eqn (If _ _ _));cbn [evaluate_body];rewrite V.
change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false;rewrite (evaluate_eqn panLang.Skip).
cbn [ValWord evaluate_body statement_steps prefix_grade option_map].
assert (Z:bool_decide((n2w 0:word 64)=n2w 0)=true) by (apply bool_decide_spec;reflexivity);rewrite Z;cbn [negb prefix_grade option_map].
change (prefix_grade 1 (sum_grades (Some ((1+operand_steps e)+1)) (block_run statement_steps q s))=prefix_grade 1 (sum_grades (Some (2+operand_steps e)) (block_run statement_steps q s))).
replace (1+operand_steps e+1) with (2+operand_steps e) by lia;reflexivity.
Qed.
Theorem allocate_unused_node_graded {F} (s t:state 64 F) tab next cap ret :
has_word s (strlit "t") tab ->
(forall off w,(off,w)=(72,n2w 0) \/ (off,w)=(64,next) \/ (off,w)=(80,cap) ->
memaddrs s (tab+n2w off)%w /\ gas_cell s tab off=panSem.Word w) ->
w2n next<=w2n cap ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\ gas_cell t tab 64=panSem.Word(next+n2w 1)%w /\
(forall a,a<>(tab+n2w 64)%w -> memory t a=memory s a) /\
source_work statement_steps (function_body guestFn_htab_new_node) s=Some 40.
Proof.
intros T Fields Bound Run.
destruct (Fields _ _ (or_introl eq_refl)) as (Df & Mf).
destruct (Fields _ _ (or_intror(or_introl eq_refl))) as (Dn & Mn).
destruct (Fields _ _ (or_intror(or_intror eq_refl))) as (Dc & Mc).
destruct (returned_decl _ _ _ _ _ _ _ Run) as (f & last & Read & Body & ->).
change (eval s (table_arg 72)=Some f) in Read.
rewrite (header_read_at s tab 72 _ T Df Mf) in Read;injection Read as <-.
set (u:=set_var (strlit "f") (ValWord(n2w 0)) s) in *.
assert (Tu:has_word u (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Fz:eval u free_node_test=Some(ValWord(n2w 0))).
{ cbn [free_node_test eval];unfold u;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
apply (skipped_guard _ _ _ _ _ _ Fz) in Body.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & last2 & Read & Tail & ->).
change (eval u (table_arg 64)=Some v) in Read.
rewrite (header_read_at u tab 64 next Tu Dn Mn) in Read;injection Read as <-.
set (v:=set_var (strlit "next") (ValWord next) u) in *.
assert (Tv:has_word v (strlit "t") tab) by (apply bind_other;[discriminate|exact Tu]).
assert (NoGrow:eval v grow_node_test=Some(ValWord(n2w 0))).
{ unfold grow_node_test;cbn [eval];rewrite (header_read_at v tab 80 cap Tv Dc Mc);unfold v;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct (decide (strlit "next"=strlit "next")) as [_|Bad];[|contradiction];cbn [ValWord word_cmp]. rewrite word_lo_w2n;destruct (N.ltb_spec (w2n cap) (w2n next));[lia|reflexivity]. }
apply (skipped_guard _ _ _ _ _ _ NoGrow) in Tail.
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (n & finish & Read & Writes & ->).
change (eval v (table_arg 64)=Some n) in Read.
rewrite (header_read_at v tab 64 next Tv Dn Mn) in Read;injection Read as <-.
set (w:=set_var (strlit "n") (ValWord next) v) in *.
assert (Tw:has_word w (strlit "t") tab) by (apply bind_other;[discriminate|exact Tv]).
pose proof (bind_same v (strlit "n") next) as Nw.
destruct (return_after_store _ _ _ _ _ _ Writes) as (z & Put & End).
destruct (stored_word _ _ _ _ _ _ (increment_eval _ _ _ (n2w 64) Tw) (increment_eval w _ _ (n2w 1) Nw) Put) as (_ & Slot & Outside).
destruct (store_keeps_bindings _ _ _ _ Put) as (L & _).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;change (has_word w (strlit "n") next) in Nw;rewrite L,Nw in End;destruct (_<=?_) in End;[injection End as <- <-|discriminate End].
repeat split;try assumption;try reflexivity.
apply source_work_block;cbn [function_body guestFn_htab_new_node body].
erewrite word_decl_grade by exact (header_read_at _ _ _ _ T Df Mf);fold u.
erewrite skipped_guard_grade by exact Fz.
erewrite word_decl_grade by exact (header_read_at _ _ _ _ Tu Dn Mn);fold v.
erewrite skipped_guard_grade by exact NoGrow.
erewrite word_decl_grade by exact (header_read_at _ _ _ _ Tv Dn Mn);fold w.
cbn [block_run];rewrite Put;reflexivity.
Qed.
Theorem allocate_unused_node {F} (s t:state 64 F) tab next cap ret :
has_word s (strlit "t") tab ->
(forall off w,(off,w)=(72,n2w 0) \/ (off,w)=(64,next) \/ (off,w)=(80,cap) ->
memaddrs s (tab+n2w off)%w /\ gas_cell s tab off=panSem.Word w) ->
w2n next<=w2n cap ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\ gas_cell t tab 64=panSem.Word(next+n2w 1)%w /\
(forall a,a<>(tab+n2w 64)%w -> memory t a=memory s a).
Proof. intros T H B E;destruct (allocate_unused_node_graded _ _ _ _ _ _ T H B E) as (R & S & M & _);auto. Qed.
End Qz155.

Module Qz156.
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
Import Qzfd Qz9d Qzc Qz10 Qz84 Qzcb Qz147 Qz152 Qz14a Qz153 Qz8c Qzd4.
Definition copy_call dst src len:prog 64:=Call (Some(None,None)) (strlit "memcpy") [dst;src;len].
Lemma copy_call_range {F} (s t:state 64 F) dst src len base size:
code s=guest_table -> eval s dst=Some(ValWord base) -> eval s len=Some(ValWord(n2w size)) ->
size+32<dimword 64 -> w2n base+size<=dimword 64 ->
evaluate(copy_call dst src len,s)=(None,t) ->
locals t=locals s /\ unchanged_around_bytes s t (w2n base) size.
Proof.
intros C D Len Fit Room E;unfold copy_call in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
rewrite D,Len in E;destruct (eval s src) as [v|];try discriminate E.
cbn [option.OPTION_BIND Basics.compose] in E;unfold lookup_code in E;rewrite C,(proj2 scan_code_lookup) in E;destruct (_ && _)%bool in E;try discriminate E.
destruct (clock s=?0) in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set (entry:=st) in E end.
destruct (evaluate(function_body guestFn_memcpy,entry)) as [[r|] u] eqn:R;try discriminate E;destruct r;try discriminate E.
destruct (negb _) in E;try discriminate E;injection E as <-.
split;[reflexivity|exact(copied_range entry u base size _ ltac:(reflexivity) ltac:(reflexivity) Fit Room R)].
Qed.
Lemma copy_call_fine {F} (s:state 64 F) dst src len size :
code s=guest_table -> eval s len=Some(ValWord(n2w size)) -> size+32<dimword 64 ->
Qzcb.work_at s (copy_call dst src len) (statement_steps(copy_call dst src len)+(38+96*(size/8+size mod 8))).
Proof.
intros C Len Fit;apply discard_call_work;intros vs p ls sh A L;cbn [extra.OPT_MMAP] in A;rewrite Len in A.
destruct (eval s dst),(eval s src);try discriminate A;injection A as <-.
unfold lookup_code in L;rewrite C,(proj2 scan_code_lookup) in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
intros r t k _ _ W;eapply memcpy_fine_by_length in W;[exact W|exact Fit|reflexivity].
Qed.
Definition leaf_copy_dest:exp 64:=Op Add [table_arg 32;Panop Mul [Var Local(strlit "n");Var Local(strlit "stride")]].
Definition leaf_copy:=copy_call leaf_copy_dest (Var Local(strlit "key")) (Var Local(strlit "klen")).


Theorem leaf_key_copy {F} (s t:state 64 F) tab keys (nodes:word 64) idx stride size :
code s=guest_table -> has_word s (strlit "t") tab ->
memaddrs s (tab+n2w 32)%w -> gas_cell s tab 32=panSem.Word keys ->
has_word s (strlit "n") (n2w idx) -> has_word s (strlit "stride") (n2w stride) -> has_word s (strlit "klen") (n2w size) ->
w2n tab+88<=w2n keys -> w2n keys+idx*stride+size<=w2n nodes ->
w2n keys+idx*stride<dimword 64 -> size+32<dimword 64 ->
evaluate(leaf_copy,s)=(None,t) ->
locals t=locals s /\ (forall off,off+8<=88 -> gas_cell t tab off=gas_cell s tab off) /\
(forall a,w2n nodes<=w2n a -> memory t a=memory s a) /\
Qzcb.work_at s leaf_copy (49+96*(size/8+size mod 8)).
Proof.
intros C T Dom Key I Str Len Below Above Addr Fit Run.
assert (D:eval s leaf_copy_dest=Some(ValWord(keys+n2w(idx*stride))%w)).
{ unfold leaf_copy_dest;cbn [eval extra.OPT_MMAP];rewrite (header_read_at _ _ _ _ T Dom Key),I,Str.
change (Some(ValWord(keys+((n2w idx*n2w stride)+n2w 0))%w)=Some(ValWord(keys+n2w(idx*stride))%w)).
rewrite (proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
pose proof (frame_slot_offset keys (idx*stride) Addr) as Address.
destruct (copy_call_range s t leaf_copy_dest (Var Local(strlit "key")) (Var Local(strlit "klen")) _ size C D Len Fit ltac:(rewrite Address;pose proof (w2n_lt nodes);lia) Run) as (Loc & O).
split;[exact Loc|split;[intros off B;apply O;left;rewrite Address,frame_slot_offset by (pose proof(w2n_lt keys);lia);lia|split]].
- intros a B;apply O;right;rewrite Address;lia.
- pose proof (copy_call_fine s leaf_copy_dest (Var Local(strlit "key")) (Var Local(strlit "klen")) size C Len Fit) as Price.
replace (49+96*(size/8+size mod 8)) with (11+(38+96*(size/8+size mod 8))) by lia;exact Price.
Qed.
End Qz156.

Module Qz157.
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
Import Qzfd Qz9d Qzc Qz10 Qz84 Qzcb Qz147 Qz152 Qz14a Qz153 Qz8c Qzd4.
Import Qz11 Qz80 Qz12f Qzcd Qzb5 Qz67 Qz155 Qz18 Qz156 Qz40.
Definition leaf_after_copy:=match function_body guestFn_htab_new_leaf with
| DecCall _ _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq _ q)))=>q | _=>panLang.Skip end.
Definition leaf_after_node:=Dec (strlit "klen") One (table_arg 0)
(Dec (strlit "stride") One (table_arg 8) (Seq leaf_copy leaf_after_copy)).
Lemma leaf_allocation_code:function_body guestFn_htab_new_leaf=
DecCall (strlit "n") One (strlit "htab_new_node") [Var Local(strlit "t")] leaf_after_node.
Proof. reflexivity. Qed.









Import Qz50 Qz150 Qz68.
Definition unused_node_header {F} (s:state 64 F) tab next cap:=
forall off w,(off,w)=(72,n2w 0) \/ (off,w)=(64,next) \/ (off,w)=(80,cap) ->
memaddrs s (tab+n2w off)%w /\ gas_cell s tab off=panSem.Word w.
End Qz157.

Module Qz158.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1 Qz3 Qz40 Qz4d Qz2d Qz152 Qz151 Qz150 Qz154 Qz14a Qzd4 Qza1 Qzc Qz10 Qz11 Qzb5 Qzcb Qz107.
Open Scope N_scope.
Definition root_known_empty {F} (s:state 64 F) tab := gas_cell s tab 56=panSem.Word(n2w 0).
Lemma root_read_zero {F} (s:state 64 F) tab v :
has_word s (strlit "t") tab -> root_known_empty s tab -> eval s (table_arg 56)=Some v -> v=ValWord(n2w 0).
Proof.
intros T Root E;unfold table_arg in E;cbn [eval] in E;rewrite (increment_eval _ _ _ _ T) in E.
cbn [ValWord mem_load mem_load_f is_wf_shape] in E;destruct (classical_dec _) in E;try discriminate E.
unfold root_known_empty,gas_cell in Root;rewrite Root in E;now injection E.
Qed.
Lemma zero_cursor {F} (s:state 64 F) : has_word s (strlit "n") (n2w 0) ->
eval s (cursor_guard (strlit "n"))=Some(ValWord(n2w 0)).
Proof. intro N;cbn [cursor_guard eval];rewrite N;reflexivity. Qed.
Lemma empty_lookup_returns {F} (s t:state 64 F) tab out :
has_word s (strlit "t") tab -> root_known_empty s tab ->
evaluate(function_body guestFn_htab_find_leaf,s)=(Some(panSem.Return out),t) -> out=ValWord(n2w 0).
Proof.
intros T Root E;destruct (returned_decl _ _ _ _ _ _ _ E) as (bits & _u & _ & U & ->).
destruct (returned_decl _ _ _ _ _ _ _ U) as (nodes & _v & _ & V & ->).
set (pre:=set_var (strlit "nodes") nodes (set_var (strlit "keybits") bits s)) in *.
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|apply bind_other;[discriminate|exact T]]).
destruct (returned_decl _ _ _ _ _ _ _ V) as (root & z & Read & Body & ->).
pose proof (root_read_zero pre tab root Tp Root Read) as ->.
set (entry:=set_var (strlit "n") (ValWord(n2w 0)) pre) in *.
assert (N:has_word entry (strlit "n") (n2w 0)) by apply bind_same.
change (evaluate(Seq leaf_loop (panLang.Return (Var Local (strlit "n"))),entry)=(Some(panSem.Return out),z)) in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;assert (Off:evaluate(leaf_loop,entry)=(None,entry)) by exact(skipped_loop _ leaf_body entry (zero_cursor _ N));rewrite fix_clock_evaluate,Off,(evaluate_eqn (panLang.Return _)) in Body.
cbn [evaluate_body eval] in Body;rewrite N in Body;destruct (_<=?_) in Body;[now injection Body|discriminate Body].
Qed.
End Qz158.

Module Qz159.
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
Import Qz3 Qz1 Qz8c Qz14a Qz14e Qz150 Qz151 Qz152 Qz50 Qz51 Qzd4.
Open Scope N_scope.
Import Qz154 Qz4f Qz67 Qz40 Qz5 Qz68 Qz153.
Local Opaque evaluate guest_table.
Definition heap_ptr_at {F} (s:state 64 F) p:=FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p).
Lemma heap_bind_range {F} k e q (s t:state 64 F) p bytes ret:
code s=guest_table -> heap_ptr_at s p -> w2n p<=w2n heap_limit -> eval s e=Some(ValWord bytes) ->
evaluate(DecCall k One (strlit "alloc") [e] q,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) next,locals entry=locals s |+ (k,ValWord p) /\ memory entry=memory s /\
code entry=guest_table /\ heap_ptr_at entry next /\ w2n p+w2n bytes<=w2n next /\ w2n next<=w2n heap_limit /\
evaluate(q,entry)=(Some(panSem.Return ret),final) /\ memory final=memory t.
Proof.
intros C Hp Fit V E;destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & val & z & final & A & L & Alloc & Tail & ->).
cbn [extra.OPT_MMAP] in A;rewrite V in A;injection A as <-.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct (heap_alloc_return st z bytes val C ltac:(reflexivity) Alloc)
as (base & Start & Room & Lim & -> & Mem & G) end.
change (heap_ptr_at s base) in Start;unfold heap_ptr_at in Start,Hp;rewrite Hp in Start;injection Start as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,final,(heap_next p bytes) end.
repeat split;try reflexivity;try assumption.
- exact(eq_trans (evaluate_code_invariant _ _ _ _ Alloc) C).
- unfold heap_ptr_at;cbn [set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Room Fit).
Qed.
Definition array_size d:exp 64:=Panop Mul [Op Add [Var Local(strlit "ncap");Const(n2w 1)];Const(n2w d)].
Lemma array_size_eval {F} (s:state 64 F) cap d:has_word s (strlit "ncap") (n2w cap) ->
eval s (array_size d)=Some(ValWord(n2w((cap+1)*d))).
Proof.
intro C;cbn [array_size eval extra.OPT_MMAP];rewrite C.
change (Some(ValWord(((n2w cap:word 64)+(n2w 1+n2w 0))*n2w d)%w)=Some(ValWord(n2w((cap+1)*d))));
rewrite (proj1 WORD_ADD_0),word_add_n2w,word_mul_n2w;reflexivity.
Qed.
Definition allocate_arrays:=DecCall (strlit "nodes") One (strlit "alloc") [array_size 32]
(Seq (write_field 40 (Var Local(strlit "nodes"))) (last_allocation (strlit "alloc"))).
Definition order_init:=Seq (write_field 48 (Var Local(strlit "order"))) root_init.
Definition order_writes order cap:field_writes:=(48,order)::root_writes cap.
Lemma order_init_trace {F} (s:state 64 F) tab order cap:
has_word s (strlit "t") tab -> has_word s (strlit "order") order -> has_word s (strlit "ncap") cap ->
store_trace s tab (ValWord tab) (order_writes order cap) order_init.
Proof.
intros T O C;split;[|exact(root_init_trace _ _ _ T C)].
intros u L;split;[apply increment_eval|];unfold has_word in *;cbn [eval];rewrite L;assumption.
Qed.
Definition array_ranges (tab nodes order:word 64) cap :=
w2n tab+88<=w2n nodes /\ w2n nodes+(cap+1)*32<=w2n order /\ w2n order+(cap+1)*8<=w2n heap_limit.
Theorem allocate_arrays_result {F} (s t:state 64 F) tab nodes cap ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "ncap") (n2w cap) ->
heap_ptr_at s nodes -> w2n tab+88<=w2n nodes -> w2n nodes<=w2n heap_limit -> (cap+1)*32<dimword 64 ->
evaluate(allocate_arrays,s)=(Some(panSem.Return ret),t) ->
exists order,ret=ValWord tab /\ array_ranges tab nodes order cap /\
gas_cell t tab 40=panSem.Word nodes /\ gas_cell t tab 48=panSem.Word order /\ gas_cell t tab 56=panSem.Word(n2w 0) /\
gas_cell t tab 64=panSem.Word(n2w 1) /\ gas_cell t tab 72=panSem.Word(n2w 0) /\ gas_cell t tab 80=panSem.Word(n2w cap) /\
(forall off,off<40 -> gas_cell t tab off=gas_cell s tab off).
Proof.
intros C T Cap Hp Beyond Fit Counts E.
destruct (heap_bind_range _ _ _ _ _ _ _ _ C Hp Fit (array_size_eval _ _ 32 Cap) E)
as (u & final & order & Lu & Mu & Cu & Ou & Room & Limit & Run & Out).
assert (Tu:has_word u (strlit "t") tab /\ has_word u (strlit "nodes") nodes /\ has_word u (strlit "ncap") (n2w cap)).
{ unfold has_word;rewrite Lu,!FLOOKUP_UPDATE;auto. }
destruct Tu as (Tu & Nu & Capu).
destruct (return_after_store _ _ _ _ _ _ Run) as (v & Put & Tail).
destruct (stored_word _ _ _ (Var Local(strlit "nodes")) _ _ (increment_eval u _ _ (n2w 40) Tu) Nu Put) as (_ & Node & Other).
destruct (store_keeps_bindings _ _ _ _ Put) as [Lv Gv].
assert (Ov:heap_ptr_at v order) by (unfold heap_ptr_at;rewrite Gv;exact Ou).
assert (Cv:code v=guest_table) by exact(eq_trans (evaluate_code_invariant _ _ _ _ Put) Cu).
assert (Kv:has_word v (strlit "ncap") (n2w cap)) by (unfold has_word;rewrite Lv;exact Capu).
destruct (heap_bind_range _ _ _ _ _ _ _ _ Cv Ov Limit (array_size_eval v cap 8 Kv) Tail) as (w & z & stop & Lw & Mw & _ & _ & OrdRoom & End & Init & Mfinal).
assert (W:has_word w (strlit "t") tab /\ has_word w (strlit "order") order /\ has_word w (strlit "ncap") (n2w cap)).
{ unfold has_word;rewrite Lw,!FLOOKUP_UPDATE,Lv;auto. }
destruct W as (Tw & Ow & Kw).
destruct (store_trace_sound w w z _ _ _ order_init ret eq_refl (order_init_trace _ _ _ _ Tw Ow Kw) Init) as (-> & _ & Writes).
rewrite !w2n_n2w,N.mod_small in Room by exact Counts;rewrite w2n_n2w,N.mod_small in OrdRoom by lia.
exists order;split;[reflexivity|split;[unfold array_ranges;lia|]].
assert (Read:forall off,off<dimword 64 -> gas_cell t tab off=offset_value (order_writes order (n2w cap)) off (gas_cell v tab off)).
{ intros off Bound;unfold gas_cell;rewrite <-Out,<-Mfinal,Writes,read_written_offset;[rewrite Mw;reflexivity|exact Bound|repeat constructor]. }
repeat split.
- rewrite Read by reflexivity;exact Node.
- rewrite Read by reflexivity;reflexivity.
- rewrite Read by reflexivity;reflexivity.
- rewrite Read by reflexivity;reflexivity.
- rewrite Read by reflexivity;reflexivity.
- rewrite Read by reflexivity;reflexivity.
- intros off Small;rewrite Read by (change (off<18446744073709551616);lia).
cbn [order_writes root_writes offset_value];unfold gas_cell;rewrite Other.
+ rewrite Mu;repeat match goal with |-context[if ?i=? ?j then _ else _]=>destruct (N.eqb_spec i j);[lia|] end;reflexivity.
+ intro Eq;apply offset_equal in Eq;[lia|change (off<18446744073709551616);lia|reflexivity].
Qed.
Lemma leaf_allocation_separation tab nodes order cap idx pos :
array_ranges tab nodes order cap -> w2n idx<=cap -> w2n pos<=cap ->
let tag:=node_field_word nodes idx (n2w 24) in let ordinal:=order_slot order pos in
(tab+n2w 48)%w<>tag /\ tag<>ordinal /\ tag<>(tab+n2w 24)%w /\ ordinal<>(tab+n2w 24)%w /\ tag<>(tab+n2w 56)%w.
Proof.
intros (Header & Nodes & Order) Ix Pos tag ordinal.
change (w2n heap_limit) with 2952790016 in Order.
assert (NF:w2n tag=w2n nodes+w2n idx*32+24).
{ apply (bounded_node_field nodes idx (n2w 24) cap);[change (w2n nodes+(cap+1)*32<=18446744073709551616);lia|exact Ix|reflexivity]. }
assert (OF:w2n ordinal=w2n order+w2n pos*8).
{ unfold ordinal,order_slot,word_add,word_mul;rewrite !w2n_n2w;change (w2n(n2w 8:word 64)) with 8;
change (dimword 64) with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity. }
assert (Field:forall off,off<88 -> w2n(tab+n2w off)%w=w2n tab+off).
{ intros off Small;unfold word_add;rewrite !w2n_n2w;change (dimword 64) with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity. }
repeat split;intro Eq;apply (f_equal w2n) in Eq;rewrite ?Field in Eq by reflexivity;lia.
Qed.
Corollary marked_leaf_in_arrays {F} (s t:state 64 F) tab nodes idx bytes pos order cap ret:
array_ranges tab nodes order cap -> w2n idx<=cap -> w2n pos<=cap ->
has_word s (strlit "t") tab -> has_word s (strlit "nodes") nodes -> has_word s (strlit "n") idx ->
has_word s (strlit "klen") bytes -> has_word s (strlit "pos") pos ->
memaddrs s (tab+n2w 48)%w -> gas_cell s tab 48=panSem.Word order ->
evaluate(leaf_mark_code,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\ valid_field t nodes idx 24 (bytes*n2w 8)%w /\
memory t (order_slot order pos)=panSem.Word idx /\ gas_cell t tab 24=panSem.Word(pos+n2w 1)%w.
Proof.
intros R I P T B Id K Ps D O E;destruct (leaf_allocation_separation _ _ _ _ _ _ R I P) as (A & G & H & L & _).
exact (leaf_mark_result _ _ _ _ _ _ _ _ _ T B Id K Ps D O A G H L E).
Qed.
End Qz159.

Module Qz15a.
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
Import Qz3 Qz1 Qz8c Qz14a Qz14e Qz150 Qz151 Qz152 Qz50 Qz51 Qzd4.
Open Scope N_scope.
Import Qz154 Qz4f Qz67 Qz40 Qz5 Qz68 Qz153.
Local Opaque evaluate guest_table.
Import Qz159.
Fixpoint header_stores (fs:list (N*exp 64)) (q:prog 64):=match fs with
| []=>q | (off,e)::tail=>Seq(write_field off e)(header_stores tail q) end.
Fixpoint header_values {F} (s:state 64 F) (fs:list (N*exp 64)) (ws:field_writes):Prop:=
match fs,ws with
| [],[]=>True
| (off,e)::tail,(j,w)::rest=>off=j /\ (forall u:state 64 F,locals u=locals s -> eval u e=Some(ValWord w)) /\ header_values s tail rest
| _,_=>False end.
Lemma header_stores_run {F} (orig:state 64 F) tab fs ws tail:
header_values orig fs ws -> forall (s t:state 64 F) ret,locals s=locals orig -> has_word orig (strlit "t") tab ->
evaluate(header_stores fs tail,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s /\ globals u=globals s /\ code u=code s /\
(forall a,memory u a=written_value tab ws a (memory s a)) /\ evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
revert ws;induction fs as [|[off e] fs IH];intros ws Check s t ret L T E;destruct ws as [|[j w] ws];try contradiction.
- exists s;repeat split;assumption || reflexivity.
- destruct Check as (<- & W & More);destruct (return_after_store _ _ _ _ _ _ E) as (u & Put & Run).
assert (Ts:has_word s (strlit "t") tab) by (unfold has_word;rewrite L;exact T).
destruct (stored_word _ _ _ _ _ _ (increment_eval s _ _ (n2w off) Ts) (W s L) Put) as (_ & New & Old).
destruct (store_keeps_bindings _ _ _ _ Put) as (Lu & Gu).
destruct (IH _ More u t ret (eq_trans Lu L) T Run) as (v & Lv & Gv & Cv & Mem & End).
exists v;split;[congruence|split;[congruence|split;[exact(eq_trans Cv (evaluate_code_invariant _ _ _ _ Put))|split;[|exact End]]]].
intro a;rewrite Mem;cbn [written_value];destruct (decide _) as [->|D];[rewrite New|rewrite Old by exact D];reflexivity.
Qed.
Definition basic_fields:list (N*exp 64):=[(0,Var Local(strlit "key_len"));(8,Var Local(strlit "stride"));(16,Var Local(strlit "cap"));(24,Const(n2w 0))].
Definition key_array_size:exp 64:=Panop Mul [Op Add [Var Local(strlit "ncap");Const(n2w 1)];Var Local(strlit "stride")].
Definition allocate_keys:=DecCall (strlit "keys") One (strlit "alloc") [key_array_size]
(Seq(write_field 32 (Var Local(strlit "keys"))) allocate_arrays).
Definition init_table_fields:=header_stores basic_fields allocate_keys.
Definition basic_words len stride cap:field_writes:=[(0,len);(8,stride);(16,cap);(24,n2w 0)].
Definition key_array_fields {F} (t:state 64 F) tab (nodes:word 64) cap:=exists keys stride,
gas_cell t tab 8=panSem.Word stride /\ gas_cell t tab 32=panSem.Word keys /\ w2n tab+88<=w2n keys /\
w2n keys+w2n(n2w(cap+1)*stride)%w<=w2n nodes.
Definition fresh_heap_table {F} (t:state 64 F) tab len cap:=exists nodes order,
array_ranges tab nodes order cap /\ gas_cell t tab 0=panSem.Word len /\ gas_cell t tab 24=panSem.Word(n2w 0) /\
gas_cell t tab 40=panSem.Word nodes /\ gas_cell t tab 48=panSem.Word order /\ gas_cell t tab 56=panSem.Word(n2w 0) /\
gas_cell t tab 64=panSem.Word(n2w 1) /\ gas_cell t tab 72=panSem.Word(n2w 0) /\ gas_cell t tab 80=panSem.Word(n2w cap) /\
key_array_fields t tab nodes cap.
Theorem init_fields_result {F} (s t:state 64 F) tab keys len stride raw cap ret:
code s=guest_table -> heap_ptr_at s keys -> w2n tab+88<=w2n keys -> w2n keys<=w2n heap_limit ->
has_word s (strlit "t") tab -> has_word s (strlit "key_len") len -> has_word s (strlit "stride") stride ->
has_word s (strlit "cap") raw -> has_word s (strlit "ncap") (n2w cap) -> (cap+1)*32<dimword 64 ->
evaluate(init_table_fields,s)=(Some(panSem.Return ret),t) -> ret=ValWord tab /\ fresh_heap_table t tab len cap.
Proof.
intros C Hp HFit Fit T L S R K Small Run.
assert (Values:header_values s basic_fields (basic_words len stride raw)).
{ unfold basic_fields,basic_words;cbn [header_values];repeat split;intros u Lu;cbn [eval];rewrite ?Lu;assumption || reflexivity. }
destruct (header_stores_run s tab _ _ _ Values s t ret eq_refl T Run) as (u & Lu & Gu & Cu & Init & KeyRun).
assert (bytes:eval u key_array_size=Some(ValWord((n2w(cap+1))*stride)%w)).
{ cbn [key_array_size eval extra.OPT_MMAP];rewrite Lu,K,S;change (Some(ValWord(((n2w cap:word 64)+(n2w 1+n2w 0))*stride)%w)=Some(ValWord(n2w(cap+1)*stride)%w));rewrite (proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
assert (Hu:heap_ptr_at u keys) by (unfold heap_ptr_at;rewrite Gu;exact Hp).
destruct (heap_bind_range _ _ _ _ _ _ _ _ (eq_trans Cu C) Hu Fit bytes KeyRun)
as (v & last & nodes & Lv & Mv & Cv & Nv & KeyRoom & NodeFit & Stores & End).
assert (Tv:has_word v (strlit "t") tab /\ has_word v (strlit "keys") keys /\ has_word v (strlit "ncap") (n2w cap)).
{ unfold has_word;rewrite Lv,!FLOOKUP_UPDATE,Lu;auto. }
destruct Tv as (Tv & Key & Kv);destruct (return_after_store _ _ _ _ _ _ Stores) as (z & Put & Tail).
destruct (stored_word _ _ _ (Var Local(strlit "keys")) _ _ (increment_eval v _ _ (n2w 32) Tv) Key Put) as (_ & KeySlot & Old).
destruct (store_keeps_bindings _ _ _ _ Put) as (Lz & Gz).
assert (Tz:has_word z (strlit "t") tab) by (unfold has_word;rewrite Lz;exact Tv).
assert (Kz:has_word z (strlit "ncap") (n2w cap)) by (unfold has_word;rewrite Lz;exact Kv).
assert (Nz:heap_ptr_at z nodes) by (unfold heap_ptr_at;rewrite Gz;exact Nv).
destruct (allocate_arrays_result z last tab nodes cap ret (eq_trans (evaluate_code_invariant _ _ _ _ Put) Cv) Tz Kz Nz ltac:(lia) NodeFit Small Tail)
as (order & -> & Ranges & No & Or & Root & Next & Free & Capacity & Lower).
split;[reflexivity|exists nodes,order;unfold gas_cell in *;rewrite <-End;split;[exact Ranges|]].
assert (Keys:key_array_fields t tab nodes cap).
{ exists keys,stride;unfold gas_cell;rewrite <-End;split.
- rewrite Lower by reflexivity;rewrite Old,Mv,Init,read_written_offset;try reflexivity;try solve [repeat constructor];
intro Eq;apply offset_equal in Eq;try reflexivity;discriminate.
- split;[rewrite Lower by reflexivity;exact KeySlot|auto]. }
repeat split;try assumption;rewrite Lower by reflexivity;rewrite Old,Mv,Init,read_written_offset;try reflexivity;try solve [repeat constructor];
intro Eq;apply offset_equal in Eq;try reflexivity;discriminate.
Qed.
End Qz15a.

Module Qz15b.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qz0.
Open Scope N_scope.

Import Qz1.

Import Qz2.

Import Qz3.
Import string.
Import Ast.
Definition ci:=strlit "i".
Definition cn:=strlit "n".
Definition cmp_shape:=match function_body guestFn_memeq with
| Dec _ _ _ (Seq (If g (Seq a (Seq b (Seq c (Seq (While _ wide) (While _ word))))) _) (Seq (While _ bytes) (Seq (While _ last) (panLang.Return r)))) =>
(Build_scan_parts g wide word bytes last r,(a,b,c))
| _=>(Build_scan_parts (Const(n2w 0)) panLang.Skip panLang.Skip panLang.Skip panLang.Skip (Const(n2w 0)),(panLang.Skip,panLang.Skip,panLang.Skip)) end.
Definition cmp_program:=let parts:=fst cmp_shape in let '(a,b,c):=snd cmp_shape in
Dec ci One (Const(n2w 0)) (Seq (If (alignment_test parts) (Seq a (Seq b (Seq c
(Seq (chunk ci cn 32 (wide_block parts)) (chunk ci cn 8 (word_block parts)))))) panLang.Skip)
(scan_suffix ci cn parts)).
Lemma cmp_program_shape:cmp_program=function_body guestFn_memeq. Proof. reflexivity. Qed.
Fixpoint break_free (p:prog 64):bool:=match p with
| Seq a b | If _ a b=>break_free a && break_free b
| Assign Local _ _ | panLang.Return _ | panLang.Skip=>true | _=>false end.
Lemma break_free_sound {F} p:break_free p=true -> forall (s t:state 64 F),evaluate(p,s)<>(Some panSem.Break,t).
Proof.
induction p;cbn [break_free];intros C st final E;try discriminate C;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
all:try solve [discriminate E].
- destruct v;try discriminate C;destruct (eval st _) in E;try discriminate E;destruct (is_valid_value _ _ _ _) in E;discriminate E.
- rewrite fix_clock_evaluate in E;apply Bool.andb_true_iff in C as [A B].
destruct (evaluate(p1,st)) as [[r|] u] eqn:R in E;[injection E as -> ->;exact(IHp1 A _ _ R)|exact(IHp2 B _ _ E)].
- apply Bool.andb_true_iff in C as [A B];destruct (eval st _) as [[[w]|fs|nm fs]|] in E;try discriminate E;destruct (negb _) in E;[exact(IHp1 A _ _ E)|exact(IHp2 B _ _ E)].
- destruct (eval st _) in E;try discriminate E;destruct (_<=?_) in E;discriminate E.
Qed.
Definition comparison_chunk d body:=counter_effect ci body=Some d /\ counter_effect cn body=Some 0 /\ source_cost body=Some 0 /\ break_free body=true.
Lemma comparison_segment {F} x size d full body:x<=size -> 0<d -> size+d<dimword 64 -> (full=false -> d=1) -> comparison_chunk d body ->
@segment F ci cn size x (While(chunk_guard ci cn d full) body) (chunk_count x size d) (chunk_end x size d).
Proof.
intros Le D Fit Unit (I & N & Free & B) s Cur;apply (chunk_scan_until_exit ci cn body d full size D Fit Unit I N Free (break_free_sound _ B) x s Le Cur).
Qed.
Lemma compare_constant {F} size x p:counter_effect ci p=Some 0 -> counter_effect cn p=Some 0 -> source_cost p=Some 0 ->
@segment F ci cn size x p 0 x.
Proof.
intros I N Z s [Ix Len];pose proof(counter_effect_sound _ _ _ I s _ Ix) as J;pose proof(counter_effect_sound _ _ _ N s _ Len) as L;
pose proof(source_cost_sound _ _ Z s) as K;destruct (evaluate(p,s)) as [res u];split;[exact K|intros ->;cbn [effect_post] in J,L;rewrite (proj1 WORD_ADD_0) in J,L;split;assumption].
Qed.
Definition cmp_parts:=fst cmp_shape.
Definition cmp20:=fst(fst(snd cmp_shape)).
Definition cmp32:=snd(fst(snd cmp_shape)).
Definition cmp52:=snd(snd cmp_shape).
Lemma comparison_checks:comparison_chunk 32 (wide_block cmp_parts) /\ comparison_chunk 8 (word_block cmp_parts) /\
comparison_chunk 8 (byte_block cmp_parts) /\ comparison_chunk 1 (last_byte cmp_parts).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma memeq_length_ticks {F} (s:state 64 F) size:has_word s cn (n2w size) -> size+32<dimword 64 ->
clock s<=size/8+size mod 8+clock(snd(evaluate(function_body guestFn_memeq,s))).
Proof.
intros Nw Fit;rewrite <-scan_cost_exact.
destruct comparison_checks as (Wide & Word & Byte & Last).
set (y:=chunk_end 0 size 32);set (z:=chunk_end y size 8).
assert (Y:y<=size) by (apply chunk_end_le;lia).
assert (Z:z<=size) by (apply chunk_end_le;lia).
assert (Suffix:forall x,x<=size -> @segment F ci cn size x (scan_suffix ci cn cmp_parts) (suffix_cost x size) size).
{ intros x Le;unfold scan_suffix,suffix_cost,chunk;eapply join_segment;[apply comparison_segment;[assumption|lia|lia|discriminate|exact Byte]|].
rewrite <- (N.add_0_r (chunk_count (chunk_end x size 8) size 1)) at 1;eapply join_segment.
- apply comparison_segment;[apply chunk_end_le|..];lia || assumption.
- intros st C;rewrite evaluate_eqn;cbn [evaluate_body];destruct (eval _ _);[destruct (_<=?_)|];cbn [clock empty_locals set_locals];split;[lia|discriminate|lia|discriminate|lia|discriminate]. }
set (blocks:=Seq (chunk ci cn 32 (wide_block cmp_parts)) (chunk ci cn 8 (word_block cmp_parts))).
assert (Aligned:@segment F ci cn size 0 blocks (chunk_count 0 size 32+chunk_count y size 8) z).
{ unfold blocks,chunk;eapply join_segment;apply comparison_segment;try assumption;lia || discriminate. }
set (pre:=Seq cmp20 (Seq cmp32 (Seq cmp52 blocks))).
assert (Prefix:@segment F ci cn size 0 pre (chunk_count 0 size 32+chunk_count y size 8) z).
{ unfold pre;do 3 (apply (join_segment ci cn size 0 _ 0 0);[apply compare_constant;reflexivity|]);exact Aligned. }
set (main:=Seq (If (alignment_test cmp_parts) pre panLang.Skip) (scan_suffix ci cn cmp_parts)).
assert (Checked:@segment F ci cn size 0 main (scan_cost size) size).
{ unfold main,scan_cost;fold y z;apply branch_segment.
- eapply join_segment;[exact Prefix|apply Suffix,Z].
- intro st;intro Cur;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip);exact(Suffix 0 (N.le_0_l _) st Cur). }
change (clock s<=scan_cost size+clock(snd(evaluate(Dec ci One (Const(n2w 0)) main,s)))).
rewrite evaluate_eqn;cbn [evaluate_body eval];destruct (bool_decide _);[|cbn [snd];lia].
set (entry:=set_locals _ s);assert (C:cursor entry ci cn 0 size).
{ unfold cursor,entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|exact Nw]. }
specialize (Checked entry C);destruct (evaluate(main,entry)) as [r t];exact(proj1 Checked).
Qed.
End Qz15b.

Module Qz15c.
Import Base.
Import words.
Import panSem.
Import Qz3 Qz1 Qz15b Qz12 Qzc Qz10.
Import Ast.
Open Scope N_scope.
Definition compare_length_price size :=
match loop_prices statement_steps (function_body guestFn_memeq) with
| Some(base,rate)=>Some(base+rate*(size/8+size mod 8))
| None=>None end.
Lemma compare_length_bound {F} (s:state 64 F) size price k :
compare_length_price size=Some price -> has_word s cn (n2w size) ->
size+32<dimword 64 -> source_work statement_steps (function_body guestFn_memeq) s=Some k -> k<=price.
Proof.
unfold compare_length_price;destruct (loop_prices _ _) as [[base rate]|] eqn:Quote;[|discriminate].
intros [= <-] N Fit Work;pose proof (reflected_loop_work _ _ _ _ s k Quote Work) as Bound.
pose proof (memeq_length_ticks s size N Fit);nia.
Qed.
End Qz15c.

Module Qz15d.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qz0.
Open Scope N_scope.

Import Qz1.

Import Qz2.

Import Qz3.
Import string.
Import Ast.
Import Qz15b Qz15c Qzc Qz12 Qz10 Qz11.
Import panProps.
Definition comparison_site:=match function_body guestFn_htab_del with
| Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ (Seq _ (Dec _ _ _ q))))=>q
| _=>panLang.Skip end.
Definition comparison_tail:=match comparison_site with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition comparison_args:=match comparison_site with DecCall _ _ _ es _=>es|_=>[] end.
Definition compare_and_repair_price size:=
match compare_length_price size,loop_prices statement_steps comparison_tail with
| Some c,Some(b,0)=>Some(statement_steps comparison_site+(c+b))
| _,_=>None end.
Definition comparison_code {F} (s:state 64 F):=FLOOKUP (code s) (strlit "memeq")=
Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(function_body guestFn_memeq,One)).
Lemma deletion_comparison_work {F} (s:state 64 F) size price k :
comparison_code s -> has_word s (strlit "klen") (n2w size) -> size+32<dimword 64 ->
compare_and_repair_price size=Some price -> source_work statement_steps comparison_site s=Some k -> k<=price.
Proof.
intros Fn Len Fit;unfold compare_and_repair_price.
destruct (compare_length_price size) as [cp|] eqn:CP;[|discriminate].
destruct (loop_prices statement_steps comparison_tail) as [[base rate]|] eqn:Q;[|discriminate].
destruct rate;[|discriminate];intros [= <-] W.
change comparison_site with (DecCall (strlit "eq") One (strlit "memeq") comparison_args comparison_tail) in W.
change (statement_steps comparison_site) with (statement_steps (DecCall (strlit "eq") One (strlit "memeq") comparison_args comparison_tail)).
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A in W;[|injection W as <-;change (statement_steps comparison_site<=statement_steps comparison_site+(cp+base));lia].
destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L in W;[|injection W as <-;change (statement_steps comparison_site<=statement_steps comparison_site+(cp+base));lia].
unfold lookup_code in L;unfold comparison_code in Fn;rewrite Fn in L.
cbv beta iota zeta delta [comparison_args comparison_site function_body guestFn_htab_del body] in A.
cbn [extra.OPT_MMAP] in A.
repeat match type of A with context [eval s ?e] => first [change (eval s e) with (FLOOKUP(locals s)(strlit "klen")) in A;rewrite Len in A
| destruct (eval s e) eqn:? in A;try discriminate A] end.
injection A as <-;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
destruct (clock s=?0) in W;[injection W as <-;change (statement_steps comparison_site<=statement_steps comparison_site+(cp+base));lia|].
lazymatch type of W with context [evaluate(?p,?st)]=>set (entry:=st) in *;destruct (evaluate(p,entry)) as [res u] eqn:Run in W end.
lazymatch type of W with context [source_work _ ?p entry]=>change p with (function_body guestFn_memeq) in W end.
destruct (source_work_total statement_steps (function_body guestFn_memeq) entry) as [h H];rewrite H in W.
assert (Arg:has_word entry cn (n2w size)) by reflexivity.
pose proof (compare_length_bound entry size cp h CP Arg Fit H) as Bound.
destruct res as [res|];[destruct res|];cbn beta iota in W;try solve [injection W as <-;change (statement_steps comparison_site+(h+0)<=statement_steps comparison_site+(cp+base));lia].
destruct (_ && _)%bool in W;[|injection W as <-;change (statement_steps comparison_site+(h+0)<=statement_steps comparison_site+(cp+base));lia].
lazymatch type of W with context [source_work _ comparison_tail ?st]=>destruct (source_work_total statement_steps comparison_tail st) as [j J];rewrite J in W;pose proof (reflected_loop_work _ _ _ _ st j Q J) as Tail end.
injection W as <-;change (statement_steps comparison_site+(h+j)<=statement_steps comparison_site+(cp+base));lia.
Qed.
End Qz15d.

Module Qz15e.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qz0.
Open Scope N_scope.

Import Qz1.

Import Qz2.

Import Qz3.
Import string.
Import Ast.
Import Qz15b Qz15c Qzc Qz12 Qz10 Qz11.
Import panProps.
Import Qz15d.
Definition field_of_table n:exp 64:=panLang.Load One (increment (strlit "t") (n2w n)).
Definition no_leaf:exp 64:=Cmp Equal (Var Local (strlit "leaf")) (Const(n2w 0)).
Definition leaf_guard:=If no_leaf (panLang.Return (Const(n2w 0))) panLang.Skip.
Definition after_lookup:=Seq leaf_guard (Dec (strlit "keys") One (field_of_table 32) comparison_site).
Definition lookup_site:=DecCall (strlit "leaf") One (strlit "htab_find_leaf") [Var Local (strlit "t");Var Local (strlit "key")] after_lookup.
Lemma deletion_shape:function_body guestFn_htab_del=
Dec (strlit "klen") One (field_of_table 0) (Dec (strlit "stride") One (field_of_table 8) lookup_site).
Proof. reflexivity. Qed.
Lemma after_lookup_work {F} (s:state 64 F) size price k :
comparison_code s -> has_word s (strlit "klen") (n2w size) -> size+32<dimword 64 ->
compare_and_repair_price size=Some price -> source_work statement_steps after_lookup s=Some k -> k<=11+price.
Proof.
intros Fn Len Fit Quote W;rewrite source_work_unfold in W;unfold after_lookup in W;cbn [work_layer] in W.
rewrite (evaluate_eqn leaf_guard) in W;cbn [leaf_guard evaluate_body] in W.
destruct (eval s no_leaf) as [[[w]|fs|nm fs]|] eqn:G in W;cbn [leaf_guard work_layer] in W;rewrite ?G in W;
try (injection W as <-;change (5<=11+price);lia).
destruct (negb _) in W.
- rewrite (evaluate_eqn (panLang.Return _)) in W;cbn [evaluate_body eval] in W;destruct (_<=?_) in W;injection W as <-;change (7<=11+price);lia.
- rewrite (evaluate_eqn panLang.Skip) in W;cbn [evaluate_body] in W.
destruct (eval s (field_of_table 32)) as [v|] eqn:V in W;[destruct (bool_decide _) in W|];try (injection W as <-;change (11<=11+price);lia).
set (entry:=set_var (strlit "keys") v s).
assert (Le:has_word entry (strlit "klen") (n2w size)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
destruct (source_work_total statement_steps comparison_site entry) as [h H].
pose proof (deletion_comparison_work entry size price h Fn Le Fit Quote H) as Bound.
rewrite source_work_unfold in H;fold entry in W.
change (work_layer statement_steps (source_work statement_steps) comparison_site (set_locals (locals s |+ (strlit "keys",v)) s)) with (work_layer statement_steps (source_work statement_steps) comparison_site entry) in W.
rewrite H in W;injection W as <-;change (1+(5+(5+h))<=11+price);lia.
Qed.
Definition lookup_code_binding {F} (s:state 64 F):=FLOOKUP (code s) (strlit "htab_find_leaf")=
Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One)).
Definition lookup_bound_at {F} (s:state 64 F) tab price:=forall ls,
let entry:=set_locals ls (dec_clock s) in
has_word entry (strlit "t") tab -> forall r u h,
evaluate(function_body guestFn_htab_find_leaf,entry)=(r,u) -> r<>Some TimeOut ->
source_work statement_steps (function_body guestFn_htab_find_leaf) entry=Some h -> h<=price.
Lemma deletion_lookup_work {F} (s:state 64 F) tab size price leaf_price r t k :
comparison_code s -> lookup_code_binding s -> has_word s (strlit "t") tab -> has_word s (strlit "klen") (n2w size) ->
size+32<dimword 64 -> compare_and_repair_price size=Some price -> lookup_bound_at s tab leaf_price ->
evaluate(lookup_site,s)=(r,t) -> r<>Some TimeOut -> source_work statement_steps lookup_site s=Some k ->
k<=3+(leaf_price+(11+price)).
Proof.
intros Fn Lfn T K Fit Quote Paid E Good W;unfold lookup_site in E,W.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
cbn [extra.OPT_MMAP eval] in W,E;rewrite T in W,E;destruct (FLOOKUP (locals s) (strlit "key")) as [key|] eqn:Key;[|injection W as <-;change (3<=3+(leaf_price+(11+price)));lia].
cbn [option.OPTION_BIND Basics.compose] in W,E;unfold lookup_code in W,E;unfold lookup_code_binding in Lfn;rewrite Lfn in W,E.
destruct (_ && _)%bool;[|injection W as <-;change (3<=3+(leaf_price+(11+price)));lia].
destruct (clock s=?0);[injection W as <-;change (3<=3+(leaf_price+(11+price)));lia|].
rewrite fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?p,?st)]=>set (entry:=st) in *;destruct (evaluate(p,entry)) as [out mid] eqn:Run end.
assert (Ok:out<>Some TimeOut) by (intro Eq;subst out;injection E as <- _;contradiction).
destruct (source_work_total statement_steps (function_body guestFn_htab_find_leaf) entry) as [h H];rewrite H in W.
lazymatch type of Run with evaluate(_,entry)=_=>unfold entry in Run at 1 end.
lazymatch type of Run with evaluate(_,set_locals ?ls _)=_=>pose proof (Paid ls ltac:(reflexivity) out mid h Run Ok H) as Bound end.
destruct out as [out|];[destruct out|];cbn beta iota in W;try (injection W as <-;change (3+(h+0)<=3+(leaf_price+(11+price)));lia).
destruct (_ && _)%bool in W;[|injection W as <-;change (3+(h+0)<=3+(leaf_price+(11+price)));lia].
lazymatch type of W with context [source_work _ after_lookup ?st]=>set (cont:=st) in W end.
assert (Code:comparison_code cont).
{ unfold comparison_code in *;change (code cont) with (code mid);rewrite (evaluate_code_invariant _ _ _ _ Run);exact Fn. }
assert (Len:has_word cont (strlit "klen") (n2w size)) by (unfold cont,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
destruct (source_work_total statement_steps after_lookup cont) as [j J];rewrite J in W.
pose proof(after_lookup_work cont size price j Code Len Fit Quote J);injection W as <-;change (3+(h+j)<=3+(leaf_price+(11+price)));lia.
Qed.
Definition deletion_key_price lookup size:=option_map (fun c=>5+(5+(3+(lookup+(11+c))))) (compare_and_repair_price size).
Theorem full_deletion_work {F} (s:state 64 F) tab size lookup price r t k :
comparison_code s -> lookup_code_binding s -> has_word s (strlit "t") tab ->
eval s (field_of_table 0)=Some(ValWord(n2w size)) -> size+32<dimword 64 ->
lookup_bound_at s tab lookup -> deletion_key_price lookup size=Some price ->
evaluate(function_body guestFn_htab_del,s)=(r,t) -> r<>Some TimeOut ->
source_work statement_steps (function_body guestFn_htab_del) s=Some k -> k<=price.
Proof.
intros Fn Lfn T Size Fit Paid;unfold deletion_key_price;destruct (compare_and_repair_price size) as [c|] eqn:Quote;[|discriminate].
intros [= <-] E Good W;rewrite deletion_shape in W,E;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Size in E,W;cbn [ValWord shape_of] in W,E.
rewrite (proj2 (bool_decide_spec (One=One)) eq_refl) in W,E;cbn iota in W,E.
set (first:=set_var (strlit "klen") (ValWord(n2w size)) s).
change (set_locals (locals s |+ (strlit "klen",ValWord(n2w size))) s) with first in E,W.
lazymatch type of E with context[evaluate(?p,first)]=>destruct (evaluate(p,first)) as [out u] eqn:Run in E end;injection E as -> _.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct (eval first (field_of_table 8)) as [stride|] eqn:V;[|injection W as <-;change (10<=5+(5+(3+(lookup+(11+c)))));lia].
destruct (bool_decide _) eqn:Sh in Run;rewrite Sh in W;[|injection W as <-;change (10<=5+(5+(3+(lookup+(11+c)))));lia].
set (entry:=set_var (strlit "stride") stride first).
change (set_locals (locals first |+ (strlit "stride",stride)) first) with entry in W,Run.
destruct (evaluate(lookup_site,entry)) as [res z] eqn:Site in Run;injection Run as -> _.
assert (Te:has_word entry (strlit "t") tab /\ has_word entry (strlit "klen") (n2w size)).
{ unfold entry,first,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact T|reflexivity]. }
destruct (source_work_total statement_steps lookup_site entry) as [h H].
pose proof (deletion_lookup_work entry tab size c lookup r z h Fn Lfn (proj1 Te) (proj2 Te) Fit Quote Paid Site Good H) as Bound.
rewrite source_work_unfold in H;rewrite H in W;injection W as <-;change (5+(5+h)<=5+(5+(3+(lookup+(11+c)))));lia.
Qed.
End Qz15e.

Module Qz15f.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1 Qz3 Qz5 Qz14a Qzd4 Qz18 Qzc Qz10 Qzb5 Qzcb Qz151 Qz152 Qz15e Qz15d Qz14f Qzc7.
Open Scope N_scope.
Theorem ordered_deletion_price {F} (s:state 64 F) tab size nodes root live tag price r t k :
mapped s -> has_word s (strlit "t") tab -> size+32<dimword 64 ->
(forall off w,(off,w)=(0,n2w size) \/ (off,w)=(40,nodes) \/ (off,w)=(56,root) ->
memaddrs s (tab+n2w off)%w /\ gas_cell s tab off=panSem.Word w) ->
(root<>n2w 0 -> ordered_nodes s nodes (n2w size*n2w 8)%w live tag /\ live root) ->
deletion_key_price (lookup_table_price root (size*8)) size=Some price ->
evaluate(function_body guestFn_htab_del,s)=(r,t) -> r<>Some TimeOut ->
source_work statement_steps (function_body guestFn_htab_del) s=Some k -> k<=price.
Proof.
intros M T Fit H O Calc E Nt W.
apply (full_deletion_work s tab size (lookup_table_price root (size*8)) price r t k);try assumption.
- unfold comparison_code;rewrite (proj1 M);vm_compute;reflexivity.
- unfold lookup_code_binding;rewrite (proj1 M);vm_compute;reflexivity.
- destruct (H 0 (n2w size) ltac:(auto)) as [D V];exact(header_read_at _ _ _ _ T D V).
- intros ls entry Te;apply (lookup_table_at entry tab (n2w size) nodes root live tag (size*8));[exact M|exact Te|exact H|exact O|].
rewrite w2n_n2w,N.mod_small by lia;lia.
Qed.


Import Qz80.
End Qz15f.
