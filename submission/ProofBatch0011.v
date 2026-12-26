From Candidate Require Import ProofBatch0000 ProofBatch0009 ProofBatch0010 ProofBatch0003 ProofBatch0007 ProofBatch0008 ProofBatch0005 ProofBatch0004 ProofBatch0001 ProofBatch0006.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.backend Require backend_common.
From InitE.Guest Require Ast GasLimit.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics Require ast.

Module Qz160.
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
Import Qzd Qz12e Qz12f.
Open Scope N_scope.

Import asm.
Import Qz130 Qz131 Qz132 Qzf Qz1e.
Import Qz133 Qz134.
Import Qz135 Qz13f Qz146 Qz12d.
Import Qz147 Qz140.
Import Qz148 Qz6f Qzf6 Qz119 Qz105 Qz12f.
Local Opaque evaluate guest_table.
Import Qz159 Qzeb Qzec Qzfc Qz116 Qz145 Qz104.

Lemma scoped_cost {F} (s:state 64 F) key shape fn es tail a b : mapped s ->
(forall args p ls sh,extra.OPT_MMAP (eval s) es=Some args ->
lookup_code (code s) fn args=Some(p,(ls,sh)) ->
let entry:=set_locals ls (dec_clock s) in Qz119.work_at entry p a /\
forall ret u,evaluate(p,entry)=(Some(panSem.Return ret),u) ->
Qz119.work_at (set_var key ret (set_locals (locals s) u)) tail b) ->
Qz119.work_at s (DecCall key shape fn es tail) (statement_steps (DecCall key shape fn es tail)+(a+b)).
Proof.
intros M step r t k E ok W;rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [args|] eqn:A;[|injection W as <-;lia].
destruct (lookup_code _ _ _) as [[p [ls sh]]|] eqn:L;[|injection W as <-;lia].
destruct (clock s=?0);[injection W as <-;lia|];rewrite ?fix_clock_evaluate in E.
destruct (step _ _ _ _ eq_refl L) as [Pay Cont].
set (entry:=set_locals ls (dec_clock s)) in *.
destruct (evaluate(p,entry)) as [out u] eqn:B.
assert (nt:out<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct (source_work_total statement_steps p entry) as [j J];rewrite J in W.
pose proof (Pay _ _ _ B nt J) as H;destruct out as [out|];try destruct out;cbn beta iota in W;
try solve [injection W as <-;lia].
destruct (andb _ _);[|injection W as <-;lia].
match type of W with context[source_work _ tail ?st]=>destruct (source_work_total statement_steps tail st) as [h Z];rewrite Z in W;
destruct (evaluate(tail,st)) as [res last] eqn:T;injection E as <- _;
pose proof (Cont _ _ eq_refl res last h T ok Z) end;injection W as <-;lia.
Qed.
Import Qzad.
Definition inverse_body :=function_body guestFn_modinv_bin.
Definition inverse_entry_tail:=match inverse_body with DecCall _ _ _ _ tl=>tl|_=>panLang.Skip end.
Definition zero_test :=seq_head inverse_entry_tail.
Definition init_inverse :=seq_tail 1 inverse_entry_tail.
Definition after_loop :=seq_tail 1 (drop_declarations init_inverse).
Definition zero_fn:=function_body guestFn_u256_is_zero.
Definition routine_quote :=match normal_quote (normal_lookup inverse_table) zero_fn,
normal_quote (normal_lookup inverse_table) zero_test, inverse_loop_quote,
normal_quote (normal_lookup inverse_table) after_loop with
| Some a,Some b,Some c,Some d=>Some (statement_steps inverse_body+(a+(1+(b+declaration_work init_inverse (1+(c+d))))))|_,_,_,_=>None end.

Lemma shape_is_quad (v0:v 64) : shape_of v0=quad_shape -> is_quad v0.
Proof.
destruct v0 as [|vs|];try discriminate;intro Sh.
destruct vs as [|a vs];[discriminate Sh|];destruct vs as [|b vs];[discriminate Sh|];
destruct vs as [|c vs];[discriminate Sh|];destruct vs as [|d vs];[discriminate Sh|];
destruct vs;[|discriminate Sh].
destruct a as [[a]| | ],b as [[b]| | ],c as [[c]| | ],d as [[d]| | ];try discriminate Sh.
exists a,b,c,d;reflexivity.
Qed.
Lemma checked_declare {F} key sh e p (s:state 64 F) n :
(forall v,eval s e=Some v -> shape_of v=sh -> Qz119.work_at (set_var key v s) p n) ->
Qz119.work_at s (Dec key sh e p) ((1+operand_steps e)+n).
Proof.
intros step r t k E ok W;rewrite source_work_unfold in W;cbn [work_layer] in W;
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s e) as [v|] eqn:V;[destruct (bool_decide _) eqn:S|];
try solve [injection W as <-;cbn [statement_steps];lia].
apply bool_decide_spec in S.
destruct (source_work_total statement_steps p (set_var key v s)) as [h H].
rewrite <-source_work_unfold in W;change (prefix_grade (statement_steps (Dec key sh e p)) (source_work statement_steps p (set_var key v s))=Some k) in W;rewrite H in W.
destruct (evaluate(p,set_locals (locals s |+ (key,v)) s)) as [res u] eqn:R;injection E as <- _.
pose proof (step v eq_refl (eq_sym S) res u h R ok H);injection W as <-;apply N.add_le_mono_l;assumption.
all:injection W as <-;change ((1+operand_steps e)+0<=(1+operand_steps e)+n);apply N.add_le_mono_l;lia.
Qed.
Fixpoint checked_declarations {F} (s:state 64 F) (p:prog 64) (P:state 64 F->Prop) :=
match p with Dec key sh e tail=>forall v,eval s e=Some v -> shape_of v=sh -> checked_declarations (set_var key v s) tail P
| _=>P s end.
Lemma checked_prefix {F} p (s:state 64 F) n :
checked_declarations s p (fun u=>Qz119.work_at u (drop_declarations p) n) ->
Qz119.work_at s p (declaration_work p n).
Proof.
revert p s;fix IH 1;intros p s;destruct p;try exact (fun h=>h).
cbn [checked_declarations drop_declarations declaration_work];intro H;apply checked_declare;
intros v E Sh;apply (IH p _ (H v E Sh)).
Qed.

Lemma init_ready {F} (s:state 64 F) (P:state 64 F->Prop) : mapped s ->
(forall u a b,mapped u -> inverse_values u a b -> P u) -> checked_declarations s init_inverse P.
Proof.
intros M use;cbn [init_inverse seq_tail inverse_entry_tail inverse_body function_body guestFn_modinv_bin body checked_declarations].
intros v Av Sv w Bw Sw i Iv Si j Jv Sj.
destruct (shape_is_quad v Sv) as (a & b & c & d & ->).
destruct (shape_is_quad w Sw) as (e & f & g & h & ->).
cbn [eval set_var set_locals locals] in Bw;rewrite FLOOKUP_UPDATE in Bw.
change (FLOOKUP (locals s)(strlit "m")=Some(quad e f g h)) in Bw.
injection Iv as <-;injection Jv as <-.
apply (use _ (limbs_value [a;b;c;d]) (limbs_value [e;f;g;h]));[exact M|].
repeat split.
- exists (quad a b c d);split;[cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exists a,b,c,d;auto].
- exists (quad e f g h);split;[cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exists e,f,g,h;auto].
- exists (n2w 1),(n2w 0),(n2w 0),(n2w 0);unfold holds_limbs;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exists (n2w 0),(n2w 0),(n2w 0),(n2w 0);unfold holds_limbs;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exists e,f,g,h;unfold holds_limbs;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Bw.
Qed.
Lemma routine_quote_sound {F} price : routine_quote=Some price ->
forall (s:state 64 F),mapped s ->
Qz119.work_at s inverse_body price.
Proof.
intros Q s M;unfold routine_quote in Q.
destruct (normal_quote _ zero_fn) as [a|] eqn:Z;[|discriminate Q].
destruct (normal_quote _ zero_test) as [b|] eqn:T;[|discriminate Q].
destruct inverse_loop_quote as [c|] eqn:Loop;[|discriminate Q].
destruct (normal_quote _ after_loop) as [d|] eqn:D;[|discriminate Q].
injection Q as <-;apply (scoped_cost s (strlit "az") One (strlit "u256_is_zero") [Var Local(strlit "a")] inverse_entry_tail a (1+(b+declaration_work init_inverse (1+(c+d)))));[exact M|].
intros args p ls sh Arg L entry.
assert (Decl:FLOOKUP guest_table (strlit "u256_is_zero")=Some([(strlit "a",quad_shape)],(zero_fn,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Decl in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
split.
- intros r t k;exact (@normal_quote_sound F _ inverse_table_sound _ _ Z entry r t k M).
- intros ret u E;set (st:=set_var (strlit "az") ret (set_locals (locals s) u)).
assert (Mu:mapped u) by exact (mapped_preserved _ entry u _ E M).
change (Qz119.work_at st (Seq zero_test init_inverse) (1+(b+declaration_work init_inverse (1+(c+d))))).
apply seq_after_work;[intros r t k;exact (@normal_quote_sound F _ inverse_table_sound _ _ T st r t k Mu)|].
intros v Test;rewrite (guard_normal_same zero_test eq_refl st v Test).
apply checked_prefix;apply init_ready;[exact Mu|].
intros mid n m Mm I;change (Qz119.work_at mid (Seq inverse_loop after_loop) (1+(c+d))).
apply seq_after_work;[exact (@inverse_loop_quote_sound F _ Loop mid n m Mm I)|].
intros last R r t k;exact (@normal_quote_sound F _ inverse_table_sound _ _ D last r t k (mapped_preserved _ _ _ _ R Mm)).
Qed.
Example checked_modinv : routine_quote=Some 96947719.
Proof. vm_compute;reflexivity. Qed.

Import Qz127.
Definition modinv_work :=96947719.
Definition register_inverse (m:Qz16.summary_map) := m |+ (strlit "modinv_bin",modinv_work).
Lemma register_inverse_sound {F} m : @normal_env F (normal_lookup m) -> @normal_env F (normal_lookup (register_inverse m)).
Proof.
intro Env;assert (Decl:FLOOKUP guest_table (strlit "modinv_bin")=Some([(strlit "a",quad_shape);(strlit "m",quad_shape)],(inverse_body,quad_shape))) by (vm_compute;reflexivity).
apply (put_body_bound _ _ _ _ _ _ Env Decl).
intros s r t k M;exact (@routine_quote_sound F modinv_work checked_modinv s M r t k).
Qed.
End Qz160.

Module Qz161.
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
Import Qzd Qz12e Qz12f.
Open Scope N_scope.

Import asm.
Import Qz130 Qz131 Qz132 Qzf Qz1e.
Import Qz133 Qz134.
Import Qz135 Qz13f Qz146 Qz12d.
Import Qz147.
Local Opaque evaluate guest_table.
Lemma field_sub_ordered {F} (s t:state 64 F) a b v :
code s=guest_table -> local_number s (strlit "a") a -> local_number s (strlit "b") b -> b<=a ->
evaluate(function_body guestFn_fq_sub,s)=(Some(panSem.Return v),t) -> number v (a-b).
Proof.
intros C A B Le E;cbn [function_body guestFn_fq_sub body] in E.
destruct (scoped_call _ _ _ _ _ _ _ _ (or_intror(ex_intro _ v eq_refl)) E) as (args & p & ls & sh & cmp & u & last & Args & L & Run & Tail & End).
pose proof (@comparison_contract F s _ _ a b args p ls sh cmp u C A B Args L Run) as ->.
rewrite (proj2 (N.ltb_ge _ _) Le) in Tail.
set (mid:=set_var (strlit "lt") (ValWord(n2w 0)) (set_locals (locals s) u)).
change (set_var (strlit "lt") (ValWord(cmp_bit false)) (set_locals (locals s) u)) with mid in Tail.
assert (Am:local_number mid (strlit "a") a /\ local_number mid (strlit "b") b).
{ unfold mid,local_number;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact (conj A B). }
destruct Am as [Am Bm].
destruct (scoped_call _ _ _ _ _ _ _ _ (or_intror(ex_intro _ v eq_refl)) Tail) as (vs & sub & l & shape & d & z & fin & V & Look & R & Rest & End').
assert (Cmid:code mid=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ Run) C).
pose proof (@subtraction_contract F mid _ _ a b vs sub l shape d z Cmid Am Bm V Look R Le) as Diff.
rewrite evaluate_eqn in Rest;cbn [evaluate_body] in Rest;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Rest;cbn [evaluate_body] in Rest.
set (st:=set_var (strlit "d") d (set_locals (locals mid) z)) in *.
assert (G:eval st (Cmp Equal (Var Local (strlit "lt")) (panLang.Const(n2w 1)))=Some(ValWord(n2w 0))).
{ cbn [eval];unfold st,mid;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
rewrite G in Rest;change (negb (bool_decide(n2w 0=n2w 0:>word 64))) with false in Rest;cbn iota in Rest.
rewrite (evaluate_eqn panLang.Skip) in Rest;cbn [evaluate_body] in Rest.
change (evaluate(panLang.Return(Var Local(strlit "d")),st)=(Some(panSem.Return v),fin)) in Rest.
rewrite evaluate_eqn in Rest;cbn [evaluate_body eval] in Rest;unfold st in Rest;cbn [set_var set_locals locals] in Rest;rewrite FLOOKUP_UPDATE in Rest.
change ((if size_of_sh_with_ctxt (structs st) (shape_of d)<=?32 then (Some(panSem.Return d),empty_locals st) else (Some Error,st))=(Some(panSem.Return v),fin)) in Rest.
destruct (size_of_sh_with_ctxt (structs st) (shape_of d)<=?32) in Rest;[injection Rest as -> _;exact Diff|discriminate Rest].
Qed.
Theorem field_sub_cancel {F} (s t:state 64 F) n v :
code s=guest_table -> local_number s (strlit "a") n -> local_number s (strlit "b") n ->
evaluate(function_body guestFn_fq_sub,s)=(Some(panSem.Return v),t) ->
v=packed zero_words.
Proof.
intros C A B E;destruct (field_sub_ordered s t n n v C A B (N.le_refl n) E) as (a & b & c & d & -> & Eq).
rewrite N.sub_diag in Eq;change (packed [a;b;c;d]=packed zero_words);rewrite (zero_quad_digits _ _ _ _ Eq);reflexivity.
Qed.
End Qz161.

Module Qz162.
Import Base Classical.
Import words.
Import lemmas.

Import panLang.
Import panSem.
Import Qz133 Qz12e Qz147 Qzb4 Qz8b.
Open Scope N_scope.

Fixpoint limb_writes (offset:N) (ws:list (word 64)) : field_writes :=
match ws with []=>[] | w::tl=>(offset,w)::limb_writes (offset+8) tl end.

Lemma limb_store_effect ws (base:word 64) offset dom mem next :
mem_stores (base+n2w offset)%w (List.map panSem.Word ws) dom mem=Some next ->
forall addr,next addr=written_value base (limb_writes offset ws) addr (mem addr).
Proof.
revert offset mem;induction ws as [|w ws IH];intros offset mem E addr.
- injection E as <-;reflexivity.
- cbn [List.map mem_stores] in E;unfold mem_store in E;destruct (classical_dec _) in E;[|discriminate].
replace ((base+n2w offset)+byte.bytes_in_word)%w with (base+n2w(offset+8))%w in E
by (change (byte.bytes_in_word:word 64) with (n2w 8:word 64);rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
rewrite (IH _ _ E),combin.APPLY_UPDATE_THM;cbn [limb_writes written_value];destruct (decide _),(decide _);congruence.
Qed.

Theorem store_coefficient_effect {F} (s t:state 64 F) e v base offset a b c d :
eval s e=Some(ValWord(base+n2w offset)%w) -> eval s v=Some(quad a b c d) ->
evaluate(Store e v,s)=(None,t) -> forall addr,
memory t addr=written_value base (limb_writes offset [a;b;c;d]) addr (memory s addr).
Proof.
intros A V Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite A,V in Run.
change (flatten (quad a b c d)) with (List.map panSem.Word [a;b;c;d]) in Run.
cbn [ValWord] in Run;destruct (mem_stores _ _ _ _) as [m|] eqn:E;[injection Run as <-|discriminate].
exact (limb_store_effect _ _ _ _ _ _ E).
Qed.

Lemma coefficient_slot_effect {F} (s t:state 64 F) e v base index a b c d :
index<13 -> eval s e=Some(ValWord(base+n2w(32*index))%w) -> eval s v=Some(quad a b c d) ->
evaluate(Store e v,s)=(None,t) -> forall i,i<dimword 64 ->
memory t (base+n2w i)%w=offset_value (limb_writes (32*index) [a;b;c;d]) i (memory s (base+n2w i)%w).
Proof.
intros I A V E i Bound;rewrite (store_coefficient_effect _ _ _ _ _ _ _ _ _ _ A V E),read_written_offset;[reflexivity|exact Bound|].
cbn [limb_writes];repeat constructor;cbn [fst];change (dimword 64) with 18446744073709551616;lia.
Qed.

Definition coefficient_cell {F} (s:state 64 F) base slot limb :=
memory s (base+n2w(32*slot+8*limb))%w.

Corollary store_zero_slot {F} (s t:state 64 F) e v base slot :
slot<13 -> eval s e=Some(ValWord(base+n2w(32*slot))%w) ->
eval s v=Some(quad (n2w 0) (n2w 0) (n2w 0) (n2w 0)) ->
evaluate(Store e v,s)=(None,t) ->
forall j k,j<13 -> k<4 -> coefficient_cell t base j k=
if j=?slot then panSem.Word(n2w 0) else coefficient_cell s base j k.
Proof.
intros B A V E j k J K;unfold coefficient_cell;rewrite (coefficient_slot_effect _ _ _ _ _ _ _ _ _ _ B A V E) by (change (dimword 64) with 18446744073709551616;lia).
cbn [limb_writes offset_value];destruct (N.eqb_spec j slot);repeat match goal with |- context[?a =? ?b]=>destruct (N.eqb_spec a b) end;reflexivity || lia.
Qed.
End Qz162.

Module Qz163.
Import Base Classical.
Import string.
Import finite_map.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qzf Qza1 Qza2.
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
End Qz163.

Module Qz164.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qzac Qzae Qzb3 Qz96 Qz9c Qz9d Qzb2 Qzb1.
Import Qz92 Qzb4.
Import option.
Import Qzb5 Qza1 Qza2.
Import Qz94 Qzb6 Qzbc Qzbb Qzbe.
Import Qzbf Qz91 Qz98 Qz97.
Import SourceSemantics Parameters.
Import Qz9e Qz9d Qz9c Qz99 Qzaf Qz9a.
Import Qza8 Qzb0.
Import GasLimit.
Import Qzc4 Qzf9 Qz6f Qzeb Qzfe.
Import Classical.
Local Opaque guest_table.
Lemma literal_call_then_return {F} f arg pc ls sh rest (s t:state 64 F) value :
code s=guest_table ->
lookup_code guest_table f [ValWord arg]=Some(pc,(ls,sh)) ->
evaluate(Seq (panLang.Call (Some(None,None)) f [Const arg]) rest,s)=(Some(panSem.Return value),t) ->
exists rv u,evaluate(pc,set_locals ls (dec_clock s))=(Some(panSem.Return rv),u) /\
evaluate(rest,set_locals (locals s) u)=(Some(panSem.Return value),t).
Proof.
intros C L E;rewrite (evaluate_eqn (Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (panLang.Call _ _ _)) in E;cbn [evaluate_body extra.OPT_MMAP eval] in E;rewrite C in E. cbn [OPTION_BIND option.OPTION_BIND] in E. rewrite L in E.
destruct (clock s=?0);[discriminate E|]. rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[r|] u] eqn:B;try discriminate E;destruct r;try discriminate E.
destruct (negb _);[discriminate E|];eauto.
Qed.
Definition one_arg key := FEMPTY |+ (strlit key,ValWord (n2w 1:word 64)).
Lemma jumpdest_lookups :
lookup_code guest_table (strlit "charge_gas") [ValWord(n2w 1)]=
Some(function_body guestFn_charge_gas,(one_arg "amount",One)) /\
lookup_code guest_table (strlit "pc_add") [ValWord(n2w 1)]=
Some(function_body guestFn_pc_add,(one_arg "n",One)).
Proof.
split;unfold lookup_code.
- assert (H:FLOOKUP guest_table (strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One))) by (vm_compute;reflexivity).
rewrite H. match goal with |- context [bool_decide ?P] => assert (B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end. reflexivity.
- assert (H:FLOOKUP guest_table (strlit "pc_add")=Some([(strlit "n",One)],(function_body guestFn_pc_add,One))) by (vm_compute;reflexivity).
rewrite H. match goal with |- context [bool_decide ?P] => assert (B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end. reflexivity.
Qed.

Lemma pc_add_keeps_slot {F} (s t:state 64 F) ev value (offset:N) :
offset<dimword 64 -> offset<>0 ->
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) ->
evaluate(function_body guestFn_pc_add,s)=(Some(panSem.Return value),t) ->
memory t (ev+n2w offset)%w=memory s (ev+n2w offset)%w /\ globals t=globals s.
Proof.
intros small nonzero Ev E;unfold function_body in E;cbn [guestFn_pc_add body] in E.
destruct (return_after_store _ _ _ _ _ _ E) as (u & write & ret).
destruct (stored_value _ _ _ _ write) as [v V].
destruct (addition_inputs _ _ _ _ V) as (x & y & _ & _ & ->).
destruct (stored_word _ _ _ _ _ _ (gas_address_eval s _ ev 0 Ev) V write) as (_ & _ & other).
destruct (store_keeps_bindings _ _ _ _ write) as [_ G].
rewrite evaluate_eqn in ret;cbn [evaluate_body eval] in ret;destruct (_<=?_) in ret;[injection ret as _ <-|discriminate ret].
split;[|exact G]. apply other;intro Eq.
pose proof (proj1 (Qzb4.offset_equal ev offset 0 small ltac:(vm_compute;reflexivity)) Eq) as bad;exact (nonzero bad).
Qed.

Lemma pc_add_keeps_gas {F} (s t:state 64 F) ev value :
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) ->
evaluate(function_body guestFn_pc_add,s)=(Some(panSem.Return value),t) ->
memory t (ev+n2w 64)%w=memory s (ev+n2w 64)%w /\ globals t=globals s.
Proof.
apply (pc_add_keeps_slot s t ev value 64);vm_compute;discriminate || reflexivity.
Qed.

Theorem jumpdest_gas_work {F} (s t:state 64 F) ev before value k :
code s=guest_table -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) ->
eval s (gas_load (strlit "ev") 64)=Some(ValWord before) ->
evaluate(function_body guestFn_op_jumpdest,s)=(Some(panSem.Return value),t) ->
source_work statement_steps (function_body guestFn_op_jumpdest) s=Some k ->
exists after, memory t (ev+n2w 64)%w=panSem.Word after /\
w2n after+1=w2n before /\ k<=54*(w2n before-w2n after).
Proof.
intros C Ev bal E W. pose proof (guest_quote_sound statement_steps 1 _ _ jumpdest_quote s k C W) as work.
unfold function_body in E;cbn [guestFn_op_jumpdest body] in E.
destruct (literal_call_then_return _ _ _ _ _ _ _ _ _ C (proj1 jumpdest_lookups) E)
as (rv & u & debit & tail).
set (entry:=set_locals (one_arg "amount") (dec_clock s)) in *.
assert (arg:has_word entry (strlit "amount") (n2w 1)) by
(unfold has_word,entry,one_arg;cbn [locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert (balance:eval entry (gas_load (strlit "ev") 64)=Some(ValWord before)) by exact bal.
destruct (charge_gas_debit entry u ev before (n2w 1) rv Ev arg balance debit) as (after & stored & used).
assert (G:globals u=globals entry).
{ eapply (globals_check_sound (fun _=>false));[intros f H;discriminate H| |exact C|exact debit].
reflexivity. }
pose proof (eq_trans (evaluate_code_invariant _ _ _ _ debit) C) as Cu.
destruct (literal_call_then_return _ _ _ _ _ _ (set_locals (locals s) u) _ _ Cu (proj2 jumpdest_lookups) tail)
as (rv2 & z & advance & done).
assert (EvU:FLOOKUP (globals u) (strlit "ev")=Some(ValWord ev)) by (rewrite G;exact Ev).
match type of advance with evaluate(_,?start)=_ =>
destruct (pc_add_keeps_gas start z ev rv2 EvU advance) as [keep _] end.
rewrite evaluate_eqn in done;cbn [evaluate_body eval] in done;destruct (_<=?_) in done;[injection done as _ <-|discriminate done].
exists after;split;[etransitivity;[exact keep|exact stored]|].
change (w2n after+1=w2n before) in used;lia.
Qed.
End Qz164.

Module Qz165.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qzac Qzae Qzb3 Qz96 Qz9c Qz9d Qzb2 Qzb1.
Import Qz92 Qzb4.
Import option.
Import Qzb5 Qza1 Qza2.
Import Qz94 Qzb6 Qzbc Qzbb Qzbe.
Import Qzbf Qz91 Qz98 Qz97.
Import SourceSemantics Parameters.
Import Qz9e Qz9d Qz9c Qz99 Qzaf Qz9a.
Import Qza8 Qzb0.
Import GasLimit.
Import Qzc4 Qzf9 Qz6f Qzeb Qzfe.
Import Classical.
Local Opaque guest_table.
Import Qzfa Qz164.
Definition jumpdest_leaf : prog 64 := Seq (panLang.Call (Some(None,None)) (strlit "op_jumpdest") [])
(panLang.Return (Const(n2w 0))).
Lemma jumpdest_route : dispatch_route (n2w 91) dispatcher=Some(159,Some jumpdest_leaf).
Proof. vm_compute;reflexivity. Qed.
Lemma jumpdest_lookup :
lookup_code guest_table (strlit "op_jumpdest") (@nil (panSem.v 64))=
Some(function_body guestFn_op_jumpdest,(FEMPTY,One)).
Proof.
unfold lookup_code.
assert (H:FLOOKUP guest_table (strlit "op_jumpdest")=Some([],(function_body guestFn_op_jumpdest,One)))
by (vm_compute;reflexivity). rewrite H.
match goal with |- context [bool_decide ?P] => assert (B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end.
reflexivity.
Qed.
Lemma nullary_leaf_returns {F} f p (s t:state 64 F) rv :
code s=guest_table -> lookup_code guest_table f (@nil (panSem.v 64))=Some(p,(FEMPTY,One)) ->
evaluate(Seq (panLang.Call (Some(None,None)) f []) (panLang.Return (Const(n2w 0))),s)=(Some(panSem.Return rv),t) ->
exists inner u,evaluate(p,set_locals FEMPTY (dec_clock s))=(Some(panSem.Return inner),u) /\ memory t=memory u /\ globals t=globals u.
Proof.
intros C L run. rewrite (evaluate_eqn (Seq _ _)) in run;cbn [evaluate_body] in run;rewrite fix_clock_evaluate in run.
rewrite (evaluate_eqn (panLang.Call _ _ _)) in run;cbn [evaluate_body extra.OPT_MMAP] in run.
rewrite C,L in run;destruct (clock s=?0);[discriminate run|];rewrite fix_clock_evaluate in run.
destruct (evaluate(p,_)) as [[r|] u] eqn:body;try discriminate run.
destruct r;try discriminate run. destruct (negb _) in run;[discriminate run|].
rewrite evaluate_eqn in run;cbn [evaluate_body eval] in run;destruct (_<=?_) in run;[injection run as _ <-|discriminate run].
repeat eexists.
Qed.

Theorem dispatched_jumpdest_debit {F} (s t:state 64 F) ev before rv k :
code s=guest_table -> has_word s (strlit "op") (n2w 91) ->
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) ->
eval s (gas_load (strlit "ev") 64)=Some(ValWord before) ->
evaluate(dispatcher,s)=(Some(panSem.Return rv),t) ->
source_work statement_steps dispatcher s=Some k ->
exists after,memory t (ev+n2w 64)%w=panSem.Word after /\
w2n after+1=w2n before /\ k<=217*(w2n before-w2n after).
Proof.
intros C op Ev gas run W.
pose proof (dispatch_price_sound _ _ _ s k jumpdest_dispatch_price C op W) as cap.
destruct (dispatch_route_sound _ _ _ jumpdest_route s op) as [_ [path _]].
rewrite path in run. unfold jumpdest_leaf in run.
destruct (nullary_leaf_returns _ _ _ _ _ C jumpdest_lookup run) as (ret & u & body & memory_eq & _).
set (entry:=set_locals FEMPTY (dec_clock s)) in *.
destruct (source_work_total statement_steps (function_body guestFn_op_jumpdest) entry) as [j J].
destruct (jumpdest_gas_work entry u ev before _ j C Ev gas body J) as [after [balance [spent _]]].
exists after;rewrite memory_eq;split;[exact balance|lia].
Qed.

Definition stop_leaf : prog 64 := Seq (panLang.Call (Some(None,None)) (strlit "op_stop") [])
(panLang.Return (Const(n2w 0))).
Example stop_route : dispatch_route (n2w 0) dispatcher=Some(15,Some stop_leaf).
Proof. vm_compute;reflexivity. Qed.
Lemma stop_lookup :
lookup_code guest_table (strlit "op_stop") (@nil (panSem.v 64))=
Some(function_body guestFn_op_stop,(FEMPTY,One)).
Proof.
unfold lookup_code.
assert (H:FLOOKUP guest_table (strlit "op_stop")=Some([],(function_body guestFn_op_stop,One)))
by (vm_compute;reflexivity). rewrite H.
match goal with |- context [bool_decide ?P] => assert (B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end.
reflexivity.
Qed.

Theorem dispatched_stop_halts {F} (s t:state 64 F) ev rv k :
code s=guest_table -> has_word s (strlit "op") (n2w 0) ->
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) ->
evaluate(dispatcher,s)=(Some(panSem.Return rv),t) ->
source_work statement_steps dispatcher s=Some k ->
globals t=globals s /\ memory t (ev+n2w 104)%w=panSem.Word(n2w 0) /\ k<=43.
Proof.
intros C op Ev run W.
pose proof (dispatch_price_sound _ _ _ s k stop_dispatch_price C op W) as cap.
destruct (dispatch_route_sound _ _ _ stop_route s op) as [_ [path _]].
rewrite path in run. destruct (nullary_leaf_returns _ _ _ _ _ C stop_lookup run) as (ret & u & body & mem & globals_eq).
set (entry:=set_locals FEMPTY (dec_clock s)) in *.
unfold function_body in body;cbn [guestFn_op_stop panLang.body] in body.
destruct (return_after_store _ _ _ _ _ _ body) as (mid & flag & tail).
destruct (stored_word entry mid _ (Const (n2w 0)) _ (n2w 0) (gas_address_eval entry _ ev 104 Ev)
(eq_refl (Some (ValWord(n2w 0:word 64)))) flag) as (_ & zero & _).
destruct (store_keeps_bindings _ _ _ _ flag) as [_ G].
pose proof (eq_trans (evaluate_code_invariant _ _ _ _ flag) C) as Cmid.
destruct (literal_call_then_return _ _ _ _ _ _ mid _ _ Cmid (proj2 jumpdest_lookups) tail)
as (rv2 & z & advance & done).
assert (EvU:FLOOKUP (globals mid) (strlit "ev")=Some(ValWord ev)) by (rewrite G;exact Ev).
match type of advance with evaluate(_,?start)=_ =>
destruct (pc_add_keeps_slot start z ev rv2 104 ltac:(vm_compute;reflexivity) ltac:(discriminate) EvU advance) as [keep same] end.
rewrite evaluate_eqn in done;cbn [evaluate_body eval] in done;destruct (_<=?_) in done;[injection done as _ <-|discriminate done].
rewrite globals_eq,mem. split;[etransitivity;[exact same|exact G]|].
split;[etransitivity;[exact keep|exact zero]|exact cap].
Qed.
End Qz165.

Module Qz166.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qzfa Qzfb Qzf9 Qz6f Qzeb Qz16 Qzf Qz1e Qzb.
Open Scope N_scope.
Import Qz74 Qzd Qzfc Qzf7 Qz7a Qz75 Qz25 Qzf6 Qzfd.


Import Qzc4 Qz164 Qz165 Qz116.
Definition nullary_leaf f : prog 64 := Seq (panLang.Call (Some(None,None)) f []) (panLang.Return (Const(n2w 0))).
Definition nullary_name (p:prog 64) : option { f | p=nullary_leaf f } :=
match p as q return option {f | q=nullary_leaf f} with
| Seq (panLang.Call (Some(None,None)) f []) (panLang.Return (Const w)) =>
match decide (w=n2w 0) with left H=>Some(exist _ f (f_equal (fun v=>Seq (panLang.Call (Some(None,None)) f []) (panLang.Return (Const v))) H))
|right _=>None end
| _=>None end.
Definition charge_first f (w:word 64) tail :=
Seq (panLang.Call (Some(None,None)) f [Const w]) tail.
Definition first_debit (p:prog 64) : option { wt : word 64 * prog 64 |
p=charge_first (strlit "charge_gas") (fst wt) (snd wt) } :=
match p as q return option {wt | q=charge_first (strlit "charge_gas") (fst wt) (snd wt)} with
| Seq (panLang.Call (Some(None,None)) f [Const w]) tail =>
match decide (f=strlit "charge_gas") with left H=>Some(exist _ (w,tail) (f_equal (fun name=>charge_first name w tail) H))
|right _=>None end
| _=>None end.




Lemma literal_charge_lookup (w:word 64) :
lookup_code guest_table (strlit "charge_gas") [ValWord w]=Some(function_body guestFn_charge_gas,(FEMPTY |+ (strlit "amount",ValWord w),One)).
Proof.
unfold lookup_code. assert (L:FLOOKUP guest_table (strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One))) by (vm_compute;reflexivity).
rewrite L;match goal with |- context [bool_decide ?P] => assert (B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
End Qz166.

Module Qz167.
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
Import Qz128 Qzc7.
Local Opaque evaluate.
Import Qza1 Qz15e Qz15c Qz15d Qzd9 Qz166.
Definition fee_local name : exp 64:=Var Local (strlit name).
Definition need_call (rest:prog 64) := DecCall (strlit "need") One (strlit "add_sat")
[Op Add [fee_local "access_cost";fee_local "transfer_cost"];RField 0 (fee_local "x")]
(Seq (Call (Some(None,None)) (strlit "charge_gas") [fee_local "need"]) rest).
Definition fee_region rest := Dec (strlit "transfer_cost") One (panLang.Const(n2w 0))
(Seq (If (Cmp Equal (fee_local "vz") (panLang.Const(n2w 0)))
(Assign Local (strlit "transfer_cost") (panLang.Const(n2w 11300))) panLang.Skip) (need_call rest)).
Fixpoint find_fee_region (p:prog 64) : prog 64 :=
match p with Dec key _ _ q=>if bool_decide(key=strlit "transfer_cost") then p else find_fee_region q
| DecCall _ _ _ _ q | Seq _ q=>find_fee_region q|_=>panLang.Skip end.









Definition transfer_floor (vz:word 64) : N:=if bool_decide(vz=n2w 0) then 11300 else 0.
End Qz167.

Module Qz168.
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
Import Qz128 Qzc7.
Local Opaque evaluate.
Import Qza1 Qz15e Qz15c Qz15d Qzd9 Qz166.
Import Qz167 Qz93.
Import Qz144 Qz125 Qz104.
Import Qz123 Qz126.
Definition fq_reduce_body :=match function_body guestFn_fq12_reduce with Dec _ _ _ (Seq (While _ p) _)=>p|_=>panLang.Skip end.
Definition fq_reduce_iteration:=17044791524107625692989.
Definition fq_degree_work:=6125082604576892342248509213403280048126.
Definition fq_reduce_work:=2+(1+((4+(4+fq_reduce_iteration)*11)+2)).
Example checked_fq_loops :
(normal_quote (normal_lookup hash_precompile_table) fq_reduce_body,
down_quote (normal_lookup hash_precompile_table) (function_body guestFn_fq_poly_deg))=
(Some fq_reduce_iteration,Some fq_degree_work).
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote hash_precompile_table.
Theorem fq_reduce_bound {F} : @fine_budget F statement_steps (function_body guestFn_fq12_reduce) fq_reduce_work.
Proof.
unfold fq_reduce_work.
lazymatch goal with |- @fine_budget _ _ ?p _=>let full:=eval cbv [function_body guestFn_fq12_reduce body] in p in
lazymatch full with Dec ?key ?sh (panLang.Const ?w) (Seq (While _ (Seq _ ?rest)) ?tail)=>
exact (@literal_down_work F key sh w rest tail fq_reduce_iteration 2 eq_refl
(@normal_quote_sound F _ hash_precompile_sound fq_reduce_body fq_reduce_iteration (f_equal fst checked_fq_loops))
(@normal_quote_sound F _ hash_precompile_sound tail 2 eq_refl)) end end.
Qed.
Definition fq_count_table := hash_precompile_table |+ (strlit "fq12_reduce",fq_reduce_work) |+ (strlit "fq_poly_deg",fq_degree_work).
Lemma fq_count_table_sound {F} : @normal_env F (normal_lookup fq_count_table).
Proof.
assert (R:FLOOKUP guest_table (strlit "fq12_reduce")=Some([(strlit "t",One)],(function_body guestFn_fq12_reduce,One))) by (vm_compute;reflexivity).
assert (D:FLOOKUP guest_table (strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(function_body guestFn_fq_poly_deg,One))) by (vm_compute;reflexivity).
pose proof (@put_body_bound F _ _ _ _ _ _ hash_precompile_sound R fq_reduce_bound) as seed.
exact (@put_body_bound F _ _ _ _ _ _ seed D (@down_quote_sound F _ hash_precompile_sound _ _ (f_equal snd checked_fq_loops))).
Qed.
End Qz168.

Module Qz169.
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
Import Qz128 Qzc7.
Local Opaque evaluate.
Import Qzb1 Qz8a Qz8b Qzb4 Qz15c.
Import Qzaa Qz76 Qz1c Qz168 Qz144 Qz127 Qz102.
Lemma field_scan_fine {F} g b base key scale price :
(forall (s t:state 64 F),mapped s -> evaluate(b,s)=(None,t) ->
exists w,eval s (indexed_address base key scale)=Some(ValWord w) /\ sourceBase<=w2n w<heapEnd) ->
no_continue_check b=true -> nested_stride base b=Some 0 -> nested_stride key b=Some 1 ->
0<scale<=32 -> @fine_budget F statement_steps b price -> let d:=statement_steps (While g b) in
@fine_budget F statement_steps (While g b) (d+(d+price)*window_budget scale).
Proof.
intros inside control keep inc small paid d s r t k M E ok W.
set (rank:=fun st:state 64 F=>1+index_rank base key scale 1 st).
eapply N.le_trans with (m:=d+(d+price)*rank s).
- eapply (ranked_fine_work statement_steps g b (fun st n=>mapped st /\ n=rank st) price);
[|exact (conj M eq_refl)|exact E|exact ok|exact W].
intros st j v res u [Map ->] _ _ _ Run nt;split;[intros h;exact (paid (dec_clock st) res u h Map Run nt)|].
destruct res as [exit|];[destruct exit|];try solve [unfold rank;lia].
+ exfalso;exact (no_continue_checked b control _ _ Run).
+ destruct (inside (dec_clock st) u Map Run) as (w & A & Loc).
destruct (indexed_inputs _ _ _ _ _ A) as (p & i & P & I & Eq);injection Eq as ->.
pose proof (nested_stride_sound _ _ _ keep (dec_clock st) p P) as Base.
pose proof (nested_stride_sound _ _ _ inc (dec_clock st) i I) as Next.
rewrite Run,(proj1 WORD_ADD_0) in Base;rewrite Run in Next.
exists (rank u);split;[|split;[exact (mapped_preserved _ _ _ _ Run Map)|reflexivity]].
unfold rank,index_rank;rewrite (indexed_eval _ _ _ _ _ scale Base Next),indexed_addr_advance.
unfold dec_clock in A;rewrite eval_set_clock in A;rewrite A;rewrite N.mul_1_l;apply N.add_lt_mono_l,arena_rank_decreases;assumption.
- apply N.add_le_mono_l,N.mul_le_mono_l;unfold rank,index_rank,window_budget;apply N.add_le_mono_l.
destruct (eval s _) as [[[w]| | ]|];try apply N.le_0_l.
unfold arena_rank;rewrite N.mul_1_l;apply N.Div0.div_le_mono;lia.
Qed.
Definition submul_loop :=match function_body guestFn_fq_poly_submul with Dec _ _ _ (Seq (While g p) _)=>(g,p)|_=>(panLang.Const(n2w 0),panLang.Skip) end.
Definition coeff_addr :=indexed_address (strlit "b") (strlit "i") 32.
Lemma submul_inside {F} (s t:state 64 F) : mapped s -> evaluate(snd submul_loop,s)=(None,t) ->
exists w,eval s coeff_addr=Some(ValWord w) /\ sourceBase<=w2n w<heapEnd.
Proof.
intros M E;destruct (normal_decl _ _ _ _ _ _ E) as (v & u & Read & _).
change (eval s (panLang.Load (Comb [One;One;One;One]) coeff_addr)=Some v) in Read.
cbn [eval] in Read;destruct (eval s coeff_addr) as [[[w]| | ]|] eqn:A;try discriminate Read.
exists w;split;[reflexivity|].
unfold mem_load in Read;cbn [mem_load_f] in Read.
destruct (classical_dec (pred_set.IN w (memaddrs s))) as [Loc|] in Read;[|destruct (is_wf_shape _ _) in Read;discriminate Read].
rewrite (proj2 M) in Loc;destruct (ordinary_cell _ Loc);lia.
Qed.
Definition submul_extra c (g:exp 64) p:=option_map (fun cost=>(statement_steps (While g p)+cost)*window_budget 32) (normal_quote c p).
Definition submul_quote c:=normal_quote_using (submul_extra c) c (function_body guestFn_fq_poly_submul).
Lemma submul_quote_sound {F} c n : @normal_env F c -> submul_quote c=Some n -> @fine_budget F statement_steps (function_body guestFn_fq_poly_submul) n.
Proof.
intro env;apply normal_quote_using_sound;[exact env|];cbn [function_body guestFn_fq_poly_submul body loop_obligations];repeat split.
intros j Q;change (submul_extra c (fst submul_loop) (snd submul_loop)=Some j) in Q;unfold submul_extra in Q.
destruct (normal_quote c (snd submul_loop)) as [b|] eqn:B;[|discriminate Q];injection Q as <-.
exact (field_scan_fine (fst submul_loop) (snd submul_loop) (strlit "b") (strlit "i") 32 b submul_inside eq_refl eq_refl eq_refl ltac:(lia) (@normal_quote_sound F _ env _ _ B)).
Qed.
Definition submul_work:=3291293366691.
Example checked_submul : submul_quote (normal_lookup fq_count_table)=Some submul_work.
Proof. vm_compute;reflexivity. Qed.
Definition fq_poly_table:=fq_count_table |+ (strlit "fq_poly_submul",submul_work).
Theorem fq_poly_table_sound {F} : @normal_env F (normal_lookup fq_poly_table).
Proof.
assert (D:FLOOKUP guest_table (strlit "fq_poly_submul")=Some([(strlit "a",One);(strlit "b",One);(strlit "q",Comb [One;One;One;One]);(strlit "s",One);(strlit "db",One)],(function_body guestFn_fq_poly_submul,One))) by (vm_compute;reflexivity).
exact (@put_body_bound F _ _ _ _ _ _ fq_count_table_sound D (@submul_quote_sound F _ _ fq_count_table_sound checked_submul)).
Qed.
End Qz169.

Module Qz16a.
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
Definition submul_address : exp 64 :=Op Add [Var Local(strlit "a");Panop Mul [Op Add [Var Local(strlit "s");Var Local(strlit "i")];panLang.Const(n2w 32)]].
Definition submul_subtract : prog 64:=panLang.Call (Some(Some(Local,strlit "ai"),None)) (strlit "fq_sub") [Var Local(strlit "ai");Var Local(strlit "p")].
Definition submul_increment : prog 64:=Assign Local (strlit "i") (Op Add [Var Local(strlit "i");panLang.Const(n2w 1)]).
Definition submul_write:=Seq submul_subtract (Seq (panLang.Store submul_address (Var Local(strlit "ai"))) submul_increment).


Lemma shifted_slot_addr {F} (s:state 64 F) base shift i :
has_word s (strlit "a") base -> has_word s (strlit "s") (n2w shift) -> has_word s (strlit "i") (n2w i) ->
eval s submul_address=Some(ValWord(base+n2w(32*(shift+i)))%w).
Proof.
intros A S I;cbn [submul_address eval extra.OPT_MMAP];rewrite A,S,I.
change (Some(ValWord(base+(((n2w shift+(n2w i+n2w 0))*n2w 32)+n2w 0))%w)=Some(ValWord(base+n2w(32*(shift+i)))%w)).
rewrite !(proj1 WORD_ADD_0),word_add_n2w,word_mul_n2w,N.mul_comm;reflexivity.
Qed.
Theorem submul_cancel_store {F} (s t:state 64 F) n base shift i :
code s=guest_table -> local_number s (strlit "ai") n -> local_number s (strlit "p") n ->
has_word s (strlit "a") base -> has_word s (strlit "s") (n2w shift) -> has_word s (strlit "i") (n2w i) ->
shift+i<13 -> evaluate(submul_write,s)=(None,t) ->
forall j k,j<13 -> k<4 -> coefficient_cell t base j k=
if j=?shift+i then panSem.Word(n2w 0) else coefficient_cell s base j k.
Proof.
intros C (av & A & An) (pv & P & Pn) Base Sh Id Bound E.
destruct (seq_done _ _ _ _ E) as (mid & Sub & Rest).
destruct (seq_done _ _ _ _ Rest) as (z & Store & Inc).
destruct (updated_local _ _ _ _ _ Sub) as (args & p & ls & shape & ret & done_ & Args & Look & R & Loc).
cbn [extra.OPT_MMAP eval] in Args;rewrite A,P in Args;injection Args as <-.
assert (D:FLOOKUP guest_table (strlit "fq_sub")=Some([(strlit "a",quad_shape);(strlit "b",quad_shape)],(function_body guestFn_fq_sub,quad_shape))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct (_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
lazymatch type of R with evaluate(_,?entry)=_=>assert (Z:ret=packed zero_words) by
(apply (field_sub_cancel entry done_ n ret C);[exists av;split;[reflexivity|exact An]|exists pv;split;[reflexivity|exact Pn]|exact R]) end.
subst ret.
assert (V:eval mid (Var Local(strlit "ai"))=Some(packed zero_words)) by (cbn [eval];rewrite Loc,FLOOKUP_UPDATE;reflexivity).
assert (At:eval mid submul_address=Some(ValWord(base+n2w(32*(shift+i)))%w)).
{ apply shifted_slot_addr;unfold has_word;rewrite Loc,FLOOKUP_UPDATE;assumption. }
pose proof (@arithmetic_body_sound F (arithmetic_function 2) (arithmetic_functions_sound 2) submul_subtract ltac:(vm_compute;reflexivity) s mid _ C Sub) as Frame.
pose proof (@read_only_sound F _ no_reads_sound submul_increment eq_refl z t _ (eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Sub) C)) Inc) as End.
apply (f_equal fst) in End,Frame;change (memory t=memory z) in End;change (memory mid=memory s) in Frame.
intros j k J K;pose proof (store_zero_slot mid z _ _ base (shift+i) Bound At V Store j k J K) as H.
unfold coefficient_cell in *;rewrite End,<-Frame;exact H.
Qed.
End Qz16a.

Module Qz16b.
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
Lemma initialized_inverse_answer {F} (s:state 64 F) n :
code s=guest_table -> local_number s (strlit "a") n -> local_number s (strlit "m") bn_prime ->
checks s init_inverse (fun _=>False) (inverse_answer n).
Proof.
intros C (av & A & An) (mv & M & Mn).
do 4 (apply checks_dec;intros ? ?).
match goal with H:eval s _=Some ?v |- _=>change (FLOOKUP(locals s)(strlit "a")=Some v) in H;rewrite A in H;injection H as <- end.
match goal with H:eval (set_var _ _ s) _=Some ?v |- _=>cbn [eval set_var locals set_locals] in H;rewrite FLOOKUP_UPDATE in H;change (FLOOKUP(locals s)(strlit "m")=Some v) in H;rewrite M in H;injection H as <- end.
repeat match goal with H:eval _ _=Some _ |- _=>injection H as <- end.
eapply checks_follow;[apply inverse_loop_answer;[exact C|]|intros u Bad;contradiction].
destruct (initial_coefficients n) as [I J].
unfold inverse_residues,side_residue;split;[exists n,1|split;[exists bn_prime,0|]].
all:try split;try exact I;try exact J;try match goal with |- local_number _ x1_key 1 /\ _=>split end;try match goal with |- local_number _ x2_key 0 /\ _=>split end.
all:try exact I;try exact J.
all:unfold local_number; eexists;split;[cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;exact M|].
all:try exact An;try exact Mn.
all:do 4 eexists;split;reflexivity.
Qed.

Theorem modinv_bin_answer {F} (s t:state 64 F) n ret :
code s=guest_table -> local_number s (strlit "a") n -> local_number s (strlit "m") bn_prime ->
0<n -> evaluate(inverse_body,s)=(Some(panSem.Return ret),t) -> inverse_answer n ret.
Proof.
intros C (av & A & An) M Pos Run.
destruct An as (i & j & k & l & -> & V).
destruct (scoped_call s t (strlit "az") One (strlit "u256_is_zero") [Var Local(strlit "a")] inverse_entry_tail _ (or_intror (ex_intro _ ret eq_refl)) Run)
as (args & p & ls & sh & flag & u & last & Args & Look & Test & Tail & _).
cbn [extra.OPT_MMAP eval] in Args;rewrite A in Args;injection Args as <-.
assert (Decl:FLOOKUP guest_table (strlit "u256_is_zero")=Some([(strlit "a",quad_shape)],(zero_fn,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct (_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
assert (NZ:call_value i j k l<>zero_value).
{ intro E;injection E as I J K L;subst;change (0<0) in Pos;lia. }
assert (Flag:flag=ValWord(n2w 0)).
{ eapply nonzero_test;[|exact NZ|exact Test];cbn [set_locals locals];try rewrite FLOOKUP_UPDATE;reflexivity. }
subst flag.
set (st:=set_var (strlit "az") (ValWord(n2w 0)) (set_locals (locals s) u)) in *.
assert (Ct:code st=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ Test) C).
assert (Ready:checks st init_inverse (fun _=>False) (inverse_answer n)).
{ apply initialized_inverse_answer;[exact Ct|exists (quad i j k l);split;[|exists i,j,k,l;auto]|destruct M as (v & L & Nm);exists v;split;[|exact Nm]].
all:unfold st;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;assumption. }
apply (Ready (Some(panSem.Return ret)) last).
assert (G:eval st (Cmp Equal (Var Local (strlit "az")) (panLang.Const(n2w 1)))=Some(ValWord(n2w 0))).
{ cbn [eval st set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
exact (guard_return _ _ _ _ _ _ _ G Tail).
Qed.
End Qz16b.

Module Qz16c.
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
Definition modulus_fields:=panLang.RStruct (List.map literal [4332616871279656263;10917124144477883021;13281191951274694749;3486998266802970665]).
Definition modulus_value:=quad (n2w 4332616871279656263) (n2w 10917124144477883021) (n2w 13281191951274694749) (n2w 3486998266802970665).
Lemma modulus_number:number modulus_value bn_prime.
Proof. do 4 eexists;split;reflexivity. Qed.
Lemma pair_values {F} fn pred : @pair_contract F fn pred -> forall (s t:state 64 F) x y a b p ls sh v,
code s=guest_table -> number x a -> number y b ->
lookup_code (code s) fn [x;y]=Some(p,(ls,sh)) ->
evaluate(p,set_locals ls (dec_clock s))=(Some(panSem.Return v),t) -> pred a b v.
Proof.
intros Contract s t x y a b p ls sh v C X Y L E.
set (call:=set_var (strlit "b") y (set_var (strlit "a") x s)).
assert (A:FLOOKUP(locals call)(strlit "a")=Some x /\ FLOOKUP(locals call)(strlit "b")=Some y)
by (unfold call;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto).
destruct A as [A B];apply (Contract call (strlit "a") (strlit "b") a b [x;y] p ls sh v t C).
- exists x;auto.
- exists y;auto.
- cbn [extra.OPT_MMAP eval];rewrite A,B;reflexivity.
- exact L.
- exact E.
Qed.
Definition reduction_args:=[reg "r";modulus_fields].
Definition reduction_call:=panLang.Call None (strlit "u256_sub") reduction_args:prog 64.
Definition reduction_test:=Cmp Equal (reg "lt") (literal 0).
Definition reduction_tail:=Seq (If reduction_test reduction_call panLang.Skip) (panLang.Return(reg "r")).
Definition reduction_dec:=DecCall (strlit "lt") One (strlit "u256_lt") reduction_args reduction_tail.
Lemma reduction_shape:output_reduction=Dec (strlit "r") quad_shape result_words reduction_dec.
Proof. reflexivity. Qed.
Lemma reduce_args {F} (s:state 64 F) x:eval s (reg "r")=Some x ->
extra.OPT_MMAP (eval s) reduction_args=Some [x;modulus_value].
Proof. intros V;cbn [reduction_args extra.OPT_MMAP];rewrite V;reflexivity. Qed.
Lemma reduction_sub {F} (s t:state 64 F) x n r:
code s=guest_table -> eval s (reg "r")=Some x -> number x n -> bn_prime<=n ->
evaluate(reduction_call,s)=(r,t) ->
r<>None /\ forall v,r=Some(panSem.Return v) -> number v (n-bn_prime).
Proof.
intros C V X Le E;unfold reduction_call in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite (reduce_args _ _ V) in E.
destruct (lookup_code _ _ _) as [[p [ls sh]]|] eqn:L;[|injection E as <- _;split;discriminate].
destruct (clock s=?0);[injection E as <- _;split;discriminate|];rewrite fix_clock_evaluate in E.
destruct (evaluate(p,set_locals ls(dec_clock s))) as [[res|] u] eqn:Run;try destruct res;try solve [injection E as <- _;split;discriminate].
destruct (negb _) in E;[injection E as <- _;split;discriminate|];injection E as <- _;split;[discriminate|intros v' [= <-]].
exact (pair_values _ _ subtraction_contract s u _ _ n bn_prime _ _ _ _ C X modulus_number L Run Le).
Qed.
Lemma reduction_cont {F} (s:state 64 F) raw n :
code s=guest_table -> eval s (reg "r")=Some raw -> number raw n ->
eval s reduction_test=Some(ValWord(if n<?bn_prime then n2w 0 else n2w 1)) ->
checks s reduction_tail (fun _=>False) (fun v=>number v (canonical_reduce n)).
Proof.
intros C R X G;apply checks_seq,checks_if;unfold canonical_reduce;destruct (N.ltb_spec n bn_prime) as [Small|Large].
- intros w Z NZ;rewrite G in Z;injection Z as <-;contradiction.
- intros w Z NZ r t E;destruct (reduction_sub s t raw n r C R X Large E) as [No Post];destruct r as [res|];[destruct res;try exact Logic.I;apply Post;reflexivity|contradiction].
- intros _;apply checks_skip,checks_ret;intros v E;rewrite R in E;injection E as <-;exact X.
- intros Z;rewrite G in Z;discriminate.
Qed.
Theorem output_reduction_value {F} (s t:state 64 F) raw n v :
code s=guest_table -> eval s result_words=Some raw -> number raw n ->
evaluate(output_reduction,s)=(Some(panSem.Return v),t) -> number v (canonical_reduce n).
Proof.
intros C Packed Raw E;rewrite reduction_shape in E.
assert (H:checks s (Dec (strlit "r") quad_shape result_words reduction_dec) (fun _=>False) (fun v=>number v (canonical_reduce n))).
{ apply checks_dec;intros x V;rewrite Packed in V;injection V as <-.
set (entry:=set_var (strlit "r") raw s).
assert (R:eval entry (reg "r")=Some raw) by (cbn [reg eval];unfold entry;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
intros r u Run;destruct r as [res|];[destruct res;try exact Logic.I|].
all:unfold reduction_dec in Run;match type of Run with evaluate(_,_ )=(?rr,_)=>destruct (scoped_call _ _ _ _ _ _ _ rr ltac:(first [left;reflexivity|right;eexists;reflexivity]) Run)
as (vs & p & ls & sh & ret & z & last & Args & Lookup & Body & Tail & End) end;
rewrite (reduce_args _ _ R) in Args;injection Args as <-;
pose proof(pair_values _ _ comparison_contract entry z _ _ n bn_prime _ _ _ _ C Raw modulus_number Lookup Body) as ->;
set (mid:=set_var (strlit "lt") (ValWord(cmp_bit(n<?bn_prime))) (set_locals (locals entry) z)) in *;
assert (CM:code mid=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ Body) C);
assert (Rm:eval mid (reg "r")=Some raw) by (unfold mid,entry;cbn [reg eval locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity);
assert (LT:eval mid reduction_test=Some(ValWord(if n<?bn_prime then n2w 0 else n2w 1))) by
(unfold mid;cbn [reduction_test reg literal eval locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct (n<?bn_prime);reflexivity);
exact (reduction_cont mid raw n CM Rm Raw LT _ _ Tail). }
exact (H _ _ E).
Qed.
Import Qz150.
Lemma run_preserves_code {F} ops (s t:state 64 F) : run_list s t ops -> code t=code s.
Proof.
intros Run;pose proof(Run panLang.Skip) as E;rewrite (evaluate_eqn panLang.Skip) in E;
exact (evaluate_code_invariant _ _ _ _ E).
Qed.
Theorem accumulator_value {F} (s t:state 64 F) a b v :
code s=guest_table -> entry_registers s a b 0 -> List.length a=8%nat -> List.length b=8%nat ->
digit_sum a<bn_prime -> digit_sum b<bn_prime ->
evaluate(accumulator,s)=(Some(panSem.Return v),t) -> number v (montgomery_product a b).
Proof.
intros C Entry A B Ra Rb E;pose proof(lower_execution 8 s 0 a b [] 0 ltac:(lia) eq_refl Entry ltac:(intros i I;lia)) as Low.
unfold montgomery_product;destruct (lower_columns a b 0 8 [] 0) as [m c] eqn:L;destruct Low as (u & Eu & Fu & Rl).
pose proof(upper_execution 7 u 8 a b m [] c ltac:(lia) eq_refl Eu Fu ltac:(intros i I;lia)) as High.
destruct (upper_columns a b m 8 7 c) as [ds last] eqn:U;destruct High as (z & (_ & _ & _ & Carry & _) & Out & Rh).
assert (Code:code z=guest_table) by (rewrite (run_preserves_code _ u z Rh),(run_preserves_code _ s u Rl);exact C).
assert (Calc:computed_outputs a b=(ds,last)) by (unfold computed_outputs;rewrite L;exact U).
destruct (computed_bounds a b ds last A B Ra Rb Calc) as (Len & Small & _).
destruct (packed_outputs z ds last Len Small Out Carry) as (raw & V & Num).
rewrite guest_montgomery_columns in E;change (List.seq 0 15) with (List.seq 0 8++List.seq 8 7) in E.
rewrite List.flat_map_app,List.fold_right_app,Rl,Rh in E.
exact (output_reduction_value z t raw _ v Code V Num E).
Qed.
End Qz16c.

Module Qz16d.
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
Import Qz16c Qz150 Qz156 Qz131.
Definition limb_parts (ws:list(word 64)):=List.flat_map (fun w=>[low_digit(w2n w);high_digit(w2n w)]) ws.
Lemma limb_parts_small ws:List.Forall (fun n=>n<base32) (limb_parts ws).
Proof.
induction ws as [|w ws IH];[constructor|];cbn [limb_parts List.flat_map List.app];constructor;[apply low_digit_bound|constructor;[apply N.div_lt_upper_bound;[discriminate|exact(w2n_lt w)]|exact IH]].
Qed.
Lemma limb_parts_value ws:digit_sum(limb_parts ws)=limbs_value ws.
Proof.
induction ws as [|w ws IH];[reflexivity|];change (low_digit(w2n w)+base32*(high_digit(w2n w)+base32*digit_sum(limb_parts ws))=w2n w+18446744073709551616*limbs_value ws).
rewrite IH;pose proof(split_digit(w2n w));unfold base32 in *;lia.
Qed.
Lemma split_digits_unique ds:List.Forall(fun n=>n<base32) ds -> split_digits (List.length ds) (digit_sum ds)=ds.
Proof.
intros H;induction H as [|x ds X H IH];[reflexivity|].
change (low_digit(x+base32*digit_sum ds)::split_digits (List.length ds) (high_digit(x+base32*digit_sum ds))=x::ds).
replace (base32*digit_sum ds) with (digit_sum ds*base32) by ring.
unfold low_digit,high_digit;rewrite N.Div0.mod_add,N.mod_small by exact X.
rewrite N.div_add by discriminate;rewrite N.div_small by exact X;exact (f_equal (cons x) IH).
Qed.
Inductive digit_source:=low_limb (key:mlstring)(i:nat)|high_limb (key:mlstring)(i:nat)|zero_limb.
Definition setup_expr src:exp 64:=match src with
|low_limb key i=>low32(digit_expr key (N.of_nat i))
|high_limb key i=>high32(digit_expr key (N.of_nat i))
|zero_limb=>literal 0 end.
Definition split_sources key:=List.flat_map(fun i=>[low_limb key i;high_limb key i]) (List.seq 0 4).
Definition init_order:=["pr";"L";"H";"c";"col";"col2";"dg"]++factors++outputs.
Definition setup_steps:=List.combine input_a (split_sources(strlit "a")) ++ List.combine input_b (split_sources(strlit "b")) ++ List.map(fun k=>(k,zero_limb)) init_order.
Definition setup_program steps tail:=List.fold_right(fun step body=>Dec (strlit(fst step)) One (setup_expr(snd step)) body) tail steps.
Lemma checked_setup_program:function_body guestFn_fq_mul=setup_program setup_steps accumulator.
Proof. reflexivity. Qed.
Definition source_value (a b:list(word 64)) src:=match src with
| low_limb key i=>low_digit(w2n(List.nth i (if decide(key=strlit "a") then a else b) (n2w 0)))
| high_limb key i=>high_digit(w2n(List.nth i (if decide(key=strlit "a") then a else b) (n2w 0)))
| zero_limb=>0 end.
Fixpoint setup_state {F} a b (steps:list(string*digit_source)) (s:state 64 F):=
match steps with []=>s| (key,src)::rest=>setup_state a b rest (write_register key (source_value a b src) s) end.
Definition field_value {F} (s:state 64 F) key ws:=holds_limbs s key ws.
Lemma four_fields {F} (s:state 64 F) key a b c d i : (i<4)%nat -> field_value s key [a;b;c;d] ->
eval s (digit_expr key (N.of_nat i))=Some(ValWord(n2w(w2n(List.nth i [a;b;c;d] (n2w 0))))).
Proof.
intros I V;unfold field_value,holds_limbs in V;cbn [digit_expr eval];rewrite V.
do 4 (destruct i as [|i];[cbn [N.of_nat List.nth];rewrite n2w_w2n;reflexivity|]);lia.
Qed.
Definition setup_ok step:=let '(key,src):=step in
negb(bool_decide(strlit key=strlit "a")) && negb(bool_decide(strlit key=strlit "b")) &&
match src with low_limb name i|high_limb name i=>(bool_decide(name=strlit "a") || bool_decide(name=strlit "b")) && Nat.ltb i 4 |zero_limb=>true end.
Lemma checked_setup:List.forallb setup_ok setup_steps=true.
Proof. vm_compute;reflexivity. Qed.
Lemma setup_run {F} steps tail (s:state 64 F) a b c d e f g h (P:panSem.v 64->Prop):
List.forallb setup_ok steps=true -> field_value s (strlit "a") [a;b;c;d] -> field_value s (strlit "b") [e;f;g;h] ->
checks (setup_state [a;b;c;d] [e;f;g;h] steps s) tail (fun _=>True) P ->
checks s (setup_program steps tail) (fun _=>True) P.
Proof.
revert s;induction steps as [|[key src] steps IH];intros s Safe A B Tail;[exact Tail|].
apply Bool.andb_true_iff in Safe as [Key Safe];unfold setup_ok in Key;apply Bool.andb_true_iff in Key as [Keys Source];apply Bool.andb_true_iff in Keys as [Ka Kb].
assert (NE:forall x y:mlstring,negb(bool_decide(x=y))=true -> x<>y) by (intros x y H ->;unfold bool_decide in H;destruct (decide _);congruence || discriminate).
apply NE in Ka;apply NE in Kb;apply checks_dec;intros v V.
assert (Value:eval s (setup_expr src)=Some(ValWord(n2w(source_value [a;b;c;d] [e;f;g;h] src)))).
{ destruct src as [name i|name i|];[| |reflexivity].
all:apply Bool.andb_true_iff in Source as [Names I];apply Nat.ltb_lt in I;apply Bool.orb_true_iff in Names;destruct Names as [N|N];apply bool_decide_spec in N;subst name;cbn [setup_expr source_value].
all: repeat match goal with |- context[if decide ?D then _ else _]=>destruct (decide D);try solve [congruence|exfalso;discriminate] end.
all:first [apply low_value|apply high_value];[apply four_fields;assumption|exact (w2n_lt _)].
}
change (eval s (setup_expr src)=Some v) in V;rewrite Value in V;injection V as <-;apply IH;[exact Safe| | |exact Tail].
all:unfold field_value,holds_limbs in *;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);cbn [fst] in *;congruence.
Qed.
Fixpoint initialized_by (steps:list(string*digit_source)) key:option digit_source:=
match steps with []=>None | (j,src)::rest=>match initialized_by rest key with Some x=>Some x|None=>if decide(key=j) then Some src else None end end.
Lemma setup_lookup {F} steps a b (s:state 64 F) key:
FLOOKUP(locals(setup_state a b steps s))(strlit key)=
match initialized_by steps key with Some src=>Some(ValWord(n2w(source_value a b src)))|None=>FLOOKUP(locals s)(strlit key) end.
Proof.
revert s;induction steps as [|[j src] steps IH];intro s;[reflexivity|];cbn [setup_state initialized_by];rewrite IH;destruct (initialized_by steps key);[reflexivity|].
cbn [write_register set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _), (decide _);congruence.
Qed.
Lemma setup_register {F} steps a b (s:state 64 F) key src:initialized_by steps key=Some src ->
register_value (setup_state a b steps s) key (source_value a b src).
Proof. intro E;unfold register_value,has_word;rewrite setup_lookup,E;reflexivity. Qed.
Lemma setup_code {F} steps a b (s:state 64 F):code(setup_state a b steps s)=code s.
Proof. revert s;induction steps as [|[j src] steps IH];intro s;[reflexivity|];cbn [setup_state];rewrite IH;reflexivity. Qed.
Lemma setup_entry {F} (s:state 64 F) a b c d e f g h :
let xs:=[a;b;c;d] in let ys:=[e;f;g;h] in
entry_registers (setup_state xs ys setup_steps s) (limb_parts xs) (limb_parts ys) 0.
Proof.
intros xs ys;set (st:=setup_state xs ys setup_steps s).
assert (Zero:forall name,List.In name column_names -> register_value st name 0).
{ assert (All:List.forallb (fun key=>match initialized_by setup_steps key with Some zero_limb=>true|_=>false end) column_names=true) by (vm_compute;reflexivity).
intros name InN;apply List.forallb_forall with (x:=name) in All;[|exact InN].
destruct (initialized_by setup_steps name) as [[k i|k i|]|] eqn:D;try discriminate All;
exact (setup_register setup_steps xs ys s name zero_limb D). }
split;[intros key I;exists 0;apply Zero,I|].
split;[apply Zero;declared|];split;[apply Zero;declared|];split;[apply Zero;declared|];split;[reflexivity|].
assert (Small:forall ds i,List.nth i (limb_parts ds) 0<base32).
{ intros ds i;destruct (Nat.lt_ge_cases i (List.length(limb_parts ds))).
- pose proof(limb_parts_small ds) as Hs;rewrite List.Forall_forall in Hs;apply Hs,List.nth_In;assumption.
- rewrite List.nth_overflow by assumption;reflexivity. }
split;intros i I;split;try apply Small;do 8 (destruct i as [|i];[
lazymatch goal with |- register_value _ (digit_name ?ks ?idx) _ =>
let src:=eval vm_compute in (initialized_by setup_steps (digit_name ks idx)) in
lazymatch src with Some ?source=>exact (setup_register setup_steps xs ys s (digit_name ks idx) source eq_refl) end end|]);lia.
Qed.
Theorem fq_mul_value {F} (s t:state 64 F) a b c d e f g h v :
let xs:=[a;b;c;d] in let ys:=[e;f;g;h] in code s=guest_table ->
holds_limbs s (strlit "a") xs -> holds_limbs s (strlit "b") ys ->
limbs_value xs<bn_prime -> limbs_value ys<bn_prime ->
evaluate(function_body guestFn_fq_mul,s)=(Some(panSem.Return v),t) ->
number v (bn_mul (limbs_value xs) (limbs_value ys)).
Proof.
intros xs ys Code A B X Y E;rewrite checked_setup_program in E.
set (st:=setup_state xs ys setup_steps s).
assert (Hx:split_digits 8 (limbs_value xs)=limb_parts xs).
{ rewrite <-limb_parts_value;exact (split_digits_unique _ (limb_parts_small xs)). }
assert (Hy:split_digits 8 (limbs_value ys)=limb_parts ys).
{ rewrite <-limb_parts_value;exact (split_digits_unique _ (limb_parts_small ys)). }
unfold bn_mul;rewrite Hx,Hy.
refine (setup_run setup_steps accumulator s a b c d e f g h
(fun ret=>number ret (montgomery_product (limb_parts xs) (limb_parts ys))) checked_setup A B _ _ _ E).
intros r u Run;destruct r as [res|];[destruct res;try exact Logic.I|exact Logic.I].
eapply (accumulator_value st u (limb_parts xs) (limb_parts ys));[unfold st;rewrite setup_code;exact Code|apply setup_entry|reflexivity|reflexivity|rewrite limb_parts_value;exact X|rewrite limb_parts_value;exact Y|exact Run].
Qed.
End Qz16d.

Module Qz16e.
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
Import Qz16b Qz16d.
Lemma returned_tail_call {F} (s t:state 64 F) fn es ret :
evaluate(panLang.Call None fn es,s)=(Some(panSem.Return ret),t) ->
exists args p ls sh u,extra.OPT_MMAP(eval s) es=Some args /\ lookup_code(code s) fn args=Some(p,(ls,sh)) /\
evaluate(p,set_locals ls (dec_clock s))=(Some(panSem.Return ret),u).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (extra.OPT_MMAP _ _) as [args|] eqn:A;[|discriminate].
destruct (lookup_code _ _ _) as [[p [ls sh]]|] eqn:L;[|discriminate];destruct (clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct (evaluate(p,set_locals ls (dec_clock s))) as [[r|] u] eqn:Run;try destruct r;try discriminate E.
destruct (negb _) in E;[discriminate|];injection E as -> _;exists args,p,ls,sh,u;auto.
Qed.
Definition fq_inv_result n ret := exists x,represents n 1 x /\ number ret (bn_mul x inverse_scale).
Theorem fq_inv_answer {F} (s t:state 64 F) n ret :
code s=guest_table -> local_number s (strlit "a") n -> 0<n ->
evaluate(function_body guestFn_fq_inv,s)=(Some(panSem.Return ret),t) -> fq_inv_result n ret.
Proof.
intros C (av & A & An) Pos Run.
let form:=eval cbv [function_body guestFn_fq_inv body] in (function_body guestFn_fq_inv) in
lazymatch form with DecCall ?key ?shape ?fn ?es ?tail=>destruct (scoped_call s t key shape fn es tail _ (or_intror (ex_intro _ ret eq_refl)) Run)
as (args & p & ls & sh & inv & u & last & Args & Look & Inv & Tail & _) end.
cbn [extra.OPT_MMAP eval] in Args;rewrite A in Args;injection Args as <-.
assert (Decl:FLOOKUP guest_table (strlit "modinv_bin")=Some([(strlit "a",quad_shape);(strlit "m",quad_shape)],(inverse_body,quad_shape))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct (_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Inv with evaluate(_,?entry)=_=>pose proof(modinv_bin_answer entry u n inv C) as H end.
destruct H as (x & X & Rep);[exists av;split;[|exact An]|exists (quad (n2w 4332616871279656263) (n2w 10917124144477883021) (n2w 13281191951274694749) (n2w 3486998266802970665));split;[|do 4 eexists;split;reflexivity]|exact Pos|exact Inv|].
1,2:cbn [set_locals locals];try rewrite !FLOOKUP_UPDATE;reflexivity.
exists x;split;[exact Rep|].
lazymatch type of Tail with evaluate(panLang.Call None ?fn ?es,?st)=_=>set (mid:=st) in *;destruct (returned_tail_call mid last fn es ret Tail)
as (vs & q & bindings & shape & done_ & Vs & Found & Mul) end.
assert (Cm:code mid=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ Inv) C).
cbn [extra.OPT_MMAP eval mid set_var set_locals locals] in Vs;rewrite FLOOKUP_UPDATE in Vs;injection Vs as <-.
assert (Dm:FLOOKUP guest_table (strlit "fq_mul")=Some([(strlit "a",quad_shape);(strlit "b",quad_shape)],(function_body guestFn_fq_mul,quad_shape))) by (vm_compute;reflexivity).
unfold lookup_code in Found;rewrite Cm,Dm in Found;destruct (_ && _)%bool;[injection Found as <- <- <-|discriminate Found].
destruct X as (a & b & c & d & -> & <-).
lazymatch type of Mul with evaluate(_,?entry)=_=>eapply (fq_mul_value entry done_ a b c d (n2w 12812017116984455391) (n2w 7129779742913871286) (n2w 17257524443456604923) (n2w 2377177743836652868)) end;[exact Cm| | |exact (proj1 Rep)|vm_compute;reflexivity|exact Mul].
all:unfold holds_limbs;cbn [set_locals locals];try rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Corollary fq_inv_cancels n ret top : fq_inv_result n ret -> top<bn_prime -> n<bn_prime ->
exists inverse,number ret inverse /\ inverse<bn_prime /\ bn_mul (bn_mul top inverse) n=top.
Proof.
intros (x & (Bound & Eq) & Value) T Nn;exists (bn_mul x inverse_scale);split;[exact Value|split].
- exact (proj1 (bn_mul_spec x inverse_scale Bound ltac:(vm_compute;reflexivity))).
- exact (leading_product top n x T Nn Bound ltac:(rewrite N.mul_comm;exact Eq)).
Qed.
End Qz16e.

Module Qz16f.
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
Definition slot_number {F} (s:state 64 F) base slot n :=
exists a b c d,limbs_value [a;b;c;d]=n /\ coefficient_cell s base slot 0=panSem.Word a /\
coefficient_cell s base slot 1=panSem.Word b /\ coefficient_cell s base slot 2=panSem.Word c /\ coefficient_cell s base slot 3=panSem.Word d.
Lemma loaded_slot {F} (s:state 64 F) addr base slot n v :
eval s addr=Some(ValWord(base+n2w(32*slot))%w) -> slot_number s base slot n ->
eval s (panLang.Load quad_shape addr)=Some v -> number v n.
Proof.
intros A (a & b & c & d & Num & M0 & M1 & M2 & M3) E;cbn [eval] in E;rewrite A in E;destruct (is_wf_shape _ _) in E;[|discriminate E].
cbn [ValWord quad_shape mem_load mem_load_f] in E.
repeat match type of E with context [classical_dec ?P]=>destruct (classical_dec P) in E;[|discriminate E] end.
unfold coefficient_cell in *.
change (byte.bytes_in_word*n2w(size_of_sh_with_ctxt (structs s) One))%w with (n2w 8:word 64) in E.
repeat rewrite <-WORD_ADD_ASSOC in E;repeat rewrite word_add_n2w in E.
rewrite N.add_0_r in M0;rewrite M0 in E.
change (8*1) with 8 in M1;change (8*2) with 16 in M2;change (8*3) with 24 in M3.
change (8+8) with 16 in E;change (8+16) with 24 in E;rewrite M1,M2,M3 in E;injection E as <-;exists a,b,c,d;auto.
Qed.
Lemma mul_bound_arguments {F} (s t:state 64 F) q b p l shape v av bv :
number av q -> number bv b -> q<bn_prime -> b<bn_prime -> code s=guest_table ->
lookup_code (code s) (strlit "fq_mul") [av;bv]=Some(p,(l,shape)) ->
evaluate(p,set_locals l (dec_clock s))=(Some(panSem.Return v),t) ->
number v (bn_mul q b).
Proof.
intros (a & b0 & c & d & -> & <-) (e & f & g & h & -> & <-) Q B C L E.
assert (D:FLOOKUP guest_table (strlit "fq_mul")=Some([(strlit "a",quad_shape);(strlit "b",quad_shape)],(function_body guestFn_fq_mul,quad_shape))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
eapply (fq_mul_value (set_locals _ (dec_clock s)) t a b0 c d e f g h v C);[| |exact Q|exact B|exact E];reflexivity.
Qed.

Lemma slot_memory {F} (s t:state 64 F) base i n :
memory t=memory s -> slot_number s base i n -> slot_number t base i n.
Proof. unfold slot_number,coefficient_cell;intros ->;auto. Qed.

Theorem submul_leading_iteration {F} (s t:state 64 F) dst src shift i quotient lead top :
code s=guest_table -> has_word s (strlit "a") dst -> has_word s (strlit "b") src ->
has_word s (strlit "s") (n2w shift) -> has_word s (strlit "i") (n2w i) ->
local_number s (strlit "q") quotient -> slot_number s src i lead -> slot_number s dst (shift+i) top ->
quotient<bn_prime -> lead<bn_prime -> bn_mul quotient lead=top -> shift+i<13 ->
evaluate(snd submul_loop,s)=(None,t) ->
forall j k,j<13 -> k<4 -> coefficient_cell t dst j k=
if j=?shift+i then panSem.Word(n2w 0) else coefficient_cell s dst j k.
Proof.
intros C A B Sh I (q & Q & Qn) Lead Top Qb Lb Product Bound Run.
destruct (normal_decl _ _ _ _ _ _ Run) as (bi & u & Read & Bind & ->).
set (sb:=set_var (strlit "bi") bi s) in *.
assert (Bi:number bi lead).
{ eapply (loaded_slot s coeff_addr src i lead bi);[|exact Lead|exact Read].
unfold coeff_addr;rewrite (indexed_eval _ _ _ _ _ 32 B I);unfold indexed_word;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
destruct (normal_bind _ _ _ _ _ _ _ Bind) as (vs & p & ls & sh & prod & z & last & Vs & Look & Mul & Decl & ->).
cbn [extra.OPT_MMAP eval sb locals set_var set_locals] in Vs;rewrite !FLOOKUP_UPDATE in Vs;rewrite Q in Vs;injection Vs as <-.
pose proof (mul_bound_arguments sb z quotient lead p ls sh prod q bi Qn Bi Qb Lb C Look Mul) as Pr;rewrite Product in Pr.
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
assert (Post:forall j k,j<13 -> k<4 -> coefficient_cell fin dst j k=
if j=?shift+i then panSem.Word(n2w 0) else coefficient_cell sa dst j k).
{ apply (submul_cancel_store sa fin top dst shift i);[exact (eq_trans(evaluate_code_invariant _ _ _ _ Mul) C)| | | | | |exact Bound|exact Write].
- exists ai;split;[unfold sa;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Num].
- exists prod;split;[unfold sa,sp;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Pr].
- unfold has_word,sa;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Da.
- unfold has_word,sa;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Ss.
- unfold has_word,sa;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Ii. }
intros j k J K;specialize (Post j k J K);unfold coefficient_cell in *;cbn [leave_local set_locals memory sa sp set_var] in *;rewrite Memory in Post;exact Post.
Qed.
End Qz16f.

Module Qz170.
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
Lemma assigned_return_shape {F} (s t:state 64 F) key f es params body sh :
FLOOKUP (code s) f=Some(params,(body,sh)) ->
evaluate(panLang.Call(Some(Some(Local,key),None)) f es,s)=(None,t) ->
exists v,FLOOKUP(locals t) key=Some v /\ shape_of v=sh.
Proof.
intros D E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _);[|discriminate];unfold lookup_code in E;rewrite D in E;destruct (_ && _)%bool;[|discriminate].
destruct (clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct (evaluate(body,_)) as [[r|] u];try destruct r;try discriminate E.
destruct (bool_decide _) eqn:Sh;cbn [negb] in E;[|discriminate];destruct (is_valid_value _ _ _ _);[injection E as <-|discriminate].
exists v;split;[cbn [set_kvar set_var locals set_locals];rewrite FLOOKUP_UPDATE;destruct (decide (key=key));congruence|apply bool_decide_spec in Sh;exact Sh].
Qed.
Definition outside_slot (base addr:word 64) j :=
forall k,k<4 -> addr<>(base+n2w(32*j+8*k))%w.
Lemma slot_write_other {F} (s t:state 64 F) base shift i :
code s=guest_table -> has_word s (strlit "a") base -> has_word s (strlit "s") (n2w shift) -> has_word s (strlit "i") (n2w i) ->
evaluate(submul_write,s)=(None,t) -> forall addr,outside_slot base addr (shift+i) -> memory t addr=memory s addr.
Proof.
intros C A S I E addr Out.
destruct (seq_done _ _ _ _ E) as (mid & Sub & Rest);destruct (seq_done _ _ _ _ Rest) as (z & Store & Inc).
assert (D:FLOOKUP (code s) (strlit "fq_sub")=Some([(strlit "a",quad_shape);(strlit "b",quad_shape)],(function_body guestFn_fq_sub,quad_shape))) by (rewrite C;vm_compute;reflexivity).
destruct (assigned_return_shape _ _ _ _ _ _ _ _ D Sub) as (v & Val & Shape).
destruct (shape_is_quad v Shape) as (a & b & c & d & ->).
destruct (updated_local _ _ _ _ _ Sub) as (args & p & ls & sh & ret & done_ & Args & Look & R & Loc).
assert (At:eval mid submul_address=Some(ValWord(base+n2w(32*(shift+i)))%w)).
{ apply shifted_slot_addr;unfold has_word;rewrite Loc,FLOOKUP_UPDATE;assumption. }
pose proof (@arithmetic_body_sound F (arithmetic_function 2) (arithmetic_functions_sound 2) submul_subtract ltac:(vm_compute;reflexivity) s mid _ C Sub) as Frame.
pose proof (@read_only_sound F _ no_reads_sound submul_increment eq_refl z t _ (eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Sub) C)) Inc) as End.
apply (f_equal fst) in End,Frame;change (memory t=memory z) in End;change (memory mid=memory s) in Frame.
rewrite End,(store_coefficient_effect mid z submul_address (Var Local(strlit "ai")) base _ a b c d At Val Store addr),Frame.
cbn [limb_writes written_value].
set (j:=shift+i) in *.
assert (O0:addr<>(base+n2w(32*j))%w) by (specialize (Out 0 ltac:(lia));rewrite N.add_0_r in Out;exact Out).
assert (O1:=Out 1 ltac:(lia));assert (O2:=Out 2 ltac:(lia));assert (O3:=Out 3 ltac:(lia)).
change (8*1) with 8 in O1;change (8*2) with 16 in O2;change (8*3) with 24 in O3.
repeat rewrite <-N.add_assoc;repeat match goal with |- context[if decide ?P then _ else _]=>destruct (decide P);[contradiction|] end;reflexivity.
Qed.
Theorem submul_iteration_other {F} (s t:state 64 F) base shift i :
code s=guest_table -> has_word s (strlit "a") base -> has_word s (strlit "s") (n2w shift) -> has_word s (strlit "i") (n2w i) ->
evaluate(snd submul_loop,s)=(None,t) -> forall addr,outside_slot base addr (shift+i) -> memory t addr=memory s addr.
Proof.
intros C A Sh I E addr Out;destruct (normal_decl _ _ _ _ _ _ E) as (bi & u & Read & Bind & ->).
destruct (normal_bind _ _ _ _ _ _ _ Bind) as (vs & p & ls & shape & prod & z & last & Vs & Look & Mul & Decl & ->).
destruct (normal_decl _ _ _ _ _ _ Decl) as (ai & fin & Ai & Write & ->).
assert (Memory:memory z=memory s).
{ change (code s) with (code (set_var (strlit "bi") bi s)) in C;rewrite C in Look.
exact (f_equal fst ((proj1 (@fq_arithmetic_frames F)) _ _ _ _ Look (set_locals ls (dec_clock (set_var (strlit "bi") bi s))) z _ C Mul)). }
lazymatch type of Write with evaluate(_,?st)=_=>set (sa:=st) in * end.
assert (Fmem:=slot_write_other sa fin base shift i (eq_trans(evaluate_code_invariant _ _ _ _ Mul) C)).
assert (Args:has_word sa (strlit "a") base /\ has_word sa (strlit "s") (n2w shift) /\ has_word sa (strlit "i") (n2w i)).
{ unfold sa,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as (Da & Ds & Di);specialize (Fmem Da Ds Di Write addr Out).
change (memory fin addr=memory s addr);change (memory fin addr=memory z addr) in Fmem;rewrite Memory in Fmem;exact Fmem.
Qed.
End Qz170.

Module Qz171.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzf Qzb Qz1e Qzaf Qz9b Qzb0 Qzcd Qzd2 Qzc7 Qzc6 Qzc8 Qzda Qzdb.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qzd Qzdc Qzc4 Qz96 Qz9d Qz9c Qzd1 Qzdd Qzae.
Import Ast.
Import Parameters.
Import Qz99 Qze2 Qze1 Qzb8.
Import Qzb1 Qze9 Qze5 Qzdf Qzb3 Qzac Qz77 Qzad Qz22 Qzbf.
Import Qzea Qze4 Qzd1 Qzd0 Qze0 Qz118 Qzaf Qzb2.
Definition ordered_at_frame {F} (s:state 64 F) fp :=
exists hp sp,arena_pointers s hp fp sp /\ ordered_arenas hp fp sp.
Lemma witness_body_frame {F} (s t:state 64 F) hp fp sp root fs mode :
witness_configuration s hp fp sp root fs mode -> evaluate(snd witness_loop,s)=(None,t) -> ordered_at_frame t fp.
Proof.
intros (M & P & O & Top & Md & Ch & Own & Kind) Run.
assert (Cap:scratchEnd<=dimword 64) by (vm_compute;discriminate).
assert (Room:w2n hp<=w2n sp) by (destruct O as (_ & H & L & R & _);lia).
destruct Kind as [(-> & Nonempty)|[(-> & child & Res & Size)| ->]].
- destruct fs as [|f fs];[contradiction|].
destruct (resolve_preserves_branch_owners s t hp fp sp scratchEnd root f fs (w2n sp-w2n fp) M P O Top Md Cap Ch Own Run)
as (next & m & _ & Pt & Ot & _);exists next,sp;auto.
- destruct fs as [|f fs].
+ change (root=n2w 0) in Ch;subst;rewrite (empty_witness_body s Md Top) in Run.
destruct (assignment_state _ _ _ _ Run) as (w & [= <-] & ->);exists hp,sp;auto.
+ destruct f as [|slot].
* destruct (extension_iteration_decreases s t hp fp sp scratchEnd root child fs (w2n sp-w2n fp) M P O Top Res Md ltac:(lia) Cap Ch Run)
as (prev & _ & _ & _ & Pt & Ot & _);exists (heap_next hp (n2w 56)),sp;exact (conj Pt Ot).
* destruct (proj1 Own) as (br & Br & Safe).
destruct (branch_iteration_decreases s t hp fp sp scratchEnd br root child slot fs (w2n sp-w2n fp)
M P O Top Res Md Br ltac:(lia) ltac:(lia) Cap Ch Run) as (top & frames & mode & _ & _ & Pt & _);exists hp,sp;auto.
- destruct (decode_iteration_decreases s t hp fp sp root fs M P O Top Md Ch Own Run) as (next & sp' & top & fs' & m & _ & Pt & Ot & _).
exists next,sp';auto.
Qed.

Fixpoint falls_through (p:prog 64) : bool :=
match p with Dec _ _ _ q | DecCall _ _ _ _ q=>falls_through q
| Seq x y | If _ x y=>falls_through x && falls_through y
| panLang.Call (Some(_,None)) _ _|panLang.Skip=>true
| _=>ordinary_code p end.
Lemma falls_through_sound {F} p : falls_through p=true -> forall (s t:state 64 F) r,
evaluate(p,s)=(r,t) -> ordinary_exit r.
Proof.
induction p;cbn [falls_through];intros H st t r E;try solve [exact (ordinary_code_sound _ H _ _ _ E)|discriminate H].
all: rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- _;exact I.
- destruct (eval st e);[destruct (bool_decide _)|];try solve [injection E as <- _;exact I].
destruct (evaluate(p,_)) as [o u] eqn:R;injection E as <- _;exact (IHp H _ _ _ R).
- apply Bool.andb_true_iff in H as [A B];destruct (evaluate(p1,st)) as [[o|] u] eqn:L;[injection E as <- <-;exact (IHp1 A _ _ _ L)|exact (IHp2 B _ _ _ E)].
- apply Bool.andb_true_iff in H as [A B];destruct (eval st e) as [[[w]| | ]|];try solve [injection E as <- _;exact I].
destruct (negb _);[exact (IHp1 A _ _ _ E)|exact (IHp2 B _ _ _ E)].
- destruct o as [[dst [[tag [key h]]|]]|];try discriminate H.
destruct (extra.OPT_MMAP _ _);[|injection E as <- _;exact I];destruct (lookup_code _ _ _) as [[pc [ls rt]]|];[|injection E as <- _;exact I].
destruct (clock st=?0);[injection E as <- _;exact I|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[res|] u];[destruct res|];try solve [injection E as <- _;exact I].
destruct (negb _);[injection E as <- _;exact I|];destruct dst as [[kind key]|];[destruct (is_valid_value _ _ _ _)|];injection E as <- _;exact I.
- destruct (extra.OPT_MMAP _ _);[|injection E as <- _;exact I];destruct (lookup_code _ _ _) as [[pc [ls rt]]|];[|injection E as <- _;exact I].
destruct (clock st=?0);[injection E as <- _;exact I|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[res|] u];[destruct res|];try solve [injection E as <- _;exact I].
destruct (_ && _)%bool;[|injection E as <- _;exact I];destruct (evaluate(p,_)) as [o z] eqn:B;injection E as <- _;exact (IHp H _ _ _ B).
Qed.
Lemma witness_ordinary {F} (s t:state 64 F) r : evaluate(snd witness_loop,s)=(r,t) -> ordinary_exit r.
Proof. apply falls_through_sound;vm_compute;reflexivity. Qed.

Import Qzc1.
Lemma witness_scan_frame {F} rank (s:state 64 F) fp :
witness_ranked s rank -> ordered_at_frame s fp -> forall r t,
evaluate(witness_scan,s)=(r,t) -> successful r -> r=None /\ ordered_at_frame t fp.
Proof.
revert s;induction rank as [rank IH] using (well_founded_induction N.lt_wf_0).
intros s ranked frame r t E good.
destruct ranked as [(-> & stop)|(hp & fp' & sp & root & fs & mode & config & ->)].
- rewrite (stopped_witness s stop) in E;injection E as <- <-;auto.
- assert (same:fp'=fp).
{ destruct frame as (h & sp0 & (_ & Fp & _) & _).
destruct config as (_ & (_ & Fp' & _) & _);rewrite Fp in Fp';injection Fp' as ->;reflexivity. }
subst fp'. unfold witness_scan in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s (fst witness_loop)) as [[[v]| | ]|];try solve [injection E as <- _;contradiction].
destruct (bool_decide _);[injection E as <- <-;auto|].
destruct (clock s=?0);[injection E as <- _;contradiction|].
destruct (evaluate(snd witness_loop,dec_clock s)) as [[res|] u] eqn:B.
+ pose proof (witness_ordinary _ _ _ B) as exit;destruct res;try contradiction;injection E as <- _;contradiction.
+ destruct (witness_body_progress (dec_clock s) u hp fp sp root fs mode config B) as (n & lt & next).
exact (IH n lt u next (witness_body_frame (dec_clock s) u hp fp sp root fs mode config B) r t E good).
Qed.

Definition frame_on_return {F} (s:state 64 F) p fp := forall v t,
evaluate(p,s)=(Some(panSem.Return v),t) -> ordered_at_frame t fp.
Lemma declaration_frame_return {F} p (s:state 64 F) fp :
after_declarations s p (fun u=>frame_on_return u (drop_declarations p) fp) -> frame_on_return s p fp.
Proof.
revert p s;fix IH 1;intros p s;destruct p;try exact (fun H=>H).
cbn [after_declarations drop_declarations];intros H v t R.
destruct (returned_decl _ _ _ _ _ _ _ R) as (arg & u & V & run & ->).
exact (IH p _ (H _ V) v u run).
Qed.
Theorem witness_decoder_frame {F} (s:state 64 F) hp fp sp :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
frame_on_return s (function_body guestFn__decode_witness_node_body) fp.
Proof.
intros M P O;apply declaration_frame_return.
change (drop_declarations (function_body guestFn__decode_witness_node_body)) with (Seq witness_scan (panLang.Return (Var Local (strlit "result")))).
unfold frame_on_return.
cbn [function_body guestFn__decode_witness_node_body body after_declarations].
intros top [= <-] result [= <-] curp Pval curn Nval mode [= <-] slot [= <-] go [= <-].
match goal with |- forall _ _,evaluate(_,?st)=_ -> _ => set (entry:=st) end.
assert (Rank:witness_ranked entry (decoder_rank (w2n sp-w2n fp) [] 1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold witness_configuration;split;[exact M|split;[exact P|split;[exact O|]]].
assert (Keys:has_word entry top_key (n2w 0) /\ has_word entry empty_mode (n2w 1)).
{ unfold has_word,entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact (proj1 Keys)|split;[exact (proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }

intros v t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert (start:ordered_at_frame entry fp) by (exists hp,sp;split;assumption).
destruct (evaluate(witness_scan,entry)) as [[res|] u] eqn:L.
- injection E as eq _;subst res;destruct (witness_scan_frame _ entry fp Rank start _ _ L I) as (bad & _);discriminate bad.
- destruct (witness_scan_frame _ entry fp Rank start _ _ L I) as (_ & done).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;repeat match type of E with context [match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E;injection E as _ <-;exact done.
Qed.
End Qz171.

Module Qz172.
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
Definition submul_while:=While (fst submul_loop) (snd submul_loop).
Lemma submul_guard_value {F} (s:state 64 F) n i :
has_word s (strlit "db") (n2w n) -> has_word s (strlit "i") (n2w i) -> n<13 -> i<=13 ->
eval s (fst submul_loop)=Some(ValWord(if i<=?n then n2w 1 else n2w 0)).
Proof.
intros D I N B;change (fst submul_loop) with (@Cmp 64 NotLower (Var Local(strlit "db")) (Var Local(strlit "i"))).
cbn [eval];rewrite D,I;cbn [word_cmp ValWord];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by (change (dimword 64) with 18446744073709551616;lia).
destruct (N.ltb_spec n i),(N.leb_spec i n);try lia;reflexivity.
Qed.
Lemma submul_fold {F} n (P:N->state 64 F->Prop) :
n<13 ->
(forall i (s t:state 64 F),i<=n -> has_word s (strlit "i") (n2w i) -> P i s -> evaluate(snd submul_loop,dec_clock s)=(None,t) -> P (i+1) t) ->
forall (s t:state 64 F) i r,
has_word s (strlit "db") (n2w n) -> has_word s (strlit "i") (n2w i) -> i<=n+1 -> P i s ->
(r=None \/ exists v,r=Some(panSem.Return v)) -> evaluate(submul_while,s)=(r,t) ->
r=None /\ P (n+1) t.
Proof.
intros Cap Step s;remember (clock s) as k eqn:K;revert s K;induction k as [k IH] using (well_founded_induction N.lt_wf_0).
intros s K t i r D I B Inv Good E;unfold submul_while in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite (submul_guard_value _ _ _ D I Cap ltac:(lia)) in E.
destruct (N.leb_spec i n) as [Active|Over];[|change ((None,s)=(r,t)) in E;injection E as <- <-;replace (n+1) with i by lia;auto].
change (negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
destruct (clock s=?0) eqn:Zero;[destruct Good as [->|[rv ->]];discriminate E|apply N.eqb_neq in Zero].
rewrite fix_clock_evaluate in E;destruct (evaluate(snd submul_loop,dec_clock s)) as [out u] eqn:Body.
pose proof (falls_through_sound (snd submul_loop) eq_refl (dec_clock s) u out Body) as Flow.
destruct out as [exit|];[destruct exit;try contradiction;destruct Good as [->|[rv ->]];discriminate E|].
assert (Next:has_word u (strlit "i") (n2w(i+1))).
{ pose proof(nested_stride_sound (strlit "i") (snd submul_loop) 1 eq_refl (dec_clock s) (n2w i) I) as Nxt;rewrite Body in Nxt;rewrite <-word_add_n2w;exact Nxt. }
assert (Db:has_word u (strlit "db") (n2w n)).
{ unfold has_word;rewrite (framed_sound (strlit "db") (snd submul_loop) eq_refl _ _ _ Body Logic.I);exact D. }
pose proof(evaluate_clock _ _ _ _ Body) as Time;cbn [clock dec_clock set_clock] in Time.
exact (IH (clock u) ltac:(lia) u eq_refl t (i+1) r Db Next ltac:(lia) (Step _ _ _ Active I Inv Body) Good E).
Qed.

Lemma submul_routine_fold {F} n (P:N->state 64 F->Prop) (s t:state 64 F) ret :
n<13 -> has_word s (strlit "db") (n2w n) -> P 0 (set_var(strlit "i")(ValWord(n2w 0)) s) ->
(forall i (u v:state 64 F),i<=n -> has_word u (strlit "i") (n2w i) -> P i u ->
evaluate(snd submul_loop,dec_clock u)=(None,v) -> P (i+1) v) ->
evaluate(function_body guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->
exists last,P (n+1) last /\ memory t=memory last.
Proof.
intros Cap Db Start Step E;destruct (returned_decl _ _ _ _ _ _ _ E) as (val & fin & V & Body & ->);injection V as <-.
set (entry:=set_var (strlit "i") (ValWord(n2w 0)) s) in *.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate in Body.
lazymatch type of Body with context [evaluate(?p,?u)]=>change (evaluate(p,u)) with (evaluate(submul_while,entry)) in Body end.
destruct (evaluate(submul_while,entry)) as [r last] eqn:L.
assert (Good:r=None \/ exists v,r=Some(panSem.Return v)).
{ destruct r;[injection Body as -> _;eauto|auto]. }
assert (D:has_word entry (strlit "db") (n2w n) /\ has_word entry (strlit "i") (n2w 0)).
{ unfold entry,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct D as [D I];destruct (submul_fold n P Cap Step entry last 0 r D I ltac:(lia) Start Good L) as [-> Post].
rewrite evaluate_eqn in Body;cbn [evaluate_body eval] in Body;destruct (_<=?_) in Body;[injection Body as <- <-|discriminate Body].
exists last;auto.
Qed.
End Qz172.

Module Qz173.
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
Lemma distinct_slot base j k slot : j<13 -> k<4 -> slot<13 -> j<>slot ->
outside_slot base (base+n2w(32*j+8*k))%w slot.
Proof.
intros J K B Diff l L Eq;apply offset_equal in Eq;try (change (dimword 64) with 18446744073709551616);lia.
Qed.
Definition array_disjoint (dst src:word 64) :=
forall i j k,i<13 -> j<13 -> k<4 -> outside_slot dst (src+n2w(32*j+8*k))%w i.
Lemma array_disjoint_ranges dst src :
w2n dst+416<=dimword 64 -> w2n src+416<=dimword 64 ->
(w2n dst+416<=w2n src \/ w2n src+416<=w2n dst) -> array_disjoint dst src.
Proof.
intros D S Gap i j k I J K l L Eq;apply (f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
Lemma slot_cells_transfer {F} (s t:state 64 F) base i n :
(forall k,k<4 -> coefficient_cell t base i k=coefficient_cell s base i k) ->
slot_number s base i n -> slot_number t base i n.
Proof.
intros T (a & b & c & d & V & A & B & C & D);exists a,b,c,d;rewrite !T by lia;auto.
Qed.
Definition division_args {F} (s:state 64 F) dst src shift q :=
code s=guest_table /\ has_word s (strlit "a") dst /\ has_word s (strlit "b") src /\
has_word s (strlit "s") (n2w shift) /\ local_number s (strlit "q") q.
Lemma submul_step_args {F} (s t:state 64 F) dst src shift q :
division_args s dst src shift q -> evaluate(snd submul_loop,dec_clock s)=(None,t) ->
division_args t dst src shift q.
Proof.
intros (C & A & B & Sh & v & Q & V) E;unfold division_args.
split;[exact (eq_trans(evaluate_code_invariant _ _ _ _ E) C)|].
unfold has_word;split;[rewrite (framed_sound (strlit "a") (snd submul_loop) eq_refl _ _ _ E Logic.I);exact A|].
split;[rewrite (framed_sound (strlit "b") (snd submul_loop) eq_refl _ _ _ E Logic.I);exact B|].
split;[rewrite (framed_sound (strlit "s") (snd submul_loop) eq_refl _ _ _ E Logic.I);exact Sh|].
exists v;split;[rewrite (framed_sound (strlit "q") (snd submul_loop) eq_refl _ _ _ E Logic.I);exact Q|exact V].
Qed.
Definition leading_progress {F} (orig:state 64 F) dst src shift n q lead top i (s:state 64 F) :=
division_args s dst src shift q /\ slot_number s src n lead /\
(if i<=?n then slot_number s dst (shift+n) top else
forall k,k<4 -> coefficient_cell s dst (shift+n) k=panSem.Word(n2w 0)) /\
forall j k,shift+n<j<13 -> k<4 -> coefficient_cell s dst j k=coefficient_cell orig dst j k.
Lemma submul_step_progress {F} (orig s t:state 64 F) dst src shift n q lead top i :
shift+n<13 -> array_disjoint dst src -> q<bn_prime -> lead<bn_prime -> bn_mul q lead=top ->
i<=n -> has_word s (strlit "i") (n2w i) -> leading_progress orig dst src shift n q lead top i s ->
evaluate(snd submul_loop,dec_clock s)=(None,t) -> leading_progress orig dst src shift n q lead top (i+1) t.
Proof.
intros Cap Disjoint Q L Product Active I (Args & Src & Top & High) Run.
pose proof (submul_step_args _ _ _ _ _ _ Args Run) as Args'.
destruct Args as (C & A & B & Sh & Qn).
pose proof (submul_iteration_other (dec_clock s) t dst shift i C A Sh I Run) as Frame.
rewrite (proj2 (N.leb_le _ _) Active) in Top.
split;[exact Args'|];split.
- apply (slot_cells_transfer s);[intros k K;apply Frame,Disjoint;lia|exact Src].
- split.
+ destruct (N.leb_spec (i+1) n) as [Earlier|Last].
* apply (slot_cells_transfer s);[intros k K;apply Frame,distinct_slot;lia|exact Top].
* assert (i=n) by lia;subst i;intros k K.
pose proof(submul_leading_iteration (dec_clock s) t dst src shift n q lead top C A B Sh I Qn Src Top Q L Product Cap Run (shift+n) k Cap K) as Z.
rewrite N.eqb_refl in Z;exact Z.
+ intros j k J K;rewrite <- (High j k J K);apply Frame,distinct_slot;lia.
Qed.
Theorem submul_routine_cancels {F} (s t:state 64 F) dst src shift n q lead top ret :
division_args s dst src shift q -> has_word s (strlit "db") (n2w n) ->
slot_number s src n lead -> slot_number s dst (shift+n) top -> shift+n<13 -> array_disjoint dst src ->
q<bn_prime -> lead<bn_prime -> bn_mul q lead=top ->
evaluate(function_body guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->
(forall k,k<4 -> coefficient_cell t dst (shift+n) k=panSem.Word(n2w 0)) /\
(forall j k,shift+n<j<13 -> k<4 -> coefficient_cell t dst j k=coefficient_cell s dst j k).
Proof.
intros Args D Src Top Cap Disjoint Q L Product E.
set (P:=leading_progress s dst src shift n q lead top).
assert (Start:P 0 (set_var (strlit "i") (ValWord(n2w 0)) s)).
{ unfold P,leading_progress;destruct Args as (C & A & B & Sh & v & V & Val).
split;[unfold division_args,has_word,local_number;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists v;auto|].
rewrite (proj2(N.leb_le 0 n)(N.le_0_l n));split;[exact Src|split;[exact Top|intros;reflexivity]]. }
destruct (submul_routine_fold n P s t ret ltac:(lia) D Start
(fun i u v=>submul_step_progress s u v dst src shift n q lead top i Cap Disjoint Q L Product) E) as (last & Post & Mem).
destruct Post as (_ & _ & Zero & High);rewrite (proj2(N.leb_gt (n+1) n) ltac:(lia)) in Zero.
unfold coefficient_cell in *;rewrite Mem;auto.
Qed.
End Qz173.

Module Qz174.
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
Import Qzd Qzb Qz123 Qz17 Qz135 Qz147 Qzf Qz8e.
Local Opaque evaluate.
Open Scope N_scope.
Definition degree_key:=strlit "i".
Definition degree_rest:=match function_body guestFn_fq_poly_deg with Dec _ _ _ (Seq (While _ (Seq _ rest)) _)=>rest|_=>panLang.Skip end.
Definition degree_body:=Seq (subtract_one degree_key) degree_rest.
Definition degree_loop:=While (positive_guard degree_key) degree_body.
End Qz174.

Module Qz175.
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
Import Qzd Qzb Qz123 Qz17 Qz135 Qz147 Qzf Qz8e.
Local Opaque evaluate.
Open Scope N_scope.
Import Qz174 Qz107 Qz1e Qzfc Qz6f Qzeb Qz119 Qzc Qzf6 Qz160 Qz104 Qz125 Qz76.
Import SourceSemantics.
Definition zero_bytes:=function_body guestFn_is_zero_bytes.
Definition after_zero:=match degree_rest with DecCall _ _ _ _ tail=>tail|_=>panLang.Skip end.
Definition no_prices (_:mlstring):option N:=None.
Lemma empty_prices_sound {F}:@normal_env F no_prices.
Proof. intros f a p sh n L H;discriminate H. Qed.
Local Opaque guest_table.
Lemma zero_bytes_work {F} (s:state 64 F) w : mapped s -> has_word s (strlit "n") w ->
Qz119.work_at s zero_bytes (9+32*w2n w).
Proof.
intros M H r t k E ok W.
pose proof (@shallow_quote_sound F 32 no_prices empty_prices_sound zero_bytes 9 eq_refl eq_refl s r t k M E ok W) as Cost.
pose proof (is_zero_bytes_cost s w H) as Iter;change (clock s<=w2n w+clock(snd(evaluate(zero_bytes,s)))) in Iter;rewrite E in Iter;cbn in Iter;lia.
Qed.
Lemma degree_rest_work {F}:@fine_budget F statement_steps degree_rest (7+(1033+6)).
Proof.
intros s r t k M;unfold degree_rest;cbn [function_body guestFn_fq_poly_deg body].
refine (scoped_cost s _ _ _ _ _ 1033 6 M _ r t k).
intros args p ls sh A L entry.
cbn [extra.OPT_MMAP] in A;destruct (eval s (Op Add _)) as [ptr|] eqn:Ptr;[|discriminate A].
injection A as <-.
assert (D:FLOOKUP guest_table (strlit "is_zero_bytes")=Some([(strlit "p",One);(strlit "n",One)],(zero_bytes,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),D in L.
match type of L with context[if ?chk then _ else _]=>destruct chk in L end;[|discriminate L].
injection L as <- SL <-;subst ls;split.
- apply (zero_bytes_work entry (n2w 32) M);change (FLOOKUP ((FEMPTY |+ (strlit "p",ptr)) |+ (strlit "n",ValWord(n2w 32))) (strlit "n")=Some(ValWord(n2w 32)));rewrite FLOOKUP_UPDATE;reflexivity.
- intros ret u Run o z j;apply (@normal_quote_sound F no_prices empty_prices_sound after_zero 6 eq_refl).
exact (mapped_preserved _ entry u _ Run M).
Qed.
Lemma degree_iteration_work {F}:@fine_budget F statement_steps degree_body 1051.
Proof.
intros s r t k M;apply (sequence_work_at (subtract_one degree_key) degree_rest 4 (7+(1033+6)) s M);[|exact degree_rest_work].
intros o u j;exact (@normal_quote_sound F no_prices empty_prices_sound (subtract_one degree_key) 4 eq_refl s o u j M).
Qed.
Definition degree_tail:=panLang.Return(Op Sub [panLang.Const(n2w 0);panLang.Const(n2w 1)]):prog 64.
Definition degree_work n:=2+(1+((4+(4+1051)*n)+4)).
Theorem fq_poly_degree_work {F} (s:state 64 F) w : mapped s -> has_word s (strlit "n") w ->
Qz119.work_at s (function_body guestFn_fq_poly_deg) (degree_work (w2n w)).
Proof.
intros M Len r t k E ok W;unfold degree_work.
change (function_body guestFn_fq_poly_deg) with (Dec degree_key One (Var Local (strlit "n")) (Seq degree_loop degree_tail)) in E,W.
refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ E ok W);intros v Init u o h;change (FLOOKUP (locals s) (strlit "n")=Some v) in Init;rewrite Len in Init;injection Init as <-.
set (entry:=set_var degree_key (ValWord w) s).
apply (sequence_work_at degree_loop degree_tail _ 4 entry M).
- intros res last j Run nt J;pose proof (countdown_fine degree_key degree_rest 1051 eq_refl (@degree_iteration_work F) entry res last j M Run nt J) as Cost.
assert (I:has_word entry degree_key w) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite (ordered_index_word _ _ _ _ I) in Cost;exact Cost.
- exact (@normal_quote_sound F no_prices empty_prices_sound degree_tail 4 eq_refl).
Qed.
End Qz175.

Module Qz176.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz92 Qz94.
Open Scope N_scope.
Import Qzba Qzb9 Qz14a Qzc Qz175.
Local Opaque evaluate.
Definition zero_parts:=match zero_bytes with Dec _ _ _ (Seq (While g b) _)=>(g,b)|_=>(Const(n2w 0),panLang.Skip) end.
Definition zero_flag (bs:list (word 64)) : word 64 :=
if List.forallb (fun w=>bool_decide(w=n2w 0)) bs then n2w 1 else n2w 0.
Lemma zero_step_result {F} (s:state 64 F) p i byte :
has_word s (strlit "p") p -> has_word s idx_key i -> prefix_byte s (p+i)%w byte ->
evaluate(snd zero_parts,s)=
if decide(byte=n2w 0) then (None,set_var idx_key (ValWord(next_acc i)) s)
else (Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof.
intros P I (raw & Read & ->).
set (byte:=w2w raw:word 64).
set (e:=LoadByte(Op Add [Var Local(strlit "p");Var Local idx_key]):exp 64).
assert (A:eval s e=Some(ValWord byte)).
{ change (match eval s (Op Add [Var Local (strlit "p");Var Local idx_key]) with Some(panSem.Val (Word w))=>match mem_load_byte (memory s) (memaddrs s) (be s) w with Some x=>Some(ValWord(w2w x:word 64))|_=>None end|_=>None end=Some(ValWord byte));rewrite (plus_vars _ _ _ _ _ P I);cbn [ValWord];rewrite Read;reflexivity. }
change (snd zero_parts) with (Seq (If (Cmp NotEqual e (Const(n2w 0))) (panLang.Return(Const(n2w 0))) panLang.Skip) (Assign Local idx_key (Qzb.increment idx_key (n2w 1)))).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _));cbn [evaluate_body].
assert (G:eval s (Cmp NotEqual e (Const(n2w 0)))=Some(ValWord(if decide(byte=n2w 0) then n2w 0 else n2w 1))).
{ cbn [eval];fold e;rewrite A;cbn [word_cmp ValWord];unfold bool_decide;repeat destruct (decide _);congruence || reflexivity. }
rewrite G;fold byte;destruct (decide _) as [Z|NZ];cbn [ValWord bool_decide negb].
- change (negb (bool_decide(n2w 0=n2w 0:>word 64))) with false;cbn iota;rewrite (evaluate_eqn panLang.Skip);cbn [evaluate_body];rewrite evaluate_eqn;cbn [evaluate_body];change (eval _ (Qzb.increment idx_key (n2w 1))) with (eval s (Qzb.increment idx_key (n2w 1)));rewrite (Qzb.increment_eval _ _ _ _ I),(valid_word_local s _ _ _ I);reflexivity.
- change (negb (bool_decide(n2w 1=n2w 0:>word 64))) with true;cbn iota;rewrite evaluate_eqn;reflexivity.
Qed.
Lemma zero_loop_result {F} bs (s:state 64 F) p i n :
has_word s (strlit "p") p -> has_word s idx_key i -> has_word s (strlit "n") n ->
w2n i+N.of_nat(List.length bs)=w2n n -> length_bytes s p i bs ->
checks s (While (fst zero_parts) (snd zero_parts))
(fun _=>zero_flag bs=n2w 1) (fun v=>v=ValWord (zero_flag bs)).
Proof.
revert s i;induction bs as [|b rest IH];intros s i P I L Bound Bytes r t E;
change (fst zero_parts) with (Cmp Lower (Var Local idx_key) (Var Local (strlit "n")):exp 64) in E;
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
assert (G:eval s (Cmp Lower (Var Local idx_key) (Var Local (strlit "n")))=Some(ValWord(if w2n i <? w2n n then n2w 1 else n2w 0))) by
(cbn [eval];rewrite I,L;cbn [ValWord word_cmp];rewrite word_lo_w2n;reflexivity);rewrite G in E.
- assert (D:(w2n i <? w2n n)=false) by (apply N.ltb_ge;cbn in Bound;lia).
rewrite D in E;change ((None,s)=(r,t)) in E;injection E as <- <-;reflexivity.
- change (w2n i+N.of_nat(Datatypes.S(List.length rest))=w2n n) in Bound;rewrite Nat2N.inj_succ in Bound.
assert (D:(w2n i <? w2n n)=true) by (apply N.ltb_lt;lia).
rewrite D in E;cbn [ValWord] in E;destruct (clock s=?0);[injection E as <- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct Bytes as [Byte Rest];rewrite (zero_step_result (dec_clock s) p i b P I Byte) in E.
unfold zero_flag;cbn [List.forallb];unfold bool_decide;destruct (decide (b=n2w 0)) as [Z|NZ];cbn [andb].
+ set (u:=set_var idx_key (ValWord(next_acc i)) (dec_clock s)) in *.
eapply (IH u (next_acc i));[| | | | |exact E].
* unfold u,has_word,idx_key;cbn [set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;exact P.
* unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
* unfold u,has_word,idx_key;cbn [set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;exact L.
* unfold next_acc,word_add;rewrite w2n_n2w;change (w2n (n2w 1:word 64)) with 1;rewrite N.mod_small by (pose proof(w2n_lt n);lia);lia.
* eapply (length_bytes_data s);[reflexivity|reflexivity|reflexivity|exact Rest].
+ injection E as <- <-;reflexivity.
Qed.
Theorem is_zero_bytes_result {F} (s t:state 64 F) p n bs v :
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
N.of_nat(List.length bs)=w2n n -> length_bytes s p (n2w 0) bs ->
evaluate(zero_bytes,s)=(Some(panSem.Return v),t) -> v=ValWord(zero_flag bs).
Proof.
intros P L Width Bytes E.
assert (H:checks s zero_bytes (fun _=>False) (fun x=>x=ValWord(zero_flag bs))).
{ apply checks_dec;intros i [= <-];apply checks_seq.
set (st:=set_var idx_key (ValWord(n2w 0)) s).
assert (V:has_word st (strlit "p") p /\ has_word st idx_key (n2w 0) /\ has_word st (strlit "n") n).
{ unfold st,has_word,idx_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct V as (P' & I & L');intros r u R;pose proof (zero_loop_result bs st p (n2w 0) n P' I L' Width (length_bytes_data s st _ _ _ eq_refl eq_refl eq_refl Bytes) r u R) as Post.
destruct r as [res|];[destruct res;exact Post|];apply checks_ret;intros x [= <-];rewrite Post;reflexivity. }
exact (H _ _ E).
Qed.
End Qz176.

Module Qz177.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz92 Qz94.
Open Scope N_scope.
Import Qzba Qzb9 Qz14a Qzc Qz175.
Import Qz174 Qz176 Qz8b Qz135 Qza1 Qza2.
Local Opaque evaluate guest_table.
Definition coefficient_bytes {F} (s:state 64 F) base index bytes :=
N.of_nat(List.length bytes)=32 /\ length_bytes s (indexed_word base index 32) (n2w 0) bytes.
Lemma zero_lookup_args : FLOOKUP guest_table (strlit "is_zero_bytes")=
Some([(strlit "p",One);(strlit "n",One)],(zero_bytes,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma scan_read_only {F}:@preserves_data F degree_body.
Proof.
apply (@read_only_sound F (grant (strlit "is_zero_bytes") no_reads)).
- apply grant_sound;[apply no_reads_sound|];apply (read_only_entry no_reads _ _ _ _ zero_lookup_args no_reads_sound);reflexivity.
- reflexivity.
Qed.
Lemma coefficient_test {F} (s t:state 64 F) p i bs r :
code s=guest_table -> has_word s (strlit "a") p -> has_word s degree_key i ->
coefficient_bytes s p i bs -> r=None \/ (exists v,r=Some(panSem.Return v)) ->
evaluate(degree_rest,s)=(r,t) ->
r=if decide (zero_flag bs=n2w 0) then Some(panSem.Return(ValWord i)) else None.
Proof.
intros C A I [Width Bytes] Good E.
unfold degree_rest in E;cbn [function_body guestFn_fq_poly_deg body] in E.
destruct (scoped_call _ _ _ _ _ _ _ _ Good E) as (args & pc & ls & sh & ret & u & last & Args & Lookup & Call & Tail & End).
change (extra.OPT_MMAP (eval s) [indexed_address (strlit "a") degree_key 32;Const(n2w 32)]=Some args) in Args;
cbn [extra.OPT_MMAP] in Args;rewrite (indexed_eval _ _ _ _ _ 32 A I) in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite C,zero_lookup_args in Lookup;destruct (_ && _)%bool in Lookup;[|discriminate Lookup];injection Lookup as <- <- <-.
match type of Call with evaluate (_,?st)=_=>set (entry:=st) in * end.
assert (Ptr:has_word entry (strlit "p") (indexed_word p i 32) /\ has_word entry (strlit "n") (n2w 32)).
{ unfold has_word,entry;change (FLOOKUP (FEMPTY |+ (strlit "p",ValWord(indexed_word p i 32)) |+ (strlit "n",ValWord(n2w 32))) (strlit "p")=Some(ValWord(indexed_word p i 32)) /\ FLOOKUP (FEMPTY |+ (strlit "p",ValWord(indexed_word p i 32)) |+ (strlit "n",ValWord(n2w 32))) (strlit "n")=Some(ValWord(n2w 32)));rewrite !FLOOKUP_UPDATE;auto. }
destruct Ptr as [P Nn];pose proof (is_zero_bytes_result entry u _ _ bs _ P Nn Width (length_bytes_data s entry _ _ _ eq_refl eq_refl eq_refl Bytes) Call) as ->.
set (st:=set_var (strlit "z") (ValWord(zero_flag bs)) (set_locals (locals s) u)) in *.
assert (Z:has_word st (strlit "z") (zero_flag bs)) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert (Ii:has_word st degree_key i) by (unfold st,has_word,degree_key;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail.
assert (G:eval st (Cmp Equal (Var Local(strlit "z")) (Const(n2w 0)))=Some(ValWord(if decide(zero_flag bs=n2w 0) then n2w 1 else n2w 0))).
{ cbn [eval];rewrite Z;cbn [word_cmp ValWord];unfold bool_decide;destruct (decide _);reflexivity. }
rewrite G in Tail;destruct (decide _) in *.
- change (evaluate(panLang.Return(Var Local degree_key),st)=(r,last)) in Tail;rewrite evaluate_eqn in Tail;cbn [evaluate_body eval] in Tail;rewrite Ii in Tail;injection Tail as <- _;reflexivity.
- change (evaluate(panLang.Skip,st)=(r,last)) in Tail;rewrite evaluate_eqn in Tail;injection Tail as <- _;reflexivity.
Qed.
End Qz177.

Module Qz178.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz92 Qz94.
Open Scope N_scope.
Import Qzba Qzb9 Qz14a Qzc Qz175.
Import Qz174 Qz176 Qz8b Qz135 Qza1 Qza2.
Import Qz177 Qz76 Qz123 Qz17 Qz102 Qz8e.
Local Opaque evaluate guest_table.
(** Coefficients are listed in scan order, highest index first. *)
Fixpoint coefficient_view {F} (s:state 64 F) p (count:word 64) (cs:list(list(word 64))) :=
match cs with []=>True|bs::rest=>let i:=(count-n2w 1)%w in coefficient_bytes s p i bs /\ coefficient_view s p i rest end.
Fixpoint first_nonzero (count:word 64) (cs:list(list(word 64))) : option(word 64) :=
match cs with []=>None|bs::rest=>let i:=(count-n2w 1)%w in
if decide(zero_flag bs=n2w 0) then Some i else first_nonzero i rest end.
Lemma coefficient_view_data {F} (s t:state 64 F) base cs :
memory t=memory s -> memaddrs t=memaddrs s -> be t=be s ->
forall w,coefficient_view s base w cs -> coefficient_view t base w cs.
Proof.
intros M D B;induction cs as [|b cs IH];intros w H;[exact I|];destruct H as [[Width Bytes] Tail];split.
- split;[exact Width|eapply length_bytes_data; eassumption].
- apply IH,Tail.
Qed.
Lemma iteration_test {F} (s t:state 64 F) p w bs r :
code s=guest_table -> has_word s (strlit "a") p -> has_word s degree_key w ->
coefficient_bytes s p (w-n2w 1)%w bs -> r=None \/ (exists v,r=Some(panSem.Return v)) ->
evaluate(degree_body,s)=(r,t) ->
r=if decide(zero_flag bs=n2w 0) then Some(panSem.Return(ValWord(w-n2w 1)%w)) else None.
Proof.
intros C A W [Width Bytes] Good E;unfold degree_body in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (subtract_one _)) in E.
cbn [subtract_one evaluate_body] in E.
assert (V:eval s (Op Sub [Var Local degree_key;Const(n2w 1)])=Some(ValWord(w-n2w 1)%w)) by (cbn [eval extra.OPT_MMAP];rewrite W;reflexivity).
rewrite V,(valid_word_local _ _ _ _ W) in E.
set (mid:=set_var degree_key (ValWord(w-n2w 1)%w) s);change (evaluate(degree_rest,mid)=(r,t)) in E.
eapply (coefficient_test mid t p _ bs r C);[| | |exact Good|exact E].
- unfold mid,has_word,degree_key;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A.
- unfold mid,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- split;[exact Width|eapply (length_bytes_data s);[reflexivity|reflexivity|reflexivity|exact Bytes]].
Qed.
Lemma scan_coefficients {F} cs (s:state 64 F) p w :
code s=guest_table -> has_word s (strlit "a") p -> has_word s degree_key w ->
N.of_nat(List.length cs)=w2n w -> coefficient_view s p w cs ->
checks s degree_loop (fun _=>first_nonzero w cs=None) (fun v=>exists d,first_nonzero w cs=Some d /\ v=ValWord d).
Proof.
revert s w;induction cs as [|b cs IH];intros s w C A W Len View r t E;
unfold degree_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
assert (G:eval s (positive_guard degree_key)=Some(ValWord(if 0 <? w2n w then n2w 1 else n2w 0))) by
(cbn [positive_guard eval];rewrite W;cbn [ValWord word_cmp];rewrite word_lo_w2n;reflexivity);rewrite G in E.
- assert (B:(0 <? w2n w)=false) by (apply N.ltb_ge;cbn in Len;lia).
rewrite B in E;change ((None,s)=(r,t)) in E;injection E as <- <-;reflexivity.
- change (N.of_nat(Datatypes.S(List.length cs))=w2n w) in Len;rewrite Nat2N.inj_succ in Len.
assert (B:(0 <? w2n w)=true) by (apply N.ltb_lt;lia);rewrite B in E.
change (negb (bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
destruct (clock s=?0);[injection E as <- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct (evaluate(degree_body,dec_clock s)) as [out u] eqn:Step;destruct View as [[Width Bytes] Rest].
assert (Byte:coefficient_bytes (dec_clock s) p (w-n2w 1)%w b) by (split;[exact Width|exact (length_bytes_data s (dec_clock s) _ _ _ eq_refl eq_refl eq_refl Bytes)]).
destruct out as [exit|];[destruct exit|];try solve [injection E as <- <-;exact Logic.I].
+ exfalso;exact (break_free_sound degree_body eq_refl _ _ Step).
+ exfalso;pose proof (nested_stride_sound (strlit "a") degree_body 0 eq_refl (dec_clock s) p A) as K;rewrite Step in K;exact K.
+ injection E as <- <-;pose proof (iteration_test (dec_clock s) u p w b _ C A W Byte (or_intror(ex_intro _ _ eq_refl)) Step) as H;
cbn [first_nonzero];destruct (decide _) in *;[injection H as ->;eexists;auto|discriminate H].
+ pose proof (iteration_test (dec_clock s) u p w b _ C A W Byte (or_introl eq_refl) Step) as H;
cbn [first_nonzero];destruct (decide _) in *;[discriminate H|].
pose proof (scan_read_only (dec_clock s) u _ C Step) as Mem;apply (f_equal fst) in Mem.
destruct (evaluate_invariants _ _ _ _ Step) as (Dom & _ & Endian & _).
refine (IH u (w-n2w 1)%w _ _ _ _ _ r t _);[exact (eq_trans (evaluate_code_invariant _ _ _ _ Step) C)| | | | |exact E].
* unfold has_word;rewrite (framed_sound (strlit "a") degree_body eq_refl _ _ _ Step I);exact A.
* exact (decrement_then_frame degree_key degree_rest (dec_clock s) u w _ W eq_refl Step I).
* rewrite word_sub_w2n;[change (N.of_nat(List.length cs)=w2n w-1);lia|rewrite word_ls_w2n;apply N.leb_le;change (1<=w2n w);lia].
* exact (coefficient_view_data s u p cs Mem Dom Endian _ Rest).
Qed.
Definition degree_word (d:option(word 64)):=match d with Some w=>w|None=>(n2w 0-n2w 1)%w end.
Theorem fq_degree_result {F} (s t:state 64 F) p w cs v :
code s=guest_table -> has_word s (strlit "a") p -> has_word s (strlit "n") w ->
N.of_nat(List.length cs)=w2n w -> coefficient_view s p w cs ->
evaluate(function_body guestFn_fq_poly_deg,s)=(Some(panSem.Return v),t) ->
v=ValWord(degree_word(first_nonzero w cs)).
Proof.
intros C A W Len View E.
assert (H:checks s (function_body guestFn_fq_poly_deg) (fun _=>False) (fun v=>v=ValWord(degree_word(first_nonzero w cs)))).
{ apply checks_dec;intros x Init;cbn [eval] in Init;rewrite W in Init;injection Init as <-.
apply checks_seq;set (st:=set_var degree_key (ValWord w) s).
assert (V:has_word st (strlit "a") p /\ has_word st degree_key w) by (unfold st,has_word,degree_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct V as [P I];intros r u R;pose proof (scan_coefficients cs st p w C P I Len (coefficient_view_data s st p cs eq_refl eq_refl eq_refl _ View) r u R) as Post.
destruct r as [res|];[destruct res;try exact Logic.I;destruct Post as (d & D & ->);rewrite D;reflexivity|].
apply checks_ret;intros z [= <-];rewrite Post;reflexivity. }
exact (H _ _ E).
Qed.
End Qz178.

Module Qz179.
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
Definition prime_quad:=quad (n2w 4332616871279656263) (n2w 10917124144477883021) (n2w 13281191951274694749) (n2w 3486998266802970665).
Definition prime_expr:exp 64:=panLang.RStruct [panLang.Const(n2w 4332616871279656263);panLang.Const(n2w 10917124144477883021);panLang.Const(n2w 13281191951274694749);panLang.Const(n2w 3486998266802970665)].
Lemma prime_quad_value:number prime_quad bn_prime.
Proof. do 4 eexists;split;reflexivity. Qed.
Definition field_correction:=panLang.Call(Some(Some(Local,strlit "d"),None))(strlit "u256_add") [Var Local(strlit "d");prime_expr]:prog 64.
Lemma field_correction_return {F} (s t:state 64 F) d v:code s=guest_table -> local_number s (strlit "d") d ->
evaluate(Seq field_correction (panLang.Return(Var Local(strlit "d"))),s)=(Some(panSem.Return v),t) ->
number v ((d+bn_prime) mod quad_modulus).
Proof.
intros C (dv & D & Num) E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(field_correction,s)) as [[res|] u] eqn:Step.
- injection E as -> _;exfalso;exact (assigned_no_control _ _ _ _ _ _ Step).
- destruct (updated_local _ _ _ _ _ Step) as (args & p & ls & sh & w & z & A & L & Run & Slots).
cbn [extra.OPT_MMAP eval prime_expr] in A;rewrite D in A;injection A as <-.
set (st:=set_var (strlit "m") prime_quad s).
pose proof (@wrapped_addition F st (strlit "d") (strlit "m") d bn_prime [dv;prime_quad] p ls sh w z C) as H.
assert (Out:number w ((d+bn_prime) mod quad_modulus)).
{ apply H;[exists dv;split;[|exact Num]|exists prime_quad;split;[|exact prime_quad_value]| |exact L|].
1,2:unfold st;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity.
- unfold st;cbn [extra.OPT_MMAP eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE,D;reflexivity.
- unfold st;exact Run. }
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite Slots,FLOOKUP_UPDATE in E.
change ((if size_of_sh_with_ctxt (structs u)(shape_of w)<=?32 then (Some(panSem.Return w),empty_locals u) else (Some Error,u))=(Some(panSem.Return v),t)) in E.
destruct (size_of_sh_with_ctxt (structs u)(shape_of w)<=?32);[injection E as -> _;exact Out|discriminate E].
Qed.
Theorem fq_sub_value {F} (s t:state 64 F) x y v :
code s=guest_table -> local_number s (strlit "a") x -> local_number s (strlit "b") y ->
x<bn_prime -> y<bn_prime -> evaluate(function_body guestFn_fq_sub,s)=(Some(panSem.Return v),t) ->
number v (sub_coefficient x y bn_prime).
Proof.
intros C X Y Xb Yb E;unfold sub_coefficient;destruct (N.ltb_spec x y) as [Lt|Ge];[|exact (field_sub_ordered s t x y v C X Y Ge E)].
cbn [function_body guestFn_fq_sub body] in E.
destruct (scoped_call _ _ _ _ _ _ _ _ (or_intror(ex_intro _ v eq_refl)) E) as (args & p & ls & sh & cmp & u & last & Args & L & Run & Tail & End).
pose proof(@comparison_contract F s _ _ x y args p ls sh cmp u C X Y Args L Run) as ->.
rewrite (proj2(N.ltb_lt _ _) Lt) in Tail.
set (mid:=set_var (strlit "lt") (ValWord(cmp_bit true)) (set_locals (locals s) u)) in *.
assert (Xm:local_number mid (strlit "a") x /\ local_number mid (strlit "b") y).
{ unfold mid,local_number;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Xm as (Xm & Ym).
destruct (scoped_call _ _ _ _ _ _ _ _ (or_intror(ex_intro _ v eq_refl)) Tail) as (vs & sub & l & shape & d & z & fin & V & Look & R & Rest & End').
assert (Cm:code mid=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ Run) C).
pose proof(@wrapped_subtraction F mid _ _ x y vs sub l shape d z Cm Xm Ym V Look R) as Diff.
set (st:=set_var (strlit "d") d (set_locals (locals mid) z)) in *.
assert (Cst:code st=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ R) Cm).
assert (Dst:local_number st (strlit "d") (wrapping_sub x y)).
{ exists d;split;[unfold st;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Diff]. }
set (guard:=Cmp Equal (Var Local(strlit "lt")) (panLang.Const(n2w 1)):exp 64).
assert (G:eval st guard=Some(ValWord(n2w 1))) by (unfold guard,st,mid;cbn [eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change (evaluate(Seq (If guard field_correction panLang.Skip) (panLang.Return(Var Local(strlit "d"))),st)=(Some(panSem.Return v),fin)) in Rest.
rewrite evaluate_eqn in Rest;cbn [evaluate_body] in Rest;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Rest;cbn [evaluate_body] in Rest;rewrite G in Rest.
rewrite <-(corrective_sum x y bn_prime Lt Yb Xb ltac:(vm_compute;reflexivity));apply (field_correction_return st fin _ v Cst Dst).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate;exact Rest.
Qed.
End Qz179.

Module Qz17a.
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
Import Qzb4 Qz179 Qz16a Qz16f Qz173 Qz170 Qz172.
Lemma stored_slot_number {F} (s t:state 64 F) e exp base i n v :
i<13 -> eval s e=Some(ValWord(base+n2w(32*i))%w) -> eval s exp=Some v -> number v n ->
evaluate(panLang.Store e exp,s)=(None,t) -> slot_number t base i n.
Proof.
intros I A V (a & b & c & d & -> & Nn) E;exists a,b,c,d;split;[exact Nn|].
unfold coefficient_cell;repeat split;rewrite (coefficient_slot_effect _ _ _ _ _ _ _ _ _ _ I A V E) by (change (dimword 64) with 18446744073709551616;lia).
all:cbn [limb_writes offset_value];repeat match goal with |- context[?x =? ?y]=>destruct (N.eqb_spec x y) end;reflexivity || lia.
Qed.
Theorem submul_value_store {F} (s t:state 64 F) x y base shift i :
code s=guest_table -> local_number s (strlit "ai") x -> local_number s (strlit "p") y -> x<bn_prime -> y<bn_prime ->
has_word s (strlit "a") base -> has_word s (strlit "s") (n2w shift) -> has_word s (strlit "i") (n2w i) ->
shift+i<13 -> evaluate(submul_write,s)=(None,t) ->
slot_number t base (shift+i) (sub_coefficient x y bn_prime).
Proof.
intros C (av & A & An) (pv & P & Pn) Xb Yb Base Sh Id Bound E.
destruct (seq_done _ _ _ _ E) as (mid & Sub & Rest).
destruct (seq_done _ _ _ _ Rest) as (z & Store & Inc).
destruct (updated_local _ _ _ _ _ Sub) as (args & p & ls & shape & ret & done_ & Args & Look & R & Loc).
cbn [extra.OPT_MMAP eval] in Args;rewrite A,P in Args;injection Args as <-.
assert (D:FLOOKUP guest_table (strlit "fq_sub")=Some([(strlit "a",quad_shape);(strlit "b",quad_shape)],(function_body guestFn_fq_sub,quad_shape))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct (_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
lazymatch type of R with evaluate(_,?entry)=_=>assert (Z:number ret (sub_coefficient x y bn_prime)) by
(apply (fq_sub_value entry done_ x y ret C);[exists av;split;[reflexivity|exact An]|exists pv;split;[reflexivity|exact Pn]|exact Xb|exact Yb|exact R]) end.
assert (V:eval mid (Var Local(strlit "ai"))=Some ret) by (cbn [eval];rewrite Loc,FLOOKUP_UPDATE;reflexivity).
assert (At:eval mid submul_address=Some(ValWord(base+n2w(32*(shift+i)))%w)).
{ apply shifted_slot_addr;unfold has_word;rewrite Loc,FLOOKUP_UPDATE;assumption. }
pose proof (@read_only_sound F _ no_reads_sound submul_increment eq_refl z t _ (eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Sub) C)) Inc) as End.
apply (slot_memory z t);[exact (f_equal fst End)|exact (stored_slot_number mid z submul_address (Var Local(strlit "ai")) base (shift+i) _ ret Bound At V Z Store)].
Qed.
Theorem submul_iteration_value {F} (s t:state 64 F) dst src shift i quotient lead top :
code s=guest_table -> has_word s (strlit "a") dst -> has_word s (strlit "b") src ->
has_word s (strlit "s") (n2w shift) -> has_word s (strlit "i") (n2w i) ->
local_number s (strlit "q") quotient -> slot_number s src i lead -> slot_number s dst (shift+i) top ->
quotient<bn_prime -> lead<bn_prime -> top<bn_prime -> shift+i<13 ->
evaluate(snd submul_loop,s)=(None,t) ->
slot_number t dst (shift+i) (sub_coefficient top (bn_mul quotient lead) bn_prime).
Proof.
intros C A B Sh I (q & Q & Qn) Lead Top Qb Lb Tb Bound Run.
destruct (normal_decl _ _ _ _ _ _ Run) as (bi & u & Read & Bind & ->).
set (sb:=set_var (strlit "bi") bi s) in *.
assert (Bi:number bi lead).
{ eapply (loaded_slot s coeff_addr src i lead bi);[|exact Lead|exact Read].
unfold coeff_addr;rewrite (indexed_eval _ _ _ _ _ 32 B I);unfold indexed_word;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
destruct (normal_bind _ _ _ _ _ _ _ Bind) as (vs & p & ls & sh & prod & z & last & Vs & Look & Mul & Decl & ->).
cbn [extra.OPT_MMAP eval sb locals set_var set_locals] in Vs;rewrite !FLOOKUP_UPDATE in Vs;rewrite Q in Vs;injection Vs as <-.
pose proof (mul_bound_arguments sb z quotient lead p ls sh prod q bi Qn Bi Qb Lb C Look Mul) as Pr.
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
apply (submul_value_store sa fin top (bn_mul quotient lead) dst shift i);[exact (eq_trans(evaluate_code_invariant _ _ _ _ Mul) C)| | |exact Tb|exact (proj1(bn_mul_spec quotient lead Qb Lb))| | | |exact Bound|exact Write].
- exists ai;split;[unfold sa;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Num].
- exists prod;split;[unfold sa,sp;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Pr].
- unfold has_word,sa;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Da.
- unfold has_word,sa;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Ss.
- unfold has_word,sa;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Ii.
Qed.

Definition reduced_array {F} (s:state 64 F) base :=
forall j,j<13 -> exists x,slot_number s base j x /\ x<bn_prime.
Lemma reduced_submul_step {F} (s t:state 64 F) dst src shift i q :
division_args s dst src shift q -> has_word s (strlit "i") (n2w i) ->
reduced_array s dst -> reduced_array s src -> q<bn_prime -> shift+i<13 -> array_disjoint dst src ->
evaluate(snd submul_loop,dec_clock s)=(None,t) -> reduced_array t dst /\ reduced_array t src.
Proof.
intros (C & A & B & Sh & Qn) I D S Q Cap Apart E.
destruct (D (shift+i) Cap) as (x & X & Xb);destruct (S i ltac:(lia)) as (y & Y & Yb).
pose proof(submul_iteration_value (dec_clock s) t dst src shift i q y x C A B Sh I Qn Y X Q Yb Xb Cap E) as Stored.
pose proof(submul_iteration_other (dec_clock s) t dst shift i C A Sh I E) as Frame.
split;intros j J.
- destruct (N.eq_dec j (shift+i)) as [->|Diff].
+ exists (sub_coefficient x (bn_mul q y) bn_prime);split;[exact Stored|].
pose proof(proj1(bn_mul_spec q y Q Yb));unfold sub_coefficient;destruct (N.ltb_spec x (bn_mul q y));lia.
+ destruct (D j J) as (z & Z & Zb);exists z;split;[apply (slot_cells_transfer s);[intros k K;apply Frame,distinct_slot;lia|exact Z]|exact Zb].
- destruct (S j J) as (z & Z & Zb);exists z;split;[apply (slot_cells_transfer s);[intros k K;apply Frame,Apart;lia|exact Z]|exact Zb].
Qed.
Theorem reduced_submul_return {F} (s t:state 64 F) dst src shift n q ret :
division_args s dst src shift q -> has_word s (strlit "db") (n2w n) ->
reduced_array s dst -> reduced_array s src -> q<bn_prime -> shift+n<13 -> array_disjoint dst src ->
evaluate(function_body guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->
reduced_array t dst /\ reduced_array t src.
Proof.
intros Args Db D S Q Cap Apart E.
set (P:=fun (_:N) (u:state 64 F)=>division_args u dst src shift q /\ reduced_array u dst /\ reduced_array u src).
assert (Start:P 0 (set_var (strlit "i") (ValWord(n2w 0)) s)).
{ destruct Args as (C & A & B & Sh & v & V & Val);unfold P;split;[|auto].
unfold division_args,local_number,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists v;auto. }
assert (Step:forall i (u v:state 64 F),i<=n -> has_word u (strlit "i") (n2w i) -> P i u -> evaluate(snd submul_loop,dec_clock u)=(None,v) -> P (i+1) v).
{ intros i u v Active I (Ar & Du & Su) Body;split;[exact (submul_step_args _ _ _ _ _ _ Ar Body)|exact (reduced_submul_step u v dst src shift i q Ar I Du Su Q ltac:(lia) Apart Body)]. }
destruct (submul_routine_fold n P s t ret ltac:(lia) Db Start Step E) as (last & (_ & Dt & St) & Mem).
split;intros j J;first [destruct (Dt j J) as (x & X & Xb);exists x;split;[exact (slot_memory last t dst j x Mem X)|exact Xb]|destruct (St j J) as (x & X & Xb);exists x;split;[exact (slot_memory last t src j x Mem X)|exact Xb]].
Qed.
End Qz17a.

Module Qz17b.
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
Definition accessible_coefficients {F} (s:state 64 F) base :=
forall j k,j<13 -> k<4 -> let p:=(base+n2w(32*j+8*k))%w in aligned 3 p=true /\ memaddrs s p.







Definition zero_suffix {F} (s:state 64 F) base cutoff :=
forall j k,cutoff<=j<13 -> k<4 -> coefficient_cell s base j k=panSem.Word(n2w 0).
End Qz17b.

Module Qz17c.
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
Definition limb_at {F} (s:state 64 F) base j k :=match coefficient_cell s base j k with panSem.Word w=>w end.
Definition slot_octet {F} (s:state 64 F) base j b : word 64 :=
w2w (get_byte (n2w (b mod 8)) (limb_at s base j (b/8)) (be s)).
Fixpoint sample_bytes (count:nat) (offset:N) (f:N->word 64) :=
match count with O=>[]|S k=>f offset::sample_bytes k (offset+1) f end.
Lemma sampled_length count off f:List.length(sample_bytes count off f)=count.
Proof. revert off;induction count;intros;cbn;auto. Qed.
Lemma sampled_zero count off f :
List.forallb (fun w=>bool_decide(w=n2w 0)) (sample_bytes count off f)=true <->
forall b,off<=b<off+N.of_nat count -> f b=n2w 0.
Proof.
revert off;induction count as [|count IH];intros off;[cbn;split;intros;lia || reflexivity|].
cbn [sample_bytes List.forallb];rewrite Bool.andb_true_iff,bool_decide_spec,IH,Nat2N.inj_succ;split.
- intros [H R] b B;destruct (N.eq_dec off b) as [<-|D];[exact H|apply R;lia].
- intro R;split;[apply R;lia|intros;apply R;lia].
Qed.
Lemma every_slot_word {F} (s:state 64 F) base j k : coefficient_cell s base j k=panSem.Word(limb_at s base j k).
Proof. unfold limb_at;destruct (coefficient_cell s base j k);reflexivity. Qed.
Lemma extend_zero (x:word8): (w2w x:word 64)=n2w 0 -> x=n2w 0.
Proof.
intro E;apply (f_equal w2n) in E;unfold w2w in E;rewrite w2n_n2w,N.mod_small in E by (pose proof(w2n_lt x);change (w2n x<18446744073709551616);change (w2n x<256) in H;lia).
change (w2n x=0) in E;rewrite <-(n2w_w2n x),E;reflexivity.
Qed.
Lemma slot_sample_read {F} (s:state 64 F) base j b :
j<13 -> b<32 -> accessible_coefficients s base ->
prefix_byte s (base+n2w(32*j+b))%w (slot_octet s base j b).
Proof.
intros J B Range;set (k:=b/8);set (lane:=b mod 8).
assert (K:k<4) by (apply N.div_lt_upper_bound;lia).
assert (L:lane<8) by (apply N.mod_lt;lia).
assert (Split:b=8*k+lane) by (exact (N.div_mod b 8 ltac:(discriminate))).
destruct (Range j k J K) as (Align & Domain).
set (p:=(base+n2w(32*j+8*k))%w) in *.
assert (Addr:(base+n2w(32*j+b))%w=(p+n2w lane)%w) by (unfold p;rewrite <-WORD_ADD_ASSOC,word_add_n2w;replace (32*j+8*k+lane) with (32*j+b) by lia;reflexivity).
assert (Aligned:byte_align (p+n2w lane)%w=p).
{ apply (align_add_aligned 3);split;[exact Align|rewrite w2n_n2w,N.mod_small;[exact L|change (lane<18446744073709551616);lia]]. }
assert (Low:w2n(p+n2w lane)%w mod 8=lane).
{ apply aligned_iff in Align;change (w2n p mod 8=0) in Align.
unfold word_add;rewrite !w2n_n2w;change (dimword 64) with 18446744073709551616.
rewrite (N.mod_small lane) by lia;pose proof(w2n_lt p) as Fit;change (w2n p<18446744073709551616) in Fit.
assert (Room:w2n p+lane<18446744073709551616) by lia;rewrite (N.mod_small _ _ Room),N.Div0.add_mod,Align,N.add_0_l,!N.mod_small by lia;reflexivity. }
exists (get_byte (n2w lane) (limb_at s base j k) (be s));split;[|reflexivity].
rewrite Addr;unfold mem_load_byte;rewrite Aligned.
pose proof(every_slot_word s base j k) as W;change (memory s p=panSem.Word(limb_at s base j k)) in W;rewrite W.
destruct (classical_dec _);[|contradiction];f_equal;rewrite <-(get_byte_cycle (p+n2w lane)%w _ _ ltac:(change (8<=64);lia)).
change (dimindex 64/8) with 8;rewrite Low;reflexivity.
Qed.
Definition sampled_slot {F} (s:state 64 F) base j:=sample_bytes 32 0 (slot_octet s base j).
Lemma sampled_slot_reads {F} (s:state 64 F) base j : j<13 -> accessible_coefficients s base ->
coefficient_bytes s base (n2w j) (sampled_slot s base j).
Proof.
intros J Region;split;[unfold sampled_slot;rewrite sampled_length;reflexivity|].
assert (Run:forall (count:nat) off,off+N.of_nat count<=32 ->
length_bytes s (indexed_word base (n2w j) 32) (n2w off) (sample_bytes count off (slot_octet s base j))).
{ induction count as [|count IH];intros off Room;[exact Logic.I|];rewrite Nat2N.inj_succ in Room;split.
- unfold indexed_word;rewrite word_mul_n2w,<-WORD_ADD_ASSOC,word_add_n2w,(N.mul_comm j 32);apply slot_sample_read;try assumption;lia.
- unfold next_acc;rewrite word_add_n2w;apply IH;lia. }
apply Run;reflexivity.
Qed.

Definition empty_slot {F} (s:state 64 F) base j:=forall k,k<4 -> coefficient_cell s base j k=panSem.Word(n2w 0).
Lemma all_lanes_zero {F} (s:state 64 F) base j :
(forall b,b<32 -> slot_octet s base j b=n2w 0) <-> empty_slot s base j.
Proof.
split.
- intros Z k K;rewrite every_slot_word;f_equal;apply (word_eq_of_get_byte _ _ (be s)).
{ split;[change (8<=64);lia|exists 8;reflexivity]. }
intros lane L;change (lane<8) in L;specialize (Z (lane+k*8) ltac:(lia)).
unfold slot_octet in Z;rewrite N.Div0.mod_add,N.div_add in Z by discriminate.
rewrite (N.mod_small _ _ L),(N.div_small _ _ L),N.add_0_l in Z.
rewrite get_byte_n2w_0;apply extend_zero,Z.
- intros Zero b B;assert (K:b/8<4) by (apply N.div_lt_upper_bound;lia).
specialize (Zero _ K);rewrite every_slot_word in Zero;injection Zero as Z;unfold slot_octet;rewrite Z,get_byte_n2w_0;reflexivity.
Qed.
Lemma sampled_flag {F} (s:state 64 F) base j :
zero_flag (sampled_slot s base j)=if decide(empty_slot s base j) then n2w 1 else n2w 0.
Proof.
unfold zero_flag,sampled_slot;destruct (List.forallb _ _) eqn:All;destruct (decide _) as [Z|NZ];try reflexivity.
- exfalso;apply NZ,all_lanes_zero;intros b B;apply (proj1(sampled_zero 32 0 (slot_octet s base j)) All);change (0<=b<32);lia.
- assert (Good:List.forallb (fun w:word 64=>bool_decide(w=n2w 0)) (sample_bytes 32 0 (slot_octet s base j))=true).
{ apply sampled_zero;intros b B;apply (proj2(all_lanes_zero s base j) Z);exact (proj2 B). }
congruence.
Qed.
Lemma numbered_slot_empty {F} (s:state 64 F) base j x : slot_number s base j x ->
(empty_slot s base j <-> x=0).
Proof.
intros (a & b & c & d & Nn & A & B & C & D);split.
- intro Z;pose proof (Z 0 ltac:(lia)) as Z0;pose proof (Z 1 ltac:(lia)) as Z1;pose proof (Z 2 ltac:(lia)) as Z2;pose proof (Z 3 ltac:(lia)) as Z3.
rewrite A in Z0;rewrite B in Z1;rewrite C in Z2;rewrite D in Z3;injection Z0 as ->;injection Z1 as ->;injection Z2 as ->;injection Z3 as ->;subst x;reflexivity.
- intros ->;pose proof(zero_quad_digits a b c d Nn) as Dig;injection Dig as -> -> -> ->.
intros k K;assert (k=0 \/ k=1 \/ k=2 \/ k=3) by lia;destruct H as [->|[->|[->| ->]]];assumption.
Qed.
End Qz17c.

Module Qz17d.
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

Fixpoint descending_samples {F} (s:state 64 F) base (n:nat) :=
match n with O=>[]|S k=>sampled_slot s base (N.of_nat k)::descending_samples s base k end.
Fixpoint highest_slot {F} (s:state 64 F) base (n:nat) : option N :=
match n with O=>None|S k=>if decide(empty_slot s base (N.of_nat k)) then highest_slot s base k else Some(N.of_nat k) end.
Lemma previous_slot k : (n2w (N.of_nat (S k))-n2w 1:word 64)%w=n2w (N.of_nat k).
Proof. rewrite Nat2N.inj_succ;replace (N.succ (N.of_nat k)) with (N.of_nat k+1) by lia;rewrite <-word_add_n2w;stack_removeProof.wring. Qed.
Lemma descending_view {F} (s:state 64 F) base n : accessible_coefficients s base -> N.of_nat n<=13 ->
coefficient_view s base (n2w(N.of_nat n)) (descending_samples s base n).
Proof.
intros A;induction n as [|k IH];intro B;[exact Logic.I|];cbn [descending_samples coefficient_view];rewrite previous_slot;rewrite Nat2N.inj_succ in B.
split;[apply sampled_slot_reads;assumption || lia|apply IH;lia].
Qed.
Lemma first_sampled {F} (s:state 64 F) base n :
first_nonzero (n2w(N.of_nat n)) (descending_samples s base n)=option_map n2w (highest_slot s base n).
Proof.
induction n as [|k IH];[reflexivity|];cbn [descending_samples highest_slot first_nonzero];rewrite previous_slot,sampled_flag.
destruct (decide(empty_slot s base (N.of_nat k)));[exact IH|reflexivity].
Qed.
Lemma highest_slot_spec {F} (s:state 64 F) base n :
match highest_slot s base n with
| Some d=>d<N.of_nat n /\ ~empty_slot s base d /\ forall j,d<j<N.of_nat n -> empty_slot s base j
| None=>forall j,j<N.of_nat n -> empty_slot s base j end.
Proof.
induction n as [|k IH];[cbn;intros;lia|];cbn [highest_slot];rewrite Nat2N.inj_succ.
destruct (decide(empty_slot s base (N.of_nat k))) as [Z|NZ].
- destruct (highest_slot s base k) as [d|];[destruct IH as (B & H & High);split;[lia|split;[exact H|]]|];
intros j J;destruct (N.eq_dec j (N.of_nat k)) as [->|D];try exact Z;first [apply High;lia|apply IH;lia].
- split;[lia|split;[exact NZ|intros;lia]].
Qed.
Theorem fq_degree_exact {F} (s t:state 64 F) base v :
code s=guest_table -> has_word s (strlit "a") base -> has_word s (strlit "n") (n2w 13) ->
accessible_coefficients s base -> evaluate(function_body guestFn_fq_poly_deg,s)=(Some(panSem.Return v),t) ->
(v=ValWord(n2w 0-n2w 1)%w /\ zero_suffix s base 0) \/
exists d,d<13 /\ v=ValWord(n2w d) /\ ~empty_slot s base d /\ zero_suffix s base (d+1).
Proof.
intros C A Nn Access E;pose proof (fq_degree_result s t base (n2w 13) (descending_samples s base 13) v C A Nn ltac:(reflexivity)
(descending_view s base 13 Access ltac:(reflexivity)) E) as Eq.
change (n2w 13:word 64) with (n2w(N.of_nat 13):word 64) in Eq;rewrite first_sampled in Eq.
pose proof(highest_slot_spec s base 13) as Spec;destruct (highest_slot s base 13) as [d|];cbn [option_map degree_word] in Eq.
- destruct Spec as (B & H & High);right;exists d;split;[exact B|split;[exact Eq|split;[exact H|]]].
intros j k J K;apply High;lia.
- left;split;[exact Eq|intros j k J K;apply Spec;lia].
Qed.
End Qz17d.

Module Qz17e.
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
Lemma outside_array_return {F} (s t:state 64 F) dst src shift n q ret addr :
division_args s dst src shift q -> has_word s (strlit "db") (n2w n) -> shift+n<13 ->
(forall j,j<13 -> outside_slot dst addr j) ->
evaluate(function_body guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) -> memory t addr=memory s addr.
Proof.
intros Args Db Cap Out E.
set (P:=fun (_:N) (u:state 64 F)=>division_args u dst src shift q /\ memory u addr=memory s addr).
assert (Start:P 0 (set_var (strlit "i") (ValWord(n2w 0)) s)).
{ destruct Args as (C & A & B & Sh & v & V & Val);split;[|reflexivity].
unfold division_args,local_number,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists v;auto. }
assert (Step:forall i (u v:state 64 F),i<=n -> has_word u (strlit "i") (n2w i) -> P i u -> evaluate(snd submul_loop,dec_clock u)=(None,v) -> P (i+1) v).
{ intros i u v Active I (Ar & Mem) Body;split;[exact (submul_step_args _ _ _ _ _ _ Ar Body)|].
destruct Ar as (C & A & B & S & Q);rewrite <-Mem;exact (submul_iteration_other (dec_clock u) v dst shift i C A S I Body addr (Out (shift+i) ltac:(lia))). }
destruct (submul_routine_fold n P s t ret ltac:(lia) Db Start Step E) as (last & (_ & Cell) & Mem);rewrite Mem;exact Cell.
Qed.
Definition degree_call (key:mlstring):=panLang.Call (Some(Some(Local,strlit "d0"),None)) (strlit "fq_poly_deg") [Var Local key;panLang.Const(n2w 13)]:prog 64.
Definition known_degree {F} (s:state 64 F) base (v:panSem.v 64) :=
(v=ValWord(n2w 0-n2w 1)%w /\ zero_suffix s base 0) \/
exists d,d<13 /\ v=ValWord(n2w d) /\ ~empty_slot s base d /\ zero_suffix s base (d+1).
Lemma assigned_degree {F} (s t:state 64 F) key base :
code s=guest_table -> has_word s key base -> accessible_coefficients s base ->
evaluate(degree_call key,s)=(None,t) ->
exists v,locals t=locals s |+ (strlit "d0",v) /\ memory t=memory s /\ known_degree s base v.
Proof.
intros C Ptr Access E.
destruct (updated_local _ _ _ _ _ E) as (vs & p & ls & sh & v & z & Args & Look & Callee & Loc).
cbn [extra.OPT_MMAP eval] in Args;rewrite Ptr in Args;injection Args as <-.
assert (Decl:FLOOKUP guest_table (strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(function_body guestFn_fq_poly_deg,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct (_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
exists v;split;[exact Loc|split].
- exact (f_equal fst (@arithmetic_body_sound F (arithmetic_function 2) (arithmetic_functions_sound 2) (degree_call key) ltac:(vm_compute;reflexivity) s t _ C E)).
- lazymatch type of Callee with evaluate(_,?entry)=_=>exact (fq_degree_exact entry z base v C eq_refl eq_refl Access Callee) end.
Qed.
Definition poly_submul_call:=panLang.Call (Some(None,None)) (strlit "fq_poly_submul")
[Var Local(strlit "r0");Var Local(strlit "r1");Var Local(strlit "cf");Op Sub [Var Local(strlit "d0");Var Local(strlit "d1")];Var Local(strlit "d1")]:prog 64.
Lemma submul_call_entry {F} (s t:state 64 F) dst src d n q :
code s=guest_table -> has_word s (strlit "r0") dst -> has_word s (strlit "r1") src ->
has_word s (strlit "d0") (n2w d) -> has_word s (strlit "d1") (n2w n) -> n<=d ->
local_number s (strlit "cf") q -> evaluate(poly_submul_call,s)=(None,t) ->
exists (entry final:state 64 F) ret, division_args entry dst src (d-n) q /\ has_word entry (strlit "db") (n2w n) /\
memory entry=memory s /\ evaluate(function_body guestFn_fq_poly_submul,entry)=(Some(panSem.Return ret),final) /\
memory t=memory final /\ locals t=locals s.
Proof.
intros C D S D0 D1 Le (v & V & Num) Run.
destruct (ordinary_call_exit _ _ _ _ _ Run Logic.I) as (vs & p & ls & sh & ret & z & Args & Look & E & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite D,S,V,D0,D1 in Args;injection Args as <-.
assert (Sub:(n2w d-n2w n:word 64)%w=n2w(d-n)).
{ replace d with ((d-n)+n) at 1 by lia;rewrite <-word_add_n2w;stack_removeProof.wring. }
assert (Decl:FLOOKUP guest_table (strlit "fq_poly_submul")=Some([(strlit "a",One);(strlit "b",One);(strlit "q",quad_shape);(strlit "s",One);(strlit "db",One)],(function_body guestFn_fq_poly_submul,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct (_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
lazymatch type of E with evaluate(_,?entry)=_=>exists entry,z,ret end;split;[|split;[reflexivity|auto]].
unfold division_args;split;[exact C|split;[reflexivity|split;[reflexivity|split;[|exists v;split;[reflexivity|exact Num]]]]].
change (Some(@ValWord 64 (n2w d-n2w n)%w)=Some(ValWord(n2w(d-n))));rewrite Sub;reflexivity.
Qed.

Definition division_tail:=Seq poly_submul_call (degree_call (strlit "r0")).
Definition degree_certificate {F} (s:state 64 F) base limit (v:panSem.v 64) :=
(v=ValWord(n2w 0-n2w 1)%w /\ zero_suffix s base 0) \/
exists j,j<limit /\ v=ValWord(n2w j) /\ ~empty_slot s base j /\ zero_suffix s base (j+1).
Lemma narrow_degree {F} (s t:state 64 F) base d v : memory t=memory s ->
zero_suffix s base d -> known_degree s base v -> degree_certificate t base d v.
Proof.
intros Mem Z H;unfold known_degree,degree_certificate,empty_slot,zero_suffix,coefficient_cell in *;rewrite Mem.
destruct H as [Neg|(j & J & Eq & NZ & High)];[left;exact Neg|right;exists j;repeat split;try assumption].
destruct (N.lt_ge_cases j d);[assumption|exfalso;apply NZ;intros;apply Z;lia].
Qed.
Lemma division_tail_result {F} (s t:state 64 F) dst src d n q lead top :
code s=guest_table -> has_word s (strlit "r0") dst -> has_word s (strlit "r1") src ->
has_word s (strlit "d0") (n2w d) -> has_word s (strlit "d1") (n2w n) -> n<=d<13 ->
local_number s (strlit "cf") q -> slot_number s src n lead -> slot_number s dst d top ->
reduced_array s dst -> reduced_array s src -> array_disjoint dst src -> accessible_coefficients s dst ->
q<bn_prime -> lead<bn_prime -> bn_mul q lead=top -> zero_suffix s dst (d+1) ->
evaluate(division_tail,s)=(None,t) ->
exists v,locals t=locals s |+ (strlit "d0",v) /\ degree_certificate t dst d v /\
reduced_array t dst /\ reduced_array t src /\ slot_number t src n lead.
Proof.
intros C D S D0 D1 Bound Qn Lead Top Rd Rs Apart Access Q L Product High E.
destruct (seq_done _ _ _ _ E) as (u & Sub & Deg).
destruct (submul_call_entry s u dst src d n q C D S D0 D1 (proj1 Bound) Qn Sub) as (ent & fin & ret & Args & Db & Me & R & Mu & Loc).
assert (Sum:d-n+n=d) by lia.
assert (Re:forall base,reduced_array s base -> reduced_array ent base).
{ intros base Arr j J;destruct (Arr j J) as (x & X & Xb);exists x;split;[apply (slot_memory s);assumption|exact Xb]. }
destruct (reduced_submul_return ent fin dst src (d-n) n q ret Args Db (Re _ Rd) (Re _ Rs) Q ltac:(lia) Apart R) as (Td & Ts).
assert (TL:slot_number fin src n lead).
{ apply (slot_cells_transfer ent);[|apply (slot_memory s);assumption].
intros k K;apply (outside_array_return ent fin dst src (d-n) n q ret _ Args Db ltac:(lia));[intros j J;apply Apart;lia|exact R]. }
assert (Lead':slot_number ent src n lead) by (apply (slot_memory s);assumption).
assert (Top':slot_number ent dst (d-n+n) top) by (rewrite Sum;apply (slot_memory s);assumption).
destruct (submul_routine_cancels ent fin dst src (d-n) n q lead top ret Args Db Lead' Top' ltac:(lia) Apart Q L Product R) as [Zero Rest];rewrite Sum in Zero,Rest.
assert (Zu:zero_suffix u dst d).
{ intros j k J K;unfold coefficient_cell;rewrite Mu;change (coefficient_cell fin dst j k=panSem.Word(n2w 0)).
destruct (N.eq_dec j d) as [->|Diff];[apply Zero,K|rewrite Rest by lia;unfold coefficient_cell;rewrite Me;apply High;lia]. }
assert (Au:accessible_coefficients u dst).
{ destruct (evaluate_invariants _ _ _ _ Sub) as [Dom _];unfold accessible_coefficients in *;rewrite Dom;exact Access. }
assert (Du:has_word u (strlit "r0") dst) by (unfold has_word;rewrite Loc;exact D).
destruct (assigned_degree u t _ dst (eq_trans(evaluate_code_invariant _ _ _ _ Sub) C) Du Au Deg) as (v & Slots & Mt & Know).
exists v;rewrite Loc in Slots;split;[exact Slots|split;[exact (narrow_degree u t dst d v Mt Zu Know)|]].
assert (Mem:memory t=memory fin) by (rewrite Mt,Mu;reflexivity).
split;[|split];try exact (slot_memory fin t src n lead Mem TL).
all:intros j J;first [destruct (Td j J) as (x & X & Xb);exists x;split;[exact (slot_memory fin t dst j x Mem X)|exact Xb]|destruct (Ts j J) as (x & X & Xb);exists x;split;[exact (slot_memory fin t src j x Mem X)|exact Xb]].
Qed.
End Qz17e.

Module Qz17f.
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
Definition top_load:=panLang.Load quad_shape (indexed_address (strlit "r0")(strlit "d0") 32).
Definition difference_expr:exp 64:=Op Sub [Var Local(strlit "d0");Var Local(strlit "d1")].
Definition quotient_address:exp 64:=Op Add [Var Local(strlit "q");Panop Mul [difference_expr;panLang.Const(n2w 32)]].
Definition division_iteration:=Dec (strlit "top") quad_shape top_load
(DecCall (strlit "cf") quad_shape (strlit "fq_mul") [Var Local(strlit "top");Var Local(strlit "linv")]
(Seq (panLang.Store quotient_address (Var Local(strlit "cf"))) division_tail)).
Fixpoint first_while (p:prog 64):option(prog 64):=
match p with While _ _=>Some p | Dec _ _ _ b|DecCall _ _ _ _ b=>first_while b
| Seq a b|If _ a b=>match first_while a with Some x=>Some x|None=>first_while b end|_=>None end.
Definition division_guard:exp 64:=Cmp NotLess (Var Local(strlit "d0")) (Var Local(strlit "d1")).


Definition same_coefficients {F} (s t:state 64 F) base :=
forall j k,j<13 -> k<4 -> coefficient_cell t base j k=coefficient_cell s base j k.
Lemma reduced_transfer {F} (s t:state 64 F) base : same_coefficients s t base -> reduced_array s base -> reduced_array t base.
Proof. intros Same Arr j J;destruct (Arr j J) as (x & X & Xb);exists x;split;[apply (slot_cells_transfer s);[intros;apply Same;assumption|exact X]|exact Xb]. Qed.
Lemma zero_transfer {F} (s t:state 64 F) base d : same_coefficients s t base -> zero_suffix s base d -> zero_suffix t base d.
Proof. intros Same Z j k J K;rewrite Same by lia;apply Z;assumption. Qed.
Lemma quotient_store_frame {F} (s t:state 64 F) qbase d n cf x :
has_word s (strlit "q") qbase -> has_word s (strlit "d0") (n2w d) -> has_word s (strlit "d1") (n2w n) ->
n<=d<13 -> FLOOKUP(locals s)(strlit "cf")=Some cf -> number cf x ->
evaluate(panLang.Store quotient_address (Var Local(strlit "cf")),s)=(None,t) ->
forall base,array_disjoint qbase base -> same_coefficients s t base.
Proof.
intros Q D Nn Bound V (a & b & c & e & -> & Num) Store base Apart j k J K.
assert (Sub:(n2w d-n2w n:word 64)%w=n2w(d-n)).
{ replace d with ((d-n)+n) at 1 by lia;rewrite <-word_add_n2w;stack_removeProof.wring. }
assert (At:eval s quotient_address=Some(ValWord(qbase+n2w(32*(d-n)))%w)).
{ cbn [quotient_address difference_expr eval extra.OPT_MMAP];rewrite Q,D,Nn.
change (Some(ValWord(qbase+(((n2w d-n2w n)*n2w 32)+n2w 0))%w)=Some(ValWord(qbase+n2w(32*(d-n)))%w));rewrite Sub,(proj1 WORD_ADD_0),word_mul_n2w,N.mul_comm;reflexivity. }
unfold coefficient_cell;set (addr:=(base+n2w(32*j+8*k))%w).
rewrite (store_coefficient_effect s t quotient_address (Var Local(strlit "cf")) qbase _ a b c e At V Store addr).
assert (Out:outside_slot qbase addr (d-n)) by (apply Apart;lia).
cbn [limb_writes written_value];assert (O0:addr<>(qbase+n2w(32*(d-n)))%w) by (specialize (Out 0 ltac:(lia));rewrite N.add_0_r in Out;exact Out).
assert (O1:=Out 1 ltac:(lia));assert (O2:=Out 2 ltac:(lia));assert (O3:=Out 3 ltac:(lia)).
change (8*1) with 8 in O1;change (8*2) with 16 in O2;change (8*3) with 24 in O3.
repeat rewrite <-N.add_assoc;repeat match goal with |- context[if decide ?P then _ else _]=>destruct (decide P);[contradiction|] end;reflexivity.
Qed.

Theorem division_iteration_result {F} (s t:state 64 F) dst src qbase d n lead inverse :
code s=guest_table -> has_word s (strlit "r0") dst -> has_word s (strlit "r1") src ->
has_word s (strlit "q") qbase -> has_word s (strlit "d0") (n2w d) -> has_word s (strlit "d1") (n2w n) ->
FLOOKUP(locals s)(strlit "linv")=Some inverse -> fq_inv_result lead inverse ->
n<=d<13 -> slot_number s src n lead -> lead<bn_prime -> reduced_array s dst -> reduced_array s src ->
array_disjoint dst src -> array_disjoint qbase dst -> array_disjoint qbase src ->
accessible_coefficients s dst -> zero_suffix s dst (d+1) ->
evaluate(division_iteration,s)=(None,t) ->
exists v,FLOOKUP(locals t)(strlit "d0")=Some v /\ degree_certificate t dst d v /\
reduced_array t dst /\ reduced_array t src /\ slot_number t src n lead.
Proof.
intros C D S Q D0 D1 LInv Inv Bound Lead Lb Rd Rs Apart Qd Qs Access High E.
destruct (Rd d (proj2 Bound)) as (top & Top & Tb).
destruct (fq_inv_cancels lead inverse top Inv Tb Lb) as (x & X & Xb & Cancel).
destruct (normal_decl _ _ _ _ _ _ E) as (tv & u & Read & Bind & ->).
assert (Tn:number tv top).
{ apply (loaded_slot s (indexed_address (strlit "r0") (strlit "d0") 32) dst d top tv);[rewrite (indexed_eval _ _ _ _ _ 32 D D0);unfold indexed_word;rewrite word_mul_n2w,N.mul_comm;reflexivity|exact Top|exact Read]. }
set (st:=set_var (strlit "top") tv s) in *.
destruct (normal_bind _ _ _ _ _ _ _ Bind) as (vs & p & ls & sh & cf & z & fin & Args & Look & Mul & Tail & ->).
cbn [extra.OPT_MMAP eval st set_var set_locals locals] in Args;rewrite !FLOOKUP_UPDATE,LInv in Args;injection Args as <-.
pose proof(mul_bound_arguments st z top x p ls sh cf tv inverse Tn X Tb Xb C Look Mul) as Cf.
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
destruct (Qz9d.store_keeps_bindings _ _ _ _ Store) as (Lm & Gm).
assert (Cm:code mid=guest_table) by exact (eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Mul) C)).
assert (Ac:accessible_coefficients mid dst).
{ destruct (evaluate_invariants _ _ _ _ Mul) as (Dm & _);destruct (evaluate_invariants _ _ _ _ Store) as (Ds & _).
unfold accessible_coefficients in *;rewrite Ds;change (memaddrs z=memaddrs s) in Dm;change (forall j k,j<13 -> k<4 -> let p:=(dst+n2w(32*j+8*k))%w in aligned 3 p=true /\ memaddrs z p);rewrite Dm;exact Access. }
assert (Slots:has_word mid (strlit "r0") dst /\ has_word mid (strlit "r1") src /\ has_word mid (strlit "d0") (n2w d) /\ has_word mid (strlit "d1") (n2w n) /\ local_number mid (strlit "cf") (bn_mul top x)).
{ unfold has_word,local_number;rewrite Lm;unfold sc,st;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists cf;auto. }
destruct Slots as (Md & Ms & M0 & M1 & Mn).
destruct (division_tail_result mid fin dst src d n (bn_mul top x) lead top Cm Md Ms M0 M1 Bound Mn
(slot_cells_transfer s mid src n lead (fun k K=>Same src Qs n k ltac:(lia) K) Lead)
(slot_cells_transfer s mid dst d top (fun k K=>Same dst Qd d k (proj2 Bound) K) Top)
(reduced_transfer s mid dst (Same dst Qd) Rd) (reduced_transfer s mid src (Same src Qs) Rs) Apart Ac
(proj1(bn_mul_spec top x Tb Xb)) Lb Cancel (zero_transfer s mid dst (d+1) (Same dst Qd) High) End) as (v & Loc & Cert & DA & SA & Lead').
exists v;split;[|exact (conj Cert (conj DA (conj SA Lead')))].
cbn [leave_local set_locals locals];rewrite !FLOOKUP_pan_res_var_thm,Loc,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz17f.
