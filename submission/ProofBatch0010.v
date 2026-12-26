From Candidate Require Import ProofBatch0000 ProofBatch0009 ProofBatch0008 ProofBatch0001 ProofBatch0003 ProofBatch0007 ProofBatch0004 ProofBatch0006 ProofBatch0005.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.backend Require backend_common wordLang.
From InitE.Guest Require Ast.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.semantics Require ast.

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
Import SourceSemantics.
Import Qzd Qz12e Qz12f.
Open Scope N_scope.

Import asm.
Import Qz130 Qz131 Qz132 Qzf Qz1e.
Import Qz133 Qz119.
Import Qz134 Qz12d Qz13f.
Lemma low_bit_guard {F} (s:state 64 F) key a b c d :
holds_limbs s key [a;b;c;d] ->
eval s (half_guard key)=Some(ValWord(cmp_bit(N.even(limbs_value [a;b;c;d])))).
Proof.
intro H;unfold holds_limbs in H;cbn [half_guard digit_expr eval extra.OPT_MMAP];rewrite H.
change (Some(ValWord(if bool_decide(word_and a (n2w 1)=n2w 0) then n2w 1 else n2w 0))=
Some(ValWord(cmp_bit(N.even(limbs_value [a;b;c;d]))))).
change (limbs_value [a;b;c;d]) with (w2n a+18446744073709551616*limbs_value [b;c;d]).
rewrite N.even_add,N.even_mul.
change (N.even 18446744073709551616) with true. rewrite Bool.orb_true_l.
assert (Mask:word_and a (n2w 1)=(if N.even (w2n a) then n2w 0 else n2w 1):>word 64).
{ unfold word_and;change (n2w (N.land (w2n a) 1)=(if N.even(w2n a) then n2w 0 else n2w 1):>word 64).
destruct (w2n a) as [|[p|p|]];reflexivity. }
rewrite Mask;destruct (N.even(w2n a));reflexivity.
Qed.
Definition other_locals {F} key aux (s t:state 64 F) := forall name,name<>key -> name<>aux ->
FLOOKUP (locals t) name=FLOOKUP (locals s) name.
Local Opaque evaluate guest_table.
Lemma half_body_summary {F} (s t:state 64 F) key aux r a b c d :
key<>aux -> key<>strlit "m" -> aux<>strlit "m" ->
code s=guest_table -> holds_limbs s key [a;b;c;d] -> has_quad s aux -> has_quad s (strlit "m") ->
evaluate(half_body key aux,s)=(r,t) -> r<>Some TimeOut ->
r=None /\ holds_limbs t key (half_limbs [a;b;c;d]) /\ has_quad t aux /\ other_locals key aux s t.
Proof.
intros D K M C H A Mod E nt;unfold half_body in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
rewrite fix_clock_evaluate,(evaluate_eqn (Assign _ _ _)) in E;cbn [evaluate_body] in E;
rewrite (shift_four_value _ _ _ _ _ _ H) in E.
set (value:=packed (half_limbs [a;b;c;d])).
assert (V:is_valid_value s Local key value=true).
{ unfold is_valid_value;cbn [lookup_kvar];unfold holds_limbs in H;rewrite H;apply bool_decide_spec;reflexivity. }
change (panSem.RStruct(List.map ValWord (half_limbs [a;b;c;d]))) with value in E.
rewrite V in E;set (entry:=set_var key value s).
assert (keep:forall name,name<>key -> FLOOKUP(locals entry) name=FLOOKUP(locals s) name).
{ intros name diff;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. }
assert (keep_quad:forall name,name<>key -> has_quad s name -> has_quad entry name).
{ intros name diff (i & j & k & l & W);exists i,j,k,l;unfold holds_limbs;rewrite keep by exact diff;exact W. }
destruct (set_half_normal entry aux r t C (keep_quad aux ltac:(congruence) A) (keep_quad (strlit "m") ltac:(congruence) Mod) E nt)
as [-> [At Rest]];split;[reflexivity|];split.
- unfold holds_limbs;rewrite Rest by exact D;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;
destruct (decide _);congruence || reflexivity.
- split;[exact At|];intros name NK NA;rewrite Rest by exact NA;apply keep,NK.
Qed.

Inductive halves_to : N->N->Prop :=
| stop_odd x : N.even x=false -> halves_to x x
| strip_even x y : N.even x=true -> halves_to (N.div2 x) y -> halves_to x y.
Lemma halves_properties x y : halves_to x y ->
0<x /\ N.odd y=true /\ inverse_operand_rank y<=inverse_operand_rank x.
Proof.
intro T;induction T as [x O|x y E next (P & O & R)].
- split;[destruct x;[discriminate|lia]|];split;[rewrite <-N.negb_even,O;reflexivity|lia].
- assert (0<x) as X by (destruct x;[inversion P|lia]).
pose proof (positive_even_half x X E);repeat split;assumption || lia.
Qed.
Theorem half_loop_normal {F} key aux (s t:state 64 F) a b c d :
key<>aux -> key<>strlit "m" -> aux<>strlit "m" -> code s=guest_table ->
holds_limbs s key [a;b;c;d] -> has_quad s aux -> has_quad s (strlit "m") ->
evaluate(half_loop key aux,s)=(None,t) ->
exists i j k l,holds_limbs t key [i;j;k;l] /\ halves_to (limbs_value [a;b;c;d]) (limbs_value [i;j;k;l]) /\
has_quad t aux /\ other_locals key aux s t.
Proof.
intros D K M;remember (clock s) as n eqn:Eq;revert s t a b c d Eq.
induction n as [n IH] using (well_founded_induction N.lt_wf_0);intros s t a b c d Eq Code H A Mod E.
unfold half_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
rewrite (low_bit_guard _ _ _ _ _ _ H) in E.
destruct (N.even(limbs_value [a;b;c;d])) eqn:G;cbn [cmp_bit ValWord bool_decide negb] in E.
2:{ injection E as <-;exists a,b,c,d;split;[exact H|];split;[constructor;exact G|];split;[exact A|red;reflexivity]. }
destruct (clock s=?0) eqn:Clock;[discriminate E|apply N.eqb_neq in Clock].
rewrite fix_clock_evaluate in E.
destruct (evaluate(half_body key aux,dec_clock s)) as [r u] eqn:B.
assert (nt:r<>Some TimeOut) by (intros ->;discriminate E).
destruct (half_body_summary (dec_clock s) u _ _ _ _ _ _ _ D K M Code H A Mod B nt) as [-> [W [Au Keep]]].
assert (Mu:has_quad u (strlit "m")).
{ destruct Mod as (i & j & k & l & Mt);exists i,j,k,l;unfold holds_limbs;rewrite Keep by congruence;exact Mt. }
pose proof (evaluate_clock _ _ _ _ B) as bound;cbn [dec_clock set_clock clock] in bound.
destruct (IH (clock u) ltac:(lia) u t (half_word a b) (half_word b c) (half_word c d) (word_lsr d 1)
eq_refl (eq_trans (evaluate_code_invariant _ _ _ _ B) Code) W Au Mu E)
as (i & j & k & l & Ht & Step & At & Tail).
exists i,j,k,l;split;[exact Ht|];split.
- apply strip_even;[exact G|].
change (halves_to (limbs_value(half_limbs [a;b;c;d])) (limbs_value [i;j;k;l])) in Step.
rewrite half_limbs_value in Step;exact Step.
- split;[exact At|];intros name NK NA;rewrite Tail,Keep by assumption;reflexivity.
Qed.
End Qz140.

Module Qz141.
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
Definition block_index (w:word 64) := (heapEnd / 64 + 1) - ((N.max sourceBase (w2n w)) / 64).
Definition block_limit := heapEnd / 64 + 1 - sourceBase / 64.
Lemma block_index_bounded w : block_index w<=block_limit.
Proof.
unfold block_index,block_limit;apply N.sub_le_mono_l,N.div_le_mono;[discriminate|apply N.le_max_l].
Qed.
Lemma next_block_index w : writable_base w -> block_index (w+n2w 64)%w < block_index w.
Proof.
intros [low high];unfold block_index,word_add;rewrite w2n_n2w;change (w2n (n2w 64:word 64)) with 64.
rewrite N.mod_small by (change (dimword 64) with 18446744073709551616;change heapEnd with 33806089704 in high;lia).
rewrite !N.max_r by lia.
replace (w2n w+64) with (w2n w+1*64) by lia;rewrite N.div_add by discriminate.
assert (w2n w/64<=heapEnd/64) by (apply N.div_le_mono;lia).
lia.
Qed.
Definition scan_blocks {F} (s:state 64 F) :=
match eval s hash_ptr with Some(Val(Word w))=>block_index w | _=>0 end.
Definition block_step f stp := Seq (discard f [stp;hash_ptr]) (Assign Local (strlit "i") (increment (strlit "i") (n2w 64))).
Lemma scan_block_progress {F} f stp (s t:state 64 F) :
(forall (s u:state 64 F) w,mapped s -> eval s hash_ptr=Some(ValWord w) -> evaluate(discard f [stp;hash_ptr],s)=(None,u) -> writable_base w) -> mapped s -> evaluate((block_step f stp),s)=(None,t) ->
scan_blocks t<scan_blocks s.
Proof.
intros reads M E;pose proof E as Run;unfold block_step in E;destruct (seq_done _ _ _ _ E) as (u & C & S).
destruct (discard_done _ _ _ _ C) as [_ [vs args]];cbn [extra.OPT_MMAP] in args.
destruct (eval s stp),(eval s hash_ptr) as [actual|] eqn:ptr;try discriminate args.
cbn [hash_ptr local_arg eval extra.OPT_MMAP] in ptr.
destruct (FLOOKUP (locals s) (strlit "p")) as [[[base]|fs|nm fs]|] eqn:B,
(FLOOKUP (locals s) (strlit "i")) as [[[idx]|gs|nm' gs]|] eqn:I;try discriminate ptr.
pose proof (indexed_pointer s "p" base idx B I) as A.
pose proof (reads s u _ M A C) as Valid.
pose proof (counter_effect_sound (strlit "p") (block_step f stp) 0 eq_refl s base B) as K.
pose proof (counter_effect_sound (strlit "i") (block_step f stp) 64 eq_refl s idx I) as Inc.
rewrite Run,(proj1 WORD_ADD_0) in K;rewrite Run in Inc.
unfold scan_blocks,hash_ptr;rewrite A,(indexed_pointer _ _ _ _ K Inc),WORD_ADD_ASSOC.
exact (next_block_index _ Valid).
Qed.

Definition sha_loop_extra callee (g:exp 64) (body:prog 64) :=
option_map (fun price=>(statement_steps (While g body)+price)*(1+block_limit)) (normal_quote callee body).
Lemma block_loop_fine {F} f stp g price :
(forall (s u:state 64 F) w,mapped s -> eval s hash_ptr=Some(ValWord w) -> evaluate(discard f [stp;hash_ptr],s)=(None,u) -> writable_base w) -> @fine_budget F statement_steps (block_step f stp) price ->
@fine_budget F statement_steps (While g (block_step f stp)) (statement_steps (While g (block_step f stp))+(statement_steps (While g (block_step f stp))+price)*(1+block_limit)).
Proof.
intros reads body s r t k M E good W.
set (loop:=While g (block_step f stp)).
eapply N.le_trans with (m:=statement_steps loop+(statement_steps loop+price)*(1+scan_blocks s)).
- eapply (ranked_fine_work statement_steps g (block_step f stp) (fun st n=>mapped st /\ n=1+scan_blocks st) price);
[|exact (conj M eq_refl)|exact E|exact good|exact W].
intros st n v res u [Map ->] _ _ _ Run ok;split.
+ intros j J;exact (body (dec_clock st) res u j Map Run ok J).
+ destruct res as [exit|];[destruct exit|];try lia.
* exfalso;exact (no_continue (block_step f stp) eq_refl _ _ Run).
* exists (1+scan_blocks u);split;[|split;[exact (mapped_preserved _ _ _ _ Run Map)|reflexivity]].
pose proof (scan_block_progress f stp (dec_clock st) u reads Map Run) as lt;change (scan_blocks (dec_clock st)) with (scan_blocks st) in lt;lia.
- apply N.add_le_mono_l,N.mul_le_mono_l,N.add_le_mono_l;unfold scan_blocks;destruct (eval s hash_ptr) as [[[w]| | ]|];try apply N.le_0_l;apply block_index_bounded.
Qed.

Lemma checked_sha_loop {F} callee : @normal_env F callee -> @loop_obligations (sha_loop_extra callee) F sha_body.
Proof.
intros env;cbn [sha_body function_body guestFn_sha256 body loop_obligations];repeat split.
intros n Q;unfold sha_loop_extra in Q;change (option_map (fun price=>(statement_steps (While (Cmp NotLower (Var Local (strlit "len")) (Op Add [Var Local (strlit "i");panLang.Const(n2w 64)])) sha_step)+price)*(1+block_limit)) (normal_quote callee sha_step)=Some n) in Q.
destruct (normal_quote callee sha_step) as [b|] eqn:B;[|discriminate Q];injection Q as <-.
exact (block_loop_fine "sha256_block" (Var Global (strlit "sha_st")) (Cmp NotLower (Var Local (strlit "len")) (Op Add [Var Local (strlit "i");panLang.Const(n2w 64)])) b (fun s u w=>sha_call_reads s u _ _ w) (normal_quote_sound _ env _ _ B)).
Qed.
Definition sha_fine_quote callee := normal_quote_using (sha_loop_extra callee) callee sha_body.
Lemma sha_fine_sound {F} callee n : @normal_env F callee -> sha_fine_quote callee=Some n ->
@fine_budget F statement_steps sha_body n.
Proof. intros env;apply normal_quote_using_sound;[exact env|exact (checked_sha_loop _ env)]. Qed.

Definition sha_work := 470391984224908195826.


Local Opaque crypto_caller_prices sha_fine_quote.
End Qz141.

Module Qz142.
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
Import Qz99 Qzc7 Qz126 Qz106.
Definition rmd_block := function_body guestFn_ripemd160_block.
Definition rmd_address := Op Add [Var Local (strlit "blk");Panop Mul [Var Local (strlit "i");panLang.Const(n2w 4)]] : exp 64.
Lemma rmd_block_reads {F} (s t:state 64 F) w v : memaddrs s=ordinaryDomain -> has_word s (strlit "blk") w ->
evaluate(rmd_block,s)=(Some(panSem.Return v),t) -> writable_base w.
Proof.
intros D W E;destruct (Classical_Prop.classic (writable_base w)) as [valid|bad];[exact valid|exfalso].
destruct (returned_decl _ _ _ _ _ _ _ E) as (idx & u & [= <-] & Run & _).
set (entry:=set_var (strlit "i") (ValWord(n2w 0)) s) in *.
assert (addr:eval entry rmd_address=Some(ValWord w)).
{ unfold entry,rmd_address;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE,W.
change (Some(ValWord(w+n2w 0)%w)=Some(ValWord w));rewrite (proj1 WORD_ADD_0);reflexivity. }
pose proof (out_of_range_load true entry rmd_address w D addr bad) as No.
change (eval entry (LoadByte rmd_address)=None) in No.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
match type of Run with context [evaluate(While ?g ?p,?st)] =>set (guard:=g) in *;set (body:=p) in * end.
rewrite (evaluate_eqn (While guard body)) in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
assert (G:eval entry guard=Some(ValWord(n2w 1))) by (unfold entry,guard;cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite G in Run;change (negb (bool_decide (n2w 1=n2w 0:>word 64))) with true in Run.
destruct (clock entry=?0);[discriminate Run|].
match type of Run with context [evaluate(body,?st)]=>set (z:=st) in * end.
unfold body at 1 in Run;rewrite (evaluate_eqn (Seq _ _)) in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
rewrite (evaluate_eqn (Store _ _)) in Run;cbn [evaluate_body] in Run.
match type of Run with context [eval z (Op Or ?xs)] =>
assert (Fail:eval z (Op Or xs)=None) by (eapply failed_operand;[left;reflexivity|exact No]);
rewrite Fail in Run end.
repeat match type of Run with context [match eval z ?e with _=>_ end]=>destruct (eval z e) as [[[x]| | ]|] end;discriminate Run.
Qed.

Import Qz141 Qz8c Qzf8.
Definition rmd_block_entry : FLOOKUP guest_table (strlit "ripemd160_block")=
Some ([(strlit "hp",One);(strlit "blk",One)],(rmd_block,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma rmd_call_reads {F} (s t:state 64 F) stp addr w : mapped s -> eval s addr=Some(ValWord w) ->
evaluate(discard "ripemd160_block" [stp;addr],s)=(None,t) -> writable_base w.
Proof.
intros M V E;unfold discard in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
rewrite V in E;destruct (eval s stp);try discriminate E;cbn [option.OPTION_BIND] in E.
unfold lookup_code in E;rewrite (proj1 M),rmd_block_entry in E;destruct (_ && _)%bool;[|discriminate E].
destruct (clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
match type of E with context [evaluate(rmd_block,?entry)] =>
destruct (evaluate(rmd_block,entry)) as [[exit|] u] eqn:B;[destruct exit|];try discriminate E;
exact (rmd_block_reads entry u w _ (proj2 M) eq_refl B) end.
Qed.
Definition rmd_extra callee (g:exp 64) (p:prog 64) := match g with
| Cmp NotLower _ _=>sha_loop_extra callee g p
| _=>match normal_quote callee p with Some b=>iteration_price statement_steps g p b|None=>None end end.


Definition rmd_body := function_body guestFn_ripemd160.


Definition rmd_quote callee := normal_quote_using (rmd_extra callee) callee rmd_body.







Local Opaque rmd_quote crypto_caller_prices.
End Qz142.

Module Qz143.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qz16 Qzb Qzc Qz76 Qz10 Qz8c Qzf8 Qzf6 Qz1e Qzfc Qzeb Qz6f Qzf7.
Open Scope N_scope.

Import Qz104 Qz126 Qz125 Qz127 Qz116.
Import finite_map.
Import mlstring.
Import string.
Lemma unit_work_from {F} project key guard body limit price
(next:forall w:word 64,project w<limit -> project (w+n2w 1)%w=project w+1)
(taken:forall (s:state 64 F) v,eval s guard=Some(ValWord v) -> v<>n2w 0 ->
exists w,has_word s key w /\ project w<limit)
(stride:nested_stride key body=Some 1)
(cost:@fine_budget F statement_steps body price) :
let p:=While guard body in forall (s:state 64 F) r t k, mapped s ->evaluate(p,s)=(r,t) -> r<>Some TimeOut -> source_work statement_steps p s=Some k -> k<=statement_steps p+(statement_steps p+price)*(limit-ordered_index project s key).
Proof.
intros p s r t k M E good W.
set (rank:=fun st:state 64 F=>limit-ordered_index project st key).

eapply (ranked_fine_work statement_steps guard body (fun st j=>mapped st /\ j=rank st) price);
[|exact (conj M eq_refl)|exact E|exact good|exact W].
intros st j v res u [Map ->] G nz fuel run ok;split.
- intros h H;exact (cost (dec_clock st) res u h Map run ok H).
- destruct (taken _ _ G nz) as (w & word & lt).
pose proof (nested_stride_sound _ _ _ stride (dec_clock st) w word) as delta;rewrite run in delta.
unfold rank;rewrite (ordered_index_word _ _ _ _ word).
destruct res as [res|];[destruct res|];try solve [lia|contradiction].
exists (limit-project (w+n2w 1)%w);rewrite next by exact lt;split;[lia|].
split;[exact (mapped_preserved _ _ _ _ run Map)|rewrite (ordered_index_word _ _ _ _ delta),next by exact lt;reflexivity].
Qed.

Definition signed_guard key bound := Cmp Less (Var Local key) (panLang.Const bound) : exp 64.
Lemma signed_region_work {F} key sh init bound b q price last :
nested_stride key b=Some 1 -> @fine_budget F statement_steps b price -> @fine_budget F statement_steps q last ->
let g:=signed_guard key bound in @fine_budget F statement_steps (Dec key sh (panLang.Const init) (Seq (While g b) q))
(2+(1+((4+(4+price)*(signed_index bound-signed_index init))+last))).
Proof.
intros stride paid tail g s r t k M E ok W.
refine (fine_decl_at _ _ _ _ _ _ _ _ (1+((4+(4+price)*(signed_index bound-signed_index init))+last)) _ E ok W).
intros v [= <-] u o h;set (entry:=set_var key (ValWord init) s).
apply (sequence_work_at _ q (4+(4+price)*(signed_index bound-signed_index init)) last entry M);[|exact tail].
assert (V:has_word entry key init) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence).
intros result final j R nt J.
assert (safe:signed_index bound<dimword 64) by (unfold signed_index;apply N.mod_lt;discriminate).
pose proof (unit_work_from signed_index key g b (signed_index bound) price
(fun w lt=>signed_index_step w 1 (signed_index bound) lt ltac:(lia))
(fun st v G NZ=>signed_guard_taken st key (panLang.Const bound) v G NZ) stride paid entry result final j M R nt J) as Cost.
rewrite (ordered_index_word _ _ _ _ V) in Cost;exact Cost.
Qed.
Inductive literal_plan : prog 64 -> Type :=
| Priced p : literal_plan p
| BindLocal key sh e q : literal_plan q -> literal_plan (Dec key sh e q)
| CountSigned key sh init bound b q : literal_plan q ->
literal_plan (Dec key sh (panLang.Const init) (Seq (While (signed_guard key bound) b) q)).
Fixpoint literal_price callee p (plan:literal_plan p) : option N :=
match plan with
| Priced q=>normal_quote callee q
| BindLocal _ _ e q tail=>prefix_grade (1+operand_steps e) (literal_price callee q tail)
| CountSigned key _ init bound b q tail=>match nested_stride key b with
|Some 1=>match normal_quote callee b,literal_price callee q tail with Some n,Some m=>
Some (2+(1+((4+(4+n)*(signed_index bound-signed_index init))+m)))|_,_=>None end|_=>None end
end.
Local Opaque signed_index normal_quote nested_stride.
Lemma literal_price_sound {F} callee : @normal_env F callee -> forall p (plan:literal_plan p) n,
literal_price callee p plan=Some n -> @fine_budget F statement_steps p n.
Proof.
intros env p plan;induction plan as [p|key sh e q tail IH|key sh init bound b q tail IH];cbn [literal_price];intros n Q.
- exact (normal_quote_sound _ env p n Q).
- destruct (literal_price callee q tail) as [m|] eqn:S;[|discriminate Q];injection Q as <-.
intros s r t k M E good W;refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ E good W).
intros v V u o h;exact (IH m eq_refl (set_var key v s) o u h M).
- destruct (nested_stride key b) as [[|[x|x|]]|] eqn:step;try discriminate Q.
destruct (normal_quote callee b) as [a|] eqn:B,(literal_price callee q tail) as [m|];try discriminate Q.
assert (eq:n=2+(1+((4+(4+a)*(signed_index bound-signed_index init))+m))) by congruence;subst n.
exact (signed_region_work _ sh _ _ _ q a m step (normal_quote_sound _ env _ _ B) (IH _ eq_refl)).
Qed.

Ltac plan_literal_loops :=
lazymatch goal with
| |- literal_plan (Dec ?key ?sh (panLang.Const ?init) (Seq (While (Cmp Less (Var Local ?key) (panLang.Const ?bound)) ?b) ?q)) =>
refine (CountSigned key sh init bound b q _);plan_literal_loops
| |- literal_plan (Dec ?key ?sh ?e ?q) =>refine (BindLocal key sh e q _);plan_literal_loops
| |- literal_plan ?q=>exact (Priced q) end.
Import Qz142.
Import Ast.
Definition rmd_plan : literal_plan rmd_block.
Proof. unfold rmd_block;cbn [Qzd.function_body guestFn_ripemd160_block body];plan_literal_loops. Defined.

Definition finish_body := Qzd.function_body guestFn_sha256_finish.
Definition finish_plan : literal_plan finish_body.
Proof. unfold finish_body;cbn [Qzd.function_body guestFn_sha256_finish body];plan_literal_loops. Defined.
Definition hash_inner_prices table := let c:=normal_lookup table in
(literal_price c rmd_block rmd_plan,literal_price c finish_body finish_plan).

Example checked_inner_prices : hash_inner_prices crypto_caller_prices=(Some 32589,Some 417).
Proof. vm_compute;reflexivity. Qed.
Local Opaque literal_price crypto_caller_prices.
Definition hash_inner_table := crypto_caller_prices |+ (strlit "ripemd160_block",32589) |+ (strlit "sha256_finish",417).
Lemma hash_inner_sound {F} : @normal_env F (normal_lookup hash_inner_table).
Proof.
unfold hash_inner_table;apply (put_body_bound _ _ [(strlit "stp",One);(strlit "out",One)] finish_body One _).
- apply (put_body_bound _ _ [(strlit "hp",One);(strlit "blk",One)] rmd_block One _).
+ exact crypto_callers_sound.
+ vm_compute;reflexivity.
+ exact (literal_price_sound _ crypto_callers_sound _ rmd_plan _ (f_equal fst checked_inner_prices)).
- vm_compute;reflexivity.
- exact (literal_price_sound _ crypto_callers_sound _ finish_plan _ (f_equal snd checked_inner_prices)).
Qed.
End Qz143.

Module Qz144.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qz16 Qzb Qzc Qz76 Qz10 Qz8c Qzf8 Qzf6 Qz1e Qzfc Qzeb Qz6f Qzf7.
Open Scope N_scope.

Import Qz104 Qz126 Qz125 Qz127 Qz116.
Import finite_map.
Import mlstring.
Import string.
Import Qz143 Qz141 Qz142 Qz122.


Import Qzc7 Qz119 Qzec Qzb Qzb1 Qz125.
Import Ast.
Lemma reset_loop_work {F} key init bound b q price last :
nested_stride key b=Some 1 -> @fine_budget F statement_steps b price -> @fine_budget F statement_steps q last ->
let g:=signed_guard key bound in @fine_budget F statement_steps (Seq (Assign Local key (panLang.Const init)) (Seq (While g b) q))
(1+(2+(1+((4+(4+price)*(signed_index bound-signed_index init))+last)))).
Proof.
intros stride paid tail g s r t k M E ok W.
rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
set (a:=Assign Local key (panLang.Const init):prog 64) in *.
destruct (evaluate(a,s)) as [[exit|] u] eqn:Run.
- injection W as <-;change (1+2<=1+(2+(1+((4+(4+price)*(signed_index bound-signed_index init))+last))));apply N.add_le_mono_l,N.le_add_r.
- unfold a in Run;destruct (assignment_state _ _ _ _ Run) as (v & [= <-] & ->).
set (entry:=set_var key (ValWord init) s) in *.
set (loop:=While g b) in *.
destruct (source_work_total statement_steps (Seq loop q) entry) as [j Original];pose proof Original as J.
unfold loop in J at 1;rewrite source_work_unfold in J;cbn [work_layer] in J;fold loop in J;rewrite J in W.
change (Some(1+(2+j))=Some k) in W;assert (total:k=1+(2+j)) by congruence;rewrite total.
apply N.add_le_mono_l,N.add_le_mono_l.
eapply (sequence_work_at loop q (4+(4+price)*(signed_index bound-signed_index init)) last entry M);[|exact tail|exact E|exact ok|exact Original].
assert (local:has_word entry key init) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence).
intros res final h R nt H;pose proof (unit_work_from signed_index key g b (signed_index bound) price
(fun w lt=>signed_index_step w 1 (signed_index bound) lt ltac:(unfold signed_index;pose proof (N.mod_lt (w2n bound+INT_MIN 64) (dimword 64) ltac:(discriminate));lia))
(fun st v G NZ=>signed_guard_taken st key (panLang.Const bound) v G NZ) stride paid entry res final h M R nt H) as Cost.
rewrite (ordered_index_word _ _ _ _ local) in Cost;exact Cost.
Qed.

Import Qz16 Qzd Qzf Qz7c Qz20 Qz11.
Section HashPlan.
Variable f : string.
Variable stp : exp 64.
Inductive hash_plan : prog 64 -> Type :=
| Ordinary p : hash_plan p
| Scan64 g : hash_plan (While g (block_step f stp))
| Concat p q : hash_plan p -> hash_plan q -> hash_plan (Seq p q)
| BindValue key sh e q : hash_plan q -> hash_plan (Dec key sh e q)
| BindResult key sh name args q : hash_plan q -> hash_plan (DecCall key sh name args q)
| ResetCount key init bound b q : hash_plan q ->
hash_plan (Seq (Assign Local key (panLang.Const init)) (Seq (While (signed_guard key bound) b) q)).
Fixpoint hash_price c p (plan:hash_plan p) : option N :=
match plan with
| Ordinary q=>normal_quote c q
| Scan64 g=>let body:=block_step f stp in let d:=statement_steps (While g body) in
option_map (fun b=>d+(d+b)*(1+block_limit)) (normal_quote c body)
| Concat x y leftp rightp=>prefix_grade 1 (sum_grades (hash_price c x leftp) (hash_price c y rightp))
| BindValue _ _ e q tail=>prefix_grade (1+operand_steps e) (hash_price c q tail)
| BindResult key sh name args q tail=>prefix_grade (statement_steps (DecCall key sh name args q)) (sum_grades (c name) (hash_price c q tail))
| ResetCount key init bound b q tail=>match nested_stride key b with Some 1=>
match normal_quote c b,hash_price c q tail with Some n,Some m=>Some (1+(2+(1+((4+(4+n)*(signed_index bound-signed_index init))+m))))|_,_=>None end|_=>None end
end.
Local Opaque normal_quote block_limit statement_steps signed_index.
Lemma hash_price_sound {F} c : @normal_env F c ->
(forall (s u:state 64 F) w,mapped s -> eval s hash_ptr=Some(ValWord w) -> evaluate(discard f [stp;hash_ptr],s)=(None,u) -> writable_base w) ->
forall p (plan:hash_plan p) n,hash_price c p plan=Some n -> @fine_budget F statement_steps p n.
Proof.
intros env reads p plan;induction plan as [p|g|p q l IHl rr IHr|key sh e q tail IH|key sh name args q tail IH|key init bound b q tail IH];cbn [hash_price];intros n Q.
- exact (normal_quote_sound _ env _ _ Q).
- destruct (normal_quote c (block_step f stp)) as [b|] eqn:B;[|discriminate].
injection Q as <-;exact (block_loop_fine f stp g b reads (normal_quote_sound _ env _ _ B)).
- destruct (hash_price c p l) as [a|],(hash_price c q rr) as [b|];try discriminate Q.
change (Some(1+(a+b))=Some n) in Q;assert (eq:n=1+(a+b)) by congruence;subst n.
intros s r t k M;exact (sequence_work_at p q a b s M (fun o u j=>IHl _ eq_refl s o u j M) (IHr _ eq_refl) r t k).
- destruct (hash_price c q tail) as [m|];[|discriminate Q];injection Q as <-.
intros s r t k M E ok W;refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ E ok W).
intros v V u o h;exact (IH m eq_refl (set_var key v s) o u h M).
- destruct (c name) as [a|] eqn:A,(hash_price c q tail) as [b|];try discriminate Q.
injection Q as <-;intros s r t k M;refine (declaration_call_work_at key sh name args q a b s (fun _=>True) M _ _ r t k).
+ intros ps pc rt ls L;split;[|auto];intros o u j;exact (env _ _ _ _ _ L A (set_locals ls (dec_clock s)) o u j M).
+ intros u ls Mu _ o z j;exact (IH _ eq_refl (set_locals ls u) o z j Mu).
- destruct (nested_stride key b) as [[|[x|x|]]|] eqn:step;try discriminate Q.
destruct (normal_quote c b) as [a|] eqn:B,(hash_price c q tail) as [m|];try discriminate Q.
assert (eq:n=1+(2+(1+((4+(4+a)*(signed_index bound-signed_index init))+m)))) by congruence;subst n.
exact (reset_loop_work key init bound b q a m step (normal_quote_sound _ env _ _ B) (IH m eq_refl)).
Qed.
End HashPlan.

Ltac plan_hash :=
lazymatch goal with
| |- hash_plan ?f ?stp (Seq (Assign Local ?key (panLang.Const ?init)) (Seq (While (Cmp Less (Var Local ?key) (panLang.Const ?bound)) ?b) ?q)) =>
refine (ResetCount f stp key init bound b q _);plan_hash
| |- hash_plan ?f ?stp (While ?g _) =>exact (Scan64 f stp g)
| |- hash_plan ?f ?stp (Seq ?p ?q)=>refine (Concat f stp p q _ _);plan_hash
| |- hash_plan ?f ?stp (Dec ?key ?sh ?e ?q)=>refine (BindValue f stp key sh e q _);plan_hash
| |- hash_plan ?f ?stp (DecCall ?key ?sh ?name ?args ?q)=>refine (BindResult f stp key sh name args q _);plan_hash
| |- hash_plan ?f ?stp ?p=>exact (Ordinary f stp p) end.
Definition rmd_program_plan : hash_plan "ripemd160_block" (Var Global (strlit "rmd_h")) rmd_body.
Proof. unfold rmd_body;cbn [function_body guestFn_ripemd160 body];plan_hash. Defined.
Definition rmd_program_quote c:=hash_price _ _ c _ rmd_program_plan.

Definition hash_body_costs table := let c:=normal_lookup table in (sha_fine_quote c,rmd_program_quote c).
Example checked_hash_bodies : hash_body_costs hash_inner_table=(Some 10345314629618,Some 22262887733277).
Proof. vm_compute;reflexivity. Qed.
Local Opaque sha_fine_quote hash_price hash_inner_table.
Definition hash_seed := hash_inner_table |+ (strlit "sha256",10345314629618) |+ (strlit "ripemd160",22262887733277).
Lemma hash_seed_sound {F} : @normal_env F (normal_lookup hash_seed).
Proof.
set (args:=[(strlit "p",One);(strlit "n",One);(strlit "out",One)]).
unfold hash_seed;apply (put_body_bound _ _ args rmd_body One _).
- apply (put_body_bound _ _ [(strlit "p",One);(strlit "len",One);(strlit "out",One)] sha_body One _).
+ exact hash_inner_sound.
+ vm_compute;reflexivity.
+ exact (@sha_fine_sound F _ _ hash_inner_sound (f_equal fst checked_hash_bodies)).
- vm_compute;reflexivity.
- exact (@hash_price_sound "ripemd160_block" (Var Global (strlit "rmd_h")) F (normal_lookup hash_inner_table) hash_inner_sound (fun s u w=>rmd_call_reads s u (Var Global (strlit "rmd_h")) hash_ptr w) _ rmd_program_plan _ (f_equal snd checked_hash_bodies)).
Qed.
Import Qz117 Qzed.
Definition hash_precompiles := List.map strlit ["pre_sha256";"pre_ripemd160"].
Definition hash_precompile_table := List.fold_left add_with_ticks hash_precompiles hash_seed.
Lemma hash_precompile_sound {F} : @normal_env F (normal_lookup hash_precompile_table).
Proof.
exact (Qzed.fold_property add_with_ticks (fun m=>@normal_env F (normal_lookup m)) (@add_with_ticks_sound F) hash_precompiles hash_seed hash_seed_sound).
Qed.
End Qz144.

Module Qz145.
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
Import Qz144 Qz128 Qz141 Qz143.
Import Qz119 Qz125 Qz104 Qzec Qz124.
Lemma seq_after_work {F} (s:state 64 F) p q a b :
Qz119.work_at s p a -> (forall u,evaluate(p,s)=(None,u) -> Qz119.work_at u q b) ->
Qz119.work_at s (Seq p q) (1+(a+b)).
Proof.
intros left right r t k E good W.
rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p,s)) as [[z|] u] eqn:L;rewrite <-?source_work_unfold in W;
destruct (source_work_total statement_steps p s) as [j J];rewrite J in W.
- injection E as <- <-;pose proof (left _ _ _ L good J);injection W as <-;change (1+j<=1+(a+b));lia.
- destruct (source_work_total statement_steps q u) as [h H];rewrite H in W.
pose proof (left _ _ _ L ltac:(discriminate) J);pose proof (right u eq_refl _ _ _ E good H).
injection W as <-;change (1+(j+h)<=1+(a+b));lia.
Qed.
Definition sha_init := match sha_body with Seq p _=>p|_=>panLang.Skip end.
Definition sha_padding := match sha_body with Seq _ (Dec _ _ _ (Seq _ q))=>q|_=>panLang.Skip end.










Local Opaque hash_inner_table normal_lookup normal_quote sha_init sha_padding.
End Qz145.

Module Qz146.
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
Import Qz130 Qz131 Qz132 Qzf.
Import Qz133 Qz119.
Import Qz140 Qz134 Qzf6 Qz1e Qz117 Qz116 Qzfc Qzed Qz6f Qz145 Qzf3.
Definition inverse_step_body :=outer_step guestFn_modinv_bin.
Fixpoint seq_tail (n:nat) (p:prog 64) := match n,p with S i,Seq _ tail=>seq_tail i tail|_,_=>p end.
Definition seq_head (p:prog 64):=match p with Seq head _=>head|_=>p end.
Definition first_exit :=seq_head inverse_step_body.
Definition second_exit :=seq_head(seq_tail 1 inverse_step_body).
Definition update_inverse :=seq_tail 4 inverse_step_body.
Definition u_key:=strlit "u". Definition v_key:=strlit "v".
Definition x1_key:=strlit "x1". Definition x2_key:=strlit "x2".
Lemma inverse_body_eq : inverse_step_body=Seq first_exit (Seq second_exit
(Seq (half_loop u_key x1_key) (Seq (half_loop v_key x2_key) update_inverse))).
Proof. reflexivity. Qed.
Fixpoint guard_returns (p:prog 64) :=match p with If _ a b=>guard_returns a && guard_returns b
| panLang.Return _|panLang.Skip=>true|_=>false end.
Local Opaque evaluate.
Lemma guard_normal_same {F} p : guard_returns p=true -> forall (s t:state 64 F),
evaluate(p,s)=(None,t) -> t=s.
Proof.
induction p;try discriminate;intros H st t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
- now injection E.
- apply Bool.andb_true_iff in H as [L R];destruct (eval st e) as [[[w]|vs|nm vs]|];try discriminate E.
destruct (negb _);[exact (IHp1 L _ _ E)|exact (IHp2 R _ _ E)].
- destruct (eval st e);try discriminate E;destruct (_<=?_);discriminate E.
Qed.
Definition inverse_helpers :=[strlit "u256_lt";strlit "u256_sub";strlit "u256_add";strlit "mod_sub"].
Definition inverse_table := List.fold_left add_with_ticks inverse_helpers half_table.
Lemma inverse_table_sound {F} : @normal_env F (normal_lookup inverse_table).
Proof. apply (fold_property add_with_ticks (fun t=>@normal_env F (normal_lookup t)) (@add_with_ticks_sound F)),half_table_sound. Qed.
Local Opaque inverse_table half_table.
Definition step_quotes := (normal_quote (normal_lookup inverse_table) first_exit,
normal_quote (normal_lookup inverse_table) second_exit,half_quote u_key x1_key,half_quote v_key x2_key,
normal_quote (normal_lookup inverse_table) update_inverse).
Definition inverse_iteration_quote :=
match step_quotes with (Some a,Some b,Some c,Some d,Some e)=>Some (1+(a+(1+(b+(1+(c+(1+(d+e))))))))
| _=>None end.

Lemma keep_quad_after {F} key aux (s t:state 64 F) name : other_locals key aux s t ->
name<>key -> name<>aux -> has_quad s name -> has_quad t name.
Proof. intros K D E (a & b & c & d & V);exists a,b,c,d;unfold holds_limbs;rewrite K by assumption;exact V. Qed.
Theorem iteration_quote_sound {F} price : inverse_iteration_quote=Some price ->
forall (s:state 64 F),mapped s -> has_quad s u_key -> has_quad s v_key -> has_quad s x1_key ->
has_quad s x2_key -> has_quad s (strlit "m") -> Qz119.work_at s inverse_step_body price.
Proof.
intros Q s M U V X Y Mod;unfold inverse_iteration_quote,step_quotes in Q.
destruct (normal_quote _ first_exit) as [a|] eqn:A;[|discriminate Q].
destruct (normal_quote _ second_exit) as [b|] eqn:B;[|discriminate Q].
destruct (half_quote u_key x1_key) as [c|] eqn:C;[|discriminate Q].
destruct (half_quote v_key x2_key) as [d|] eqn:D;[|discriminate Q].
destruct (normal_quote _ update_inverse) as [e|] eqn:E;[|discriminate Q].
injection Q as <-;rewrite inverse_body_eq;apply seq_after_work.
- intros r t k;exact (@normal_quote_sound F _ inverse_table_sound _ _ A s r t k M).
- intros t T;rewrite (guard_normal_same first_exit eq_refl s t T);apply seq_after_work.
+ intros r u k;exact (@normal_quote_sound F _ inverse_table_sound _ _ B s r u k M).
+ intros u T2;rewrite (guard_normal_same second_exit eq_refl s u T2);apply seq_after_work.
* exact (@typed_half_quote_sound F u_key x1_key _ ltac:(discriminate) ltac:(discriminate) C s M U X Mod).
* intros mid Run;destruct U as (i & j & k & l & Us).
destruct (half_loop_normal u_key x1_key s mid i j k l ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
(proj1 M) Us X Mod Run) as (i' & j' & k' & l' & Ui & Half & X' & Keep).
pose proof (mapped_preserved _ _ _ _ Run M) as Mmid.
apply seq_after_work.
-- apply (@typed_half_quote_sound F v_key x2_key _ ltac:(discriminate) ltac:(discriminate) D mid Mmid).
all:eapply keep_quad_after;[exact Keep|discriminate|discriminate|assumption].
-- intros last R r t' k0;exact (@normal_quote_sound F _ inverse_table_sound _ _ E last r t' k0 (mapped_preserved _ _ _ _ R Mmid)).
Qed.
End Qz146.

Module Qz147.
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
Definition number (v0:v 64) n:=exists a b c d,v0=quad a b c d /\ limbs_value [a;b;c;d]=n.
Definition local_number {F} (s:state 64 F) key n:=exists v,FLOOKUP(locals s) key=Some v /\ number v n.
Definition pair_contract {F} fn (pred:N->N->v 64->Prop) := forall (s:state 64 F) k j a b args p ls sh ret t,
code s=guest_table -> local_number s k a -> local_number s j b ->
extra.OPT_MMAP(eval s)[Var Local k;Var Local j]=Some args ->
lookup_code (code s) fn args=Some(p,(ls,sh)) ->
evaluate(p,set_locals ls (dec_clock s))=(Some(panSem.Return ret),t) -> pred a b ret.
Definition quad_params :=[(strlit "a",quad_shape);(strlit "b",quad_shape)].
Local Opaque guest_table evaluate.
Lemma verify_pair {F} fn p sh (pred:N->N->v 64->Prop) : FLOOKUP guest_table fn=Some(quad_params,(p,sh)) ->
(forall (entry t:state 64 F) a b c d e f g h ret,
holds_limbs entry (strlit "a") [a;b;c;d] -> holds_limbs entry (strlit "b") [e;f;g;h] ->
evaluate(p,entry)=(Some(panSem.Return ret),t) -> pred (limbs_value [a;b;c;d]) (limbs_value [e;f;g;h]) ret) ->
@pair_contract F fn pred.
Proof.
intros D spec s k j n m args q ls shape ret t Code (v1 & V1 & a & b & c & d & -> & <-)
(v2 & V2 & e & f & g & h & -> & <-) A L E.
cbn [extra.OPT_MMAP eval] in A;rewrite V1,V2 in A;injection A as <-.
rewrite Code,(lookup_quads fn (strlit "a") (strlit "b") p sh a b c d e f g h ltac:(discriminate) D) in L.
injection L as <- <- <-;eapply spec;[| |exact E];unfold holds_limbs,pair_args;cbn [locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma unpack_quad xs a b c d : packed xs=quad a b c d -> xs=[a;b;c;d].
Proof.
intro H;unfold packed,quad in H;injection H as H.
do 4 (destruct xs as [|? xs];[discriminate H|]);destruct xs;injection H;congruence.
Qed.
Lemma comparison_contract {F} : @pair_contract F (strlit "u256_lt") (fun a b v=>v=ValWord(cmp_bit(a<?b))).
Proof.
eapply verify_pair with (p:=function_body guestFn_u256_lt)(sh:=One);[vm_compute;reflexivity|].
intros;match goal with A:holds_limbs _ _ _,B:holds_limbs _ _ _,E:evaluate _=_ |- _=>
rewrite (u256_lt_value _ _ _ _ _ _ _ _ _ A B) in E;now injection E end.
Qed.
Lemma subtraction_contract {F} : @pair_contract F (strlit "u256_sub") (fun a b v=>b<=a -> number v (a-b)).
Proof.
eapply verify_pair with (p:=function_body guestFn_u256_sub)(sh:=quad_shape);[vm_compute;reflexivity|].
intros entry t a b c d e f g h ret X Y E order.
destruct (u256_sub_ordered entry t _ _ _ _ _ _ _ _ ret X Y E order) as (rs & Out & Val).
destruct (sub_returns_quad _ _ _ E) as (i & j & k & l & ->).
assert (rs=[i;j;k;l]) as -> by (apply unpack_quad;symmetry;exact Out).
exists i,j,k,l;auto.
Qed.

Import Qz140.
Definition update_side key other aux aux2 : prog 64 :=
Seq (panLang.Call (Some(Some(Local,key),None)) (strlit "u256_sub") [Var Local key;Var Local other])
(panLang.Call (Some(Some(Local,aux),None)) (strlit "mod_sub") [Var Local aux;Var Local aux2;Var Local(strlit "m")]).
Lemma updated_side {F} (s t:state 64 F) key other aux aux2 a b :
key<>aux -> code s=guest_table -> local_number s key a -> local_number s other b -> b<=a ->
evaluate(update_side key other aux aux2,s)=(None,t) ->
local_number t key (a-b) /\ has_quad t aux /\ other_locals key aux s t.
Proof.
intros D C X Y order E;unfold update_side in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(panLang.Call _ _ _,s)) as [[z|] mid] eqn:Sub;[discriminate E|].
destruct (updated_local _ _ _ _ _ Sub) as (args & p & ls & sh & v & u & A & L & B & S).
pose proof (@subtraction_contract F s key other a b args p ls sh v u C X Y A L B order) as Diff.
pose proof (eq_trans (evaluate_code_invariant _ _ _ _ Sub) C) as Cm.
destruct (updated_local _ _ _ _ _ E) as (args2 & p2 & ls2 & sh2 & v2 & u2 & A2 & L2 & B2 & S2).
split;[exists v;split;[rewrite S2,S,!FLOOKUP_UPDATE;destruct (decide _);try congruence;destruct (decide _);congruence|exact Diff]|].
split;[exact (quad_assigned mid t _ _ _ mod_sub_quad Cm E)|].
intros name K J;rewrite S2,S,!FLOOKUP_UPDATE;destruct (decide _);[congruence|destruct (decide _);congruence].
Qed.
End Qz147.

Module Qz148.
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
Definition inverse_values {F} (s:state 64 F) a b := local_number s u_key a /\ local_number s v_key b /\
has_quad s x1_key /\ has_quad s x2_key /\ has_quad s (strlit "m").
Lemma transfer_number {F} (s t:state 64 F) k n : FLOOKUP(locals t) k=FLOOKUP(locals s) k ->
local_number s k n -> local_number t k n.
Proof. intros Eq (v & V & N);exists v;rewrite Eq;auto. Qed.
Lemma transfer_quad {F} (s t:state 64 F) k : FLOOKUP(locals t) k=FLOOKUP(locals s) k ->
has_quad s k -> has_quad t k.
Proof. intros Eq (a & b & c & d & H);exists a,b,c,d;unfold holds_limbs;rewrite Eq;exact H. Qed.
Lemma transfer_inverse {F} (s t:state 64 F) a b :
(forall k,k<>strlit "ult" -> FLOOKUP(locals t) k=FLOOKUP(locals s) k) ->
inverse_values s a b -> inverse_values t a b.
Proof.
intros Loc (U & V & X & Y & M);repeat split;
first [eapply transfer_number;[apply Loc;discriminate|eassumption]|eapply transfer_quad;[apply Loc;discriminate|eassumption]].
Qed.
Definition select_side : prog 64 :=If (Cmp asm.Equal (Var Local(strlit "ult"))(panLang.Const(n2w 0)))
(update_side u_key v_key x1_key x2_key) (update_side v_key u_key x2_key x1_key).
Lemma update_eq : update_inverse=DecCall (strlit "ult") One (strlit "u256_lt") [Var Local u_key;Var Local v_key] select_side.
Proof. reflexivity. Qed.
Local Opaque guest_table evaluate.
Theorem update_decreases {F} (s t:state 64 F) a b : code s=guest_table ->
inverse_values s a b -> N.odd a=true -> N.odd b=true -> evaluate(update_inverse,s)=(None,t) ->
exists i j,inverse_values t i j /\ inverse_rank i j<inverse_rank a b.
Proof.
intros Code I Oa Ob E;rewrite update_eq in E.
destruct (scoped_call _ _ _ _ _ _ _ _ (or_introl eq_refl) E) as (args & p & ls & sh & w & u & last & A & L & C & Branch & End).
destruct I as (U & V & X & Y & M).
pose proof (@comparison_contract F s u_key v_key a b args p ls sh w u Code U V A L C) as ->.
set (entry:=set_var (strlit "ult") (ValWord(cmp_bit(a<?b))) (set_locals (locals s) u)) in *.
assert (Mid:inverse_values entry a b).
{ eapply (transfer_inverse s);[|repeat split;assumption].
intros k D;unfold entry;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. }
assert (Out:forall n m,inverse_values last n m -> inverse_values t n m).
{ intros n m;apply transfer_inverse;intros k D;rewrite End,FLOOKUP_pan_res_var_thm;destruct (decide _);congruence. }
assert (Code':code entry=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ C) Code).
destruct Mid as (U' & V' & X' & Y' & M').
unfold select_side in Branch;rewrite evaluate_eqn in Branch;cbn [evaluate_body eval] in Branch.
assert (G:FLOOKUP(locals entry)(strlit "ult")=Some(ValWord(cmp_bit(a<?b)))) by
(unfold entry;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite G in Branch;destruct (a<?b) eqn:Ord;cbn [cmp_bit ValWord asm.word_cmp bool_decide negb] in Branch.
- apply N.ltb_lt in Ord.
destruct (updated_side entry last v_key u_key x2_key x1_key b a ltac:(discriminate) Code' V' U' ltac:(lia) Branch) as [New [Coeff Keep]].
exists a,(b-a);split;[apply Out;repeat split|].
+ eapply transfer_number;[apply Keep;discriminate|exact U'].
+ exact New.
+ eapply transfer_quad;[apply Keep;discriminate|exact X'].
+ exact Coeff.
+ eapply transfer_quad;[apply Keep;discriminate|exact M'].
+ unfold inverse_rank;apply N.add_lt_mono_l,odd_difference_rank;assumption || lia.
- apply N.ltb_ge in Ord.
destruct (updated_side entry last u_key v_key x1_key x2_key a b ltac:(discriminate) Code' U' V' Ord Branch) as [New [Coeff Keep]].
exists (a-b),b;split;[apply Out;repeat split|].
+ exact New.
+ eapply transfer_number;[apply Keep;discriminate|exact V'].
+ exact Coeff.
+ eapply transfer_quad;[apply Keep;discriminate|exact Y'].
+ eapply transfer_quad;[apply Keep;discriminate|exact M'].
+ unfold inverse_rank;apply N.add_lt_mono_r,odd_difference_rank;assumption.
Qed.
End Qz148.

Module Qz149.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import Qzd Qz12e Qz12f.
Open Scope N_scope.

Import Qz130 Qz131.
Import Qz13e Qz132.
Local Opaque evaluate.
Lemma add_limb_balance (a b c r k:word 64) : w2n c<=1 -> word_add_carry a b c=(r,k) ->
w2n k<=1 /\ w2n r+radix*w2n k=w2n a+w2n b+w2n c.
Proof.
intros small;unfold word_add_carry.
assert (cin:(if decide(c=n2w 0) then 0 else 1)=w2n c).
{ destruct (decide(c=n2w 0)) as [->|D];[reflexivity|].
assert (w2n c<>0) by (intro Z;apply D;apply word_eq_w2n;exact Z);lia. }
rewrite cin;set (s:=w2n a+w2n b+w2n c).
assert (A:w2n a<radix) by exact (w2n_lt a).
assert (B:w2n b<radix) by exact (w2n_lt b).
change (dimword 64) with radix.
destruct (radix<=?s) eqn:D;intros [= <- <-].
- apply N.leb_le in D;change (1<=1 /\ w2n (n2w s:word 64)+radix*1=s).
rewrite w2n_n2w;change (dimword 64) with radix.
replace (s mod radix) with (s-radix);[lia|apply N.mod_unique with (q:=1);unfold s,radix in *;lia].
- apply N.leb_gt in D;change (0<=1 /\ w2n (n2w s:word 64)+radix*0=s).
rewrite w2n_n2w,N.mod_small by exact D;lia.
Qed.
Theorem add_carry_balance {F} (s:state 64 F) a0 a1 a2 a3 b0 b1 b2 b3 :
holds_limbs s (strlit "a") [a0;a1;a2;a3] -> holds_limbs s (strlit "b") [b0;b1;b2;b3] ->
exists r0 r1 r2 r3 k,fst(evaluate(function_body guestFn_u256_add_carry,s))=
Some(panSem.Return(packed [r0;r1;r2;r3;k])) /\ w2n k<=1 /\
limbs_value [a0;a1;a2;a3]+limbs_value [b0;b1;b2;b3]=limbs_value [r0;r1;r2;r3]+quad_modulus*w2n k.
Proof.
unfold holds_limbs;intros A B.
destruct (word_add_carry a0 b0 (n2w 0)) as [r0 k0] eqn:L0.
destruct (word_add_carry a1 b1 k0) as [r1 k1] eqn:L1.
destruct (word_add_carry a2 b2 k1) as [r2 k2] eqn:L2.
destruct (word_add_carry a3 b3 k2) as [r3 k3] eqn:L3.
exists r0,r1,r2,r3,k3;split;[|destruct (add_limb_balance a0 b0 (n2w 0) r0 k0 ltac:(change (0<=1);lia) L0) as [C0 B0];
destruct (add_limb_balance _ _ _ _ _ C0 L1) as [C1 B1];
destruct (add_limb_balance _ _ _ _ _ C1 L2) as [C2 B2];
destruct (add_limb_balance _ _ _ _ _ C2 L3) as [C3 B3];
split;[exact C3|change (w2n (n2w 0:word 64)) with 0 in B0;cbn [limbs_value];unfold radix in *;unfold quad_modulus;change (2^256) with 115792089237316195423570985008687907853269984665640564039457584007913129639936;lia]].
cbn [function_body guestFn_u256_add_carry body];fold zero_pair.
erewrite (add_row _ _ _ _ _ _ a0 b0 (n2w 0) r0 k0);[|row_field|row_field|row_field|exact L0].
erewrite (add_row _ _ _ _ _ _ a1 b1 k0 r1 k1);[|row_field|row_field|row_field|exact L1].
erewrite (add_row _ _ _ _ _ _ a2 b2 k1 r2 k2);[|row_field|row_field|row_field|exact L2].
erewrite (add_row _ _ _ _ _ _ a3 b3 k2 r3 k3);[|row_field|row_field|row_field|exact L3].
rewrite evaluate_eqn;cbn [evaluate_body eval extra.OPT_MMAP row_post set_var set_locals locals];
rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz149.

Module Qz14a.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import Qzd Qz12e Qz12f.
Open Scope N_scope.

Import Qz130 Qz131.
Import Qz13e Qz132.
Local Opaque evaluate.
Import lemmas.
Import Qz147 Qz13f Qz148 Qz13e Qz149 Qz135 Qz133 Qzb.
Import SourceSemantics.
Import Qzf.
Local Opaque guest_table.
Import asm.

Definition nx:=strlit "x". Definition nn:=strlit "n".
Definition shr_stage k:exp 64:=panLang.Shift ast.Lsr (Var Local nx) (panLang.Const(n2w k)).
Definition bit_stage k:prog 64:=If (Cmp NotEqual (shr_stage k) (panLang.Const(n2w 0)))
(Seq (Assign Local nn (Op Add [Var Local nn;panLang.Const(n2w k)])) (Assign Local nx (shr_stage k))) panLang.Skip.
Lemma shift_eval {F} (s:state 64 F) k x : k<64 -> has_word s nx x ->
eval s (shr_stage k)=Some(ValWord(word_lsr x k)).
Proof.
intros L X;cbn [shr_stage eval];unfold has_word in X;rewrite X;change (option_map ValWord (wordLang.word_sh ast.Lsr x (w2n(n2w k:word 64)))=Some(ValWord(word_lsr x k)));unfold wordLang.word_sh;rewrite w2n_n2w.
rewrite N.mod_small by (change (k<18446744073709551616);lia).
change (dimindex 64) with 64;rewrite (proj2 (N.leb_gt _ _) L),Bool.andb_false_r;reflexivity.
Qed.
Lemma valid_word_local {F} (s:state 64 F) key w v:has_word s key w -> is_valid_value s Local key (ValWord v)=true.
Proof. intro W;unfold is_valid_value;cbn [lookup_kvar];unfold has_word in W;rewrite W;apply bool_decide_spec;reflexivity. Qed.
Lemma bit_stage_run {F} (s:state 64 F) k x n : k<64 -> has_word s nx x -> has_word s nn n ->
evaluate(bit_stage k,s)=(None,if decide(word_lsr x k=n2w 0) then s
else set_var nx (ValWord(word_lsr x k)) (set_var nn (ValWord(n+n2w k)%w) s)).
Proof.
intros L X Nn;unfold bit_stage;rewrite evaluate_eqn;cbn [evaluate_body].
assert (G:eval s (Cmp NotEqual (shr_stage k) (panLang.Const(n2w 0)))=
Some(ValWord(if decide(word_lsr x k=n2w 0) then n2w 0 else n2w 1))).
{ cbn [eval];fold (eval s (shr_stage k));rewrite (shift_eval s k x L X).
cbn [word_cmp ValWord];unfold bool_decide;destruct (decide _);repeat destruct (decide _);congruence || reflexivity. }
rewrite G;destruct (decide _) as [Z|NZ];cbn [ValWord bool_decide negb];[rewrite evaluate_eqn;reflexivity|].
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn (Assign _ _ _));cbn [evaluate_body eval extra.OPT_MMAP];unfold has_word in Nn;rewrite Nn.
change (negb (bool_decide(n2w 1=n2w 0:>word 64))) with true;cbn iota.
change (match (if is_valid_value s Local nn (ValWord(n+(n2w k+n2w 0))%w) then (None,set_var nn (ValWord(n+(n2w k+n2w 0))%w) s) else (Some (@Error 64),s)) with (None,u)=>evaluate(Assign Local nx (shr_stage k),u)|(r,u)=>(r,u) end=(None,set_var nx (ValWord(word_lsr x k)) (set_var nn (ValWord(n+n2w k)%w) s))).
rewrite (proj1 WORD_ADD_0).
rewrite (valid_word_local s nn _ _ Nn).
set (st:=set_var nn (ValWord(n+n2w k)%w) s).
assert (X':has_word st nx x) by (unfold st,has_word;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact X).
change (evaluate(Assign Local nx (shr_stage k),st)=(None,set_var nx (ValWord(word_lsr x k)) st)).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite (shift_eval st k x L X'),(valid_word_local st nx _ _ X');reflexivity.
Qed.
Definition bit_state {F} (s:state 64 F) width :=exists x n,has_word s nx x /\ has_word s nn n /\ w2n x<2^width /\ w2n n+width<=64.
Lemma stage_progress {F} (s:state 64 F) k:0<k<64 -> bit_state s (k+k) ->
exists t,evaluate(bit_stage k,s)=(None,t) /\ bit_state t k.
Proof.
intros [P L] (x & n & X & Nn & bound & count);rewrite (bit_stage_run s _ _ _ L X Nn).
rewrite N.pow_add_r in bound;destruct (decide (word_lsr x k=n2w 0)) as [Z|NZ];eexists;split;[reflexivity| |reflexivity|].
- exists x,n;repeat split;try assumption;[|lia].
apply (f_equal w2n) in Z;rewrite w2n_lsr in Z;change (w2n x/2^k=0) in Z.
destruct (N.lt_ge_cases (w2n x) (2^k));[assumption|];assert (0<2^k) by (apply N.neq_0_lt_0,N.pow_nonzero;discriminate).
assert (0<w2n x/2^k) by (apply N.div_str_pos;lia);lia.
- exists (word_lsr x k),(n+n2w k)%w;split;[unfold has_word;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[unfold has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[rewrite w2n_lsr;apply N.div_lt_upper_bound;[apply N.pow_nonzero;discriminate|exact bound]|].
unfold word_add;rewrite !w2n_n2w;change (dimword 64) with 18446744073709551616;rewrite !N.mod_small by lia;lia.
Qed.
Definition bit_return:prog 64:=panLang.Return (Op Add [Var Local nn;Var Local nx]).
Fixpoint bit_stages (ks:list N):prog 64:=match ks with []=>bit_return|k::rest=>Seq (bit_stage k) (bit_stages rest) end.
Lemma bit_return_range {F} (s t:state 64 F) v:bit_state s 1 -> evaluate(bit_return,s)=(Some(panSem.Return v),t) ->
exists w,v=ValWord w /\ w2n w<=64.
Proof.
intros (x & n & X & Nn & B & C) E;unfold bit_return in E;rewrite evaluate_eqn in E;cbn [evaluate_body eval extra.OPT_MMAP] in E;
unfold has_word in X,Nn;rewrite X,Nn in E.
change ((Some(panSem.Return(ValWord(n+(x+n2w 0))%w)),empty_locals s)=(Some(panSem.Return v),t)) in E.
rewrite (proj1 WORD_ADD_0) in E;injection E as <- _;eexists;split;[reflexivity|].
unfold word_add;rewrite w2n_n2w;change (2^1) with 2 in B;rewrite N.mod_small;[lia|change (w2n n+w2n x<18446744073709551616);lia].
Qed.
Lemma stages_next {F} (s t:state 64 F) v k ks : 0<k<64 -> bit_state s (k+k) ->
evaluate(bit_stages (k::ks),s)=(Some(panSem.Return v),t) ->
exists u,bit_state u k /\ evaluate(bit_stages ks,u)=(Some(panSem.Return v),t).
Proof.
intros R S E;destruct (stage_progress s k R S) as (u & Step & Post);cbn [bit_stages] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,Step in E;eauto.
Qed.
Lemma bit_length_range {F} (s t:state 64 F) x v:has_word s nx x ->
evaluate(function_body guestFn_bit_length64,s)=(Some(panSem.Return v),t) -> exists w,v=ValWord w /\ w2n w<=64.
Proof.
intros X;change (function_body guestFn_bit_length64) with (Dec nn One (panLang.Const(n2w 0)) (bit_stages [32;16;8;4;2;1])).
rewrite evaluate_eqn;cbn [evaluate_body eval];cbn iota.
set (start:=set_var nn (ValWord(n2w 0)) s).
match goal with |- context[bool_decide ?P]=>assert (V:bool_decide P=true) by (apply bool_decide_spec;reflexivity);rewrite V end.
change (set_locals (locals s |+ (nn,ValWord(n2w 0))) s) with start.
destruct (evaluate(bit_stages [32;16;8;4;2;1],start)) as [r endst] eqn:E.
change ((r,set_locals (res_var (locals endst) (nn,FLOOKUP (locals s) nn)) endst)=(Some(panSem.Return v),t) -> exists w,v=ValWord w /\ w2n w<=64);intros [= -> _].
assert (S:bit_state start 64).
{ exists x,(n2w 0);unfold has_word,start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;[exact X|exact (w2n_lt x)|reflexivity]. }
let H:=fresh "stages" in rename E into H;
do 6 (lazymatch type of H with evaluate(bit_stages (?k::?ks),?st)=_ =>
let u:=fresh "st" in let V:=fresh "bounds" in let R:=fresh "rest" in destruct (stages_next st endst v k ks ltac:(lia) S H) as (u & V & R);clear S H;rename V into S,R into H end);
exact (bit_return_range _ _ _ S H).
Qed.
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
Import asm.
Import Qz13c Qz13d Qzb Qz14a.
Open Scope N_scope.
Local Opaque evaluate.
Definition register_value {F} (s:state 64 F) key n:=has_word s (strlit key) (n2w n).
Definition write_register {F} key n (s:state 64 F):=set_var (strlit key) (ValWord(n2w n)) s.
Lemma write_same {F} k n (s:state 64 F):register_value (write_register k n s) k n.
Proof. unfold register_value,write_register,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. Qed.
Lemma write_other {F} k j m n (s:state 64 F):strlit k<>strlit j -> register_value s j m -> register_value (write_register k n s) j m.
Proof. unfold register_value,write_register,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. Qed.
Lemma assign_then {F} (s:state 64 F) key e old n tail :
register_value s key old -> eval s e=Some(ValWord(n2w n)) ->
evaluate(Seq (assign key e) tail,s)=evaluate(tail,write_register key n s).
Proof.
intros V E;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn (assign _ _));cbn [assign evaluate_body].
rewrite E,(valid_word_local s _ _ _ V);reflexivity.
Qed.
Lemma digit_fits n:n<base32*base32 -> w2n(n2w n:word 64)=n.
Proof. intros H;rewrite w2n_n2w;apply N.mod_small,H. Qed.
Lemma product_value {F} (s:state 64 F) x y a b:
eval s x=Some(ValWord(n2w a)) -> eval s y=Some(ValWord(n2w b)) ->
a<base32*base32 -> b<base32*base32 ->
eval s (product32 x y)=Some(ValWord(n2w (a*b))).
Proof. intros X Y A B;cbn [product32 eval extra.OPT_MMAP];rewrite X,Y;
change (Some(ValWord(word_mul (n2w a:word 64) (n2w b)))=Some(ValWord(n2w(a*b))));unfold word_mul;rewrite !digit_fits by assumption;reflexivity. Qed.
Lemma sum_value {F} (s:state 64 F) x y a b:
eval s x=Some(ValWord(n2w a)) -> eval s y=Some(ValWord(n2w b)) ->
a<base32*base32 -> b<base32*base32 ->
eval s (Op Add [x;y])=Some(ValWord(n2w(a+b))).
Proof. intros X Y A B;cbn [eval extra.OPT_MMAP];rewrite X,Y;change (Some(ValWord((n2w a:word 64)+(n2w b+n2w 0))%w)=Some(ValWord(n2w(a+b))));
rewrite (proj1 WORD_ADD_0);unfold word_add;rewrite !digit_fits by assumption;reflexivity. Qed.
Lemma low_value {F} (s:state 64 F) e n:eval s e=Some(ValWord(n2w n)) -> n<base32*base32 ->
eval s (low32 e)=Some(ValWord(n2w(low_digit n))).
Proof.
intros E Fits;cbn [low32 literal eval extra.OPT_MMAP];rewrite E;
change (Some(ValWord(word_and (n2w n:word 64) (n2w 4294967295)))=Some(ValWord(n2w(low_digit n)))).
unfold word_and;rewrite (digit_fits n Fits);change (w2n(n2w 4294967295:word 64)) with (N.ones 32);rewrite N.land_ones;reflexivity.
Qed.
Lemma high_value {F} (s:state 64 F) e n:eval s e=Some(ValWord(n2w n)) -> n<base32*base32 ->
eval s (high32 e)=Some(ValWord(n2w(high_digit n))).
Proof.
intros E Fits;cbn [high32 literal eval];rewrite E;change (Some(ValWord(word_lsr (n2w n:word 64) 32))=Some(ValWord(n2w(high_digit n)))).
f_equal;f_equal;apply word_eq_w2n;rewrite w2n_lsr,(digit_fits n Fits);rewrite digit_fits;[reflexivity|unfold high_digit;apply N.div_lt_upper_bound;[discriminate|unfold base32 in *;lia]].
Qed.
Definition product_state {F} (s:state 64 F) p l h:=
write_register "H" (h+high_digit p) (write_register "L" (l+low_digit p) (write_register "pr" p s)).
Theorem add_product_run {F} (s:state 64 F) x y a b old l h tail :
eval s x=Some(ValWord(n2w a)) -> eval s y=Some(ValWord(n2w b)) ->
a<base32 -> b<base32 -> l<base32*base32 -> h<base32*base32 ->
register_value s "pr" old -> register_value s "L" l -> register_value s "H" h ->
evaluate(List.fold_right (@Seq 64) tail (add_product x y),s)=
evaluate(tail,product_state s (a*b) l h).
Proof.
intros X Y A B L H P Lv Hv.
assert (Fits:a*b<base32*base32) by (apply N.mul_lt_mono;assumption).
assert (Low:low_digit(a*b)<base32*base32) by (pose proof(low_digit_bound(a*b));unfold base32 in *;lia).
assert (High:high_digit(a*b)<base32*base32) by (assert (high_digit(a*b)<base32) by (apply N.div_lt_upper_bound;[discriminate|exact Fits]);unfold base32 in *;lia).
cbn [add_product List.fold_right];rewrite (assign_then _ _ _ _ _ _ P (product_value _ _ _ _ _ X Y ltac:(unfold base32 in *;lia) ltac:(unfold base32 in *;lia))).
set (s1:=write_register "pr" (a*b) s).
assert (L1:register_value s1 "L" l) by (apply write_other;[discriminate|exact Lv]).
rewrite (assign_then _ _ _ _ _ _ L1 (sum_value s1 (reg "L") _ l _ L1 (low_value s1 (reg "pr") _ (write_same _ _ _) Fits) L Low)).
set (s2:=write_register "L" (l+low_digit(a*b)) s1).
assert (H2:register_value s2 "H" h) by (apply write_other;[discriminate|apply write_other;[discriminate|exact Hv]]).
assert (P2:register_value s2 "pr" (a*b)) by (apply write_other;[discriminate|apply write_same]).
rewrite (assign_then _ _ _ _ _ _ H2 (sum_value s2 (reg "H") _ h _ H2 (high_value s2 (reg "pr") _ P2 Fits) H High));reflexivity.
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
Import asm.
Import Qz13c Qz13d Qzb Qz14a.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz14b.
Lemma sum_four_value {F} (s:state 64 F) x y z t a b c d :
eval s x=Some(ValWord(n2w a)) -> eval s y=Some(ValWord(n2w b)) ->
eval s z=Some(ValWord(n2w c)) -> eval s t=Some(ValWord(n2w d)) ->
eval s (Op Add [x;y;z;t])=Some(ValWord(n2w (a+b+c+d))).
Proof.
intros X Y Z T;cbn [eval extra.OPT_MMAP];rewrite X,Y,Z,T.
change (Some(ValWord((n2w a:word 64)+(n2w b+(n2w c+(n2w d+n2w 0))))%w)=Some(ValWord(n2w (a+b+c+d)))).
rewrite (proj1 WORD_ADD_0),!word_add_n2w;replace (a+(b+(c+d))) with (a+b+c+d) by lia;reflexivity.
Qed.
Definition low_state {F} (s:state 64 F) factor l h carry:=
let col:=l+carry in let dg:=low_digit col in let f:=cancelling_digit col in let pr:=correction_product col in
write_register "c" (carry_low l h carry)
(write_register "col2" (dg+low_digit pr) (write_register "pr" pr
(write_register factor f (write_register "dg" dg s)))).
Definition temporary_names:=["pr";"L";"H";"col";"col2";"dg";"c"].
Definition separate_register key:=forall j,List.In j temporary_names -> strlit key<>strlit j.
Lemma factor_separate k:(k<8)%nat -> separate_register(digit_name factors k).
Proof.
intros Bound;do 8 (destruct k as [|k];[unfold separate_register,temporary_names;cbn [List.In];intros j H;repeat destruct H as [<-|H];discriminate || contradiction|]);lia.
Qed.
Lemma output_separate k:(8<=k<15)%nat -> separate_register(digit_name outputs (k-8)).
Proof.
intros Bound;assert (D:(k-8<7)%nat) by lia;generalize (k-8)%nat D;intros n Nn;
do 7 (destruct n as [|n];[unfold separate_register,temporary_names;cbn [List.In];intros j H;repeat destruct H as [<-|H];discriminate || contradiction|]);lia.
Qed.
Ltac other_key Sep := first [discriminate|apply Sep;unfold temporary_names;cbn [List.In];tauto|apply not_eq_sym;apply Sep;unfold temporary_names;cbn [List.In];tauto].
Ltac slot Sep := first [assumption|apply write_same|apply write_other;[other_key Sep|slot Sep]].
Theorem finish_low_run {F} (s:state 64 F) k l h carry oldf oldp oldd old2 tail :
(k<8)%nat -> l<=15*(base32-1) -> h<=15*(base32-1) -> carry<32*base32 ->
register_value s "col" (l+carry) -> register_value s "H" h -> register_value s "c" carry ->
register_value s "pr" oldp -> register_value s "dg" oldd -> register_value s "col2" old2 ->
register_value s (digit_name factors k) oldf ->
evaluate(List.fold_right (@Seq 64) tail (finish_low k),s)=
evaluate(tail,low_state s (digit_name factors k) l h carry).
Proof.
intros K L H C Col HH CC Pr Dg Col2 Factor;pose proof (factor_separate k K) as Sep.
set (f:=digit_name factors k) in *;set (n:=l+carry) in *.
destruct (carry_register_bounds l h carry L H C) as (Fits & Pfit & Sfit & Cout & _).
fold n in Fits,Pfit,Sfit.
assert (DF:low_digit n*correction_factor<base32*base32) by (apply N.mul_lt_mono;[apply low_digit_bound|vm_compute;reflexivity]).
assert (Lo:forall x,low_digit x<base32*base32) by (intro x;pose proof(low_digit_bound x);unfold base32 in *;lia).
cbn [finish_low List.fold_right];fold f.
rewrite (assign_then _ _ _ _ _ _ Dg (low_value s (reg "col") n Col Fits)).
set (s1:=write_register "dg" (low_digit n) s).
assert (F1:register_value s1 f oldf) by (unfold s1;slot Sep).
rewrite (assign_then _ _ _ _ _ _ F1 (low_value s1 _ _ (product_value s1 (reg "dg") (literal correction_factor) _ _ (write_same _ _ _) eq_refl (Lo n) ltac:(vm_compute;reflexivity)) DF)).
change (low_digit(low_digit n*correction_factor)) with (cancelling_digit n).
set (s2:=write_register f (cancelling_digit n) s1).
assert (P2:register_value s2 "pr" oldp) by (unfold s2,s1;slot Sep).
rewrite (assign_then _ _ _ _ _ _ P2 (product_value s2 (reg f) (literal 3632069959) _ _ (write_same _ _ _) eq_refl (Lo _) ltac:(vm_compute;reflexivity))).
change (cancelling_digit n*3632069959) with (correction_product n).
set (s3:=write_register "pr" (correction_product n) s2).
assert (D3:register_value s3 "dg" (low_digit n)) by (unfold s3,s2,s1;slot Sep).
assert (S3:register_value s3 "col2" old2) by (unfold s3,s2,s1;slot Sep).
rewrite (assign_then _ _ _ _ _ _ S3 (sum_value s3 (reg "dg") _ _ _ D3 (low_value s3 (reg "pr") _ (write_same _ _ _) Pfit) (Lo _) (Lo _))).
set (s4:=write_register "col2" (low_digit n+low_digit(correction_product n)) s3).
assert (N4:register_value s4 "col" n) by (unfold s4,s3,s2,s1;slot Sep).
assert (H4:register_value s4 "H" h) by (unfold s4,s3,s2,s1;slot Sep).
assert (C4:register_value s4 "c" carry) by (unfold s4,s3,s2,s1;slot Sep).
assert (P4:register_value s4 "pr" (correction_product n)) by (unfold s4,s3;slot Sep).
rewrite (assign_then _ _ _ _ _ _ C4 (sum_four_value s4 _ (reg "H") _ _ _ h _ _ (high_value s4 (reg "col") _ N4 Fits) H4
(high_value s4 (reg "col2") _ (write_same _ _ _) Sfit) (high_value s4 (reg "pr") _ P4 Pfit)));reflexivity.
Qed.
Definition high_state {F} (s:state 64 F) key l h carry :=
write_register "c" (carry_high l h carry) (write_register key (low_digit(l+carry)) s).
Theorem finish_high_run {F} (s:state 64 F) k l h carry old tail :
(8<=k<15)%nat -> l<=15*(base32-1) -> h<=15*(base32-1) -> carry<32*base32 ->
register_value s "col" (l+carry) -> register_value s "H" h -> register_value s "c" carry ->
register_value s (digit_name outputs (k-8)) old ->
evaluate(List.fold_right (@Seq 64) tail (finish_high k),s)=
evaluate(tail,high_state s (digit_name outputs (k-8)) l h carry).
Proof.
intros K L H C Col HH CC Old;pose proof(output_separate k K) as Sep.
set (out:=digit_name outputs (k-8)) in *;destruct (carry_register_bounds l h carry L H C) as (Fits & _).
cbn [finish_high List.fold_right];fold out.
rewrite (assign_then _ _ _ _ _ _ Old (low_value s (reg "col") _ Col Fits)).
set (u:=write_register out (low_digit(l+carry)) s).
assert (Cu:register_value u "c" carry) by (unfold u;slot Sep).
assert (Nu:register_value u "col" (l+carry)) by (unfold u;slot Sep).
assert (Hu:register_value u "H" h) by (unfold u;slot Sep).
assert (Div:high_digit(l+carry)<base32*base32) by (apply N.div_lt_upper_bound;[discriminate|unfold base32 in *;lia]).
rewrite (assign_then _ _ _ _ _ _ Cu (sum_value u _ (reg "H") _ _ (high_value u (reg "col") _ Nu Fits) Hu Div ltac:(unfold base32 in *;lia)));reflexivity.
Qed.
Definition reset_column {F} (s:state 64 F):=write_register "H" 0 (write_register "L" 0 s).
Lemma reset_column_run {F} (s:state 64 F) l h tail : register_value s "L" l -> register_value s "H" h ->
evaluate(List.fold_right (@Seq 64) tail [assign "L" (literal 0);assign "H" (literal 0)],s)=evaluate(tail,reset_column s).
Proof.
intros L H;cbn [List.fold_right];rewrite (assign_then _ _ (literal 0) _ 0 _ L eq_refl).
assert (U:register_value (write_register "L" 0 s) "H" h) by (apply write_other;[discriminate|exact H]).
rewrite (assign_then _ _ (literal 0) _ 0 _ U eq_refl);reflexivity.
Qed.
End Qz14c.

Module Qz14d.
Import Base.
Import Qz13c Qz13d.
Open Scope N_scope.
Definition digit_sum (ds:list N):=List.fold_right (fun d n=>d+base32*n) 0 ds.
Definition natural_diagonal (col:nat) (eligible:nat->nat->bool) (term:nat->nat->N):=
List.flat_map (fun i=>let j:=(col-i)%nat in if (Nat.leb i col && Nat.ltb j 8 && eligible i j)%bool then [term i j] else []) (List.seq 0 8).
Definition number_products (a b m:list N) (col:nat) :=
natural_diagonal col (fun _ _=>true) (fun i j=>List.nth i a 0 * List.nth j b 0) ++
natural_diagonal col (fun _ j=>negb(Nat.eqb j 0)) (fun i j=>List.nth i m 0 * List.nth j bn_digits 0).
Definition full_column a b m col :=
List.fold_right N.add 0 (number_products a b m col) +
(if Nat.ltb col 8 then List.nth col m 0*3632069959 else 0).
Lemma expand_columns a b m : List.length a=8%nat -> List.length b=8%nat -> List.length m=8%nat ->
digit_sum (List.map (full_column a b m) (List.seq 0 15))=digit_sum a*digit_sum b+digit_sum m*bn_prime.
Proof.
intros A B M.
Ltac eight ds len:=do 8 (let d:=fresh "digit" in destruct ds as [|d ds];[discriminate len|]);destruct ds;[|discriminate len];clear len.
eight a A;eight b B;eight m M.
cbv [digit_sum full_column number_products natural_diagonal bn_prime bn_digits List.map List.nth List.seq List.flat_map List.fold_right List.app Nat.sub Nat.ltb Nat.leb Nat.eqb negb andb].
ring.
Qed.
(** A low column emits zero and the upper columns emit seven digits followed by the final carry. *)
Inductive carry_trace : list N -> list N -> N -> N -> Prop :=
| trace_done c : carry_trace [] [] c c
| trace_digit col digit cols digits c next final :
col+c=digit+base32*next -> carry_trace cols digits next final ->
carry_trace (col::cols) (digit::digits) c final.
Lemma carry_trace_balance cols ds c final : carry_trace cols ds c final ->
digit_sum cols+c=digit_sum ds+base32^(N.of_nat(List.length ds))*final.
Proof.
intro H;induction H.
- cbn [digit_sum List.fold_right List.length N.of_nat N.pow];lia.
- change (col+base32*digit_sum cols+c=digit+base32*digit_sum digits+base32^N.of_nat(S(List.length digits))*final).
rewrite Nat2N.inj_succ,N.pow_succ_r';nia.
Qed.
Lemma full_montgomery_balance a b m outputs final :
List.length a=8%nat -> List.length b=8%nat -> List.length m=8%nat -> List.length outputs=7%nat ->
carry_trace (List.map (full_column a b m) (List.seq 0 15)) (List.repeat 0 8 ++ outputs) 0 final ->
digit_sum a*digit_sum b+digit_sum m*bn_prime=(base32^8)*(digit_sum outputs+base32^7*final).
Proof.
intros A B M U T;pose proof(carry_trace_balance _ _ _ _ T) as H.
rewrite (expand_columns _ _ _ A B M),N.add_0_r,List.length_app,U in H.
change (digit_sum a*digit_sum b+digit_sum m*bn_prime=
0+base32*(0+base32*(0+base32*(0+base32*(0+base32*(0+base32*(0+base32*(0+base32*digit_sum outputs)))))))+base32^15*final) in H.
rewrite H;change (base32^15) with 3121748550315992231381597229793166305748598142664971150859156959625371738819765620120306103063491971159826931121406622895447975679288285306290176. change (base32^8) with 115792089237316195423570985008687907853269984665640564039457584007913129639936. change (base32^7) with 26959946667150639794667015087019630673637144422540572481103610249216. change base32 with 4294967296;ring.
Qed.
Definition column_transition a b m k carry :=
let '(l,h):=column_parts(number_products a b m k) in
if Nat.ltb k 8 then (cancelling_digit(l+carry),0,carry_low l h carry)
else (0,low_digit(l+carry),carry_high l h carry).
Lemma transition_balance a b m k carry f d next :
column_transition a b m k carry=(f,d,next) ->
(Nat.ltb k 8=true -> List.nth k m 0=f) ->
full_column a b m k+carry=d+base32*next.
Proof.
unfold column_transition,full_column;pose proof(column_parts_balance (number_products a b m k)) as Parts;
destruct (column_parts _) as [l h];rewrite Parts.
destruct (Nat.ltb k 8) eqn:K;intros [= <- <- <-] Factor.
- rewrite (Factor eq_refl);pose proof(low_column_balance l h carry);unfold correction_product in H;lia.
- rewrite N.add_0_r;apply high_column_balance.
Qed.
Definition montgomery_radix:=base32^8.
Definition canonical_reduce x:=if x <? bn_prime then x else x-bn_prime.
Theorem normalized_product a b m u :
a<bn_prime -> b<bn_prime -> m<montgomery_radix ->
a*b+m*bn_prime=montgomery_radix*u ->
canonical_reduce u<bn_prime /\
(montgomery_radix*canonical_reduce u) mod bn_prime=(a*b) mod bn_prime.
Proof.
intros A B M Eq.
assert (P:bn_prime<montgomery_radix) by (vm_compute;reflexivity).
assert (U:u<2*bn_prime).
{ assert (a*b<bn_prime*bn_prime) by (apply N.mul_lt_mono;assumption).
assert (m*bn_prime<montgomery_radix*bn_prime) by (apply N.mul_lt_mono_pos_r;[vm_compute;reflexivity|exact M]).
assert (bn_prime*bn_prime<=montgomery_radix*bn_prime) by (apply N.mul_le_mono_r;lia).
nia. }
pose proof (f_equal (fun n=>n mod bn_prime) Eq) as Cong;cbn beta in Cong;rewrite N.Div0.mod_add in Cong.
unfold canonical_reduce;destruct (N.ltb_spec u bn_prime) as [Lt|Ge];[auto|].
split;[lia|];replace (montgomery_radix*u) with (montgomery_radix*(u-bn_prime)+montgomery_radix*bn_prime) in Cong by nia.
rewrite N.Div0.mod_add in Cong;auto.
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
Import asm.
Import Qz13c Qz13d Qzb Qz14a.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz14b Qz14c.
Definition product_temps:=["pr";"L";"H"].
Definition preserves_inputs {F} (s u:state 64 F):=forall name n,~List.In name product_temps ->
register_value s name n -> register_value u name n.
Definition stable_operand {F} (s:state 64 F) (e:exp 64) n:=forall u,preserves_inputs s u -> eval u e=Some(ValWord(n2w n)).
Lemma stable_reg {F} (s:state 64 F) name n:~List.In name product_temps -> register_value s name n -> stable_operand s (reg name) n.
Proof. intros Sep V u P;apply (P name n Sep V). Qed.


Lemma product_preserves {F} (s:state 64 F) p l h : preserves_inputs s (product_state s p l h).
Proof. intros name n Sep V;unfold product_state;do 3 (apply write_other;[intro Eq;apply Sep;injection Eq as <-;unfold product_temps;cbn [List.In];tauto|]);exact V. Qed.
Definition term_matches {F} (s:state 64 F) (xy:exp 64*exp 64) p:=
exists a b,p=a*b /\ a<base32 /\ b<base32 /\ stable_operand s (fst xy) a /\ stable_operand s (snd xy) b.
Definition product_code (terms:list(exp 64*exp 64)):=List.flat_map (fun xy=>add_product (fst xy) (snd xy)) terms.
Lemma matches_preserved {F} (s u:state 64 F) terms ps:preserves_inputs s u ->
List.Forall2 (term_matches s) terms ps -> List.Forall2 (term_matches u) terms ps.
Proof.
intros P H;induction H as [|xy p terms ps (a & b & -> & A & B & X & Y) R IH];constructor;[|exact IH].
exists a,b;repeat split;try assumption.
all:intros t T;first [apply X|apply Y];intros k n Sep V;apply T;[exact Sep|apply P;assumption].
Qed.
Theorem product_row_run {F} (s:state 64 F) terms ps l h old :
List.Forall2 (term_matches s) terms ps ->
l+N.of_nat(List.length ps)*(base32-1)<base32*base32 ->
h+N.of_nat(List.length ps)*(base32-1)<base32*base32 ->
register_value s "L" l -> register_value s "H" h -> register_value s "pr" old ->
let '(dl,dh):=column_parts ps in exists u pr,
register_value u "L" (l+dl) /\ register_value u "H" (h+dh) /\ register_value u "pr" pr /\
preserves_inputs s u /\ forall tail,evaluate(List.fold_right (@Seq 64) tail (product_code terms),s)=evaluate(tail,u).
Proof.
revert s ps l h old;induction terms as [|[x y] terms IH];intros s ps l h old H Lcap Hcap Lv Hv Pv.
- inversion H;subst;cbn [column_parts];rewrite !N.add_0_r;exists s,old;repeat split;try assumption;try reflexivity;intros k n Sep;auto.
- inversion H as [|xy p ts rest Match M];subst.
destruct Match as (a & b & -> & A & B & X & Y).
cbn [fst snd] in X,Y.
cbn [List.length] in Lcap,Hcap;rewrite Nat2N.inj_succ in Lcap,Hcap.
assert (Fits:a*b<base32*base32) by (apply N.mul_lt_mono;assumption).
assert (LB:low_digit(a*b)<base32) by apply low_digit_bound.
assert (HB:high_digit(a*b)<base32) by (apply N.div_lt_upper_bound;[discriminate|exact Fits]).
set (u:=product_state s (a*b) l h);assert (P:preserves_inputs s u) by apply product_preserves.
assert (PL:register_value u "L" (l+low_digit(a*b))) by (unfold u,product_state;apply write_other;[discriminate|apply write_same]).
assert (PH:register_value u "H" (h+high_digit(a*b))) by apply write_same.
assert (PP:register_value u "pr" (a*b)) by (unfold u,product_state;do 2 (apply write_other;[discriminate|]);apply write_same).
pose proof(IH u rest (l+low_digit(a*b)) (h+high_digit(a*b)) (a*b) (matches_preserved s u terms rest P M) ltac:(unfold base32 in *;lia) ltac:(unfold base32 in *;lia) PL PH PP) as Tail.
cbn [column_parts];destruct (column_parts rest) as [dl dh];destruct Tail as (z & pr & ZL & ZH & ZP & Keep & Run).
exists z,pr;rewrite !N.add_assoc;repeat split;try assumption.
+ intros key n Sep V;apply Keep;[exact Sep|apply P;assumption].
+ intro tail;unfold product_code;cbn [List.flat_map fst snd];rewrite List.fold_right_app.
rewrite (@add_product_run F s x y a b old l h _ (X s ltac:(intros k n Sep V;exact V)) (Y s ltac:(intros k n Sep V;exact V)) A B ltac:(unfold base32 in *;lia) ltac:(unfold base32 in *;lia) Pv Lv Hv).
apply Run.
Qed.
End Qz14e.

Module Qz14f.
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
Import Qz14b Qz14c.
Import Qz14d Qz14e.
Definition index_pairs col (eligible:nat->nat->bool):=
List.flat_map (fun i=>let j:=(col-i)%nat in if (Nat.leb i col && Nat.ltb j 8 && eligible i j)%bool then [(i,j)] else []) (List.seq 0 8).
Definition operand_pairs col:=
List.map (fun ij=>let '(i,j):=ij in (reg(digit_name input_a i),reg(digit_name input_b j))) (index_pairs col (fun _ _=>true)) ++
List.map (fun ij=>let '(i,j):=ij in (reg(digit_name factors i),literal(List.nth j bn_digits 0))) (index_pairs col (fun _ j=>negb(Nat.eqb j 0))).
Lemma checked_product_code k : (k<15)%nat -> products_at k++corrections_at k=product_code(operand_pairs k).
Proof. intros K;do 15 (destruct k as [|k];[reflexivity|]);lia. Qed.
Lemma natural_pairs k eligible term : natural_diagonal k eligible term=
List.map (fun ij=>term (fst ij) (snd ij)) (index_pairs k eligible).
Proof.
unfold natural_diagonal,index_pairs;generalize (List.seq 0 8);intros ids;induction ids as [|i ids IH];[reflexivity|].
cbn [List.flat_map];rewrite IH;destruct (_ && _)%bool;reflexivity.
Qed.
Lemma indices_in_column k eligible i j :
List.In (i,j) (index_pairs k eligible) -> (i<8 /\ j<8 /\ i+j=k)%nat /\ eligible i j=true.
Proof.
unfold index_pairs;intros I;apply List.in_flat_map in I as (x & X & In);apply List.in_seq in X;cbn beta zeta in In.
destruct (Nat.leb x k && Nat.ltb (k-x) 8 && eligible x (k-x)%nat)%bool eqn:G;[|contradiction].
destruct In as [Eq|[]];injection Eq as <- <-;apply Bool.andb_true_iff in G as [G H];apply Bool.andb_true_iff in G as [G J].
apply Nat.leb_le in G;apply Nat.ltb_lt in J;split;[lia|exact H].
Qed.
Definition live_digits {F} (s:state 64 F) keys digits used:=forall i,(i<used)%nat ->
register_value s (digit_name keys i) (List.nth i digits 0) /\ List.nth i digits 0<base32.
Lemma input_separation k : (k<8)%nat -> ~List.In (digit_name input_a k) product_temps /\
~List.In (digit_name input_b k) product_temps /\ ~List.In (digit_name factors k) product_temps.
Proof.
intro K;do 8 (destruct k as [|k];[vm_compute;intuition discriminate|]);lia.
Qed.
Lemma map_matches {A B C:Type} (xs:list A) (f:A->B) (g:A->C) (rel:B->C->Prop):
(forall x,List.In x xs -> rel (f x) (g x)) -> List.Forall2 rel (List.map f xs) (List.map g xs).
Proof.
induction xs;intros P;constructor;[apply P;left;reflexivity|apply IHxs;intros x X;apply P;right;exact X].
Qed.
Lemma checked_operands {F} (s:state 64 F) k a b m :
live_digits s input_a a 8 -> live_digits s input_b b 8 -> live_digits s factors m (Nat.min k 8) ->
List.Forall2 (term_matches s) (operand_pairs k) (number_products a b m k).
Proof.
intros A B M;unfold operand_pairs,number_products;rewrite !natural_pairs;apply List.Forall2_app;apply map_matches;intros [i j] I;
destruct (indices_in_column _ _ _ _ I) as [(Li & Lj & Sum) E];cbn [fst snd].
- destruct (A i Li) as [Ai As];destruct (B j Lj) as [Bj Bs];exists (List.nth i a 0),(List.nth j b 0);repeat split;try assumption.
+ apply stable_reg;[exact (proj1 (input_separation i Li))|exact Ai].
+ apply stable_reg;[exact (proj1 (proj2 (input_separation j Lj)))|exact Bj].
- apply Bool.negb_true_iff,Nat.eqb_neq in E;destruct (M i ltac:(lia)) as [Mi Ms].
assert (P:List.nth j bn_digits 0<base32) by (do 8 (destruct j as [|j];[vm_compute;reflexivity|]);lia).
exists (List.nth i m 0),(List.nth j bn_digits 0);repeat split;try assumption.
+ apply stable_reg;[exact (proj2 (proj2 (input_separation i Li)))|exact Mi].
Qed.
Lemma row_size a b m k : (k<15)%nat -> (List.length(number_products a b m k)<=15)%nat.
Proof.
intros K;unfold number_products;rewrite !natural_pairs,List.length_app,!List.length_map.
do 15 (destruct k as [|k];[vm_compute;lia|]);lia.
Qed.
Theorem guest_product_row {F} (s:state 64 F) k a b m old :
(k<15)%nat -> live_digits s input_a a 8 -> live_digits s input_b b 8 -> live_digits s factors m (Nat.min k 8) ->
register_value s "L" 0 -> register_value s "H" 0 -> register_value s "pr" old ->
let '(l,h):=column_parts(number_products a b m k) in exists u pr,
register_value u "L" l /\ register_value u "H" h /\ register_value u "pr" pr /\ preserves_inputs s u /\
forall tail,evaluate(List.fold_right (@Seq 64) tail (products_at k++corrections_at k),s)=evaluate(tail,u).
Proof.
intros K A B M L H P;rewrite (checked_product_code k K).
pose proof(row_size a b m k K) as Size.
assert (Fits:0+N.of_nat(List.length(number_products a b m k))*(base32-1)<base32*base32) by (unfold base32;lia).
exact (product_row_run s _ _ 0 0 old (checked_operands s k a b m A B M) Fits Fits L H P).
Qed.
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
Import asm.
Import Qz13c Qz13d Qzb Qz14a.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz14b Qz14c.
Import Qz14d Qz14e.
Import Qz14f.
Definition result_key k:=if Nat.ltb k 8 then digit_name factors k else digit_name outputs (k-8).
Definition column_names:=temporary_names++factors++outputs.
Definition ready {F} (s:state 64 F):=forall key,List.In key column_names -> exists n, register_value s key n.
Lemma ready_write {F} (s:state 64 F) k n : ready s -> ready(write_register k n s).
Proof.
intros R key I;destruct (decide(strlit k=strlit key)) as [Eq|Sep].
- injection Eq as ->;exists n;apply write_same.
- destruct (R _ I) as [v V];exists v;apply write_other;assumption.
Qed.
Lemma ready_row {F} (s u:state 64 F) l h pr:ready s -> preserves_inputs s u ->
register_value u "L" l -> register_value u "H" h -> register_value u "pr" pr -> ready u.
Proof.
intros R P L H Pr k I;destruct (in_dec (fun a b:string=>decide(a=b)) k product_temps) as [T|T].
- destruct T as [<-|[<-|[<-|[]]]];eauto.
- destruct (R k I) as [v V];exists v;exact (P k v T V).
Qed.
Lemma result_declared k : (k<15)%nat -> List.In (result_key k) column_names.
Proof. intros K;do 15 (destruct k as [|k];[unfold result_key,column_names,temporary_names,outputs,factors,digit_name;cbn;tauto|]);lia. Qed.
Definition preserves_column {F} (s u:state 64 F) k:=forall name n,
~List.In name temporary_names -> strlit (result_key k)<>strlit name ->
register_value s name n -> register_value u name n.
Lemma products_small {F} (s:state 64 F) ts ps:List.Forall2 (term_matches s) ts ps ->
List.Forall (fun p=>p<base32*base32) ps.
Proof. intros R;induction R as [|xy p ts ps (a & b & -> & A & B & _) R IH];constructor;[apply N.mul_lt_mono;assumption|exact IH]. Qed.
Definition run_list {F} (s u:state 64 F) (ops:list(prog 64)):=forall tail,evaluate(List.fold_right (@Seq 64) tail ops,s)=evaluate(tail,u).
Definition column_exit {F} (s u:state 64 F) k digit carry:=
ready u /\ register_value u "L" 0 /\ register_value u "H" 0 /\ register_value u "c" carry /\
register_value u (result_key k) digit /\ preserves_column s u k.
Ltac declared := unfold column_names,temporary_names;cbn [List.app List.In];tauto.
Ltac preserve_named Nkey := repeat first [assumption|apply write_other;[first [assumption|let E:=fresh in intro E;injection E as <-;apply Nkey;unfold temporary_names;cbn [List.In];tauto]|]].
Lemma column_end {F} (s:state 64 F) k l h carry :
(k<15)%nat -> l<=15*(base32-1) -> h<=15*(base32-1) -> carry<32*base32 ->
ready s -> register_value s "L" l -> register_value s "H" h -> register_value s "c" carry ->
let low:=Nat.ltb k 8 in let digit:=if low then cancelling_digit(l+carry) else low_digit(l+carry) in
let next:=if low then carry_low l h carry else carry_high l h carry in
exists u,column_exit s u k digit next /\
run_list s u ([assign "col" (Op Add [reg "L";reg "c"])]++
(if low then finish_low k else finish_high k)++[assign "L" (literal 0);assign "H" (literal 0)]).
Proof.
intros K L H C R Lv Hv Cv low digit next.
destruct (R "col" ltac:(declared)) as [old Old].
set (mid:=write_register "col" (l+carry) s).
assert (MC:register_value mid "col" (l+carry)) by apply write_same.
assert (MH:register_value mid "H" h) by (apply write_other;[discriminate|exact Hv]).
assert (Mcarry:register_value mid "c" carry) by (apply write_other;[discriminate|exact Cv]).
assert (Rm:ready mid) by (apply ready_write,R).
destruct (Rm (result_key k) (result_declared _ K)) as [o O].
unfold result_key in O;unfold digit,next,low;destruct (Nat.ltb_spec k 8) as [Below|Above].
- assert (Case:Nat.ltb k 8=true) by (apply Nat.ltb_lt;lia).
set (f:=digit_name factors k) in *;pose proof(factor_separate k Below) as Sep;fold f in Sep.
destruct (Rm "pr" ltac:(declared)) as [pr Pr];destruct (Rm "dg" ltac:(declared)) as [dg Dg];destruct (Rm "col2" ltac:(declared)) as [n2 S2].
set (z:=low_state mid f l h carry);exists (reset_column z).
assert (ZL:register_value z "L" l) by (unfold z,low_state,mid;slot Sep).
assert (ZH:register_value z "H" h) by (unfold z,low_state,mid;slot Sep).
split.
+ unfold column_exit,result_key;rewrite Case;fold f;split;[unfold reset_column,z,low_state;repeat apply ready_write;exact R|].
repeat split;try solve [unfold reset_column,z,low_state;slot Sep].
intros name n Nkey Diff V;unfold result_key in Diff;rewrite Case in Diff;fold f in Diff;unfold reset_column,z,low_state,mid;preserve_named Nkey.
+ intro tail;cbn [List.app List.fold_right];rewrite (assign_then _ _ _ _ _ _ Old (sum_value s (reg "L") (reg "c") _ _ Lv Cv ltac:(unfold base32 in *;lia) ltac:(unfold base32 in *;lia))).
fold mid;rewrite List.fold_right_app,(finish_low_run mid k l h carry o pr dg n2 _ Below L H C MC MH Mcarry Pr Dg S2 O).
exact (reset_column_run z l h tail ZL ZH).
- assert (Case:Nat.ltb k 8=false) by (apply Nat.ltb_ge;lia).
set (f:=digit_name outputs (k-8)) in *;pose proof(output_separate k ltac:(lia)) as Sep;fold f in Sep.
set (z:=high_state mid f l h carry);exists (reset_column z).
assert (ZL:register_value z "L" l) by (unfold z,high_state,mid;slot Sep).
assert (ZH:register_value z "H" h) by (unfold z,high_state,mid;slot Sep).
split.
+ unfold column_exit,result_key;rewrite Case;fold f;split;[unfold reset_column,z,high_state;repeat apply ready_write;exact R|].
repeat split;try solve [unfold reset_column,z,high_state;slot Sep].
intros name n Nkey Diff V;unfold result_key in Diff;rewrite Case in Diff;fold f in Diff;unfold reset_column,z,high_state,mid;preserve_named Nkey.
+ intro tail;cbn [List.app List.fold_right];rewrite (assign_then _ _ _ _ _ _ Old (sum_value s (reg "L") (reg "c") _ _ Lv Cv ltac:(unfold base32 in *;lia) ltac:(unfold base32 in *;lia))).
fold mid;rewrite List.fold_right_app,(finish_high_run mid k l h carry o _ ltac:(lia) L H C MC MH Mcarry O).
exact (reset_column_run z l h tail ZL ZH).
Qed.
Lemma not_product_temp name:~List.In name temporary_names -> ~List.In name product_temps.
Proof. unfold temporary_names,product_temps;cbn [List.In];tauto. Qed.
Theorem guest_column {F} (s:state 64 F) k a b m carry :
(k<15)%nat -> live_digits s input_a a 8 -> live_digits s input_b b 8 -> live_digits s factors m (Nat.min k 8) ->
ready s -> register_value s "L" 0 -> register_value s "H" 0 -> register_value s "c" carry -> carry<32*base32 ->
let '(f,d,next):=column_transition a b m k carry in exists t,
column_exit s t k (if Nat.ltb k 8 then f else d) next /\ next<32*base32 /\
(if Nat.ltb k 8 then f else d)<base32 /\ run_list s t (column_code k).
Proof.
intros K A B M R Lv Hv C Small;destruct (R "pr" ltac:(declared)) as [old Old].
pose proof(guest_product_row s k a b m old K A B M Lv Hv Old) as Row.
pose proof(column_parts_bounds _ (products_small s _ _ (checked_operands s k a b m A B M))) as Bounds.
unfold column_transition;destruct (column_parts _) as [l h].
destruct Row as (u & pr & UL & UH & UP & Keep & Run);destruct Bounds as [L H].
pose proof(row_size a b m k K) as Size.
assert (Lmax:l<=15*(base32-1)) by (unfold base32 in *;lia).
assert (Hmax:h<=15*(base32-1)) by (unfold base32 in *;lia).
assert (Cu:register_value u "c" carry) by (apply Keep;[unfold product_temps;cbn [List.In];intuition discriminate|exact C]).
destruct (column_end u k l h carry K Lmax Hmax Small (ready_row s u l h pr R Keep UL UH UP) UL UH Cu) as (t & Exit & End).
destruct Exit as (Ready & Lt & Ht & Ct & Digit & Frame).
destruct (carry_register_bounds l h carry Lmax Hmax Small) as (_ & _ & _ & Lo & Hi).
assert (Both:run_list s t (column_code k)).
{ intro tail;unfold column_code;rewrite List.fold_right_app,List.fold_right_app.
pose proof(Run (List.fold_right (@Seq 64) tail
([assign "col" (Op Add [reg "L";reg "c"])]++(if Nat.ltb k 8 then finish_low k else finish_high k)++[assign "L" (literal 0);assign "H" (literal 0)]))) as Start.
rewrite List.fold_right_app in Start;rewrite Start;apply End. }
assert (Protect:preserves_column s t k) by (intros key n X Y V;apply Frame;[exact X|exact Y|apply Keep;[apply not_product_temp,X|exact V]]).
destruct (Nat.ltb k 8);exists t;unfold column_exit;repeat split;try assumption;apply low_digit_bound.
Qed.
End Qz150.

Module Qz151.
Import Base.
Import Qz13c Qz13d Qz14d.
Open Scope N_scope.
Fixpoint lower_columns a b (k count:nat) (prefix:list N) carry : list N*N :=
match count with O=>(prefix,carry) | S more=>
let '(l,h):=column_parts(number_products a b prefix k) in
lower_columns a b (S k) more (prefix++[cancelling_digit(l+carry)]) (carry_low l h carry) end.
Fixpoint upper_columns a b m (k count:nat) carry : list N*N :=
match count with O=>([],carry) | S more=>
let '(l,h):=column_parts(number_products a b m k) in
let '(digits,last):=upper_columns a b m (S k) more (carry_high l h carry) in
(low_digit(l+carry)::digits,last) end.
Lemma products_extend a b prefix k more : List.length prefix=k ->
number_products a b (prefix++more) k=number_products a b prefix k.
Proof.
intro Len;unfold number_products;f_equal;unfold natural_diagonal.
apply List.flat_map_ext;intros i.
destruct (Nat.leb i k && Nat.ltb (k-i) 8 && negb(Nat.eqb (k-i) 0))%bool eqn:Take;[|reflexivity].
apply Bool.andb_true_iff in Take as [_ P];apply Bool.negb_true_iff,Nat.eqb_neq in P.
rewrite List.app_nth1 by lia;reflexivity.
Qed.
Lemma lower_trace a b count k prefix carry m final :
List.length prefix=k -> (k+count<=8)%nat ->
lower_columns a b k count prefix carry=(m,final) ->
exists suffix,m=prefix++suffix /\ List.length suffix=count /\ List.Forall (fun x=>x<base32) suffix /\
carry_trace (List.map (full_column a b m) (List.seq k count)) (List.repeat 0 count) carry final.
Proof.
revert k prefix carry;induction count as [|count IH];intros k prefix carry Len Bound E.
- injection E as -> ->;exists [];rewrite List.app_nil_r;repeat split;constructor.
- cbn [lower_columns] in E;destruct (column_parts(number_products a b prefix k)) as [l h] eqn:Parts.
set (f:=cancelling_digit(l+carry)) in *.
destruct (IH (S k) (prefix++[f]) (carry_low l h carry) ltac:(rewrite List.length_app,Len;cbn;lia) ltac:(lia) E)
as (rest & M & Size & Small & Tail).
assert (Eq:m=prefix++(f::rest)) by (rewrite M,<-List.app_assoc;reflexivity).
exists (f::rest);split;[exact Eq|];split;[cbn;congruence|];split.
+ constructor;[apply low_digit_bound|exact Small].
+ cbn [List.seq List.map List.repeat];eapply trace_digit;[|exact Tail].
eapply (transition_balance a b m k carry f 0 (carry_low l h carry)).
* unfold column_transition;rewrite Eq,products_extend by exact Len;rewrite Parts.
assert (K:Nat.ltb k 8=true) by (apply Nat.ltb_lt;lia);rewrite K;reflexivity.
* intros _;rewrite Eq,List.app_nth2 by lia;replace (k-List.length prefix)%nat with O by lia;reflexivity.
Qed.
Lemma upper_trace a b m count k carry ds final :
(8<=k)%nat -> upper_columns a b m k count carry=(ds,final) ->
List.length ds=count /\ carry_trace (List.map (full_column a b m) (List.seq k count)) ds carry final.
Proof.
revert k carry ds final;induction count as [|count IH];intros k carry ds final Bound E.
- injection E as <- <-;split;[reflexivity|constructor].
- cbn [upper_columns] in E;destruct (column_parts(number_products a b m k)) as [l h] eqn:P.
destruct (upper_columns a b m (S k) count (carry_high l h carry)) as [tail last] eqn:T;injection E as <- <-.
destruct (IH (S k) (carry_high l h carry) tail last ltac:(lia) T) as [Len Trace];split;[cbn;congruence|].
cbn [List.seq List.map];eapply trace_digit;[|exact Trace].
eapply (transition_balance a b m k carry 0);assert (K:Nat.ltb k 8=false) by (apply Nat.ltb_ge;lia).
+ unfold column_transition;rewrite P,K;reflexivity.
+ congruence.
Qed.
Lemma trace_append a b c d x y z : carry_trace a b x y -> carry_trace c d y z -> carry_trace (a++c) (b++d) x z.
Proof. intros H;induction H;intros T;[exact T|cbn;econstructor;eauto]. Qed.
Lemma digits_below_radix ds : List.Forall (fun x=>x<base32) ds -> digit_sum ds<base32^N.of_nat(List.length ds).
Proof. intros H;induction H;[reflexivity|];change (x+base32*digit_sum l<base32^N.of_nat(S(List.length l)));rewrite Nat2N.inj_succ,N.pow_succ_r';unfold base32 in *;lia. Qed.
Definition montgomery_product a b :=
let '(m,c):=lower_columns a b 0 8 [] 0 in let '(ds,last):=upper_columns a b m 8 7 c in
canonical_reduce(digit_sum ds+base32^7*last).
Theorem montgomery_product_correct a b :
List.length a=8%nat -> List.length b=8%nat -> digit_sum a<bn_prime -> digit_sum b<bn_prime ->
montgomery_product a b<bn_prime /\
(montgomery_radix*montgomery_product a b) mod bn_prime=(digit_sum a*digit_sum b) mod bn_prime.
Proof.
intros A B Ra Rb;unfold montgomery_product.
destruct (lower_columns a b 0 8 [] 0) as [m c] eqn:L;
destruct (upper_columns a b m 8 7 c) as [ds last] eqn:U.
destruct (lower_trace a b 8 0 [] 0 m c eq_refl ltac:(lia) L) as (suffix & -> & Size & Small & T).
destruct (upper_trace a b ([]++suffix) 7 8 c ds last ltac:(lia) U) as [Len Trace].
apply (normalized_product _ _ (digit_sum suffix) _ Ra Rb).
- pose proof(digits_below_radix _ Small) as Bound;rewrite Size in Bound;exact Bound.
- eapply (full_montgomery_balance _ _ suffix _ _ A B Size Len).
change (List.seq 0 15) with (List.seq 0 8++List.seq 8 7);rewrite List.map_app;eapply trace_append;[exact T|exact Trace].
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
Import asm.
Import Qz13c Qz13d Qzb Qz14a.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz14b Qz14c.
Import Qz14d Qz14e.
Import Qz14f.
Import Qz150 Qz151.
Definition produced:=factors++outputs.
Definition past_names k:=List.firstn k produced.
Definition protected_names k:=input_a++input_b++past_names k.
Definition protected_ok k :=
List.forallb (fun name=>negb(existsb (fun temp=>bool_decide(name=temp)) temporary_names) &&
negb(bool_decide(strlit(result_key k)=strlit name))) (protected_names k).
Lemma protected_columns : List.forallb protected_ok (List.seq 0 15)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma keep_name {F} (s u:state 64 F) k digit carry name n :
(k<15)%nat -> List.In name (protected_names k) -> column_exit s u k digit carry ->
register_value s name n -> register_value u name n.
Proof.
intros K I (_ & _ & _ & _ & _ & Frame);apply Frame.
all:pose proof protected_columns as H;apply List.forallb_forall with (x:=k) in H;[|apply List.in_seq;lia];
unfold protected_ok in H;apply List.forallb_forall with (x:=name) in H;[|exact I];apply Bool.andb_true_iff in H as [T D].
- intro Bad;apply Bool.negb_true_iff in T.
assert (X:existsb (fun temp=>bool_decide(name=temp)) temporary_names=true) by (apply List.existsb_exists;exists name;split;[exact Bad|apply bool_decide_spec;reflexivity]);congruence.
- intro Eq;apply Bool.negb_true_iff in D;apply (proj2 (bool_decide_spec _)) in Eq;congruence.
Qed.
Lemma name_in ks i:(i<List.length ks)%nat -> List.In (digit_name ks i) ks.
Proof. intros H;apply List.nth_In,H. Qed.
Definition entry_registers {F} (s:state 64 F) a b carry:=
ready s /\ register_value s "L" 0 /\ register_value s "H" 0 /\ register_value s "c" carry /\ carry<32*base32 /\
live_digits s input_a a 8 /\ live_digits s input_b b 8.
Lemma entry_next {F} (s u:state 64 F) a b k digit carry old :
(k<15)%nat -> entry_registers s a b old -> column_exit s u k digit carry -> carry<32*base32 ->
entry_registers u a b carry.
Proof.
intros K (_ & _ & _ & _ & _ & A & B) Exit Small;pose proof Exit as (R & L & H & C & D & Frame).
split;[exact R|];split;[exact L|];split;[exact H|];split;[exact C|];split;[exact Small|].
split;intros i I;[destruct (A i I) as [V S]|destruct (B i I) as [V S]];split;try assumption.
all:eapply (keep_name s u k digit carry);[exact K| |exact Exit|exact V].
- unfold protected_names;apply List.in_or_app;left;apply name_in;exact I.
- unfold protected_names;apply List.in_or_app;right;apply List.in_or_app;left;apply name_in;exact I.
Qed.
Lemma nth_prefix {A} (xs:list A) i k d:(i<k)%nat -> List.nth i (List.firstn k xs) d=List.nth i xs d.
Proof. revert xs i;induction k;intros xs i H;[lia|];destruct xs,i;try reflexivity;cbn;apply IHk;lia. Qed.
Lemma factor_past k i : (i<k /\ i<8)%nat -> List.In (digit_name factors i) (protected_names k).
Proof.
intros [Lt I];unfold protected_names;apply List.in_or_app;right;apply List.in_or_app;right.
unfold past_names;replace (digit_name factors i) with (digit_name (List.firstn k produced) i).
- apply name_in;rewrite List.length_firstn;change (List.length produced) with 15%nat;lia.
- unfold digit_name;rewrite nth_prefix by lia;unfold produced;rewrite List.app_nth1 by exact I;reflexivity.
Qed.
Lemma result_past k i : (i<k /\ k<=15)%nat -> List.In (digit_name produced i) (protected_names k).
Proof.
intros [Lt K];unfold protected_names;apply List.in_or_app;right;apply List.in_or_app;right.
unfold past_names;replace (digit_name produced i) with (digit_name (List.firstn k produced) i).
- apply name_in;rewrite List.length_firstn;change (List.length produced) with 15%nat;lia.
- unfold digit_name;rewrite nth_prefix by lia;reflexivity.
Qed.
Definition series k n:=List.flat_map column_code (List.seq k n).
Lemma run_cons {F} (s u t:state 64 F) k n:run_list s u (column_code k) -> run_list u t (series (S k) n) -> run_list s t (series k (S n)).
Proof. intros First Rest tail;cbn [series List.seq List.flat_map];rewrite List.fold_right_app,First;apply Rest. Qed.
Lemma live_append {F} (s u:state 64 F) ks digits used k d c :
List.length digits=used -> live_digits s ks digits used ->
(forall i,(i<used)%nat -> List.In (digit_name ks i) (protected_names k)) ->
result_key k=digit_name ks used -> column_exit s u k d c -> d<base32 -> (k<15)%nat ->
live_digits u ks (digits++[d]) (S used).
Proof.
intros Len Old Names Name Exit Small K i Bound;destruct (Nat.eq_dec i used) as [->|Ne].
- rewrite List.app_nth2 by lia;replace (used-List.length digits)%nat with O by lia;cbn [List.nth].
split;[rewrite <-Name;exact (proj1(proj2(proj2(proj2(proj2 Exit)))))|exact Small].
- assert (I:(i<used)%nat) by lia;rewrite List.app_nth1 by lia;destruct (Old i I) as [V Fits];split;[eapply (keep_name s u k d c _ _ K (Names i I) Exit V)|exact Fits].
Qed.
Theorem lower_execution {F} count (s:state 64 F) k a b prefix carry :
(k+count<=8)%nat -> List.length prefix=k -> entry_registers s a b carry -> live_digits s factors prefix k ->
let '(m,c):=lower_columns a b k count prefix carry in exists u,
entry_registers u a b c /\ live_digits u factors m (k+count) /\ run_list s u (series k count).
Proof.
revert s k prefix carry;induction count as [|count IH];intros s k prefix carry Limit Len Entry Digits.
- cbn [lower_columns];rewrite Nat.add_0_r;exists s;split;[exact Entry|split;[exact Digits|intro;reflexivity]].
- pose proof Entry as (R & L & H & C & Small & A & B).
assert (Min:Nat.min k 8=k) by lia;pose proof (guest_column s k a b prefix carry ltac:(lia) A B ltac:(rewrite Min;exact Digits) R L H C Small) as Step.
unfold column_transition in Step;cbn [lower_columns];destruct (column_parts _) as [l h].
assert (K:Nat.ltb k 8=true) by (apply Nat.ltb_lt;lia);rewrite K in Step.
destruct Step as (u & Post & Next & Fits & Run).
pose proof (entry_next s u a b k _ _ carry ltac:(lia) Entry Post Next) as Eu.
pose proof (live_append s u factors prefix k k _ _ Len Digits ltac:(intros;apply factor_past;lia) ltac:(unfold result_key;rewrite K;reflexivity) Post Fits ltac:(lia)) as Du.
pose proof(IH u (S k) (prefix++[cancelling_digit(l+carry)]) (carry_low l h carry) ltac:(lia) ltac:(rewrite List.length_app,Len;cbn;lia) Eu Du) as Tail.
destruct (lower_columns a b (S k) count _ _) as [m last];destruct Tail as (t & Et & Dt & Rt).
exists t;split;[exact Et|];split;[replace (k+S count)%nat with (S k+count)%nat by lia;exact Dt|eapply run_cons;eassumption].
Qed.
Lemma output_past k i : (8<=k<=15 /\ i<k-8)%nat ->
List.In (digit_name outputs i) (protected_names k).
Proof.
intros B;replace (digit_name outputs i) with (digit_name produced (8+i)).
- apply result_past;lia.
- unfold digit_name,produced;rewrite List.app_nth2 by (change (8<=8+i)%nat;lia).
change (List.length factors) with 8%nat;replace (8+i-8)%nat with i by lia;reflexivity.
Qed.
Theorem upper_execution {F} count (s:state 64 F) k a b m past carry :
(8<=k /\ k+count<=15)%nat -> List.length past=(k-8)%nat ->
entry_registers s a b carry -> live_digits s factors m 8 -> live_digits s outputs past (k-8) ->
let '(ds,last):=upper_columns a b m k count carry in exists u,
entry_registers u a b last /\ live_digits u outputs (past++ds) (k+count-8) /\ run_list s u (series k count).
Proof.
revert s k past carry;induction count as [|count IH];intros s k past carry Limit Len Entry Factors Digits.
- cbn [upper_columns];rewrite Nat.add_0_r,List.app_nil_r;exists s;split;[exact Entry|split;[exact Digits|intro;reflexivity]].
- pose proof Entry as (R & L & H & C & Small & A & B).
assert (Min:Nat.min k 8=8%nat) by lia;pose proof (guest_column s k a b m carry ltac:(lia) A B ltac:(rewrite Min;exact Factors) R L H C Small) as Step.
unfold column_transition in Step;cbn [upper_columns];destruct (column_parts _) as [l h].
assert (K:Nat.ltb k 8=false) by (apply Nat.ltb_ge;lia);rewrite K in Step.
destruct Step as (u & Post & Next & Fits & Run).
pose proof(entry_next s u a b k _ _ carry ltac:(lia) Entry Post Next) as Eu.
assert (Fu:live_digits u factors m 8).
{ intros i I;destruct (Factors i I) as [V FitsM];split;[eapply (keep_name s u k _ _ _ _ ltac:(lia) (factor_past k i ltac:(lia)) Post V)|exact FitsM]. }
pose proof (live_append s u outputs past (k-8) k _ _ Len Digits ltac:(intros;apply output_past;lia) ltac:(unfold result_key;rewrite K;reflexivity) Post Fits ltac:(lia)) as Du.
replace (S (k-8)) with (S k-8)%nat in Du by lia.
pose proof(IH u (S k) (past++[low_digit(l+carry)]) (carry_high l h carry) ltac:(lia) ltac:(rewrite List.length_app,Len;cbn;lia) Eu Fu Du) as Tail.
destruct (upper_columns a b m (S k) count _) as [ds last];destruct Tail as (t & Et & Dt & Rt).
exists t;split;[exact Et|];split;[rewrite <-List.app_assoc in Dt;replace (k+S count-8)%nat with (S k+count-8)%nat by lia;exact Dt|eapply run_cons;eassumption].
Qed.
Definition computed_outputs a b:=
let '(m,c):=lower_columns a b 0 8 [] 0 in upper_columns a b m 8 7 c.
End Qz152.

Module Qz153.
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
Lemma computed_bounds a b ds last :
List.length a=8%nat -> List.length b=8%nat -> digit_sum a<bn_prime -> digit_sum b<bn_prime ->
computed_outputs a b=(ds,last) -> List.length ds=7%nat /\ last<base32 /\ digit_sum ds+base32^7*last<2*bn_prime.
Proof.
intros A B Va Vb;unfold computed_outputs;destruct (lower_columns a b 0 8 [] 0) as [m c] eqn:L;intro U.
destruct (lower_trace a b 8 0 [] 0 m c eq_refl ltac:(lia) L) as (ms & -> & Len & Small & T).
destruct (upper_trace a b ms 7 8 c ds last ltac:(lia) U) as [Out High].
assert (Eq:digit_sum a*digit_sum b+digit_sum ms*bn_prime=montgomery_radix*(digit_sum ds+base32^7*last)).
{ apply full_montgomery_balance;try assumption.
change (List.seq 0 15) with (List.seq 0 8++List.seq 8 7);rewrite List.map_app;eapply trace_append;[exact T|exact High]. }
pose proof(digits_below_radix _ Small) as M;rewrite Len in M;change (digit_sum ms<montgomery_radix) in M.
assert (P:2*bn_prime<montgomery_radix) by (vm_compute;reflexivity).
assert (Ubound:digit_sum ds+base32^7*last<2*bn_prime).
{ assert (digit_sum a*digit_sum b<bn_prime*bn_prime) by (apply N.mul_lt_mono;assumption).
assert (digit_sum ms*bn_prime<montgomery_radix*bn_prime) by (apply N.mul_lt_mono_pos_r;[vm_compute;reflexivity|exact M]).
assert (bn_prime*bn_prime<=montgomery_radix*bn_prime) by (apply N.mul_le_mono_r;lia).
nia. }
split;[exact Out|split;[|exact Ubound]].
change montgomery_radix with (base32^7*base32) in P;assert (0<base32^7) by (vm_compute;reflexivity);nia.
Qed.
Definition pack_pair l h:=Op Or [reg l;panLang.Shift ast.Lsl (reg h) (literal 32)]:exp 64.
Definition packed_digit l h:=l+h*base32.
Lemma pair_value {F} (s:state 64 F) low high a b :
register_value s low a -> register_value s high b -> a<base32 -> b<base32 ->
eval s (pack_pair low high)=Some(ValWord(n2w(packed_digit a b))).
Proof.
intros A B L H;cbn [pack_pair eval reg literal extra.OPT_MMAP];unfold register_value,has_word in A,B;rewrite A,B.
change (Some(ValWord(word_or (n2w a:word 64) (word_or (word_lsl (n2w b) 32) (n2w 0))))=Some(ValWord(n2w(packed_digit a b)))).
rewrite (proj1(proj2(proj2(proj2(WORD_OR_CLAUSES _))))),pack_words by (unfold base32 in *;change (dimword 64) with 18446744073709551616;lia);reflexivity.
Qed.
Definition result_words:=panLang.RStruct [pack_pair "u0" "u1";pack_pair "u2" "u3";pack_pair "u4" "u5";pack_pair "u6" "c"].
Lemma packed_digit_fits a b : a<base32 -> b<base32 -> w2n(n2w(packed_digit a b):word 64)=packed_digit a b.
Proof. intros;apply digit_fits;unfold packed_digit,base32 in *;lia. Qed.
Theorem packed_outputs {F} (s:state 64 F) ds last : List.length ds=7%nat -> last<base32 ->
live_digits s outputs ds 7 -> register_value s "c" last ->
exists v,eval s result_words=Some v /\ number v (digit_sum ds+base32^7*last).
Proof.
intros Len Carry Live C.
do 7 (let d:=fresh "d" in destruct ds as [|d ds];[discriminate Len|]);destruct ds;[|discriminate Len].
do 1 (destruct (Live 0%nat ltac:(lia)) as [R0 L0];destruct (Live 1%nat ltac:(lia)) as [R1 L1];destruct (Live 2%nat ltac:(lia)) as [R2 L2];
destruct (Live 3%nat ltac:(lia)) as [R3 L3];destruct (Live 4%nat ltac:(lia)) as [R4 L4];destruct (Live 5%nat ltac:(lia)) as [R5 L5];destruct (Live 6%nat ltac:(lia)) as [R6 L6]).
cbn [digit_name outputs List.nth] in R0,R1,R2,R3,R4,R5,R6,L0,L1,L2,L3,L4,L5,L6.
pose proof(pair_value _ _ _ _ _ R0 R1 L0 L1) as E0;pose proof(pair_value _ _ _ _ _ R2 R3 L2 L3) as E1;
pose proof(pair_value _ _ _ _ _ R4 R5 L4 L5) as E2;pose proof(pair_value _ _ _ _ _ R6 C L6 Carry) as E3.
unfold result_words;cbn [eval extra.OPT_MMAP];rewrite E0,E1,E2,E3;eexists;split;[reflexivity|].
unfold number;do 4 eexists;split;[reflexivity|];cbn [limbs_value digit_sum List.fold_right];rewrite !packed_digit_fits by assumption.
unfold packed_digit;change base32 with 4294967296;change (4294967296^7) with 26959946667150639794667015087019630673637144422540572481103610249216;ring.
Qed.
End Qz153.

Module Qz154.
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
Import Qz130 Qz12f.
Import backend_common.
Definition wrapping_sub a b:=if a<?b then quad_modulus+a-b else a-b.
Lemma wrapped_subtraction {F} : @pair_contract F (strlit "u256_sub") (fun a b ret=>number ret (wrapping_sub a b)).
Proof.
eapply verify_pair with (p:=function_body guestFn_u256_sub)(sh:=quad_shape);[vm_compute;reflexivity|].
intros s t a b c d e f g h ret A B E.
destruct (u256_sub_chain s t a b c d e f g h ret A B E) as (rs & k & Chain & Out).
destruct (sub_returns_quad _ _ _ E) as (i & j & l & z & R).
rewrite R in Out;assert (rs=[i;j;l;z]) as -> by (apply unpack_quad;symmetry;exact Out).
exists i,j,l,z;split;[exact R|].
destruct (chain_balance _ _ _ _ _ Chain ltac:(reflexivity)) as (K & Sz & Sum).
change (limb_modulus [a;b;c;d]) with quad_modulus in Sum.
change (w2n(n2w 1:word 64)) with 1 in Sum.
pose proof(limbs_below_modulus [i;j;l;z]) as Bound;change (limb_modulus [i;j;l;z]) with quad_modulus in Bound.
unfold wrapping_sub;destruct (N.ltb_spec (limbs_value[a;b;c;d]) (limbs_value[e;f;g;h]));
destruct (N.eq_dec (w2n k) 0) as [Zero|Non];[rewrite Zero,N.mul_0_r in Sum;lia|assert (One:w2n k=1) by lia;rewrite One,N.mul_1_r in Sum;lia|rewrite Zero,N.mul_0_r in Sum;lia|assert (One:w2n k=1) by lia;rewrite One,N.mul_1_r in Sum;lia].
Qed.
Lemma u256_add_balance {F} (s:state 64 F) a0 a1 a2 a3 b0 b1 b2 b3 :
holds_limbs s (strlit "a") [a0;a1;a2;a3] -> holds_limbs s (strlit "b") [b0;b1;b2;b3] ->
exists (r0 r1 r2 r3 k:word 64),fst(evaluate(function_body guestFn_u256_add,s))=Some(panSem.Return(quad r0 r1 r2 r3)) /\
limbs_value [a0;a1;a2;a3]+limbs_value [b0;b1;b2;b3]=limbs_value [r0;r1;r2;r3]+quad_modulus*w2n k.
Proof.
unfold holds_limbs;intros A B.
destruct (word_add_carry a0 b0 (n2w 0)) as [r0 k0] eqn:L0.
destruct (word_add_carry a1 b1 k0) as [r1 k1] eqn:L1.
destruct (word_add_carry a2 b2 k1) as [r2 k2] eqn:L2.
destruct (word_add_carry a3 b3 k2) as [r3 k3] eqn:L3.
exists r0,r1,r2,r3,k3;split.
2:{ destruct (add_limb_balance a0 b0 (n2w 0) r0 k0 ltac:(change (0<=1);lia) L0) as [C0 B0];
destruct (add_limb_balance _ _ _ _ _ C0 L1) as [C1 B1];
destruct (add_limb_balance _ _ _ _ _ C1 L2) as [C2 B2];
destruct (add_limb_balance _ _ _ _ _ C2 L3) as [C3 B3];
change (w2n(n2w 0:word 64)) with 0 in B0;cbn [limbs_value];unfold radix in *;change quad_modulus with 115792089237316195423570985008687907853269984665640564039457584007913129639936;lia. }
cbn [function_body guestFn_u256_add body];fold zero_pair.
erewrite (add_row _ _ _ _ _ _ a0 b0 (n2w 0) r0 k0);[|row_field|row_field|row_field|exact L0].
erewrite (add_row _ _ _ _ _ _ a1 b1 k0 r1 k1);[|row_field|row_field|row_field|exact L1].
erewrite (add_row _ _ _ _ _ _ a2 b2 k1 r2 k2);[|row_field|row_field|row_field|exact L2].
erewrite (add_row _ _ _ _ _ _ a3 b3 k2 r3 k3);[|row_field|row_field|row_field|exact L3].
rewrite evaluate_eqn;cbn [evaluate_body eval extra.OPT_MMAP row_post set_var set_locals locals];
rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma wrapped_addition {F} : @pair_contract F (strlit "u256_add") (fun a b ret=>number ret ((a+b) mod quad_modulus)).
Proof.
eapply verify_pair with (p:=function_body guestFn_u256_add)(sh:=quad_shape);[vm_compute;reflexivity|].
intros s t a b c d e f g h ret A B E.
destruct (u256_add_balance s _ _ _ _ _ _ _ _ A B) as (i & j & l & z & k & R & Sum);rewrite E in R;injection R as ->.
exists i,j,l,z;split;[reflexivity|rewrite Sum,(N.mul_comm quad_modulus),N.Div0.mod_add,N.mod_small;[reflexivity|exact(limbs_below_modulus [i;j;l;z])]].
Qed.
End Qz154.

Module Qz155.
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
Definition half_coefficient x m:=N.div2(if N.even x then x else x+m).
Lemma carry_half_value a b c d k:w2n k<=1 ->
limbs_value [half_word a b;half_word b c;half_word c d;half_word d k]=
N.div2(limbs_value[a;b;c;d]+quad_modulus*w2n k).
Proof.
intro K;pose proof(half_limbs_value [a;b;c;d;k]) as V.
assert (Z:w2n(word_lsr k 1)=0) by (rewrite w2n_lsr;apply N.div_small;change (w2n k<2);lia).
replace (limbs_value [a;b;c;d]+quad_modulus*w2n k) with (limbs_value [a;b;c;d;k]) by
(cbn [limbs_value];unfold quad_modulus;change (2^256) with 115792089237316195423570985008687907853269984665640564039457584007913129639936;ring).
rewrite <-V;cbn [half_limbs limbs_value];rewrite Z;ring.
Qed.
Lemma half_tail_value {F} (s t:state 64 F) a b c d e f g h v :
code s=guest_table -> holds_limbs s (strlit "x") [a;b;c;d] -> holds_limbs s (strlit "m") [e;f;g;h] ->
evaluate(half_tail,s)=(Some(panSem.Return v),t) ->
number v (N.div2(limbs_value[a;b;c;d]+limbs_value[e;f;g;h])).
Proof.
intros C X M E;unfold half_tail in E;cbn [function_body guestFn_mod_half body] in E.
destruct (scoped_call _ _ _ _ _ _ _ _ (or_intror(ex_intro _ v eq_refl)) E) as (args & p & ls & sh & ret & u & last & Args & L & Run & Tail & End).
cbn [extra.OPT_MMAP eval] in Args;change (FLOOKUP(locals s)(strlit "x")=Some(quad a b c d)) in X;change (FLOOKUP(locals s)(strlit "m")=Some(quad e f g h)) in M;rewrite X,M in Args;injection Args as <-;change (lookup_code (code s) (strlit "u256_add_carry") [quad a b c d;quad e f g h]=Some(p,(ls,sh))) in L.
rewrite C,(lookup_quads (strlit "u256_add_carry") (strlit "a") (strlit "b") (function_body guestFn_u256_add_carry) five_shape a b c d e f g h ltac:(discriminate) add_carry_decl) in L;injection L as <- <- <-.
match type of Run with evaluate(_,?st)=_=>set (entry:=st) in * end.
assert (A:holds_limbs entry (strlit "a") [a;b;c;d]) by (unfold entry,holds_limbs,pair_args;cbn [set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert (B:holds_limbs entry (strlit "b") [e;f;g;h]) by (unfold entry,holds_limbs,pair_args;cbn [set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct (add_carry_balance entry _ _ _ _ _ _ _ _ A B) as (r0 & r1 & r2 & r3 & k & Out & Small & Sum);change (evaluate(function_body guestFn_u256_add_carry,entry)=(Some(panSem.Return ret),u)) in Run;rewrite Run in Out;injection Out as ->.
set (st:=set_var (strlit "s") (packed [r0;r1;r2;r3;k]) (set_locals (locals s) u)) in *.
assert (S:holds_limbs st (strlit "s") [r0;r1;r2;r3;k]) by (unfold st,holds_limbs;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change (evaluate(panLang.Return(five_shift(strlit "s")),st)=(Some(panSem.Return v),last)) in Tail.
rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;rewrite (five_shift_value _ _ _ _ _ _ _ S) in Tail;injection Tail as <- _.
unfold number;do 4 eexists;split;[reflexivity|rewrite Sum;apply carry_half_value,Small].
Qed.
Theorem mod_half_value {F} (s t:state 64 F) a b c d e f g h v :
code s=guest_table -> holds_limbs s (strlit "x") [a;b;c;d] -> holds_limbs s (strlit "m") [e;f;g;h] ->
evaluate(function_body guestFn_mod_half,s)=(Some(panSem.Return v),t) ->
number v (half_coefficient (limbs_value[a;b;c;d]) (limbs_value[e;f;g;h])).
Proof.
intros C X M E;change (function_body guestFn_mod_half) with (Seq (If (half_guard(strlit "x")) (panLang.Return(shift_four(strlit "x"))) panLang.Skip) half_tail) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E;rewrite (low_bit_guard _ _ _ _ _ _ X) in E.
unfold half_coefficient;destruct (N.even _) eqn:Even.
- change (negb(bool_decide(cmp_bit true=n2w 0:>word 64))) with true in E;cbn iota in E.
rewrite (evaluate_eqn (panLang.Return _)) in E;cbn [evaluate_body] in E;rewrite (shift_four_value _ _ _ _ _ _ X) in E;injection E as <- _.
unfold number;do 4 eexists;split;[reflexivity|exact (half_limbs_value [a;b;c;d])].
- change (negb(bool_decide(cmp_bit false=n2w 0:>word 64))) with false in E;cbn iota in E.
rewrite (evaluate_eqn panLang.Skip) in E;exact (half_tail_value s t _ _ _ _ _ _ _ _ v C X M E).
Qed.
End Qz155.

Module Qz156.
Import Base.
Import Qz13c Qz13d Qz14d Qz151.
Open Scope N_scope.
Fixpoint split_digits (count:nat) n :=
match count with O=>[] | S k=>low_digit n::split_digits k (high_digit n) end.
Lemma split_count k n : List.length(split_digits k n)=k.
Proof. revert n;induction k;intros;cbn;auto. Qed.
Lemma split_value k n : n<base32^N.of_nat k -> digit_sum(split_digits k n)=n.
Proof.
revert n;induction k as [|k IH];intros n Fits.
- change (n<1) in Fits;change (0=n);lia.
- rewrite Nat2N.inj_succ,N.pow_succ_r' in Fits.
change (low_digit n+base32*digit_sum(split_digits k (high_digit n))=n).
rewrite IH;[symmetry;apply split_digit|apply N.div_lt_upper_bound;[discriminate|exact Fits]].
Qed.
Definition bn_mul a b:=montgomery_product (split_digits 8 a) (split_digits 8 b).
Definition equivalent a b:=a mod bn_prime=b mod bn_prime.
Lemma bn_mul_spec a b:a<bn_prime -> b<bn_prime ->
bn_mul a b<bn_prime /\ equivalent (montgomery_radix*bn_mul a b) (a*b).
Proof.
intros A B;assert (P:bn_prime<base32^8) by (vm_compute;reflexivity).
pose proof(montgomery_product_correct (split_digits 8 a) (split_digits 8 b) (split_count 8 a) (split_count 8 b)) as H.
rewrite (split_value 8 a ltac:(change (a<base32^8);lia)),(split_value 8 b ltac:(change (b<base32^8);lia)) in H;exact (H A B).
Qed.
Lemma equivalent_times a b k : equivalent a b -> equivalent (a*k) (b*k).
Proof. unfold equivalent;intro H;rewrite (N.Div0.mul_mod a k bn_prime),(N.Div0.mul_mod b k bn_prime),H;reflexivity. Qed.
Definition inverse_radix:N:=20988524275117001072002809824448087578619730785600314334253784976379291040311.
Definition inverse_scale:N:=14921786541159648185948152738563080959093619838510245177710943249661917737183.




Local Opaque bn_mul.
Lemma bn_mul_reduced a b:a<bn_prime -> b<bn_prime -> equivalent (bn_mul a b) (a*b*inverse_radix).
Proof.
intros A B;destruct (bn_mul_spec a b A B) as [_ H].
pose proof(equivalent_times _ _ inverse_radix H) as Scaled.
rewrite <-N.mul_assoc,(N.mul_comm (bn_mul a b) inverse_radix),N.mul_assoc in Scaled.
unfold equivalent in *;rewrite <-Scaled,N.Div0.mul_mod.
change ((montgomery_radix*inverse_radix) mod bn_prime) with 1;rewrite N.mul_1_l,N.Div0.mod_mod;reflexivity.
Qed.
(** The guest multiplies the ordinary modular inverse by R cubed, then uses
    that Montgomery inverse to divide the leading coefficient. *)
Theorem leading_product top lead inv :
top<bn_prime -> lead<bn_prime -> inv<bn_prime -> equivalent (inv*lead) 1 ->
bn_mul (bn_mul top (bn_mul inv inverse_scale)) lead=top.
Proof.
intros T L I Unit.
assert (S:inverse_scale<bn_prime) by (vm_compute;reflexivity).
pose proof (proj1 (bn_mul_spec _ _ I S)) as IS.
pose proof (proj1 (bn_mul_spec _ _ T IS)) as QS.
pose proof (proj1 (bn_mul_spec _ _ QS L)) as Reduced.
assert (Eq:equivalent (bn_mul (bn_mul top (bn_mul inv inverse_scale)) lead) top).
{ eapply eq_trans;[exact (bn_mul_reduced _ _ QS L)|].
pose proof (equivalent_times _ _ (lead*inverse_radix) (bn_mul_reduced _ _ T IS)) as Q.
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
unfold equivalent in Eq;rewrite !N.mod_small in Eq by assumption;exact Eq.
Qed.
End Qz156.

Module Qz157.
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
Definition sub_coefficient x y m:=if x<?y then x+m-y else x-y.
Lemma corrective_sum x y m : x<y -> y<m -> x<m -> m<quad_modulus ->
(wrapping_sub x y+m) mod quad_modulus=x+m-y.
Proof.
intros XY YM XM M;unfold wrapping_sub;rewrite (proj2(N.ltb_lt _ _) XY).
replace (quad_modulus+x-y+m) with ((x+m-y)+1*quad_modulus) by lia.
rewrite N.Div0.mod_add,N.mod_small by lia;reflexivity.
Qed.
Definition correct_call:=panLang.Call(Some(Some(Local,strlit "d"),None))(strlit "u256_add") [Var Local(strlit "d");Var Local(strlit "m")]:prog 64.
Lemma correct_then_return {F} (s t:state 64 F) d m v:code s=guest_table -> local_number s (strlit "d") d ->
local_number s (strlit "m") m -> evaluate(Seq correct_call (panLang.Return(Var Local(strlit "d"))),s)=(Some(panSem.Return v),t) ->
number v ((d+m) mod quad_modulus).
Proof.
intros C D M E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(correct_call,s)) as [[res|] u] eqn:Step.
- injection E as -> _;exfalso;exact (assigned_no_control _ _ _ _ _ _ Step).
- destruct (updated_local _ _ _ _ _ Step) as (args & p & ls & sh & w & z & A & L & Run & Slots).
pose proof(@wrapped_addition F s _ _ d m args p ls sh w z C D M A L Run) as Out.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite Slots,FLOOKUP_UPDATE in E.
change ((if size_of_sh_with_ctxt (structs u)(shape_of w)<=?32 then (Some(panSem.Return w),empty_locals u) else (Some Error,u))=(Some(panSem.Return v),t)) in E.
destruct (size_of_sh_with_ctxt (structs u)(shape_of w)<=?32);[injection E as -> _;exact Out|discriminate E].
Qed.
Theorem mod_sub_value {F} (s t:state 64 F) x y m v :
code s=guest_table -> local_number s (strlit "x") x -> local_number s (strlit "y") y -> local_number s (strlit "m") m ->
x<m -> y<m -> m<quad_modulus ->
evaluate(function_body guestFn_mod_sub,s)=(Some(panSem.Return v),t) -> number v (sub_coefficient x y m).
Proof.
intros C X Y M Xb Yb Mb E;cbn [function_body guestFn_mod_sub body] in E.
destruct (scoped_call _ _ _ _ _ _ _ _ (or_intror(ex_intro _ v eq_refl)) E) as (args & p & ls & sh & cmp & u & last & Args & L & Run & Tail & End).
pose proof(@comparison_contract F s _ _ x y args p ls sh cmp u C X Y Args L Run) as ->.
set (mid:=set_var (strlit "lt") (ValWord(cmp_bit(x<?y))) (set_locals (locals s) u)) in *.
assert (Xm:local_number mid (strlit "x") x /\ local_number mid (strlit "y") y /\ local_number mid (strlit "m") m).
{ unfold mid,local_number;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Xm as (Xm & Ym & Mm).
destruct (scoped_call _ _ _ _ _ _ _ _ (or_intror(ex_intro _ v eq_refl)) Tail) as (vs & sub & l & shape & d & z & fin & V & Look & R & Rest & End').
assert (Cm:code mid=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ Run) C).
pose proof(@wrapped_subtraction F mid _ _ x y vs sub l shape d z Cm Xm Ym V Look R) as Diff.
set (st:=set_var (strlit "d") d (set_locals (locals mid) z)) in *.
assert (Cst:code st=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ R) Cm).
assert (Dst:local_number st (strlit "d") (wrapping_sub x y)).
{ exists d;split;[unfold st;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Diff]. }
assert (Mst:local_number st (strlit "m") m) by (unfold st,local_number;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mm).
set (guard:=Cmp Equal (Var Local(strlit "lt")) (panLang.Const(n2w 1)):exp 64).
assert (G:eval st guard=Some(ValWord(if x<?y then n2w 1 else n2w 0))).
{ unfold guard,st,mid;cbn [eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;destruct (x<?y);reflexivity. }
change (evaluate(Seq (If guard correct_call panLang.Skip) (panLang.Return(Var Local(strlit "d"))),st)=(Some(panSem.Return v),fin)) in Rest.
rewrite evaluate_eqn in Rest;cbn [evaluate_body] in Rest;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Rest;cbn [evaluate_body] in Rest;rewrite G in Rest.
unfold sub_coefficient;destruct (N.ltb_spec x y) as [Lt|Ge].
- rewrite <-(corrective_sum x y m Lt Yb Xb Mb);apply (correct_then_return st fin _ _ v Cst Dst Mst).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate;exact Rest.
- change (negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in Rest;cbn iota in Rest;rewrite (evaluate_eqn panLang.Skip) in Rest;cbn [evaluate_body] in Rest.
change (evaluate(panLang.Return(Var Local(strlit "d")),st)=(Some(panSem.Return v),fin)) in Rest.
destruct Dst as (w & W & Nw);rewrite evaluate_eqn in Rest;cbn [evaluate_body eval] in Rest;rewrite W in Rest.
destruct (size_of_sh_with_ctxt (structs st)(shape_of w)<=?32);[injection Rest as -> _|discriminate Rest].
unfold wrapping_sub in Nw;rewrite (proj2(N.ltb_ge _ _) Ge) in Nw;exact Nw.
Qed.
End Qz157.

Module Qz158.
Import Base.
Import Qz13c Qz156 Qz155 Qz157.
Open Scope N_scope.
Definition represents a u x:=x<bn_prime /\ equivalent (a*x) u.
Lemma equiv_plus a b k : equivalent a b -> equivalent (a+k) (b+k).
Proof. unfold equivalent;intro H;rewrite (N.Div0.add_mod a k),(N.Div0.add_mod b k),H;reflexivity. Qed.
Lemma equiv_cancel_plus a b k:equivalent (a+k) (b+k) -> equivalent a b.
Proof.
intro H;pose proof(equiv_plus _ _ (bn_prime-k mod bn_prime) H) as E;unfold equivalent in *.
rewrite <-!N.add_assoc in E.
assert (K:(k+(bn_prime-k mod bn_prime)) mod bn_prime=0).
{ rewrite <-(N.Div0.add_mod_idemp_l k (bn_prime-k mod bn_prime) bn_prime),(N.add_comm (k mod bn_prime)),N.sub_add by (apply N.lt_le_incl,N.mod_lt;vm_compute;discriminate);apply N.Div0.mod_same. }
rewrite (N.Div0.add_mod a),(N.Div0.add_mod b),K,!N.add_0_r,!N.Div0.mod_mod in E;exact E.
Qed.
Lemma equiv_cancel_double x y : equivalent (x*2) (y*2) -> equivalent x y.
Proof.
intro H;pose proof(equivalent_times _ _ ((bn_prime+1)/2) H) as E.
rewrite <-!N.mul_assoc in E;change (2*((bn_prime+1)/2)) with (1+1*bn_prime) in E.
unfold equivalent in *;rewrite (N.Div0.mul_mod x),(N.Div0.mul_mod y),N.Div0.mod_add in E;
change (1 mod bn_prime) with 1 in E;rewrite !N.mul_1_r,!N.Div0.mod_mod in E;exact E.
Qed.
Lemma half_balance x : let z:=half_coefficient x bn_prime in
z*2=if N.even x then x else x+bn_prime.
Proof.
unfold half_coefficient;destruct (N.even x) eqn:Ex.
- apply N.even_spec in Ex as [j ->];rewrite N.div2_double;lia.
- assert (Even:N.even (x+bn_prime)=true) by (rewrite N.even_add,Ex;reflexivity).
apply N.even_spec in Even as [j Eq];rewrite Eq,N.div2_double;lia.
Qed.
Lemma represents_halved a u x : N.even u=true -> represents a u x ->
represents a (N.div2 u) (half_coefficient x bn_prime).
Proof.
intros Even [Bound Rep];pose proof(half_balance x) as Balance.
assert (Pos:0<bn_prime) by (vm_compute;reflexivity).
change (half_coefficient x bn_prime*2=if N.even x then x else x+bn_prime) in Balance;split;[destruct (N.even x);lia|].
apply equiv_cancel_double;rewrite <-N.mul_assoc,Balance;apply N.even_spec in Even as [k Eq].
assert (U:N.div2 u*2=u) by (rewrite Eq,N.div2_double;lia);rewrite U.
destruct (N.even x);[exact Rep|];rewrite N.mul_add_distr_l;unfold equivalent;rewrite N.Div0.mod_add;exact Rep.
Qed.
Lemma represents_difference a u v x y : v<=u -> represents a u x -> represents a v y ->
represents a (u-v) (sub_coefficient x y bn_prime).
Proof.
intros Le [X Rx] [Y Ry];split.
- unfold sub_coefficient;destruct (N.ltb_spec x y);lia.
- apply (equiv_cancel_plus _ _ v).
replace (u-v+v) with u by lia.
assert (E:equivalent (a*sub_coefficient x y bn_prime+v) (a*sub_coefficient x y bn_prime+a*y)).
{ rewrite (N.add_comm _ v),(N.add_comm _ (a*y));apply equiv_plus;symmetry;exact Ry. }
eapply eq_trans;[exact E|];rewrite <-N.mul_add_distr_l.
unfold sub_coefficient;destruct (N.ltb_spec x y).
+ replace (x+bn_prime-y+y) with (x+bn_prime) by lia;rewrite N.mul_add_distr_l;unfold equivalent;rewrite N.Div0.mod_add;exact Rx.
+ replace (x-y+y) with x by lia;exact Rx.
Qed.
Lemma initial_coefficients a:represents a a 1 /\ represents a bn_prime 0.
Proof.
unfold represents,equivalent;rewrite N.mul_1_r,N.mul_0_r,N.Div0.mod_same;repeat split;vm_compute;reflexivity.
Qed.
End Qz158.

Module Qz159.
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
Lemma sequence_normal {F} (s t:state 64 F) p q : evaluate(Seq p q,s)=(None,t) ->
exists mid,evaluate(p,s)=(None,mid) /\ evaluate(q,mid)=(None,t).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate;
destruct (evaluate(p,s)) as [[r|] mid];[discriminate|intro E;exists mid;auto].
Qed.
Lemma numeric_half {F} key aux (s t:state 64 F) a :
key<>aux -> key<>strlit "m" -> aux<>strlit "m" -> code s=guest_table ->
local_number s key a -> has_quad s aux -> has_quad s (strlit "m") ->
evaluate(half_loop key aux,s)=(None,t) ->
exists n,local_number t key n /\ N.odd n=true /\ inverse_operand_rank n<=inverse_operand_rank a /\
has_quad t aux /\ other_locals key aux s t.
Proof.
intros K D M Code (val & A & i & j & k & l & -> & <-) X Mod E.
destruct (half_loop_normal key aux s t i j k l K D M Code A X Mod E)
as (z0 & z1 & z2 & z3 & Z & Step & Xt & Keep).
destruct (halves_properties _ _ Step) as [P [Odd Bound]].
exists (limbs_value [z0;z1;z2;z3]);split;[|auto].
exists (quad z0 z1 z2 z3);split;[exact Z|];exists z0,z1,z2,z3;auto.
Qed.
Theorem inverse_back {F} (s t:state 64 F) a b :
code s=guest_table -> inverse_values s a b -> evaluate(inverse_step_body,s)=(None,t) ->
exists i j,inverse_values t i j /\ inverse_rank i j<inverse_rank a b.
Proof.
intros Code (U & V & X & Y & M) E;rewrite inverse_body_eq in E.
destruct (sequence_normal _ _ _ _ E) as (st & Fst & E1);rewrite (guard_normal_same first_exit eq_refl s st Fst) in E1.
destruct (sequence_normal _ _ _ _ E1) as (st2 & Snd & E2);rewrite (guard_normal_same second_exit eq_refl s st2 Snd) in E2.
destruct (sequence_normal _ _ _ _ E2) as (mid & Uloop & E3).
destruct (sequence_normal _ _ _ _ E3) as (last & Vloop & Tail).
destruct (numeric_half u_key x1_key s mid a ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
Code U X M Uloop) as (i & Ui & Oi & Li & Xm & Keep).
assert (Cm:code mid=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ Uloop) Code).
assert (Vm:local_number mid v_key b) by (eapply transfer_number;[apply Keep;discriminate|exact V]).
assert (Ym:has_quad mid x2_key) by (eapply transfer_quad;[apply Keep;discriminate|exact Y]).
assert (Mm:has_quad mid (strlit "m")) by (eapply transfer_quad;[apply Keep;discriminate|exact M]).
destruct (numeric_half v_key x2_key mid last b ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
Cm Vm Ym Mm Vloop) as (j & Vj & Oj & Lj & Yt & Keep2).
assert (I:inverse_values last i j).
{ repeat split;try assumption;first [eapply transfer_number;[apply Keep2;discriminate|eassumption]|
eapply transfer_quad;[apply Keep2;discriminate|eassumption]]. }
destruct (update_decreases last t i j (eq_trans (evaluate_code_invariant _ _ _ _ Vloop) Cm) I Oi Oj Tail)
as (n & m & Out & Less);exists n,m;split;[exact Out|unfold inverse_rank in *;lia].
Qed.

Definition inverse_loop :=While (panLang.Const (n2w 1)) inverse_step_body.
Definition outer_inv {F} (s:state 64 F) n :=mapped s /\ exists a b,inverse_values s a b /\ n=1+inverse_rank a b.
Lemma number_quad {F} (s:state 64 F) key n : local_number s key n -> has_quad s key.
Proof. intros (v & H & a & b & c & d & -> & N);exists a,b,c,d;exact H. Qed.
Lemma number_width {F} (s:state 64 F) key n : local_number s key n -> n<2^256.
Proof. intros (v & H & a & b & c & d & -> & <-);exact (limbs_below_modulus [a;b;c;d]). Qed.
Import Qz102.
Lemma seq_no_continue {F} a b :
(forall s t:state 64 F,evaluate(a,s)<>(Some panSem.Continue,t)) ->
(forall s t:state 64 F,evaluate(b,s)<>(Some panSem.Continue,t)) ->
forall s t:state 64 F,evaluate(Seq a b,s)<>(Some panSem.Continue,t).
Proof.
intros A B s t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(a,s)) as [[r|] mid] eqn:R;[injection E as -> ->;exact (A _ _ R)|exact (B _ _ E)].
Qed.
Lemma guarded_no_continue {F} p : guard_returns p=true -> forall s t:state 64 F,evaluate(p,s)<>(Some panSem.Continue,t).
Proof.
induction p;try discriminate;intros H st t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
- apply Bool.andb_true_iff in H as [A B];destruct (eval st e) as [[[w]|vs|nm vs]|];try discriminate E;
destruct (negb _);[exact (IHp1 A _ _ E)|exact (IHp2 B _ _ E)].
- destruct (eval st e);try discriminate E;destruct (_<=?_);discriminate E.
Qed.
Lemma inverse_no_continue {F} : forall s t:state 64 F,evaluate(inverse_step_body,s)<>(Some panSem.Continue,t).
Proof.
rewrite inverse_body_eq;repeat apply seq_no_continue;
first [apply guarded_no_continue;reflexivity|apply while_catches_continue|apply no_continue_checked;reflexivity].
Qed.
Lemma inverse_loop_work {F} price : inverse_iteration_quote=Some price -> forall (s:state 64 F) n,
outer_inv s n -> work_at s inverse_loop (statement_steps inverse_loop+(statement_steps inverse_loop+price)*n).
Proof.
intros Q s n I r t k E nt W;eapply (ranked_fine_work statement_steps _ _ (@outer_inv F) price);
[|exact I|exact E|exact nt|exact W].
intros st m g z u (M & a & b & Inv & ->) G NZ Clock Run ok.
split.
- destruct Inv as (U & V & X & Y & Mod).
intro j;exact (@iteration_quote_sound F price Q (dec_clock st) M (number_quad _ _ _ U) (number_quad _ _ _ V) X Y Mod z u _ Run ok).
- destruct z as [z|].
+ destruct z;try lia;exfalso;exact (inverse_no_continue _ _ Run).
+ destruct (inverse_back (dec_clock st) u _ _ (proj1 M) Inv Run) as (i & j & Next & Less).
exists (1+inverse_rank i j);split;[lia|];split;[exact (mapped_preserved _ _ _ _ Run M)|exists i,j;auto].
Qed.
Definition inverse_loop_quote :=option_map (fun p=>let g:=statement_steps inverse_loop in g+(g+p)*1023) inverse_iteration_quote.
Theorem inverse_loop_quote_sound {F} n : inverse_loop_quote=Some n -> forall (s:state 64 F) a b,
mapped s -> inverse_values s a b -> work_at s inverse_loop n.
Proof.
intros Q s a b M I r t k E nt W;unfold inverse_loop_quote in Q.
destruct inverse_iteration_quote as [p|] eqn:P;[|discriminate Q];injection Q as <-.
assert (Inv:outer_inv s (1+inverse_rank a b)) by (split;[exact M|exists a,b;auto]).
pose proof (@inverse_loop_work F p P s _ Inv r t k E nt W) as Bound.
destruct I as [U [V _]];pose proof (inverse_width_rank 256 a b ltac:(lia) (number_width _ _ _ U) (number_width _ _ _ V)) as Cap.
set (g:=statement_steps inverse_loop) in *;change (inverse_rank a b<=1022) in Cap.
change (k<=g+(g+p)*1023);eapply N.le_trans;[exact Bound|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
End Qz159.

Module Qz15a.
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
Definition side_residue {F} (s:state 64 F) a key aux :=
exists u x,local_number s key u /\ local_number s aux x /\ represents a u x.
Lemma move_side {F} (s t:state 64 F) a key aux :
FLOOKUP(locals t) key=FLOOKUP(locals s) key -> FLOOKUP(locals t) aux=FLOOKUP(locals s) aux ->
side_residue s a key aux -> side_residue t a key aux.
Proof. intros K A (u & x & U & X & P);exists u,x;split;[apply (transfer_number s);assumption|split;[apply (transfer_number s);assumption|exact P]]. Qed.
Lemma assigned_half_value {F} (s t:state 64 F) aux x m :
code s=guest_table -> local_number s aux x -> local_number s (strlit "m") m ->
evaluate(set_half aux,s)=(None,t) -> local_number t aux (half_coefficient x m).
Proof.
intros C (v & V & a & b & c & d & -> & <-) (w & W & e & f & g & h & -> & <-) E.
destruct (updated_local _ _ _ _ _ E) as (args & p & ls & sh & ret & u & A & L & Run & Slots).
cbn [extra.OPT_MMAP eval] in A;rewrite V,W in A;injection A as <-.
rewrite C,(lookup_quads (strlit "mod_half") (strlit "x") (strlit "m") (function_body guestFn_mod_half) quad_shape a b c d e f g h ltac:(discriminate) half_decl) in L;injection L as <- <- <-.
exists ret;split;[rewrite Slots,FLOOKUP_UPDATE;destruct (decide _);congruence|].
match type of Run with evaluate(_,?st)=_=>set (entry:=st) in * end.
apply (mod_half_value entry u _ _ _ _ _ _ _ _ ret C);[| |exact Run].
all:unfold entry,holds_limbs,pair_args;cbn [set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma half_body_coefficient {F} (s t:state 64 F) key aux a b c d x m :
key<>aux -> key<>strlit "m" -> code s=guest_table -> holds_limbs s key [a;b;c;d] ->
local_number s aux x -> local_number s (strlit "m") m ->
evaluate(half_body key aux,s)=(None,t) -> local_number t aux (half_coefficient x m).
Proof.
intros D K C H X M E;unfold half_body in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (Assign _ _ _)) in E;cbn [evaluate_body] in E;rewrite (shift_four_value _ _ _ _ _ _ H) in E.
destruct (is_valid_value _ _ _ _);[|discriminate E].
set (mid:=set_var key (packed(half_limbs[a;b;c;d])) s).
apply (assigned_half_value mid t aux x m C);[| |exact E].
all:apply (transfer_number s);try assumption;unfold mid;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
Qed.
Theorem half_loop_residue {F} (s t:state 64 F) a key aux :
key<>aux -> key<>strlit "m" -> aux<>strlit "m" -> code s=guest_table ->
local_number s (strlit "m") bn_prime -> side_residue s a key aux -> evaluate(half_loop key aux,s)=(None,t) ->
side_residue t a key aux /\ local_number t (strlit "m") bn_prime /\ other_locals key aux s t.
Proof.
intros D K J;remember (clock s) as k eqn:Clock;revert s t Clock.
induction k as [k IH] using (well_founded_induction N.lt_wf_0);intros s t Clock C M Side E.
destruct Side as (n & x & U & X & Rep);pose proof U as (v & V & i & j & l & o & -> & Eq).
assert (H:holds_limbs s key [i;j;l;o]) by exact V.
unfold half_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite (low_bit_guard _ _ _ _ _ _ H),Eq in E.
destruct (N.even n) eqn:Even;cbn [cmp_bit ValWord bool_decide negb] in E.
2:{ injection E as <-;split;[exists n,x;auto|split;[exact M|red;reflexivity]]. }
destruct (clock s=?0) eqn:Valid;[discriminate E|apply N.eqb_neq in Valid];rewrite fix_clock_evaluate in E.
destruct (evaluate(half_body key aux,dec_clock s)) as [r u] eqn:Step.
assert (nt:r<>Some TimeOut) by (intros ->;discriminate E).
destruct (half_body_summary (dec_clock s) u key aux r i j l o D K J C H (number_quad s _ _ X) (number_quad s _ _ M) Step nt) as [-> [Hu [Qu Keep]]].
assert (Mu:local_number u (strlit "m") bn_prime) by (apply (transfer_number s);[apply Keep;congruence|exact M]).
pose proof(half_body_coefficient (dec_clock s) u key aux i j l o x bn_prime D K C H X M Step) as Xu.
assert (Uu:local_number u key (N.div2 n)).
{ eexists;split;[exact Hu|];unfold number;do 4 eexists;split;[reflexivity|rewrite <-Eq;exact (half_limbs_value [i;j;l;o])]. }
pose proof(evaluate_clock _ _ _ _ Step) as Bound;cbn [clock dec_clock set_clock] in Bound.
destruct (IH (clock u) ltac:(lia) u t eq_refl (eq_trans (evaluate_code_invariant _ _ _ _ Step) C) Mu
ltac:(exists (N.div2 n),(half_coefficient x bn_prime);split;[exact Uu|split;[exact Xu|apply represents_halved;assumption]]) E)
as (Post & Mod & Tail).
split;[exact Post|split;[exact Mod|intros name NK NA;rewrite Tail,Keep by assumption;reflexivity]].
Qed.
End Qz15a.

Module Qz15b.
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
Lemma assigned_difference {F} (s t:state 64 F) aux other x y m :
code s=guest_table -> local_number s aux x -> local_number s other y -> local_number s (strlit "m") m ->
x<m -> y<m -> m<quad_modulus ->
evaluate(panLang.Call(Some(Some(Local,aux),None))(strlit "mod_sub") [Var Local aux;Var Local other;Var Local(strlit "m")],s)=(None,t) ->
local_number t aux (sub_coefficient x y m).
Proof.
intros C (a & A & X) (b & B & Y) (c & M & Mod) Xb Yb Mb E.
destruct (updated_local _ _ _ _ _ E) as (args & p & ls & sh & ret & u & Vs & L & Run & Slots).
cbn [extra.OPT_MMAP eval] in Vs;rewrite A,B,M in Vs;injection Vs as <-.
assert (D:FLOOKUP guest_table (strlit "mod_sub")=Some([(strlit "x",quad_shape);(strlit "y",quad_shape);(strlit "m",quad_shape)],(function_body guestFn_mod_sub,quad_shape))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
exists ret;split;[rewrite Slots,FLOOKUP_UPDATE;destruct (decide _);congruence|].
match type of Run with evaluate(_,?st)=_=>set (entry:=st) in * end.
apply (mod_sub_value entry u x y m ret C);try assumption.
all:unfold local_number,entry;cbn [locals set_locals ];repeat rewrite FLOOKUP_UPDATE;
first [exists a;split;[reflexivity|exact X]|exists b;split;[reflexivity|exact Y]|exists c;split;[reflexivity|exact Mod]].
Qed.
Definition inverse_residues {F} (s:state 64 F) a:=
side_residue s a u_key x1_key /\ side_residue s a v_key x2_key /\ local_number s (strlit "m") bn_prime.
Lemma residue_frame {F} (s t:state 64 F) a :
(forall k,k<>strlit "ult" -> FLOOKUP(locals t) k=FLOOKUP(locals s) k) ->
inverse_residues s a -> inverse_residues t a.
Proof.
intros Keep (U & V & M);split;[eapply (move_side s);[apply Keep;discriminate|apply Keep;discriminate|exact U]|].
split;[eapply (move_side s);[apply Keep;discriminate|apply Keep;discriminate|exact V]|apply (transfer_number s);[apply Keep;discriminate|exact M]].
Qed.
Lemma side_updated {F} (s t:state 64 F) a key other aux aux2 u v x y :
key<>aux -> key<>aux2 -> key<>strlit "m" -> code s=guest_table ->
local_number s key u -> local_number s other v -> local_number s aux x -> local_number s aux2 y ->
local_number s (strlit "m") bn_prime -> represents a u x -> represents a v y -> v<=u ->
evaluate(update_side key other aux aux2,s)=(None,t) ->
side_residue t a key aux /\ other_locals key aux s t.
Proof.
intros D D2 DM C U V X Y M Rx Ry Le E.
destruct (updated_side s t key other aux aux2 u v D C U V Le E) as (New & Q & Keep).
unfold update_side in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(panLang.Call _ _ _,s)) as [[r|] st] eqn:B;[discriminate E|].
destruct (updated_local _ _ _ _ _ B) as (args & p & ls & sh & ret & z & A & L & Run & Slots).
assert (Move:forall k n,k<>key -> local_number s k n -> local_number st k n) by (intros k n Diff;apply transfer_number;rewrite Slots,FLOOKUP_UPDATE;destruct (decide _);congruence).
assert (Cs:code st=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ B) C).
pose proof(assigned_difference st t aux aux2 x y bn_prime Cs (Move aux x ltac:(congruence) X) (Move aux2 y ltac:(congruence) Y) (Move (strlit "m") bn_prime ltac:(congruence) M) (proj1 Rx) (proj1 Ry) ltac:(vm_compute;reflexivity) E) as Updated.
split;[exists (u-v),(sub_coefficient x y bn_prime);split;[exact New|split;[exact Updated|apply represents_difference;assumption]]|exact Keep].
Qed.
Theorem update_residues {F} (s t:state 64 F) a : code s=guest_table -> inverse_residues s a ->
evaluate(update_inverse,s)=(None,t) -> inverse_residues t a.
Proof.
intros C I E;rewrite update_eq in E.
destruct (scoped_call _ _ _ _ _ _ _ _ (or_introl eq_refl) E) as (args & p & ls & sh & ret & z & last & Args & L & Run & Branch & End).
destruct I as [(u & x & U & X & Rx) [(v & y & V & Y & Ry) M]].
pose proof(@comparison_contract F s u_key v_key u v args p ls sh ret z C U V Args L Run) as ->.
set (entry:=set_var (strlit "ult") (ValWord(cmp_bit(u<?v))) (set_locals (locals s) z)) in *.
assert (Move:forall key n,key<>strlit "ult" -> local_number s key n -> local_number entry key n) by
(intros key n D;apply transfer_number;unfold entry;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence).
assert (Ce:code entry=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ Run) C).
apply (residue_frame last);[intros k D;rewrite End,FLOOKUP_pan_res_var_thm;destruct (decide _);congruence|].
unfold select_side in Branch;rewrite evaluate_eqn in Branch;cbn [evaluate_body eval] in Branch.
assert (G:FLOOKUP(locals entry)(strlit "ult")=Some(ValWord(cmp_bit(u<?v)))) by (unfold entry;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite G in Branch;destruct (u<?v) eqn:Ord;cbn [cmp_bit ValWord word_cmp bool_decide negb] in Branch.
- apply N.ltb_lt in Ord.
destruct (side_updated entry last a v_key u_key x2_key x1_key v u y x ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Ce
(Move v_key v ltac:(discriminate) V) (Move u_key u ltac:(discriminate) U) (Move x2_key y ltac:(discriminate) Y) (Move x1_key x ltac:(discriminate) X) (Move (strlit "m") bn_prime ltac:(discriminate) M) Ry Rx ltac:(lia) Branch) as [New Keep].
split;[exists u,x;split;[|split;[|exact Rx]]; (eapply (transfer_number entry);[apply Keep;discriminate|apply Move;[discriminate|assumption]])|].
split;[exact New|eapply (transfer_number entry);[apply Keep;discriminate|apply Move;[discriminate|exact M]]].
- apply N.ltb_ge in Ord.
destruct (side_updated entry last a u_key v_key x1_key x2_key u v x y ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Ce
(Move u_key u ltac:(discriminate) U) (Move v_key v ltac:(discriminate) V) (Move x1_key x ltac:(discriminate) X) (Move x2_key y ltac:(discriminate) Y) (Move (strlit "m") bn_prime ltac:(discriminate) M) Rx Ry Ord Branch) as [New Keep].
split;[exact New|];split;[exists v,y;split;[|split;[|exact Ry]]; (eapply (transfer_number entry);[apply Keep;discriminate|apply Move;[discriminate|assumption]])|].
eapply (transfer_number entry);[apply Keep;discriminate|apply Move;[discriminate|exact M]].
Qed.
End Qz15b.

Module Qz15c.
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
Definition msg_gas_tail := match function_body guestFn_calculate_message_call_gas with
| DecCall _ _ _ _ (Dec _ _ _ (Seq _ (DecCall _ _ _ _ (Seq _ tail))))=>tail
| _=>panLang.Skip end.
Definition forward_pair := panLang.Return (panLang.RStruct
[Op Add [Var Local (strlit "g");Var Local (strlit "extra_gas")];
Op Add [Var Local (strlit "g");Var Local (strlit "stipend")]]):prog 64.
Lemma forward_pair_result {F} (s t:state 64 F) g extra stipend out :
has_word s (strlit "g") g -> has_word s (strlit "extra_gas") extra ->
has_word s (strlit "stipend") stipend ->
evaluate(forward_pair,s)=(Some(panSem.Return out),t) ->
out=panSem.RStruct [ValWord(g+extra)%w;ValWord(g+stipend)%w].
Proof.
intros G E S Run;apply returned_expression in Run;cbn [eval extra.OPT_MMAP] in Run;rewrite !G,E,S in Run.
change (Some(panSem.RStruct [ValWord(g+(extra+n2w 0))%w;ValWord(g+(stipend+n2w 0))%w])=Some out) in Run.
rewrite !(proj1 WORD_ADD_0) in Run;congruence.
Qed.
Ltac msg_locals := unfold has_word in *;cbn [set_var set_locals locals];
repeat rewrite FLOOKUP_UPDATE;cbn;assumption || reflexivity.
Lemma clamp_pair {F} (s t:state 64 F) g mx stipend out :
has_word s (strlit "g") g -> has_word s (strlit "mx") mx ->
has_word s (strlit "extra_gas") (n2w 0) -> has_word s (strlit "stipend") stipend ->
evaluate(Seq (If (Cmp Lower (Var Local (strlit "mx")) (Var Local (strlit "g")))
(Assign Local (strlit "g") (Var Local (strlit "mx"))) panLang.Skip) forward_pair,s)=(Some(panSem.Return out),t) ->
let f:=if w2n mx <? w2n g then mx else g in out=panSem.RStruct [ValWord f;ValWord(f+stipend)%w].
Proof.
intros G M Z S Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
rewrite (evaluate_eqn (If _ _ _)) in Run;cbn [evaluate_body eval] in Run;rewrite M,G in Run.
cbn [ValWord word_cmp] in Run;rewrite word_lo_w2n in Run;destruct (w2n mx <? w2n g).
- change (bool_decide(n2w 1=n2w 0:>word 64)) with false in Run.
rewrite (evaluate_eqn (Assign _ _ _)) in Run;cbn [evaluate_body eval] in Run;rewrite M in Run.
destruct (is_valid_value _ _ _ _) in Run;[|discriminate Run].
pose proof (forward_pair_result (set_var (strlit "g") (ValWord mx) s) t mx (n2w 0) stipend out ltac:(msg_locals) ltac:(msg_locals) ltac:(msg_locals) Run) as H;rewrite (proj1 WORD_ADD_0) in H;exact H.
- change (bool_decide(n2w 0=n2w 0:>word 64)) with true in Run.
rewrite (evaluate_eqn panLang.Skip) in Run;pose proof (forward_pair_result _ _ _ _ _ _ G Z S Run) as H;rewrite (proj1 WORD_ADD_0) in H;exact H.
Qed.

Theorem msg_gas_tail_result {F} (s t:state 64 F) left request stipend out :
has_word s (strlit "gas_left") left -> has_word s (strlit "gas") request ->
has_word s (strlit "stipend") stipend -> has_word s (strlit "extra_gas") (n2w 0) ->
has_word s (strlit "memory_cost") (n2w 0) ->
evaluate(msg_gas_tail,s)=(Some(panSem.Return out),t) ->
exists f,out=panSem.RStruct [ValWord f;ValWord(f+stipend)%w] /\
w2n f=N.min (w2n request) (w2n left-w2n left/64).
Proof.
intros L R S X M E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (avail & u & A & Tail & _).
cbn [eval extra.OPT_MMAP] in A;rewrite L,M,X in A.
change (Some(ValWord((left-n2w 0)-n2w 0)%w)=Some avail) in A.
assert (sub0:forall w:word 64,(w-n2w 0)%w=w) by (intro w;Galette.cakeml.compiler.backend.proofs.stack_removeProof.wring).
rewrite !sub0 in A;injection A as <-.
set (st:=set_var (strlit "avail") (ValWord left) s) in *.
assert (Av:has_word st (strlit "avail") left) by (unfold st;msg_locals).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (mx & v & B & Next & _).
cbn [eval extra.OPT_MMAP] in B;rewrite !Av in B.
change (Some(ValWord(left-word_lsr left 6)%w)=Some mx) in B;injection B as <-.
set (limit:=(left-word_lsr left 6)%w) in *.
set (st':=set_var (strlit "mx") (ValWord limit) st) in *.
assert (Rq:has_word st' (strlit "gas") request) by (unfold st',st;msg_locals).
destruct (returned_decl _ _ _ _ _ _ _ Next) as (g & z & Val & Run & _).
change (FLOOKUP (locals st') (strlit "gas")=Some g) in Val;rewrite Rq in Val;injection Val as <-.
set (entry:=set_var (strlit "g") (ValWord request) st') in *.
pose proof (clamp_pair entry z request limit stipend out ltac:(unfold entry,st',st;msg_locals)
ltac:(unfold entry,st',st;msg_locals) ltac:(unfold entry,st',st;msg_locals) ltac:(unfold entry,st',st;msg_locals) Run) as Result.
assert (Bound:w2n limit=w2n left-w2n left/64).
{ unfold limit;rewrite word_sub_w2n;[rewrite w2n_lsr;reflexivity|].
apply WORD_LS;rewrite w2n_lsr;change (w2n left/64<=w2n left);apply N.div_le_upper_bound;lia. }
destruct (N.ltb_spec (w2n limit) (w2n request));[exists limit|exists request];split;try exact Result;lia.
Qed.
End Qz15c.

Module Qz15d.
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
Import Qz15c.
Lemma zero_add_sat {F} (s t:state 64 F) out :
has_word s (strlit "a") (n2w 0) -> has_word s (strlit "b") (n2w 0) ->
evaluate(function_body guestFn_add_sat,s)=(Some(panSem.Return out),t) -> out=ValWord(n2w 0).
Proof.
intros A B E;destruct (returned_decl _ _ _ _ _ _ _ E) as (sum & u & V & Run & _).
cbn [eval extra.OPT_MMAP] in V;rewrite A,B in V;change (Some(ValWord(n2w 0))=Some sum) in V;injection V as <-.
set (entry:=set_var (strlit "s") (ValWord(n2w 0)) s) in *.
assert (S:has_word entry (strlit "s") (n2w 0)) by (unfold entry;msg_locals).
assert (X:has_word entry (strlit "a") (n2w 0)) by (unfold entry;msg_locals).
assert (G:eval entry (Cmp Lower (Var Local (strlit "s")) (Var Local (strlit "a")))=Some(ValWord(n2w 0))) by (cbn [eval];rewrite S,X;reflexivity).
pose proof (guard_return _ _ _ _ _ _ _ G Run) as Tail.
change (evaluate(panLang.Return (Var Local (strlit "s")),entry)=(Some(panSem.Return out),u)) in Tail.
apply returned_expression in Tail;change (FLOOKUP (locals entry) (strlit "s")=Some out) in Tail;rewrite S in Tail;congruence.
Qed.
Definition msg_need :=match function_body guestFn_calculate_message_call_gas with
| DecCall _ _ _ _ (Dec _ _ _ (Seq _ p))=>p|_=>panLang.Skip end.
Definition forwarded (request left stipend:word 64) out :=
exists f:word 64,out=panSem.RStruct [ValWord f;ValWord(f+stipend)%w] /\
w2n f=N.min (w2n request) (w2n left-w2n left/64).
Lemma msg_need_result {F} (s t:state 64 F) left request stipend out :
code s=guest_table -> has_word s (strlit "gas_left") left -> has_word s (strlit "gas") request ->
has_word s (strlit "stipend") stipend -> has_word s (strlit "extra_gas") (n2w 0) ->
has_word s (strlit "memory_cost") (n2w 0) ->
evaluate(msg_need,s)=(Some(panSem.Return out),t) -> forwarded request left stipend out.
Proof.
intros C L R S X M E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & val & mid & z & Args & D & Call & Tail & _).
cbn [extra.OPT_MMAP eval] in Args;rewrite X,M in Args;injection Args as <-.
assert (Found:FLOOKUP guest_table (strlit "add_sat")=Some ([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One))) by (vm_compute;reflexivity).
unfold lookup_code in D;rewrite C,Found in D;destruct (_ && _)%bool;[injection D as <- <- <-|discriminate D].
match type of Call with evaluate(_,?entry)=_=>pose proof (zero_add_sat entry mid val ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Call) as -> end.
set (entry:=set_var (strlit "need") (ValWord(n2w 0)) (set_locals (locals s) mid)) in *.
assert (Need:has_word entry (strlit "need") (n2w 0)) by (unfold entry;msg_locals).
assert (Gl:has_word entry (strlit "gas_left") left) by (unfold entry;msg_locals).
rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate in Tail.
rewrite (evaluate_eqn (If _ _ _)) in Tail;cbn [evaluate_body eval] in Tail;rewrite Gl,Need in Tail.
cbn [ValWord word_cmp] in Tail;rewrite word_lo_w2n in Tail;change (w2n (n2w 0:word 64)) with 0 in Tail.
assert (Z:(w2n left <? 0)=false) by (apply N.ltb_ge;lia);rewrite Z in Tail;change (bool_decide(n2w 0=n2w 0:>word 64)) with true in Tail.
rewrite (evaluate_eqn panLang.Skip) in Tail.
exact (msg_gas_tail_result entry z left request stipend out Gl ltac:(unfold entry;msg_locals) ltac:(unfold entry;msg_locals) ltac:(unfold entry;msg_locals) ltac:(unfold entry;msg_locals) Tail).
Qed.


Definition zero_value := panSem.RStruct [ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 0)] : v 64.
Lemma zero_value_test {F} (s t:state 64 F) out :
FLOOKUP (locals s) (strlit "a")=Some zero_value ->
evaluate(function_body guestFn_u256_is_zero,s)=(Some(panSem.Return out),t) -> out=ValWord(n2w 1).
Proof.
intros V E;match type of E with evaluate(?p,_)=_=>let form:=eval cbv [function_body guestFn_u256_is_zero body] in p in
lazymatch form with Seq (If ?g _ _) _=>assert (G:eval s g=Some(ValWord(n2w 1))) by (cbn [eval extra.OPT_MMAP];rewrite !V;reflexivity) end end.
pose proof (guard_return _ _ _ _ _ _ _ G E) as B;change (Some(ValWord(n2w 1))=Some out) in B;congruence.
Qed.
Lemma static_value_result {F} (s mid:state 64 F) args pc ls rt val :
code s=guest_table -> FLOOKUP (locals s) (strlit "value")=Some zero_value ->
extra.OPT_MMAP (eval s) [Var Local (strlit "value")]=Some args ->
lookup_code (code s) (strlit "u256_is_zero") args=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls (dec_clock s))=(Some(panSem.Return val),mid) -> val=ValWord(n2w 1).
Proof.
intros C V A D E;cbn [extra.OPT_MMAP eval] in A;rewrite V in A;injection A as <-.
assert (Found:FLOOKUP guest_table (strlit "u256_is_zero")=Some ([(strlit "a",Comb [One;One;One;One])],(function_body guestFn_u256_is_zero,One))) by (vm_compute;reflexivity).
unfold lookup_code in D;rewrite C,Found in D;destruct (_ && _)%bool;[injection D as <- <- <-|discriminate D].
match type of E with evaluate(_,?entry)=_=>exact (zero_value_test entry mid val ltac:(vm_compute;reflexivity) E) end.
Qed.
Theorem calculate_message_gas_stipend {F} (s t:state 64 F) left request out :
code s=guest_table -> has_word s (strlit "gas_left") left -> has_word s (strlit "gas") request ->
has_word s (strlit "extra_gas") (n2w 0) -> has_word s (strlit "memory_cost") (n2w 0) ->
evaluate(function_body guestFn_calculate_message_call_gas,s)=(Some(panSem.Return out),t) ->
exists stipend, (stipend=n2w 0 \/ stipend=n2w 2300) /\ (FLOOKUP (locals s) (strlit "value")=Some zero_value -> stipend=n2w 0) /\ forwarded request left stipend out.
Proof.
intros C L R X M E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & val & mid & z & Args & Found & Call & Tail & _).
pose proof (fun Z=>static_value_result s mid args pc ls rt val C Z Args Found Call) as Static.
pose proof (evaluate_code_invariant _ _ _ _ Call) as Cm;change (code mid=code s) in Cm.
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (ini & u & [= <-] & Run & _).
set (vst:=set_var (strlit "vz") val (set_locals (locals s) mid)) in *.
set (st:=set_var (strlit "stipend") (ValWord(n2w 0)) vst) in *.
assert (V:FLOOKUP (locals st) (strlit "vz")=Some val) by (unfold st,vst;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
rewrite (evaluate_eqn (If _ _ _)) in Run;cbn [evaluate_body eval] in Run;rewrite V in Run.
destruct val as [[w]| |];try discriminate Run.
cbn [ValWord word_cmp] in Run;destruct (bool_decide (w=n2w 0)) eqn:Vz.
- change (bool_decide(n2w 1=n2w 0:>word 64)) with false in Run.
rewrite (evaluate_eqn (Assign _ _ _)) in Run;cbn [evaluate_body eval] in Run.
destruct (is_valid_value _ _ _ _) in Run;[|discriminate Run].
exists (n2w 2300);split;[right;reflexivity|];split.
{ intro Z;specialize (Static Z);injection Static as ->;discriminate Vz. }
refine (msg_need_result _ u left request (n2w 2300) out _ _ _ _ _ _ Run);
first [exact (eq_trans Cm C)|unfold st,vst;cbn [set_kvar];msg_locals].
- change (bool_decide(n2w 0=n2w 0:>word 64)) with true in Run.
rewrite (evaluate_eqn panLang.Skip) in Run;exists (n2w 0);split;[left;reflexivity|];split;[reflexivity|].
refine (msg_need_result st u left request (n2w 0) out _ _ _ _ _ _ Run);
first [exact (eq_trans Cm C)|unfold st,vst;msg_locals].
Qed.
End Qz15d.

Module Qz15e.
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
Import Qz15d Qz15c.
Lemma word_or_zero (a b:word 64) : word_or a b=n2w 0 -> a=n2w 0 /\ b=n2w 0.
Proof.
intro E;apply (f_equal w2n) in E;unfold word_or in E;rewrite w2n_n2w in E;change (w2n(n2w 0:word 64)) with 0 in E.
assert (log_bound:forall w:word 64,N.log2(w2n w)<64).
{ intro w;pose proof (w2n_lt w) as B;change (w2n w<2^64) in B;destruct (N.eq_dec (w2n w) 0) as [->|nz];[reflexivity|apply (proj1 (N.log2_lt_pow2 (w2n w) 64 ltac:(lia)));exact B]. }
rewrite N.mod_small in E by (change (N.lor (w2n a) (w2n b)<2^64);
destruct (N.eq_dec (N.lor (w2n a) (w2n b)) 0) as [->|nz];[reflexivity|apply (proj2 (N.log2_lt_pow2 (N.lor (w2n a) (w2n b)) 64 ltac:(lia)));rewrite N.log2_lor;pose proof (log_bound a);pose proof (log_bound b);lia]).
apply N.lor_eq_0_iff in E as [A B];split;[rewrite <- (n2w_w2n a),A|rewrite <- (n2w_w2n b),B];reflexivity.
Qed.
Definition call_value (a b c d:word 64) := panSem.RStruct [ValWord a;ValWord b;ValWord c;ValWord d].
Lemma nonzero_test {F} (s t:state 64 F) a b c d out :
FLOOKUP (locals s) (strlit "a")=Some(call_value a b c d) -> call_value a b c d<>zero_value ->
evaluate(function_body guestFn_u256_is_zero,s)=(Some(panSem.Return out),t) -> out=ValWord(n2w 0).
Proof.
intros V nz E;match type of E with evaluate(?p,_)=_=>let form:=eval cbv [function_body guestFn_u256_is_zero body] in p in
lazymatch form with Seq (If ?g _ _) _=>assert (G:eval s g=Some(ValWord(n2w 0))) end end.
{ cbn [eval extra.OPT_MMAP];rewrite !V.
change (Some(ValWord (if bool_decide (word_or a (word_or b (word_or c (word_or d (n2w 0))))=n2w 0) then (n2w 1:word 64) else n2w 0))=Some(ValWord(n2w 0))).
destruct (bool_decide _) eqn:Z;[|reflexivity];apply bool_decide_spec in Z.
apply word_or_zero in Z as [-> Z];apply word_or_zero in Z as [-> Z];apply word_or_zero in Z as [-> Z];apply word_or_zero in Z as [-> _];contradiction nz;reflexivity. }
pose proof (guard_return _ _ _ _ _ _ _ G E) as Tail;change (evaluate(panLang.Return (panLang.Const(n2w 0)),s)=(Some(panSem.Return out),t)) in Tail.
apply returned_expression in Tail;injection Tail as <-;reflexivity.
Qed.
End Qz15e.

Module Qz15f.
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
Fixpoint local_control (allow_return:bool) (p:prog 64):bool:=
match p with panLang.Skip|Assign Local _ _|panLang.Call(Some(Some(Local,_),None)) _ _=>true
|Seq l r|If _ l r=>local_control allow_return l && local_control allow_return r
|DecCall _ _ _ _ q|While _ q=>local_control allow_return q
|panLang.Return _=>allow_return|_=>false end.
Definition excluded (allow_return:bool) (r:result 64):Prop:=match r with panSem.Break=>True|panSem.Return _=>allow_return=false|_=>False end.
Lemma while_excludes {F} allow g b out : excluded allow out ->
(forall s t:state 64 F,evaluate(b,s)<>(Some out,t)) ->
forall s t:state 64 F,evaluate(While g b,s)<>(Some out,t).
Proof.
intros X No s;remember (clock s) as n;revert s Heqn;induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros s Eq t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]| | ]|];try solve [injection E as <- _;contradiction].
destruct (negb _);[|discriminate E];destruct (clock s=?0) eqn:Z;[injection E as <- _;contradiction|apply N.eqb_neq in Z].
destruct (evaluate(b,dec_clock s)) as [[r|] u] eqn:B;pose proof(evaluate_clock _ _ _ _ B) as Bound;cbn [clock dec_clock set_clock] in Bound.
1:destruct r;try solve [discriminate E|injection E as <- <-;exact (No _ _ B)].
all:exact (IH (clock u) ltac:(lia) u eq_refl t E).
Qed.
Lemma local_control_sound {F} allow p out: local_control allow p=true -> excluded allow out ->
forall s t:state 64 F,evaluate(p,s)<>(Some out,t).
Proof.
induction p;intro Safe;try discriminate Safe;intro X;try solve [apply while_excludes with (allow:=allow);[exact X|apply IHp;assumption]].
all:intros st t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- discriminate E.
- destruct v;try discriminate Safe;destruct (eval st e);[destruct (is_valid_value _ _ _ _)|];try discriminate E;injection E as <- _;contradiction.
- apply Bool.andb_true_iff in Safe as [A B];destruct (evaluate(p1,st)) as [[r|] u] eqn:U;[injection E as -> ->;exact (IHp1 A X _ _ U)|exact (IHp2 B X _ _ E)].
- apply Bool.andb_true_iff in Safe as [A B];destruct (eval st e) as [[[w]| | ]|];try solve [injection E as <- _;contradiction];destruct (negb _) in E;[exact (IHp1 A X _ _ E)|exact (IHp2 B X _ _ E)].
- destruct o as [[[[kind key]|][handler|]]|];try destruct kind;try discriminate Safe.
destruct (extra.OPT_MMAP _ _);[|injection E as <- _;contradiction];destruct (lookup_code _ _ _) as [[b [ls sh]]|];[|injection E as <- _;contradiction].
destruct (clock st=?0);[injection E as <- _;contradiction|];rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [[r|] u];[destruct r|];try solve [injection E as <- _;contradiction].
destruct (negb _) in E;[injection E as <- _;contradiction|];destruct (is_valid_value _ _ _ _);[discriminate E|injection E as <- _;contradiction].
- destruct (extra.OPT_MMAP _ _);[|injection E as <- _;contradiction];destruct (lookup_code _ _ _) as [[b [ls sh]]|];[|injection E as <- _;contradiction].
destruct (clock st=?0);[injection E as <- _;contradiction|];rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [[r|] u];[destruct r|];try solve [injection E as <- _;contradiction].
destruct (_ && _)%bool;[|injection E as <- _;contradiction];destruct (evaluate(p,_)) as [r z] eqn:B;injection E as -> _;exact (IHp Safe X _ _ B).
- destruct (eval st e);[destruct (_<=?_)|];injection E as <- _;cbn [excluded local_control] in X,Safe;congruence || contradiction.
Qed.
Definition inverse_answer a ret:=exists x,number ret x /\ represents a 1 x.
Definition exit_guard key aux:=If (Cmp Equal (Op Or [digit_expr key 1;digit_expr key 2;digit_expr key 3]) (panLang.Const(n2w 0)))
(If (Cmp Equal (digit_expr key 0) (panLang.Const(n2w 1))) (panLang.Return(Var Local aux)) panLang.Skip) panLang.Skip.
Lemma guard_answer {F} (s:state 64 F) a key aux :
side_residue s a key aux -> checks s (exit_guard key aux) (fun u=>u=s) (inverse_answer a).
Proof.
intros (n & x & (v & V & i & j & k & l & -> & <-) & (q & Q & X) & Rep).
apply checks_if;[|intros _;apply checks_skip;reflexivity].
intros w G NZ;cbn [eval digit_expr extra.OPT_MMAP] in G;rewrite V in G.
change (Some(ValWord(if bool_decide(word_or j (word_or k (word_or l (n2w 0)))=n2w 0) then n2w 1 else n2w 0))=Some(ValWord w)) in G.
destruct (bool_decide _) eqn:Z;[|injection G as <-;contradiction].
apply bool_decide_spec in Z;apply word_or_zero in Z as [-> Z];apply word_or_zero in Z as [-> Z];apply word_or_zero in Z as [-> _].
apply checks_if;[|intros _;apply checks_skip;reflexivity].
intros d D Nnz;cbn [eval digit_expr] in D;rewrite V in D.
change (Some(ValWord(if bool_decide(i=n2w 1) then n2w 1 else n2w 0))=Some(ValWord d)) in D.
destruct (bool_decide _) eqn:I;[|injection D as <-;contradiction];apply bool_decide_spec in I;subst i.
apply checks_ret;intros ret R;cbn [eval] in R;rewrite Q in R;injection R as <-;exists x;split;assumption.
Qed.
Lemma invariant_check {F} (s:state 64 F) p a : local_control false p=true ->
(forall t,evaluate(p,s)=(None,t) -> inverse_residues t a) ->
checks s p (fun t=>inverse_residues t a) (inverse_answer a).
Proof.
intros Safe Next r t E;destruct r as [res|];[destruct res;try exact Logic.I;exfalso;eapply (local_control_sound false p (panSem.Return _) Safe eq_refl _ _ E)|apply Next,E].
Qed.
Lemma checks_follow {F} (s:state 64 F) p q pre fall ret :
checks s p pre ret -> (forall u,pre u -> checks u q fall ret) -> checks s (Seq p q) fall ret.
Proof. intros P Q;apply checks_seq;intros r t E;specialize (P _ _ E);destruct r as [res|];[exact P|apply Q,P]. Qed.
Theorem inverse_iteration_residue {F} (s:state 64 F) a : code s=guest_table -> inverse_residues s a ->
checks s inverse_step_body (fun t=>inverse_residues t a) (inverse_answer a).
Proof.
intros C I;rewrite inverse_body_eq;destruct I as (U & V & M).
eapply checks_follow;[exact (guard_answer s a u_key x1_key U)|];intros z ->.
eapply checks_follow;[exact (guard_answer s a v_key x2_key V)|];intros z ->.
eapply checks_follow with (pre:=fun t=>code t=guest_table /\ inverse_residues t a).
- intros r t E;destruct r as [res|];[destruct res;try exact Logic.I;exfalso;eapply (local_control_sound false (half_loop u_key x1_key) (panSem.Return _) eq_refl eq_refl _ _ E)|].
destruct (half_loop_residue s t a u_key x1_key ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) C M U E) as (Nu & Mt & Keep).
split;[exact (eq_trans (evaluate_code_invariant _ _ _ _ E) C)|split;[exact Nu|split;[eapply (move_side s);[apply Keep;discriminate|apply Keep;discriminate|exact V]|exact Mt]]].
- intros t (Ct & Ut & Vt & Mt);eapply checks_follow with (pre:=fun z=>code z=guest_table /\ inverse_residues z a).
+ intros r z E;destruct r as [res|];[destruct res;try exact Logic.I;exfalso;eapply (local_control_sound false (half_loop v_key x2_key) (panSem.Return _) eq_refl eq_refl _ _ E)|].
destruct (half_loop_residue t z a v_key x2_key ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Ct Mt Vt E) as (Nv & Mz & Keep).
split;[exact (eq_trans (evaluate_code_invariant _ _ _ _ E) Ct)|split;[eapply (move_side t);[apply Keep;discriminate|apply Keep;discriminate|exact Ut]|exact (conj Nv Mz)]].
+ intros z [Cz Iz];apply invariant_check;[reflexivity|intros last B;exact (update_residues z last a Cz Iz B)].
Qed.
Theorem inverse_loop_answer {F} (s:state 64 F) a : code s=guest_table -> inverse_residues s a ->
checks s inverse_loop (fun _=>False) (inverse_answer a).
Proof.
remember (clock s) as k eqn:K;revert s K;induction k as [k IH] using (well_founded_induction N.lt_wf_0).
intros s K C I r t E;change (inverse_loop) with (While (panLang.Const(n2w 1)) inverse_step_body) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;change (negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
destruct (clock s=?0) eqn:Z;[injection E as <- <-;exact Logic.I|apply N.eqb_neq in Z];rewrite fix_clock_evaluate in E.
destruct (evaluate(inverse_step_body,dec_clock s)) as [out u] eqn:B.
pose proof(inverse_iteration_residue (dec_clock s) a C I out u B) as Post.
destruct out as [res|];[destruct res|];try solve [injection E as <- <-;exact Post].
- exfalso;exact (local_control_sound true inverse_step_body panSem.Break eq_refl Logic.I _ _ B).
- exfalso;exact (inverse_no_continue _ _ B).
- pose proof(evaluate_clock _ _ _ _ B) as Bound;cbn [dec_clock set_clock clock] in Bound.
exact (IH (clock u) ltac:(lia) u eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ B) C) Post r t E).
Qed.
End Qz15f.
