From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0006 ProofBatch0004 ProofBatch0012 ProofBatch0005 ProofBatch0007 ProofBatch0001 ProofBatch0002 ProofBatch0008 ProofBatch0010 ProofBatch0011 ProofBatch0009.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module Qz1a0.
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
Import Ast.
Import Qzcd Qz76 Qzc8 Qzc7.
Import Qz195 Qz61 Qzb5.
Local Opaque guest_table.
Import Qz196 Qz19b.
Import Qz19d Qz1 Qzed Qz2c Qzb6.









Import Qz19f.
Definition storage_pending := [85;240;241;242;244;245;250]%nat.
End Qz1a0.

Module Qz1a1.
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
Import Ast.
Import Qzcd Qz76 Qzc8 Qzc7.
Import Qz195 Qz61 Qzb5.
Local Opaque guest_table.
Import Qz196 Qz19b.
Import Qz19c Qz19d Qz19e Qz1a0 Qzed Qz2c Qz19f Qz1.
Definition original_work := original_overhead+storage_read_work.


Definition write_path orig current :=
let ord:=normal_lookup (affine_prices 2) in
priced_path ord (put_ordered ord (strlit "get_storage_original") orig) sstore_effects
(strlit "get_storage") current (function_body guestFn_op_sstore).
Definition sstore_work := 4971464577897956904444706464591755261814671496012380777873193+original_work+current_work.


Local Opaque affine_prices original_work current_work sstore_work.
End Qz1a1.

Module Qz1a2.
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
Import Qz55 Qzea Qze8 Qze9 Qza1 Qzed.
Import Qzee Qz47.
Import Qz106 Qzcd Qzb5.
Import Qzcf.
Import Qz63 Qz2c Qz1a1 Qzcb Qz76.






Local Opaque hash_precompile_table normal_lookup.








Fixpoint maximum_price (qs:list (option N)) : option N:=match qs with
| []=>Some 0 | Some q::tail=>option_map (N.max q) (maximum_price tail) | None::_=>None end.
End Qz1a2.

Module Qz1a3.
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
Definition jd_loop := match function_body guestFn_compute_jumpdests with
| DecCall _ _ _ _ (Seq _ (Dec _ _ _ (Seq p _)))=>p|_=>panLang.Skip end.
Definition jd_body := match jd_loop with While _ p=>p | _=>panLang.Skip end.
Definition jd_choice := match jd_body with Dec _ _ _ (Dec _ _ _ (Seq p _))=>p|_=>panLang.Skip end.
Definition jd_guard := match jd_choice with If _ _ (If g _ _)=>g | _=>panLang.Const(n2w 0) end.
Definition jd_width := match jd_choice with If _ _ (If _ (Assign _ _ e) _)=>e | _=>panLang.Const(n2w 0) end.
Definition adv_key:=strlit "adv".
Definition adv_ok {F} (s:state 64 F) := exists w,has_word s adv_key w /\ 1<=w2n w<=33.
Definition preserves_adv {F} p := forall (s t:state 64 F),adv_ok s -> evaluate(p,s)=(None,t) -> adv_ok t.
Lemma adv_unchanged {F} p : counter_effect adv_key p=Some 0 -> @preserves_adv F p.
Proof.
intros delta s t (w & V & B) E;pose proof (counter_effect_sound _ _ _ delta s w V) as Stay;rewrite E,(proj1 WORD_ADD_0) in Stay;exists w;auto.
Qed.
Lemma adv_literal {F} (w:word 64) : 1<=w2n w<=33 -> @preserves_adv F (Assign Local adv_key (panLang.Const w)).
Proof.
intros bound s t _ E;destruct (assignment_state _ _ _ _ E) as (v & [= <-] & ->).
exists w;split;[unfold adv_key;msg_locals|exact bound].
Qed.
Lemma adv_sequence {F} p q : @preserves_adv F p -> @preserves_adv F q -> @preserves_adv F (Seq p q).
Proof. intros P Q s t A E;destruct (seq_done _ _ _ _ E) as (u & L & R);exact (Q u t (P s u A L) R). Qed.
Lemma adv_branch {F} g p q : @preserves_adv F p -> @preserves_adv F q -> @preserves_adv F (If g p q).
Proof.
intros P Q s t A E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval s g) as [[[w]| | ]|];try discriminate E;destruct (negb _);[exact (P s t A E)|exact (Q s t A E)].
Qed.
Lemma adv_decl {F} key sh e p : key<>adv_key -> @preserves_adv F p -> @preserves_adv F (Dec key sh e p).
Proof.
intros diff P s t (w & V & B) E;destruct (normal_decl _ _ _ _ _ _ E) as (v & u & _ & Body & ->).
assert (A:adv_ok (set_var key v s)) by (exists w;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence|exact B]).
destruct (P _ _ A Body) as (w' & W & Bound);exists w';split;[eapply leave_word;eassumption|exact Bound].
Qed.
Ltac jd_constants :=
first [apply adv_unchanged;reflexivity|apply adv_literal;vm_compute;split;discriminate|
apply adv_branch;jd_constants|apply adv_sequence;jd_constants|apply adv_decl;[discriminate|jd_constants]].
Definition jd_lookahead:=match jd_choice with If _ _ (If _ _ p)=>p|_=>panLang.Skip end.
Lemma lookahead_width {F} : @preserves_adv F jd_lookahead.
Proof. unfold jd_lookahead,jd_choice,jd_body,jd_loop;cbn [function_body guestFn_compute_jumpdests body];jd_constants. Qed.

Lemma push_width {F} (s:state 64 F) op flag :
has_word s (strlit "op") op -> eval s jd_guard=Some(ValWord flag) -> flag<>n2w 0 ->
exists w,eval s jd_width=Some(ValWord w) /\ 1<=w2n w<=33.
Proof.
intros Op G NZ;cbn [jd_guard jd_choice jd_body jd_loop function_body guestFn_compute_jumpdests body eval extra.OPT_MMAP] in G;rewrite !Op in G;cbn [ValWord] in G.
destruct (word_cmp NotLower op (n2w 96)) eqn:L,(word_cmp NotLower (n2w 127) op) eqn:H;
change (Some(ValWord(n2w 0))=Some(ValWord flag)) in G || change (Some(ValWord(n2w 1))=Some(ValWord flag)) in G;
injection G as <-;try solve [exfalso;apply NZ;reflexivity].
change (negb(word_lo op (n2w 96))=true) in L;change (negb(word_lo (n2w 127) op)=true) in H.
rewrite word_lo_w2n in L,H;change (w2n(n2w 96:word 64)) with 96 in L;change (w2n(n2w 127:word 64)) with 127 in H.
apply Bool.negb_true_iff,N.ltb_ge in L;apply Bool.negb_true_iff,N.ltb_ge in H.
exists ((op-n2w 96)+n2w 2)%w;split.
- cbn [jd_width jd_choice jd_body jd_loop function_body guestFn_compute_jumpdests body eval extra.OPT_MMAP];rewrite Op.
change (Some(ValWord((op-n2w 96)+(n2w 2+n2w 0))%w)=Some(ValWord((op-n2w 96)+n2w 2)%w));rewrite (proj1 WORD_ADD_0);reflexivity.
- unfold word_add;rewrite w2n_n2w,word_sub_w2n by (apply WORD_LS;exact L).
change (1<=(w2n op-96+2) mod 18446744073709551616<=33);rewrite N.mod_small by lia;lia.
Qed.
Lemma jd_choice_width {F} (s t:state 64 F) op : has_word s (strlit "op") op -> adv_ok s ->
evaluate(jd_choice,s)=(None,t) -> adv_ok t.
Proof.
intros O A E;set (first:=match jd_choice with If g _ _=>g|_=>panLang.Const(n2w 0) end).
set (mark:=match jd_choice with If _ p _=>p|_=>panLang.Skip end).
change (evaluate(If first mark (If jd_guard (Assign Local adv_key jd_width) jd_lookahead),s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval s first) as [[[v]| | ]|];try discriminate E.
destruct (negb _);[exact (adv_unchanged mark eq_refl s t A E)|].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval s jd_guard) as [[[flag]| | ]|] eqn:G;try discriminate E.
destruct (bool_decide (flag=n2w 0)) eqn:Z;[exact (lookahead_width s t A E)|].
assert (NZ:flag<>n2w 0) by (intro eq;apply (proj2 (bool_decide_spec _)) in eq;congruence).
destruct (push_width s op flag O G NZ) as (w & W & Bound).
destruct (assignment_state _ _ _ _ E) as (val & V & ->);rewrite W in V;injection V as <-.
exists w;split;[unfold adv_key;msg_locals|exact Bound].
Qed.
End Qz1a3.

Module Qz1a4.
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
Definition jd_addr : exp 64:=Op Add [Var Local (strlit "code");Var Local (strlit "pc")].
Definition jd_rank {F} (s:state 64 F) := match eval s jd_addr with
| Some(Val(Word w))=>heapEnd-N.max sourceBase (w2n w)|_=>0 end.
Lemma jd_advance {F} (s t:state 64 F) : mapped s -> evaluate(jd_body,s)=(None,t) -> jd_rank t<jd_rank s.
Proof.
intros M E;destruct (normal_decl _ _ _ _ _ _ E) as (byte & u & Read & Inner & ->).
change (eval s (LoadByte jd_addr)=Some byte) in Read.
destruct (loaded_inside true jd_addr s byte (proj2 M) Read) as (addr & Addr & [Low High]).
destruct (addition_inputs _ _ _ _ Addr) as (base & idx & Base & Idx & Eq);injection Eq as ->.
cbn [eval] in Read;rewrite Addr in Read;cbn [ValWord] in Read;destruct (mem_load_byte _ _ _ _);try discriminate Read;injection Read as <-.
match type of Inner with evaluate(_,?u0)=_=>set (opst:=u0) in * end.
destruct (normal_decl _ _ _ _ _ _ Inner) as (init & final & [= <-] & Run & ->).
match type of Run with evaluate(_,?u0)=_=>set (entry:=u0) in * end.
destruct (seq_done _ _ _ _ Run) as (mid & Choice & Inc).
change (evaluate(jd_choice,entry)=(None,mid)) in Choice.
assert (O:exists op,has_word entry (strlit "op") op) by (unfold entry,opst,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;eexists;reflexivity).
destruct O as [op O].
assert (A:adv_ok entry) by (exists (n2w 1);split;[unfold entry,opst,adv_key;msg_locals|change (1<=1<=33);lia]).
destruct (jd_choice_width entry mid op O A Choice) as (d & D & Small).
change (has_word s (strlit "pc") idx) in Idx;change (has_word s (strlit "code") base) in Base.
assert (I:has_word entry (strlit "pc") idx) by (unfold entry,opst;msg_locals).
pose proof (counter_effect_sound (strlit "pc") jd_choice 0 eq_refl entry idx I) as Same;rewrite Choice,(proj1 WORD_ADD_0) in Same.
destruct (assignment_state _ _ _ _ Inc) as (next & Val & ->).
pose proof (sum_of_loads mid (Var Local (strlit "pc")) (Var Local adv_key) idx d Same D) as Sum.
unfold adv_key in Sum;rewrite Sum in Val;injection Val as <-.
set (endst:=set_var (strlit "pc") (ValWord(idx+d)%w) mid).
assert (Pc:has_word (leave_local s (leave_local opst endst (strlit "adv")) (strlit "op")) (strlit "pc") (idx+d)%w).
{ apply leave_word;[discriminate|apply leave_word;[discriminate|unfold endst;msg_locals]]. }
pose proof (counter_effect_sound (strlit "code") jd_body 0 eq_refl s base Base) as Stay.
rewrite E,(proj1 WORD_ADD_0) in Stay;fold endst in Stay.
unfold jd_rank;rewrite Addr;unfold jd_addr;rewrite (sum_of_loads _ (Var Local (strlit "code")) (Var Local (strlit "pc")) base (idx+d)%w Stay Pc).
cbn [ValWord];rewrite WORD_ADD_ASSOC;unfold word_add at 1;rewrite w2n_n2w.
rewrite N.mod_small by (change (dimword 64) with 18446744073709551616;change heapEnd with 33806089704 in High;lia).
rewrite !N.max_r by lia;lia.
Qed.

Definition jd_limit := 1+(heapEnd-sourceBase).
Definition jd_extra callee (g:exp 64) (p:prog 64) :=option_map
(fun cost=>(statement_steps (While g p)+cost)*jd_limit) (normal_quote callee p).
Definition jd_test := Cmp Lower (Var Local (strlit "pc")) (Var Local (strlit "n")) : exp 64.
Lemma jd_costed_loop {F} price : @fine_budget F statement_steps jd_body price ->
let d:=statement_steps jd_loop in @fine_budget F statement_steps jd_loop (d+(d+price)*jd_limit).
Proof.
intros paid d s r t k M E ok W.
eapply N.le_trans with (m:=d+(d+price)*(1+jd_rank s)).
- eapply (ranked_fine_work statement_steps jd_test jd_body (fun st n=>mapped st /\ n=1+jd_rank st) price);
[|exact (conj M eq_refl)|exact E|exact ok|exact W].
intros st j v res u [Map ->] _ _ _ Run Good;split;[intros h;exact (paid (dec_clock st) res u h Map Run Good)|].
destruct res as [exit|];[destruct exit|];try lia.
+ exfalso;exact (no_continue_checked jd_body eq_refl _ _ Run).
+ exists (1+jd_rank u);split;[|split;[exact (mapped_preserved _ _ _ _ Run Map)|reflexivity]].
pose proof (jd_advance (dec_clock st) u Map Run) as Lt;change (jd_rank (dec_clock st)) with (jd_rank st) in Lt;lia.
- apply N.add_le_mono_l,N.mul_le_mono_l,N.add_le_mono_l;unfold jd_rank.
destruct (eval s jd_addr) as [[[w]| | ]|];try apply N.le_0_l;apply N.sub_le_mono_l,N.le_max_l.
Qed.
Lemma jd_obligations {F} c : @normal_env F c -> @loop_obligations (jd_extra c) F (function_body guestFn_compute_jumpdests).
Proof.
intros env;cbn [function_body guestFn_compute_jumpdests body loop_obligations];repeat split.
intros n Q;change (jd_extra c jd_test jd_body=Some n) in Q;unfold jd_extra in Q.
destruct (normal_quote c jd_body) as [price|] eqn:P;[|discriminate Q];injection Q as <-.
exact (jd_costed_loop price (@normal_quote_sound F c env jd_body price P)).
Qed.
Import Qz106.
Definition jumpdest_quote := normal_quote_using (jd_extra (normal_lookup hash_precompile_table)) (normal_lookup hash_precompile_table) (function_body guestFn_compute_jumpdests).
Lemma jumpdest_quote_sound {F} n : jumpdest_quote=Some n -> @fine_budget F statement_steps (function_body guestFn_compute_jumpdests) n.
Proof. exact (@normal_quote_using_sound F (jd_extra (normal_lookup hash_precompile_table)) (normal_lookup hash_precompile_table) hash_precompile_sound _ n (jd_obligations _ hash_precompile_sound)). Qed.
Definition jumpdest_work:=5856480360445.
Example checked_jumpdest_quote : jumpdest_quote=Some jumpdest_work.
Proof. vm_compute;reflexivity. Qed.
Theorem jumpdest_work_sound {F} : @fine_budget F statement_steps (function_body guestFn_compute_jumpdests) jumpdest_work.
Proof. exact (@jumpdest_quote_sound F jumpdest_work checked_jumpdest_quote). Qed.
End Qz1a4.

Module Qz1a5.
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
Import Qz194 Qz1a2 Qzb Qzc Qz7f Qz80 Qzc7 Qzcf Qzc8 Qz3 Qz5 Qz106 Qz1a4 Qz76 Qz18 Qz1a1 Qzcb Qz2c Qz63 Qz1.
Open Scope N_scope.
Definition improve_scan_sites (table:summary_map) (f:mlstring):summary_map :=
match FLOOKUP guest_table f with
|Some(_, (body,_))=>match scan_site_quote (normal_lookup table) body with
|Some q=>match normal_lookup table f with
|Some old=>if q <? old then table |+ (f,q) else table
|None=>table |+ (f,q) end
|None=>table end
|None=>table end.
Local Opaque guest_table normal_lookup.
Lemma improve_scan_sites_sound {F} table f : @normal_env F (normal_lookup table) ->
@normal_env F (normal_lookup (improve_scan_sites table f)).
Proof.
intro Env;unfold improve_scan_sites;destruct (FLOOKUP guest_table f) as [[ps [p sh]]|] eqn:Fn;[|exact Env].
destruct (scan_site_quote _ _) as [q|] eqn:Q;[|exact Env].
pose proof (put_body_bound table f ps p sh q Env Fn (scan_site_quote_sound _ Env p q Q)) as New.
destruct (normal_lookup table f) as [old|];[destruct (q <? old)|];assumption.
Qed.
















(** Frame creation and opening do not call a precompile. Their prices can
    be certified using only the proven jump-destination price. *)
Definition constructor_seed:=hash_precompile_table |+ (strlit "compute_jumpdests",jumpdest_work).
Definition constructor_prices:=List.fold_left improve_scan_sites [strlit "frame_new";strlit "frame_open"] constructor_seed.
Lemma constructor_env {F}:@normal_env F (normal_lookup constructor_prices).
Proof.
assert (JD:FLOOKUP guest_table (strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(function_body guestFn_compute_jumpdests,One))) by (vm_compute;reflexivity).
exact (fold_property improve_scan_sites (fun t=>@normal_env F (normal_lookup t)) (@improve_scan_sites_sound F) [strlit "frame_new";strlit "frame_open"] constructor_seed (@put_body_bound F _ _ _ _ _ _ hash_precompile_sound JD jumpdest_work_sound)).
Qed.
Example checked_constructor_prices : (normal_lookup constructor_prices (strlit "frame_new"),normal_lookup constructor_prices (strlit "frame_open"))=(Some 5856480363841,Some 5856480364847).
Proof. vm_compute;reflexivity. Qed.
End Qz1a5.

Module Qz1a6.
Import Base Classical.
Import finite_map.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qz192 Qz76 Qz14f Qz7f Qz80 Qzc7 Qzc8 Qzcf Qz1a5 Qzb Qz18 Qz5 Qz3 Qz2c Qz10 Qzc Qz1.
Open Scope N_scope.
Definition access_table_seed:summary_map:=FEMPTY |+ (strlit "htab_find_leaf",167189148973).
Lemma access_seed_sound {F}:@normal_env F (normal_lookup access_table_seed).
Proof.
assert (D:FLOOKUP guest_table (strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
assert (Empty:@normal_env F (normal_lookup FEMPTY)) by (intros f args p sh k Fn Q;apply (@normal_seed_sound F f args p sh k Fn);unfold normal_lookup in Q;rewrite FLOOKUP_EMPTY in Q;exact Q).
exact (@put_body_bound F _ _ _ _ _ _ Empty D (from_ticks_sound _ _ _ (f_equal (fun t=>fst(fst t)) checked_access_prices) mapped_leaf_budget)).
Qed.
Definition repriced_access_names:=List.map strlit [
"stack_pop";"st_be32";"bswap64";"st_be64";"to_address_masked";
"htab_find_leaf";"memeq";
"htab_has";"is_warm_address";"access_gas_cost";"charge_gas";"trap_with";"alloc";"memcpy";
"htab_grow";
"htab_new_node";
"htab_new_leaf";
"htab_first_diff";
"htab_new_internal";
"htab_set";"warm_address";"warm_after_charge";
"htab_get";"record_pre_state_read";"heap_mark";"memzero";"keccak_f1600";"keccak_absorb_block";"keccak256";"key_to_nibbles";"mpt_fail";"trie_walk";"trie_lookup";"heap_release";"ws_account_leaf";"rlp_fail";
"rlp_read_length";"rlp_item_header";"scratch_mark";"scratch_release";"scratch_alloc";"_rlp_validate_items_body";"rlp_validate_items";"rlp_item_total";"rlp_list_count";"rlp_item";"rlp_decode_fully";"rlp_item_total_unchecked";"rlp_list_to_slices";"decode_account_from_leaf";"ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"acct_new";"acct_empty";"get_account";"stack_push";"pc_add";
"op_balance";"sk_make";"nodedb_lookup";"ws_get_code";"get_code";"ext_code_of";"stack_push_word";
"op_extcodesize";"sat_word";"add_sat";"ceil32";"words_of";"u256_is_zero";"mul64x64";"memory_gas_cost";"extend_memory_cost1";"frame_mem_alloc";"extend_memory";"buffer_read";
"op_extcodecopy";"acct_is_empty";"u256_from_be";
"op_extcodehash";
"op_selfbalance"].
Definition add_cell_priced (m:summary_map) f :=
if bool_decide (f=strlit "htab_set") then
match normal_quote_using insert_cell_extra (normal_lookup m) (function_body guestFn_htab_set) with
|Some n=>m |+ (f,n)|None=>add_with_ticks m f end
else add_with_ticks m f.
Lemma add_cell_priced_sound {F} m f : @normal_env F (normal_lookup m) ->
@normal_env F (normal_lookup (add_cell_priced m f)).
Proof.
intro S;unfold add_cell_priced;destruct (bool_decide _) eqn:Is;[|exact (add_with_ticks_sound m f S)].
apply bool_decide_spec in Is;subst f.
destruct (normal_quote_using _ _ _) as [n|] eqn:Q;[|apply add_with_ticks_sound,S].
assert (D:FLOOKUP guest_table (strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One))) by (vm_compute;reflexivity).
exact (put_body_bound m _ _ _ _ _ S D (normal_quote_using_sound _ _ S _ _ insert_cell_checked Q)).
Qed.
Definition access_leaf_table:=List.fold_left add_cell_priced repriced_access_names access_table_seed.
Lemma access_leaf_table_sound {F}:@normal_env F (normal_lookup access_leaf_table).
Proof. exact (fold_property add_cell_priced (fun t=>@normal_env F (normal_lookup t)) (@add_cell_priced_sound F) repriced_access_names access_table_seed (@access_seed_sound F)). Qed.












Import Qzed Qz8c.
End Qz1a6.

Module Qz1a7.
Import Base.
Import string.
Import mlstring.
Import Ast.
Import Qz191 Qzc7 Qz80 Qz1a6 Qz3.
Open Scope N_scope.




Import Qz18f.
Import GasLimit.
Definition suffix_work := 4971464577897956904325267353802505861107632379721827322409092.












(** Each successful fee payment is at least 100. Even charging the maximum
    table-growth rate for every payment improves the former per-gas bound. *)
End Qz1a7.

Module Qz1a8.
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
Lemma store64_lookup:FLOOKUP guest_table(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(function_body guestFn_st_be64,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma to_address_masked_writes {F} (s t:state 64 F) ev ret:
code s=guest_table -> FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
w2n ev+260<=dimword 64 ->
evaluate(function_body guestFn_to_address_masked,s)=(Some(panSem.Return ret),t) ->
writes_in s t (w2n ev+240) 20.
Proof.
intros Code Ev Fit Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (v & fin & Base & Body & ->).
change (eval s (gas_addr(strlit "ev")240)=Some v) in Base.
rewrite (gas_address_eval _ _ ev 240 Ev) in Base;injection Base as <-.
set (a:=(ev+n2w 240)%w) in *;set (entry:=set_var(strlit "a")(ValWord a) s) in *.
assert (A:w2n a=w2n ev+240) by (unfold a;apply frame_slot_offset;lia).
assert (Aa:has_word entry (strlit "a") a) by apply bind_same.
destruct (call_store_range _ _ entry fin (Var Local(strlit "a")) _ _ _ a (w2n ev+240) 20 store32_lookup Code Aa
(fun u z rv _ Pu B=>st_be32_writes u z a rv (w2n ev+240) 20 Pu ltac:(lia) ltac:(lia) ltac:(lia) B) Body)
as (u & Lu & Cu & W & T).
assert (Au:has_word u (strlit "a") a) by (unfold has_word;rewrite Lu;exact Aa).
assert (O4:w2n(a+n2w 4)%w=w2n a+4) by (apply frame_slot_offset;lia).
destruct (call_store_range _ _ u fin _ _ _ _ _ (w2n ev+240) 20 store64_lookup Cu (local_offset_value u _ 4 a Au)
(fun v z rv C Pv B=>st_be64_writes v z _ rv (w2n ev+240) 20 C Pv ltac:(lia) ltac:(lia) ltac:(lia) B) T)
as (v & Lv & Cv & V & T').
assert (Av:has_word v (strlit "a") a) by (unfold has_word;rewrite Lv;exact Au).
assert (O12:w2n(a+n2w 12)%w=w2n a+12) by (apply frame_slot_offset;lia).
destruct (call_store_range _ _ v fin _ _ _ _ _ (w2n ev+240) 20 store64_lookup Cv (local_offset_value v _ 12 a Av)
(fun w z rv C Pw B=>st_be64_writes w z _ rv (w2n ev+240) 20 C Pw ltac:(lia) ltac:(lia) ltac:(lia) B) T')
as (w & _ & _ & Z & End).
exact(writes_in_trans _ _ _ _ _ W (writes_in_trans _ _ _ _ _ V (writes_in_trans _ _ _ _ _ Z (return_writes_in _ _ _ _ _ _ End)))).
Qed.




Local Opaque Qz1a6.access_leaf_table Qzc7.normal_lookup balance_tail Qz80.normal_quote suffix_work.
End Qz1a8.

Module Qz1a9.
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

Definition frame_opcode_fetch:exp 64:=LoadByte(Op Add [gas_load(strlit "ev")48;Var Local(strlit "pc")]).
Definition frame_error_call:prog 64:=Call(Some(None,None))(strlit "frame_exception")[Var Local(strlit "err")].
Definition frame_dispatch_call:prog 64:=Call(Some(None,Some(strlit "EvmErr",(strlit "err",frame_error_call))))
(strlit "op_dispatch")[frame_opcode_fetch].




Definition dispatch_entry {F} (s:state 64 F) op:=set_locals (FEMPTY |+ (strlit "op",ValWord op)) (dec_clock s).
Lemma frame_call_execution {F} (s t:state 64 F) op k:
code s=guest_table -> eval s frame_opcode_fetch=Some(ValWord op) ->
evaluate(frame_dispatch_call,s)=(None,t) -> source_work statement_steps frame_dispatch_call s=Some k ->
let entry:=dispatch_entry s op in
exists z j,source_work statement_steps dispatcher entry=Some j /\
((exists rv,evaluate(dispatcher,entry)=(Some(panSem.Return rv),z) /\ t=set_locals(locals s) z /\ k=8+j) \/
(exists exn h,evaluate(dispatcher,entry)=(Some(Exception(strlit "EvmErr")exn),z) /\
let u:=set_var(strlit "err")exn(set_locals(locals s)z) in
evaluate(frame_error_call,u)=(None,t) /\ source_work statement_steps frame_error_call u=Some h /\ k=8+j+h)).
Proof.
intros Code Fetch E W entry.
assert (Fn:FLOOKUP guest_table(strlit "op_dispatch")=Some([(strlit "op",One)],(dispatcher,One))) by (vm_compute;reflexivity).
assert (L:lookup_code(code s)(strlit "op_dispatch")[ValWord op]=Some(dispatcher,((FEMPTY |+ (strlit "op",ValWord op)),One))).
{ unfold lookup_code;rewrite Code,Fn;match goal with |-context [bool_decide ?P]=>assert (B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity. }
rewrite evaluate_eqn in E;cbn [frame_dispatch_call evaluate_body extra.OPT_MMAP] in E;rewrite Fetch in E.
rewrite source_work_unfold in W;cbn [frame_dispatch_call work_layer] in W;unfold call_work in W;
cbn [extra.OPT_MMAP] in W;rewrite Fetch in W.
change (extra.OPT_MMAP (eval s) []) with (@Some (list(panSem.v 64)) []) in E,W.
cbn [option.OPTION_BIND] in E,W.
lazymatch type of E with context [lookup_code _ _ ?vs]=>change vs with [ValWord op] in E end.
lazymatch type of W with context [lookup_code _ _ ?vs]=>change vs with [ValWord op] in W end.
rewrite L in E,W;destruct (clock s=?0);try discriminate E;rewrite fix_clock_evaluate in E.
change (set_locals (FEMPTY |+ (strlit "op",ValWord op)) (dec_clock s)) with entry in E,W.
destruct (evaluate(dispatcher,entry)) as [[r|] z] eqn:Run;[destruct r|];try discriminate E.
all:destruct (source_work_total statement_steps dispatcher entry) as (j & J);rewrite J in W;exists z,j;split;[exact J|].
- destruct (negb _) in E;[discriminate E|];injection E as <-;left;eexists;split;[reflexivity|split;[reflexivity|]];injection W as <-;change (8+(j+0)=8+j);lia.
- destruct (bool_decide _) eqn:Tag in E,W;[|discriminate E];apply bool_decide_spec in Tag;subst.
destruct (FLOOKUP _ _) in E,W;[|discriminate E];destruct (_ && _)%bool in E,W;[|discriminate E].
lazymatch type of E with evaluate(_,?st)=_=>destruct(source_work_total statement_steps frame_error_call st) as (h & H) end.
rewrite H in W;injection W as <-;right;eexists _,h;split;[reflexivity|split;[exact E|split;[exact H|]]];change (8+(j+h)=8+j+h);lia.
Qed.
End Qz1a9.

Module Qz1aa.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz76 Qz106 Qz1a4 Qzc8 Qzcf Qzb Qz80 Qzc7 Qz5 Qz3 Qz7f Qz18 Qzc Qz10.
Open Scope N_scope.
Definition ready_seed:=hash_precompile_table |+ (strlit "compute_jumpdests",jumpdest_work).
Definition prep_helpers:=List.map strlit ["get_pre_state_account";"acct_is_empty";"is_account_alive";"get_delegated_code_address"].
Definition ready_table:=List.fold_left add_with_ticks prep_helpers ready_seed.
Definition dispatch_prep_quote:=normal_quote (normal_lookup ready_table) (function_body guestFn_prepare_dispatch).
Definition dispatch_prep_price:=19885858311591827617579760673718272046076810437319864443564883.
Example checked_dispatch_prep:dispatch_prep_quote=Some dispatch_prep_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque hash_precompile_table normal_lookup add_with_ticks.
Lemma ready_table_sound {F}:@normal_env F (normal_lookup ready_table).
Proof.
assert(JD:FLOOKUP guest_table (strlit "compute_jumpdests")=Some([(strlit "code",panLang.One);(strlit "n",panLang.One)],(function_body guestFn_compute_jumpdests,panLang.One))) by (vm_compute;reflexivity).
pose proof(@put_body_bound F _ _ _ _ _ _ hash_precompile_sound JD jumpdest_work_sound) as Seed.
exact(fold_property add_with_ticks (fun t=>@normal_env F (normal_lookup t)) (@add_with_ticks_sound F) prep_helpers ready_seed Seed).
Qed.
Theorem dispatch_prep_bound {F}:@fine_budget F statement_steps (function_body guestFn_prepare_dispatch) dispatch_prep_price.
Proof. exact(@normal_quote_sound F (normal_lookup ready_table) ready_table_sound _ _ checked_dispatch_prep). Qed.
End Qz1aa.

Module Qz1ab.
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

Import Qz42 Qz5e.
Definition table_base name : exp 64 := RField 0 (Var Local name).
Definition table_address name key : exp 64 := Op Add [table_base name;Panop Mul [Var Local key;Const(n2w 16)]].
Lemma table_address_at {F} (s:state 64 F) name key p i :
eval s (table_base name)=Some(ValWord p) -> has_word s key i ->
eval s (table_address name key)=Some(ValWord(indexed_word p i 16)).
Proof.
intros P I;unfold table_address;cbn [eval extra.OPT_MMAP] ;rewrite P,I.
change (Some(ValWord(p+((i*n2w 16)+n2w 0))%w)=Some(ValWord(indexed_word p i 16))).
rewrite (proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma table_base_preserved {F} name body (s t:state 64 F) r :
framed name body=true -> evaluate(body,s)=(r,t) -> resumes r ->
eval t (table_base name)=eval s (table_base name).
Proof. intros C E active;cbn [table_base eval];rewrite (framed_sound _ _ C s t r E active);reflexivity. Qed.
Lemma table_address_parts {F} (s:state 64 F) name key i w :
has_word s key i -> eval s (table_address name key)=Some(ValWord w) ->
exists p,eval s (table_base name)=Some(ValWord p) /\ w=indexed_word p i 16.
Proof.
intro I;unfold table_address;cbn [eval extra.OPT_MMAP];rewrite I.
destruct (eval s (table_base name)) as [[[p]|xs|nm xs]|] eqn:P;try discriminate.
intro H;change (Some(ValWord(p+((i*n2w 16)+n2w 0))%w)=Some(ValWord w)) in H.
rewrite (proj1 WORD_ADD_0) in H;injection H as <-;exists p;auto.
Qed.
Definition inside_table {F} name key body := forall (s t:state 64 F),
mapped s -> evaluate(body,s)=(None,t) -> exists w,eval s (table_address name key)=Some(ValWord w) /\ sourceBase<=w2n w<heapEnd.
End Qz1ab.

Module Qz1ac.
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
Import Qz5e Qz38 Qz5d Qz5 Qz3 Qz0.
Import Ast.

Import Qz1ab Qz40 Qz42.
Definition access_outer := match function_body guestFn_decode_access_list with
| DecCall _ _ _ _ (DecCall _ _ _ _ (Dec _ _ _ (Seq (While _ b) _)))=>b | _=>panLang.Skip end.
Fixpoint first_while (p:prog 64) : option (exp 64*prog 64) :=
match p with While g b=>Some(g,b) | Seq a b | If _ a b=>match first_while a with Some v=>Some v|None=>first_while b end
| Dec _ _ _ q | DecCall _ _ _ _ q=>first_while q | _=>None end.
Definition access_inner := match first_while access_outer with Some(_,b)=>b|None=>panLang.Skip end.
Lemma access_outer_inside {F} : @inside_table F (strlit "lst") (strlit "i") access_outer.
Proof. intros s t M E. destruct (head_read_active access_outer (table_address (strlit "lst") (strlit "i")) false s t None eq_refl E (or_introl eq_refl)) as [v V].
exact (loaded_inside _ _ _ _ (proj2 M) V). Qed.

Lemma first_bind_argument {F} dst sh f e es p (s t:state 64 F) ret :
evaluate(DecCall dst sh f (e::es) p,s)=(Some(panSem.Return ret),t) ->
exists v,eval s e=Some v.
Proof. rewrite evaluate_eqn;cbn [evaluate_body extra.OPT_MMAP];destruct (eval s e);[eauto|discriminate]. Qed.
Lemma fixed_bytes_lookup : FLOOKUP guest_table (strlit "tx_fixed_bytes")=Some
([(strlit "arr",One);(strlit "i",One);(strlit "width",One)],(function_body guestFn_tx_fixed_bytes,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
Lemma fixed_bytes_read {F} arr idx width p ls sh (s t:state 64 F) ret :
mapped s -> lookup_code guest_table (strlit "tx_fixed_bytes") [arr;idx;width]=Some(p,(ls,sh)) ->
evaluate(p,set_locals ls s)=(Some(panSem.Return ret),t) ->
exists a i,arr=ValWord a /\ idx=ValWord i /\ sourceBase<=w2n (indexed_word a i 16)<heapEnd.
Proof.
intros M L E;unfold lookup_code in L;rewrite fixed_bytes_lookup in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
unfold function_body in E;cbn [guestFn_tx_fixed_bytes body] in E.
apply first_bind_argument in E as [v V].
match type of V with eval ?entry _=_=>set (st:=entry) in V end.
destruct (loaded_inside false (indexed_address (strlit "arr") (strlit "i") 16) st v (proj2 M) V) as (w & A & bound).
destruct (indexed_inputs _ _ _ _ _ A) as (a & i & P & I & Eq);injection Eq as ->.
assert (A':Some arr=Some(ValWord a)).
{ unfold has_word,st in P;cbn [set_locals locals] in P.
change (FLOOKUP (((FEMPTY |+ (strlit "arr",arr)) |+ (strlit "i",idx)) |+ (strlit "width",width)) (strlit "arr")=Some(ValWord a)) in P.
rewrite !FLOOKUP_UPDATE in P;exact P. }
assert (I':Some idx=Some(ValWord i)).
{ unfold has_word,st in I;cbn [set_locals locals] in I.
change (FLOOKUP (((FEMPTY |+ (strlit "arr",arr)) |+ (strlit "i",idx)) |+ (strlit "width",width)) (strlit "i")=Some(ValWord i)) in I.
rewrite !FLOOKUP_UPDATE in I;exact I. }
injection A' as ->;injection I' as ->;exists a,i;auto.
Qed.
Definition inner_tail := match access_inner with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma access_inner_inside {F} : @inside_table F (strlit "slots") (strlit "j") access_inner.
Proof.
intros s t M E;change access_inner with (DecCall (strlit "k") One (strlit "tx_fixed_bytes")
[table_base (strlit "slots");Var Local (strlit "j");Const(n2w 32)] inner_tail) in E.
destruct (normal_bind _ _ _ _ _ _ _ E) as (vs & p & ls & sh & ret & z & u & Args & Look & B & _).
cbn [extra.OPT_MMAP] in Args;destruct (eval s (table_base (strlit "slots"))) as [arr|] eqn:A;[|discriminate Args].
destruct (eval s (Var Local (strlit "j"))) as [idx|] eqn:I;[|discriminate Args].
injection Args as <-;rewrite (proj1 M) in Look.
destruct (fixed_bytes_read arr idx (ValWord(n2w 32)) _ _ _ (dec_clock s) _ _ M Look B) as (a & i & -> & -> & bound).
exists (indexed_word a i 16);split;[apply table_address_at;assumption|exact bound].
Qed.
End Qz1ac.

Module Qz1ad.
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

Import Qz42 Qz5e.
Import Qz4a Qz1ab Qz7f Qzc Qz10.
Import string.
Import mlstring.
Import Ast.
Import Qz1ab Qz7f Qzc Qz10 Qz1ac Qz3 Qz6.
Definition auth_loop:=match Qz1ac.first_while (function_body guestFn_set_delegation) with
| Some (g,b)=>While g b|None=>Skip end.
Definition auth_item:=match auth_loop with While _ b=>b|_=>Skip end.
Definition auth_address:=indexed_address(strlit "auths")(strlit "i")120.
Local Opaque evaluate.
Lemma auth_item_mapped {F} (s t:state 64 F):mapped s ->evaluate(auth_item,s)=(None,t) ->
exists w,eval s auth_address=Some(ValWord w) /\ sourceBase<=w2n w<heapEnd.
Proof.
intros M E;destruct(normal_decl _ _ _ _ _ _ E) as (v & u & A & Next & _).
change(eval s auth_address=Some v) in A.
destruct(indexed_inputs s (strlit "auths") (strlit "i") 120 v A) as (p & i & P & I & ->).
destruct(normal_decl _ _ _ _ _ _ Next) as (z & u1 & _ & Next1 & _).
destruct(normal_decl _ _ _ _ _ _ Next1) as (cid & u2 & Read & _).
exists(indexed_word p i 120);split;[exact A|].
cbn [eval is_wf_shape extra.OPT_MMAP set_var set_locals locals] in Read;rewrite !FLOOKUP_UPDATE in Read.
cbn in Read;rewrite ?(proj1 WORD_ADD_0) in Read;unfold mem_load in Read;cbn [mem_load_f] in Read.
destruct(classical_dec _) as [D|] in Read;[|discriminate Read].
change(memaddrs s (indexed_word p i 120)) in D;rewrite(proj2 M) in D;destruct(ordinary_cell _ D);lia.
Qed.
Lemma auth_rank_decreases w:sourceBase<=w2n w<heapEnd ->
arena_rank(w+n2w 120)%w 120<arena_rank w 120.
Proof.
intro Room;unfold arena_rank;rewrite frame_slot_offset by (change(dimword 64) with 18446744073709551616;change(2701131776<=w2n w<33806089704) in Room;lia).
rewrite !N.max_r by lia;lia.
Qed.
Lemma auth_window {F} price:@fine_budget F statement_steps auth_item price ->
@fine_budget F statement_steps auth_loop
(statement_steps auth_loop+(statement_steps auth_loop+price)*window_budget 120).
Proof.
intros Price s r t k M E Good W.
set(rank:=fun st:state 64 F=>1+match eval st auth_address with Some(Val(Word w))=>arena_rank w 120|_=>0 end).
set(g:=Cmp Less (Var Local(strlit "i")) (Var Local(strlit "n")):exp 64).
change (evaluate(While g auth_item,s)=(r,t)) in E;change(source_work statement_steps (While g auth_item)s=Some k) in W.
assert(C:k<=statement_steps auth_loop+(statement_steps auth_loop+price)*rank s).
{ eapply(ranked_fine_work statement_steps g auth_item (fun st n=>mapped st /\ n=rank st) price);
[|exact(conj M eq_refl)|exact E|exact Good|exact W].
intros st n v res u [Map ->] G NZ Cl Run Ok;split;[intros h H;exact(Price (dec_clock st) _ _ h Map Run Ok H)|].
destruct(signed_guard_taken _ _ _ _ G NZ) as (i & I & Rng).
pose proof(nested_stride_sound (strlit "i") auth_item 1 eq_refl (dec_clock st) i I) as Delta;rewrite Run in Delta.
destruct res as [rr|];[destruct rr|];try solve[unfold rank;lia|contradiction].
destruct(auth_item_mapped (dec_clock st) u Map Run) as (w & A & Room).
destruct(indexed_inputs (dec_clock st) (strlit "auths") (strlit "i") 120 _ A) as (p & idx & P & Ix & Eq);injection Eq as ->.
change(has_word st (strlit "i") idx) in Ix;unfold has_word in Ix;rewrite I in Ix;injection Ix as <-.
pose proof(nested_stride_sound (strlit "auths") auth_item 0 eq_refl (dec_clock st) p P) as Same;rewrite Run,(proj1 WORD_ADD_0) in Same.
exists(rank u);split;[|split;[exact(mapped_preserved _ _ _ _ Run Map)|reflexivity]].
unfold rank,auth_address;rewrite(indexed_eval u _ _ _ _ 120 Same Delta),indexed_addr_advance.
change(1*120) with 120;unfold dec_clock in A;rewrite eval_set_clock in A;unfold auth_address in A;rewrite A;apply N.add_lt_mono_l,auth_rank_decreases,Room. }
eapply N.le_trans;[exact C|];apply N.add_le_mono_l,N.mul_le_mono_l;unfold rank,window_budget.
destruct(eval s _) as [[[w]| |]|];try lia;unfold arena_rank;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.




(** At the actual zero-initialized loop entry the positive part of the signed
    difference is bounded by the decoded count, including negative encodings. *)
End Qz1ad.

Module Qz1ae.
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

Import Qzde Qzf4 Qz149 Qzd4 Qzd3 Qz4a Qza1.
Theorem refill_exception_slots {F} (s t:state 64 F) ev left spill ret :
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) ->
eval s (gas_load (strlit "ev") 64)=Some(ValWord left) ->
eval s (gas_load (strlit "ev") 192)=Some(ValWord spill) ->
evaluate(function_body guestFn_refill_frame_state_gas,s)=(Some(panSem.Return ret),t) ->
memory t (ev+n2w 64)%w=panSem.Word(left+spill)%w /\
memory t (ev+n2w 192)%w=panSem.Word(n2w 0) /\ globals t=globals s /\ gas_cell t ev 184=gas_cell s ev 184.
Proof.
intros Ev Left Spill Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (msg & last & _ & Body & ->).
set (entry:=set_var (strlit "msg") msg s) in *.
destruct (return_after_store _ _ _ _ _ _ Body) as (u & Add & Tail).
destruct (return_after_store _ _ _ _ _ _ Tail) as (v & Copy & Tail').
destruct (return_after_store _ _ _ _ _ _ Tail') as (z & Clear & End).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_);[injection End as <- <-|discriminate End].
assert (L:eval entry (gas_load (strlit "ev") 64)=Some(ValWord left)) by exact Left.
assert (S:eval entry (gas_load (strlit "ev") 192)=Some(ValWord spill)) by exact Spill.
destruct (stored_word _ _ _ _ _ _ (gas_address_eval entry _ ev 64 Ev) (sum_of_loads entry _ _ _ _ L S) Add) as (_ & Credit & OtherAdd).
destruct (store_keeps_bindings _ _ _ _ Add) as (_ & Gu).
assert (Eu:FLOOKUP (globals u) (strlit "ev")=Some(ValWord ev)) by (rewrite Gu;exact Ev).
destruct (store_keeps_bindings _ _ _ _ Copy) as (_ & Gv).
assert (Evv:FLOOKUP (globals v) (strlit "ev")=Some(ValWord ev)) by (rewrite Gv;exact Eu).
destruct (stored_word _ _ _ _ _ _ (gas_address_eval v _ ev 192 Evv) (eq_refl:eval v (panLang.Const(n2w 0))=_) Clear) as (_ & Zero & Other).
destruct (store_keeps_bindings _ _ _ _ Clear) as (_ & Gz).
assert (G:globals z=globals s) by (rewrite Gz,Gv,Gu;reflexivity).
pose proof (copy_slot_other _ _ _ _ _ (gas_address_eval u _ ev 72 Eu) Copy) as OtherCopy.
change (memory z (ev+n2w 64)%w=panSem.Word(left+spill)%w /\ memory z (ev+n2w 192)%w=panSem.Word(n2w 0) /\ globals z=globals s /\ memory z (ev+n2w 184)%w=memory s (ev+n2w 184)%w).
split;[rewrite Other,OtherCopy by frame_offsets;exact Credit|].
split;[exact Zero|split;[exact G|rewrite Other,OtherCopy,OtherAdd by frame_offsets;reflexivity]].
Qed.

Theorem halt_exception_slots {F} (s t:state 64 F) ev spent left err ret :
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) -> has_word s (strlit "err") err ->
eval s (gas_load (strlit "ev") 184)=Some(ValWord spent) ->
eval s (gas_load (strlit "ev") 64)=Some(ValWord left) ->
evaluate(function_body guestFn_frame_halt,s)=(Some(panSem.Return ret),t) ->
memory t (ev+n2w 64)%w=panSem.Word(n2w 0) /\
memory t (ev+n2w 184)%w=panSem.Word(spent+left)%w /\
memory t (ev+n2w 160)%w=panSem.Word err /\ globals t=globals s.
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
destruct (store_keeps_bindings _ _ _ _ Flag) as (_ & Gz).
change (memory z (ev+n2w 64)%w=panSem.Word(n2w 0) /\ memory z (ev+n2w 184)%w=panSem.Word(spent+left)%w /\ memory z (ev+n2w 160)%w=panSem.Word err /\ globals z=globals s).
split;[rewrite Rest;[exact Zero|frame_offsets]|split;[rewrite Rest,Other;[exact Charged|frame_offsets|frame_offsets]|split;[exact Error|rewrite Gz,Gv,Gu;reflexivity]]].
Qed.

Definition exception_slots {F} (s:state 64 F) ev balance spent :=
gas_cell s ev 64=panSem.Word balance /\ gas_cell s ev 184=panSem.Word spent.
Lemma scalar_write_slots {F} (s t:state 64 F) ev balance spent addr value ptr w :
eval s addr=Some(ValWord ptr) -> eval s value=Some(ValWord w) ->
(ev+n2w 64)%w<>ptr -> (ev+n2w 184)%w<>ptr ->
exception_slots s ev balance spent -> evaluate(Store addr value,s)=(None,t) ->
exception_slots t ev balance spent /\ globals t=globals s.
Proof.
intros A V D1 D2 [L B] E.
destruct (stored_word _ _ _ _ _ _ A V E) as (_ & _ & Other).
unfold exception_slots,gas_cell in *;rewrite !Other by assumption.
split;[auto|exact (proj2 (store_keeps_bindings _ _ _ _ E))].
Qed.
Definition exception_done:prog 64:=Seq (Store (gas_addr (strlit "cur_cont") 32) (panLang.Const(n2w 1)))
(panLang.Return (panLang.Const(n2w 0))).
Lemma exception_done_slots {F} (s t:state 64 F) ev rec balance spent ret :
FLOOKUP (globals s) (strlit "cur_cont")=Some(ValWord rec) ->
(ev+n2w 64)%w<>(rec+n2w 32)%w -> (ev+n2w 184)%w<>(rec+n2w 32)%w ->
exception_slots s ev balance spent -> evaluate(exception_done,s)=(Some(panSem.Return ret),t) ->
exception_slots t ev balance spent.
Proof.
intros Rec D1 D2 Slots E;destruct (return_after_store _ _ _ _ _ _ E) as (u & Mark & End).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_) in End;[injection End as _ <-|discriminate End].
exact (proj1 (scalar_write_slots s u ev balance spent _ (panLang.Const(n2w 1)) _ (n2w 1) (gas_address_eval _ _ _ _ Rec) eq_refl D1 D2 Slots Mark)).
Qed.
Lemma reassociate_seq {F} (s:state 64 F) a b c :
evaluate(Seq (Seq a b) c,s)=evaluate(Seq a (Seq b c),s).
Proof.
rewrite !(evaluate_eqn (Seq _ _) s);cbn [evaluate_body];rewrite !fix_clock_evaluate.
rewrite (evaluate_eqn (Seq a b));cbn [evaluate_body];rewrite fix_clock_evaluate.
destruct (evaluate(a,s)) as [[v|] u];[reflexivity|].
rewrite (evaluate_eqn (Seq b c));cbn [evaluate_body];rewrite fix_clock_evaluate;reflexivity.
Qed.
Definition exception_result {F} (s:state 64 F) ev err left spill spent :=
if bool_decide(err=n2w 1:>word 64)
then exception_slots s ev (left+spill)%w spent
else exception_slots s ev (n2w 0) (spent+(left+spill))%w.
Theorem frame_exception_result {F} (s t:state 64 F) ev rec empty err left spill spent ret :
code s=guest_table -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) ->
FLOOKUP (globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP (globals s) (strlit "evm_empty")=Some(ValWord empty) ->
w2n rec+104<=w2n ev -> w2n ev+280<=dimword 64 ->
has_word s (strlit "err") err -> eval s (frame_slot 64)=Some(ValWord left) ->
eval s (frame_slot 192)=Some(ValWord spill) -> gas_cell s ev 184=panSem.Word spent ->
memaddrs s (ev+n2w 64)%w -> memaddrs s (ev+n2w 184)%w ->
evaluate(function_body guestFn_frame_exception,s)=(Some(panSem.Return ret),t) ->
exception_result t ev err left spill spent.
Proof.
intros C Ev Rec Empty Sep Room Err Left Spill Spent D64 D184 E.
destruct (call_then_return _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & u & [= <-] & Look & Refill & Body).
assert (Fn:FLOOKUP guest_table (strlit "refill_frame_state_gas")=Some([],(function_body guestFn_refill_frame_state_gas,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct (_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct (refill_exception_slots (set_locals (FEMPTY |++ []) (dec_clock s)) u ev left spill rv Ev Left Spill Refill) as (Credit & _ & G & Same).
lazymatch type of Body with evaluate(_,?st)=_=>set (v:=st) in Body end.
assert (D:memaddrs v=memaddrs s) by exact (proj1 (evaluate_invariants _ _ _ _ Refill)).
assert (Cu:code v=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ Refill) C).
change (globals v=globals s) in G;change (gas_cell v ev 184=gas_cell s ev 184) in Same.
assert (Reg:exception_slots v ev (left+spill)%w spent) by (split;[exact Credit|rewrite Same;exact Spent]).
assert (Eu:FLOOKUP (globals v) (strlit "ev")=Some(ValWord ev)) by (rewrite G;exact Ev).
assert (Uerr:has_word v (strlit "err") err) by exact Err.
assert (Apart:forall i,i=64 \/ i=184 -> (ev+n2w i)%w<>(rec+n2w 32)%w).
{ intros i Range Eq;apply (f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
rewrite (evaluate_eqn (Seq _ _)) in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body.
cbn [evaluate_body eval] in Body;rewrite Uerr in Body;cbn [ValWord word_cmp] in Body.
unfold exception_result;destruct (bool_decide (err=n2w 1)) eqn:Eq.
- cbn [negb] in Body;change (negb (bool_decide(n2w 0=n2w 0:>word 64))) with false in Body;cbn iota in Body.
lazymatch type of Body with context [evaluate(?p,v)]=>set (write:=p) in Body end.
destruct (evaluate(write,v)) as [[r|] z] eqn:Store in Body.
{ injection Body as -> ->;exfalso;exact (Qzde.frame_statement_exit write eq_refl _ _ _ Store). }
destruct (scalar_write_slots v z ev (left+spill)%w spent _ (Var Local (strlit "err")) _ err (gas_address_eval _ _ _ 160 Eu) Uerr ltac:(frame_offsets) ltac:(frame_offsets) Reg Store) as (Slots & Gz).
apply (exception_done_slots z t ev rec _ _ ret);[rewrite Gz,G;exact Rec|apply Apart;auto|apply Apart;auto|exact Slots|exact Body].
- cbn [negb] in Body;change (negb (bool_decide(n2w 1=n2w 0:>word 64))) with true in Body;cbn iota in Body.
lazymatch type of Body with context [evaluate(?p,v)]=>set (branch:=p) in Body end.
assert (Run:evaluate(Seq branch exception_done,v)=(Some(panSem.Return ret),t)).
{ rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate;exact Body. }
unfold branch in Run;rewrite reassociate_seq in Run.
destruct (call_then_return _ _ _ _ _ _ Run) as (vs & pc & ls & sh & rv' & z & A & L & Halt & Clean).
cbn [extra.OPT_MMAP eval] in A;rewrite Uerr in A;injection A as <-.
assert (H:FLOOKUP guest_table (strlit "frame_halt")=Some([(strlit "err",One)],(function_body guestFn_frame_halt,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cu,H in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Halt with evaluate(_,?st)=_=>set (entry:=st) in Halt end.
destruct (halt_exception_slots entry z ev spent (left+spill)%w err rv' Eu eq_refl) as (Zero & Charged & _ & Gz).
+ apply (frame_slot_read _ ev);[exact Eu|change (memaddrs v (ev+n2w 184)%w);rewrite D;exact D184|exact (proj2 Reg)].
+ apply (frame_slot_read _ ev);[exact Eu|change (memaddrs v (ev+n2w 64)%w);rewrite D;exact D64|exact (proj1 Reg)].
+ exact Halt.
+ lazymatch type of Clean with evaluate(_,?st)=_=>set (w:=st) in Clean end.
change (globals w=globals v) in Gz.
rewrite reassociate_seq in Clean.
destruct (return_after_store _ _ _ _ _ _ Clean) as (x & Put & Tail).
assert (Ew:FLOOKUP (globals w) (strlit "ev")=Some(ValWord ev)) by (rewrite Gz;exact Eu).
assert (Em:eval w (Var Global (strlit "evm_empty"))=Some(ValWord empty)) by (cbn [eval];rewrite Gz,G;exact Empty).
destruct (scalar_write_slots w x ev (n2w 0) _ _ (Var Global (strlit "evm_empty")) _ empty (gas_address_eval _ _ _ 120 Ew) Em ltac:(frame_offsets) ltac:(frame_offsets) (conj Zero Charged) Put) as (Sx & Gx).
destruct (return_after_store _ _ _ _ _ _ Tail) as (y & Put2 & End).
assert (Ex:FLOOKUP (globals x) (strlit "ev")=Some(ValWord ev)) by (rewrite Gx;exact Ew).
destruct (scalar_write_slots x y ev _ _ _ (panLang.Const(n2w 0)) _ (n2w 0) (gas_address_eval _ _ _ 128 Ex) eq_refl ltac:(frame_offsets) ltac:(frame_offsets) Sx Put2) as (Sy & Gy).
eapply (exception_done_slots y t ev rec);[rewrite Gy,Gx,Gz,G;exact Rec|apply Apart;auto|apply Apart;auto|exact Sy|exact End].
Qed.

(** The parent incorporates exactly the child's unused gas on error.
    Slot 184 receives the child's accounting counter, including the
    additional debit performed by frame_halt. *)
End Qz1ae.

Module Qz1af.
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
Definition frame_stopped {F} (s:state 64 F):=eval s (gas_load(strlit "cur_cont")32)=Some(ValWord(n2w 1)).
Lemma read_stored_scalar {F} (s:state 64 F) e p w:eval s e=Some(ValWord p) ->
memaddrs s p -> memory s p=panSem.Word w -> eval s (panLang.Load One e)=Some(ValWord w).
Proof.
intros A D M;cbn [eval];rewrite A;cbn [ValWord mem_load mem_load_f is_wf_shape].
destruct (classical_dec _);[rewrite M;reflexivity|contradiction].
Qed.
Lemma exception_marks_done {F} (s t:state 64 F) ret:
evaluate(function_body guestFn_frame_exception,s)=(Some(panSem.Return ret),t) -> frame_stopped t.
Proof.
intros E;cbv [function_body guestFn_frame_exception body] in E.
do 2 (lazymatch type of E with evaluate(Seq ?a _,_)=_ =>
destruct (seq_return_after _ _ _ _ _ (fun st en v H=>falls_through_sound a eq_refl st en _ H) E) as (? & _ & Tail);clear E;rename Tail into E end).
destruct (return_after_store _ _ _ _ _ _ E) as (u & Write & End).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_);try discriminate End;injection End as _ <-.
lazymatch type of Write with evaluate(_,?st)=_=>rename st into z end.
assert (Rec:exists rec,FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ pose proof Write as Check;rewrite evaluate_eqn in Check;cbn [evaluate_body eval extra.OPT_MMAP] in Check.
destruct (FLOOKUP _ _) as [[[rec]| | ]|] eqn:R;try discriminate Check;try (eexists;reflexivity). }
destruct Rec as (rec & R).
destruct (stored_word z u (gas_addr(strlit "cur_cont")32) (Const(n2w 1)) _ (n2w 1) (gas_address_eval _ _ _ _ R) eq_refl Write) as (D & Cell & _).
destruct (store_keeps_bindings _ _ _ _ Write) as (_ & G).
assert (R':FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec)) by (rewrite G;exact R).
assert (Du:memaddrs u (rec+n2w 32)%w) by (rewrite (proj1(evaluate_invariants _ _ _ _ Write));exact D).
exact (read_stored_scalar u _ _ _ (gas_address_eval u _ rec 32 R') Du Cell).
Qed.
Lemma frame_error_call_stops {F} (s t:state 64 F):
code s=guest_table -> evaluate(frame_error_call,s)=(None,t) -> frame_stopped t.
Proof.
intros Code E;destruct(source_work_total statement_steps frame_error_call s) as (k & W).
destruct (discard_returned_grade _ _ _ _ _ E W) as (vs & b & ls & sh & rv & z & j & _ & L & Call & _ & -> & _).
assert (Fn:FLOOKUP guest_table(strlit "frame_exception")=Some([(strlit "err",One)],(function_body guestFn_frame_exception,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L;destruct (_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
unfold frame_stopped;exact(exception_marks_done _ _ _ Call).
Qed.

Definition frame_step_select:prog 64:=
match function_body guestFn_run_frames with Dec _ _ _ (Seq (While _ (Dec _ _ _ (Seq p _))) _) => p | _=>panLang.Skip end.
Lemma stopped_frame_select {F} (s t:state 64 F) k:
frame_stopped s -> evaluate(frame_step_select,s)=(None,t) -> source_work statement_steps frame_step_select s=Some k ->
t=set_var(strlit "done")(ValWord(n2w 1)) s /\ k=9.
Proof.
intros St E W;cbv [frame_step_select function_body guestFn_run_frames body] in E,W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite source_work_unfold in W;cbn [work_layer] in W.
lazymatch type of E with context [eval s ?g]=>assert (On:eval s g=Some(ValWord(n2w 1))) by
(change (eval s (Cmp NotEqual (gas_load(strlit "cur_cont")32) (Const(n2w 0)))=Some(ValWord(n2w 1)));
unfold frame_stopped in St;cbn [eval] in *;rewrite St;reflexivity);rewrite On in E,W end.
change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in E,W.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;destruct (is_valid_value _ _ _ _) in E;try discriminate E;injection E as <-.
split;[reflexivity|injection W as <-;reflexivity].
Qed.
End Qz1af.

Module Qz1b0.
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
Import Qz1af Qz54 Qz64.
Definition mark_frame_done:prog 64:=Assign Local(strlit "done")(Const(n2w 1)).
Lemma choose_frame_step {F} (s t:state 64 F) g p k:
evaluate(If g mark_frame_done p,s)=(None,t) ->
source_work statement_steps (If g mark_frame_done p) s=Some k ->
(t=set_var(strlit "done")(ValWord(n2w 1)) s /\ k=1+operand_steps g+2) \/
(exists j,evaluate(p,s)=(None,t) /\ source_work statement_steps p s=Some j /\ k=1+operand_steps g+j).
Proof.
intros E W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite source_work_unfold in W;cbn [work_layer] in W.
destruct (eval s g) as [[[w]| | ]|];try discriminate E;destruct (negb _) in E,W.
- destruct (assignment_state _ _ _ _ E) as (v & [= <-] & ->);left;split;[reflexivity|].
injection W as <-;change (1+operand_steps g+(2+0)=1+operand_steps g+2);lia.
- destruct(source_work_total statement_steps p s) as (j & J);rewrite <-source_work_unfold,J in W.
right;exists j;split;[exact E|split;[exact J|injection W as <-;reflexivity]].
Qed.

Lemma scoped_step_work {F} (s t:state 64 F) key sh e p k:
evaluate(Dec key sh e p,s)=(None,t) -> source_work statement_steps (Dec key sh e p) s=Some k ->
exists v u j,eval s e=Some v /\ evaluate(p,set_var key v s)=(None,u) /\
source_work statement_steps p (set_var key v s)=Some j /\ t=leave_local s u key /\ k=1+operand_steps e+j.
Proof.
intros E W;destruct (normal_decl _ _ _ _ _ _ E) as (v & u & V & Run & ->).
rewrite source_work_unfold in W;cbn [work_layer] in W;rewrite V in W.
assert (Shape:bool_decide(sh=shape_of v)=true).
{ rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite V in E;destruct (bool_decide _);[reflexivity|discriminate E]. }
rewrite Shape,<-source_work_unfold in W;destruct (source_work_total statement_steps p (set_var key v s)) as (j & J).
change (set_locals (locals s |+ (key,v)) s) with (set_var key v s) in W;rewrite J in W.
exists v,u,j;repeat split;assumption || (injection W as <-;reflexivity).
Qed.
Definition frame_call_state {F} (s:state 64 F) pc:=set_var(strlit "err")(ValWord(n2w 0))(set_var(strlit "pc")pc s).
Theorem frame_step_selection {F} (s t:state 64 F) k:
evaluate(frame_step_select,s)=(None,t) -> source_work statement_steps frame_step_select s=Some k ->
(has_word t (strlit "done")(n2w 1) /\ state_frame t=state_frame s /\ (k=9 \/ k=16 \/ k=28)) \/
(exists pc u j,eval s (gas_load(strlit "ev")0)=Some pc /\
evaluate(frame_dispatch_call,frame_call_state s pc)=(None,u) /\
source_work statement_steps frame_dispatch_call (frame_call_state s pc)=Some j /\
t=leave_local s (leave_local (set_var(strlit "pc")pc s) u (strlit "err")) (strlit "pc") /\ k=28+j).
Proof.
intros E W.
destruct (choose_frame_step _ _ _ _ _ E W) as [(-> & ->)|(j & Next & J & ->)].
{ left;split;[apply bind_same|split;[reflexivity|left;reflexivity]]. }
destruct (choose_frame_step _ _ _ _ _ Next J) as [(-> & ->)|(h & More & H & ->)].
{ left;split;[apply bind_same|split;[reflexivity|right;left;reflexivity]]. }
destruct (scoped_step_work _ _ _ _ _ _ _ More H) as (pc & z & g & Pc & Select & G & -> & ->).
destruct (choose_frame_step _ _ _ _ _ Select G) as [(-> & ->)|(a & Execute & A & ->)].
{ left;split;[|split;[reflexivity|right;right;reflexivity]].
unfold has_word,leave_local;cbn [set_var set_locals locals res_var];destruct (FLOOKUP(locals s)(strlit "pc"));
rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;reflexivity. }
destruct (scoped_step_work _ _ _ _ _ _ _ Execute A) as (v & u & n & [= <-] & Call & N & -> & ->).
right;exists pc,u,n;repeat split;assumption || (change (7+(7+(5+(7+(2+n))))=28+n);lia).
Qed.
End Qz1b0.

Module Qz1b1.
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
Definition balance_call:prog 64:=Call(Some(None,None))(strlit "op_balance") [].
Definition balance_leaf:=Seq balance_call (panLang.Return(Const(n2w 0))).
Lemma balance_route:dispatch_route(n2w 49) dispatcher=Some(33,Some balance_leaf).
Proof. vm_compute;reflexivity. Qed.
End Qz1b1.

Module Qz1b2.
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

Import Qz1a9 Qz1b1 Qz2b Qz1a6 Qzc7.





Lemma frame_handler_quote:guest_quote statement_steps 3 frame_error_call=Some 95.
Proof. vm_compute;reflexivity. Qed.
End Qz1b2.

Module Qz1b3.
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
Import Qz1af Qz54 Qz64.
Import Qz1b0 Qz1b2 Qz1c.
Definition frame_iteration:=match function_body guestFn_run_frames with Dec _ _ _ (Seq(While _ p)_)=>p|_=>panLang.Skip end.
Definition frame_finish_select:=match frame_iteration with Dec _ _ _ (Seq _ p)=>p|_=>panLang.Skip end.
Definition before_selection {F}(s:state 64 F):=set_var(strlit "done")(ValWord(n2w 0))s.
Lemma normal_sequence_work {F} (s t:state 64 F) p q k:
evaluate(Seq p q,s)=(None,t) -> source_work statement_steps (Seq p q) s=Some k ->
exists u j h,evaluate(p,s)=(None,u) /\ source_work statement_steps p s=Some j /\
evaluate(q,u)=(None,t) /\ source_work statement_steps q u=Some h /\ k=1+j+h.
Proof.
intros E W;destruct (seq_done _ _ _ _ E) as (u & P & Q).
rewrite source_work_unfold in W;cbn [work_layer] in W;rewrite P,<-!source_work_unfold in W.
destruct(source_work_total statement_steps p s) as (j & J),(source_work_total statement_steps q u) as (h & H).
rewrite J,H in W;injection W as <-;exists u,j,h;repeat split;assumption || (change (1+(j+h)=1+j+h);lia).
Qed.
Lemma finish_skipped {F} (s t:state 64 F) k:
has_word s (strlit "done")(n2w 0) -> evaluate(frame_finish_select,s)=(None,t) ->
source_work statement_steps frame_finish_select s=Some k -> t=s /\ k=5.
Proof.
intros D E W;cbv [frame_finish_select frame_iteration function_body guestFn_run_frames body] in E,W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite source_work_unfold in W;cbn [work_layer] in W.
lazymatch type of E with context [eval s ?g]=>assert (Off:eval s g=Some(ValWord(n2w 0))) by
(cbn [eval];rewrite D;reflexivity);rewrite Off in E,W end.
change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in E,W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;injection E as <-;split;[reflexivity|injection W as <-;reflexivity].
Qed.
Lemma frame_fetch_byte {F} (s t:state 64 F):
evaluate(frame_dispatch_call,s)=(None,t) ->
exists b:word 8,eval s frame_opcode_fetch=Some(ValWord(w2w b)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [frame_dispatch_call evaluate_body extra.OPT_MMAP] in E.
destruct(eval s frame_opcode_fetch) as [v|] eqn:V;[|discriminate E].
assert (ByteVal:forall a,eval s (LoadByte a)=Some v -> exists b:word 8,v=ValWord(w2w b)).
{ intro a;cbn [eval];destruct(eval s a) as [[[p]| | ]|];try discriminate;destruct(mem_load_byte _ _ _ _) as [b|];try discriminate;intros [= <-];eexists;reflexivity. }
destruct (ByteVal _ V) as (b & ->);exists b;reflexivity.
Qed.
Lemma frame_call_preserves_done {F} (s t:state 64 F) k:
code s=guest_table -> evaluate(frame_dispatch_call,s)=(None,t) -> source_work statement_steps frame_dispatch_call s=Some k ->
FLOOKUP(locals t)(strlit "done")=FLOOKUP(locals s)(strlit "done").
Proof.
intros C E W;destruct(frame_fetch_byte s t E) as (b & B).
destruct(frame_call_execution _ _ _ _ C B E W) as (z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- reflexivity.
- destruct (discard_returned_grade _ _ _ _ _ Handler H) as (vs & pc & ls & sh & rv & fin & n & _ & _ & _ & _ & -> & _).
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem frame_iteration_split {F} (s t:state 64 F) k:
code s=guest_table -> evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some k ->
((exists mid u j,evaluate(frame_step_select,before_selection s)=(None,mid) /\ has_word mid (strlit "done")(n2w 1) /\ state_frame mid=state_frame s /\
evaluate(frame_finish_select,mid)=(None,u) /\ source_work statement_steps frame_finish_select mid=Some j /\
state_frame t=state_frame u /\ (k=12+j \/ k=19+j \/ k=31+j)) \/
(exists pc u (b:word 8) j,let entry:=frame_call_state (before_selection s) pc in
eval s (gas_load(strlit "ev")0)=Some pc /\ eval entry frame_opcode_fetch=Some(ValWord(w2w b)) /\
evaluate(frame_dispatch_call,entry)=(None,u) /\ source_work statement_steps frame_dispatch_call entry=Some j /\
state_frame t=state_frame u /\ k=36+j)).
Proof.
intros C E W.
destruct (scoped_step_work _ _ _ _ _ _ _ E W) as (v & fin & b & [= <-] & Body & B & -> & K).
destruct (normal_sequence_work _ _ _ _ _ Body B) as (mid & j & h & Select & J & Finish & H & ->).
destruct (frame_step_selection _ _ _ Select J) as [(D & Data & Choices)|(pc & u & n & Pc & Call & N & -> & ->)].
- left;exists mid,fin,h;split;[exact Select|];split;[exact D|split;[exact Data|split;[exact Finish|split;[exact H|split;[reflexivity|]]]]].
change (k=2+(1+j+h)) in K;lia.
- right;destruct (frame_fetch_byte _ _ Call) as (byte & Byte).
assert (D:has_word u (strlit "done")(n2w 0)).
{ unfold has_word;rewrite (frame_call_preserves_done (frame_call_state (before_selection s) pc) u n C Call N).
unfold frame_call_state,before_selection;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Finish with evaluate(_,?st)=_=>set (last:=st) in * end.
assert (Dl:has_word last (strlit "done")(n2w 0)).
{ unfold last,leave_local,has_word;cbn [set_locals set_var locals res_var].
repeat match goal with |- context [match ?x with Some _=>_ | None=>_ end]=>destruct x end;
rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
destruct (finish_skipped last fin h Dl Finish H) as (-> & ->).
exists pc,u,byte,n;split;[exact Pc|split;[exact Byte|split;[exact Call|split;[exact N|split;[reflexivity|]]]]].
change (k=2+(1+(28+n)+5)) in K;lia.
Qed.
End Qz1b3.

Module Qz1b4.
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
Import Qz1af Qz54 Qz64.
Import Qz1b0 Qz1b2 Qz1c.
Import Qz1b3 Qz73 Qzf.
Definition ordinary_run {F} (p:prog 64):=forall (s t:state 64 F) r,evaluate(p,s)=(r,t) -> ordinary_exit r.
Fixpoint handler_flow (depth:nat) (p:prog 64):bool:=
if falls_through p then true else
match depth with O=>false|S d=>match p with
| Dec _ _ _ q=>handler_flow d q
| Seq a b | If _ a b=>handler_flow d a && handler_flow d b
| Call(Some(None,Some(_,(_,handler)))) _ _=>handler_flow d handler
| _=>false end end.
Lemma catching_flow {F} tag key h f args:
@ordinary_run F h -> @ordinary_run F (Call(Some(None,Some(tag,(key,h)))) f args).
Proof.
intros IH st t r E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _);[|injection E as <- _;exact I];destruct (lookup_code _ _ _) as [[pc [ls sh]]|];[|injection E as <- _;exact I].
destruct (clock st=?0);[injection E as <- _;exact I|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[res|] u];[destruct res|];try solve [injection E as <- _;exact I].
- destruct (negb _) in E;injection E as <- _;exact I.
- destruct (bool_decide _) in E;[|injection E as <- _;exact I].
destruct (FLOOKUP _ _) in E;[|injection E as <- _;exact I];destruct (_ && _)%bool in E;[exact (IH _ _ _ E)|injection E as <- _;exact I].
Qed.
Lemma handler_flow_sound {F} depth p:handler_flow depth p=true -> @ordinary_run F p.
Proof.
revert p;induction depth as [|d IH];intros p H;cbn [handler_flow] in H;destruct(falls_through p) eqn:Flow;try discriminate H;try exact (falls_through_sound p Flow).
destruct p;try discriminate H.
- intros st t r E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval st e);[destruct (bool_decide _)|];try solve [injection E as <- _;exact I].
destruct (evaluate(p,_)) as [o u] eqn:R;injection E as <- _;exact (IH _ H _ _ _ R).
- apply Bool.andb_true_iff in H as (A & B);intros st t r E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st)) as [[res|] u] eqn:R;[injection E as <- _;exact(IH _ A _ _ _ R)|exact(IH _ B _ _ _ E)].
- apply Bool.andb_true_iff in H as (A & B);intros st t r E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e) as [[[w]| | ]|];try solve [injection E as <- _;exact I].
destruct(negb _) in E;[exact(IH _ A _ _ _ E)|exact(IH _ B _ _ _ E)].
- destruct o as [[[dst|] [[tag [key h]]|]]|];try discriminate H;apply catching_flow;exact(IH _ H).
Qed.
Lemma frame_iteration_flow {F}:@ordinary_run F frame_iteration.
Proof. apply (handler_flow_sound 16);vm_compute;reflexivity. Qed.

Definition frame_guard:exp 64:=Cmp NotEqual (Var Local(strlit "go")) (Const(n2w 0)).
Definition frame_loop:prog 64:=While frame_guard frame_iteration.
Inductive frame_trace {F}:state 64 F -> state 64 F -> N -> Prop:=
| frames_finished s:eval s frame_guard=Some(ValWord(n2w 0)) -> frame_trace s s 4
| frames_stepped s u t j rest:enters_loop frame_guard s=true ->
evaluate(frame_iteration,dec_clock s)=(None,u) -> source_work statement_steps frame_iteration (dec_clock s)=Some j ->
frame_trace u t rest -> frame_trace s t (4+(j+rest)).
Lemma frame_loop_run {F} (s t:state 64 F) r k:
evaluate(frame_loop,s)=(r,t) -> source_work statement_steps frame_loop s=Some k ->
ordinary_exit r /\ (r=None -> frame_trace s t k).
Proof.
remember (clock s) as fuel eqn:Rank;revert s t r k Rank.
induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0);intros s t r k -> E W.
unfold frame_loop in E,W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold enters_loop in W.
destruct(eval s frame_guard) as [[[w]| | ]|] eqn:Guard;try solve [injection E as <- <-;split;[exact I|discriminate]].
destruct (bool_decide(w=n2w 0)) eqn:Z;cbn [negb] in E,W.
- apply bool_decide_spec in Z;subst w;injection E as <- <-;injection W as <-;split;[exact I|intros _;apply frames_finished;exact Guard].
- destruct (clock s=?0) eqn:Clock;[injection E as <- <-;split;[exact I|discriminate]|].
rewrite fix_clock_evaluate in E;destruct (evaluate(frame_iteration,dec_clock s)) as [[v|] u] eqn:Run.
{ pose proof(frame_iteration_flow _ _ _ Run) as Exit;destruct v;try contradiction;injection E as <- <-;split;try exact I;discriminate. }
cbn [negb andb repeats_loop] in W;rewrite <-source_work_unfold in W.
destruct (source_work_total statement_steps frame_iteration (dec_clock s)) as (j & J).
destruct (source_work_total statement_steps frame_loop u) as (rest & H).
fold frame_loop in W;rewrite J,H in W;injection W as <-.
pose proof(evaluate_clock _ _ _ _ Run) as Less;cbn [clock dec_clock set_clock] in Less;apply N.eqb_neq in Clock.
destruct (IH (clock u) ltac:(lia) u t r rest eq_refl E H) as (Exit & Rec);split;[exact Exit|intro NoneR].
apply (frames_stepped s u t j rest);[unfold enters_loop;rewrite Guard,Z;apply N.eqb_neq in Clock;rewrite Clock;reflexivity|exact Run|exact J|exact(Rec NoneR)].
Qed.

Import Qz166.
Theorem run_frames_trace {F} (s t:state 64 F) rv k:
evaluate(function_body guestFn_run_frames,s)=(Some(panSem.Return rv),t) ->
source_work statement_steps (function_body guestFn_run_frames) s=Some k ->
exists fin j,frame_trace (set_var(strlit "go")(ValWord(n2w 1))s) fin j /\ state_frame t=state_frame fin /\ k=5+j.
Proof.
intros E W.
destruct (returned_decl _ _ _ _ _ _ _ E) as (v & u & [= <-] & Body & ->).
destruct (returned_decl_grade _ _ _ _ _ _ _ _ E W) as (v & u' & n & [= <-] & Body' & N & K).
rewrite Body in Body';injection Body' as <-.
assert (NoReturn:forall (a b:state 64 F) x,evaluate(frame_loop,a)<>(Some(panSem.Return x),b)).
{ intros a b x R;destruct(source_work_total statement_steps frame_loop a) as (g & G);exact(proj1(frame_loop_run a b _ g R G)). }
destruct (returned_seq_grade _ _ _ _ _ _ NoReturn Body N) as (fin & j & h & Loop & J & End & H & ->).
exists fin,j;split;[exact(proj2(frame_loop_run _ _ _ j Loop J) eq_refl)|].
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_);try discriminate End;injection End as _ <-.
split;[reflexivity|rewrite source_work_unfold in H;injection H as <-;change (k=2+(1+(j+2))) in K;lia].
Qed.
(** The potential may count regular gas, outstanding frame completions, or
    any other resource proved to decrease across an actual iteration. *)
End Qz1b4.

Module Qz1b5.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qz13c Qz25 Qz1 Qz41 Qz5e Qz24 Qz42 Qz7f Qz18 Qz3 Qz2 Qz5 Qz16 Qz40 Qzb7 Qz80 Qzc Qz10.
Open Scope N_scope.

Definition encoder_probe {F} base key scale off b:=forall (s u:state 64 F),
mapped s -> evaluate(b,s)=(None,u) -> exists p i,has_word s base p /\ has_word s key i /\
sourceBase<=w2n(indexed_word p i scale+n2w off)%w<heapEnd.

Lemma encoder_window {F} base key scale off g b price:
0<scale<=32 -> (forall (s:state 64 F) v,eval s g=Some(ValWord v) -> v<>n2w 0 -> exists i,has_word s key i) -> framed base b=true -> @acts F key b (fun w=>(w+n2w 1)%w) ->
@encoder_probe F base key scale off b -> @fine_budget F statement_steps b price ->
let loop:=While g b in @fine_budget F statement_steps loop
(statement_steps loop+(statement_steps loop+price)*window_budget scale).
Proof.
intros Range Guard Frame Step Probe Price loop s r t k M E Good W.
set(rank:=fun st:state 64 F=>1+match eval st (indexed_address base key scale) with
|Some(Val(Word w))=>arena_rank (w+n2w off)%w scale|_=>0 end).
assert (K:k<=statement_steps loop+(statement_steps loop+price)*rank s).
{ eapply (ranked_fine_work statement_steps g b (fun st n=>mapped st /\ n=rank st) price);
[|split;[exact M|reflexivity]|exact E|exact Good|exact W].
intros st j v res u [Map ->] G nz fuel Run Ok;split;[intros h H;exact(Price (dec_clock st) res u h Map Run Ok H)|].
destruct res as [res|];[destruct res|];try solve [unfold rank;lia].
- exfalso;destruct(Guard st v G nz) as (i & I);pose proof(Step (dec_clock st) i I) as No;rewrite Run in No;exact No.
- destruct(Probe (dec_clock st) u Map Run) as (p & i & P & I & Bounds).
pose proof(Step (dec_clock st) i I) as Inc;rewrite Run in Inc.
assert (Pu:has_word u base p) by (unfold has_word;rewrite(framed_sound _ _ Frame _ _ _ Run Logic.I);exact P).
exists(rank u);split;[|split;[exact(mapped_preserved _ _ _ _ Run Map)|reflexivity]].
unfold rank;rewrite(indexed_eval u _ _ _ _ scale Pu Inc),(indexed_eval st _ _ _ _ scale P I),indexed_addr_advance.
change (1+arena_rank ((indexed_word p i scale+n2w(1*scale))+n2w off)%w scale<1+arena_rank (indexed_word p i scale+n2w off)%w scale).
rewrite N.mul_1_l,<-WORD_ADD_ASSOC,(WORD_ADD_COMM (n2w scale)),WORD_ADD_ASSOC.
apply N.add_lt_mono_l,arena_rank_decreases;assumption. }
eapply N.le_trans;[exact K|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank,window_budget;destruct(eval s _) as [[[w]| | ]|];try lia;unfold arena_rank.
apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.

Import Qz73 Qz1b4 Qz1b3 Qzdf Qz19.

Definition log_encoding_body:=snd(product_outer guestFn_encode_logs).
Definition access_encoding_body:=snd(product_outer guestFn_tx_put_access_list).

Lemma log_encoder_probe {F}:@encoder_probe F (strlit "p") (strlit "i") 8 0 log_encoding_body.
Proof.
intros s u M E;destruct(head_read_active log_encoding_body (indexed_address (strlit "p") (strlit "i") 8) false _ _ _ eq_refl E (or_introl eq_refl)) as (v & V).
destruct(loaded_inside _ _ s _ (proj2 M) V) as (w & A & B).
destruct(indexed_inputs _ _ _ _ _ A) as (p & i & P & I & Eq);injection Eq as ->.
exists p,i;rewrite (proj1 WORD_ADD_0);auto.
Qed.
Lemma access_encoder_probe {F}:@encoder_probe F (strlit "recs") (strlit "i") 24 16 access_encoding_body.
Proof.
intros s u M E;destruct(normal_decl _ _ _ _ _ _ E) as (rec & t & A & Tail & _).
destruct(indexed_inputs s (strlit "recs") (strlit "i") 24 _ A) as (p & i & P & I & ->).
destruct(normal_decl _ _ _ _ _ _ Tail) as (v & z & V & _).
set(entry:=set_var (strlit "rec")(ValWord(indexed_word p i 24)) s) in *.
assert (Rec:has_word entry (strlit "rec") (indexed_word p i 24)) by
(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(loaded_inside false (increment (strlit "rec")(n2w 16)) entry v (proj2 M) V) as (w & Addr & Bounds).
rewrite(increment_eval entry _ _ (n2w 16) Rec) in Addr;injection Addr as <-;exists p,i;auto.
Qed.
Lemma log_encoder_stride {F}:@acts F (strlit "i") log_encoding_body (fun w=>(w+n2w 1)%w).
Proof. unfold log_encoding_body;cbn [product_outer first_loop function_body guestFn_encode_logs body snd];counter_tail. Qed.
Lemma access_encoder_stride {F}:@acts F (strlit "i") access_encoding_body (fun w=>(w+n2w 1)%w).
Proof. unfold access_encoding_body;cbn [product_outer first_loop function_body guestFn_tx_put_access_list body snd];counter_tail. Qed.

Definition encoding_extra scale c (g:exp 64) b:=option_map
(fun n=>(statement_steps(While g b)+n)*window_budget scale) (counted_quote c 1 b).
Definition encoding_quote scale c:=normal_quote_using (encoding_extra scale c) c.

Lemma encoding_extra_sound {F} name key scale off g b c :
@normal_env F c -> 0<scale<=32 ->
(forall (s:state 64 F) v,eval s g=Some(ValWord v) -> v<>n2w 0 -> exists i,has_word s key i) ->
framed name b=true -> @acts F key b (fun w=>(w+n2w 1)%w) -> @encoder_probe F name key scale off b ->
@loop_obligations (encoding_extra scale c) F (While g b).
Proof.
intros Env R G Fr Step Probe extra Q;unfold encoding_extra in Q.
destruct(counted_quote c 1 b) as [n|] eqn:L;[|discriminate Q].
injection Q as <-;exact(encoder_window _ _ _ _ _ _ _ R G Fr Step Probe (counted_quote_sound _ 1 Env _ _ L)).
Qed.

Lemma access_encoding_quote {F} c n : @normal_env F c ->
encoding_quote 24 c (function_body guestFn_tx_put_access_list)=Some n ->
@fine_budget F statement_steps (function_body guestFn_tx_put_access_list) n.
Proof.
intros Env Q;refine(normal_quote_using_sound _ _ Env _ _ _ Q).
unfold function_body;cbn [guestFn_tx_put_access_list body loop_obligations];repeat split.
apply(encoding_extra_sound (strlit "recs") (strlit "i") 24 16 _ access_encoding_body c Env);
[split;reflexivity || discriminate| |reflexivity|apply access_encoder_stride|apply access_encoder_probe].
intros s v G NZ;destruct(lower_true _ _ _ _ G NZ) as (i & limit & I & _);exists i;exact I.
Qed.
Lemma log_encoding_quote {F} c n : @normal_env F c ->
encoding_quote 8 c (function_body guestFn_encode_logs)=Some n ->
@fine_budget F statement_steps (function_body guestFn_encode_logs) n.
Proof.
intros Env Q;refine(normal_quote_using_sound _ _ Env _ _ _ Q).
unfold function_body;cbn [guestFn_encode_logs body loop_obligations];repeat split.
apply(encoding_extra_sound (strlit "p") (strlit "i") 8 0 _ log_encoding_body c Env);
[split;reflexivity || discriminate| |reflexivity|apply log_encoder_stride|apply log_encoder_probe].
intros s v G NZ;destruct(signed_guard_taken _ _ _ _ G NZ) as (i & I & _);exists i;exact I.
Qed.
End Qz1b5.

Module Qz1b6.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qz1b5 Qzc8 Qzc7 Qzb Qz80 Qzcf Qz76 Qz5 Qz3 Qzc Qz7f.
Open Scope N_scope.
Definition encoding_helpers:=map strlit [
"logs_encoded_bound";"trap_with";"alloc";"rlp_be_len";"rlp_put_be";
"rlp_encode_word";"memzero";"heap_mark";"keccak_f1600";"keccak_absorb_block";
"memcpy";"keccak256";"heap_release";"add_to_bloom";"logs_bloom";
"rlp_write_header";"rlp_encode_bytes";"rlp_header_len";"rlp_list_header_len";"rlp_encode_list_header";
"rlp_finish_list";"access_list_payload_len";"bit_length64";"u256_bit_length";"u256_byte_length";
"tx_u256_encoded_len";"rlp_word_encoded_len";"auth_payload_len";"auth_list_payload_len";"tx_encode_bound";
"u256_limb";"u256_to_be_min";"tx_put_u256";"tx_put_to";"tx_put_blob_hashes";
"tx_put_authorizations"].
Definition encoding_base:=fold_left add_with_ticks encoding_helpers (affine_prices 1).
Definition install_encoding (table:summary_map) f d width:=match encoding_quote width (normal_lookup table) (function_body d) with
|Some n=>table |+ (strlit f,n)|None=>table end.
Definition log_table:=install_encoding encoding_base "encode_logs" guestFn_encode_logs 8.
Definition encoding_seed:=install_encoding log_table
"tx_put_access_list" guestFn_tx_put_access_list 24.
Definition encoding_wrappers:=map strlit ["encode_receipt";"tx_encode_generic";"encode_transaction"].
Definition encoding_table:=fold_left add_with_ticks encoding_wrappers encoding_seed.

Lemma encoding_base_sound {F}:@normal_env F (normal_lookup encoding_base).
Proof. apply (fold_property add_with_ticks (fun m=>@normal_env F (normal_lookup m)) (@add_with_ticks_sound F)),affine_prices_sound. Qed.
Lemma install_encoding_sound {F} table f d width ps sh :
@normal_env F (normal_lookup table) -> FLOOKUP guest_table (strlit f)=Some(ps,(function_body d,sh)) ->
(forall n,encoding_quote width (normal_lookup table) (function_body d)=Some n ->
@fine_budget F statement_steps (function_body d) n) ->
@normal_env F (normal_lookup(install_encoding table f d width)).
Proof.
intros Env Decl Bound;unfold install_encoding;destruct(encoding_quote _ _ _) as [n|] eqn:Price;[|exact Env].
exact(put_body_bound _ _ _ _ _ _ Env Decl (Bound n eq_refl)).
Qed.
Definition log_decl : FLOOKUP guest_table (strlit "encode_logs")=
Some([(strlit "dst",One);(strlit "logs",One)],(function_body guestFn_encode_logs,One)).
Proof. vm_compute;reflexivity. Qed.
Definition access_decl : FLOOKUP guest_table (strlit "tx_put_access_list")=
Some([(strlit "dst",One);(strlit "recs",One);(strlit "n",One)],(function_body guestFn_tx_put_access_list,One)).
Proof. vm_compute;reflexivity. Qed.
Definition log_table_sound {F}:@normal_env F (normal_lookup log_table):=
@install_encoding_sound F encoding_base "encode_logs" guestFn_encode_logs 8 _ _ (@encoding_base_sound F) log_decl
(fun n=>log_encoding_quote _ n (@encoding_base_sound F)).
Definition encoding_seed_sound {F}:@normal_env F (normal_lookup encoding_seed):=
@install_encoding_sound F log_table "tx_put_access_list" guestFn_tx_put_access_list 24 _ _ (@log_table_sound F) access_decl
(fun n=>access_encoding_quote _ n (@log_table_sound F)).
Definition encoding_table_sound {F}:@normal_env F (normal_lookup encoding_table):=
fold_property add_with_ticks (fun m=>@normal_env F (normal_lookup m)) (@add_with_ticks_sound F)
encoding_wrappers encoding_seed (@encoding_seed_sound F).
Definition receipt_price:=370039900350725829074299542736655584117228283399293201755731620083791.
Definition transaction_encoding_price:=8379371279692469871749504969089240480138718271064.
Example reflected_encoding_prices:(let m:=encoding_table in map (normal_lookup m)
(map strlit ["encode_receipt";"encode_transaction"]))=[Some receipt_price;Some transaction_encoding_price].
Proof. vm_compute;reflexivity. Qed.
Local Opaque encoding_table normal_lookup.
Lemma receipt_budget {F}:@fine_budget F statement_steps (function_body guestFn_encode_receipt) receipt_price.
Proof.
eapply (@encoding_table_sound F (strlit "encode_receipt") [(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)] _ (Comb[One;One]) receipt_price);[vm_compute;reflexivity|].
exact (f_equal (fun xs=>List.hd None xs) reflected_encoding_prices).
Qed.
End Qz1b6.

Module Qz1b7.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qz1b6 Qz13b Qzc8 Qzc7 Qz80 Qzb Qzcf Qzc Qz7f Qz76 Qz3 Qz5.
Open Scope N_scope.
Definition recovery_cost:=261336857795280741362244793799120674793211.
Definition sender_seed:=encoding_table |+ (strlit "secp256k1_recover",recovery_cost).
Definition sender_helpers:=map strlit ["tx_signing_hash_mode";"signing_hash_pre155";"signing_hash_155";"signing_hash_2930";
"signing_hash_1559";"signing_hash_4844";"signing_hash_7702";"signature_recovery_parameters";"recover_transaction_public_key";
"sender_address_from_public_key";"recover_sender_with_chain_id"].
Definition sender_table:=fold_left add_with_ticks sender_helpers sender_seed.

Example recovery_lookup:normal_lookup recovery_table (strlit "secp256k1_recover")=Some recovery_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma import_price {F} (m donor:summary_map) key value :
@normal_env F (normal_lookup m) -> @normal_env F (normal_lookup donor) -> normal_lookup donor key=Some value ->
@normal_env F (normal_lookup (m |+ (key,value))).
Proof.
intros M D V f ps p sh n Decl Q;unfold normal_lookup in Q;rewrite FLOOKUP_UPDATE in Q.
destruct(decide _) as [->|];[injection Q as <-;exact(D _ _ _ _ _ Decl V)|exact(M _ _ _ _ _ Decl Q)].
Qed.
Definition sender_seed_sound {F}:@normal_env F (normal_lookup sender_seed):=
@import_price F encoding_table recovery_table (strlit "secp256k1_recover") recovery_cost
(@encoding_table_sound F) (@recovery_table_sound F) recovery_lookup.
Definition sender_table_sound {F}:@normal_env F (normal_lookup sender_table):=
fold_property add_with_ticks (fun m=>@normal_env F (normal_lookup m)) (@add_with_ticks_sound F)
sender_helpers sender_seed (@sender_seed_sound F).
End Qz1b7.

Module Qz1b8.
Import Base.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import Qz1aa Qz1ad Qz1b7 Qz76 Qzb Qzc7 Qzc8 Qzcf Qz80 Qz5 Qz3 Qz7f Qzc Qz10 Qz16.
Open Scope N_scope.
Definition recovery_price:=261336857797455640426627111701187798234936.
Example recover_authority_quote:normal_quote(normal_lookup sender_table)(function_body guestFn_recover_authority)=Some recovery_price.
Proof. vm_compute;reflexivity. Qed.
Definition auth_seed:=ready_table |+ (strlit "recover_authority",recovery_price).
Definition auth_helpers:=List.map strlit ["is_valid_delegation";"validate_authorization_checks";"account_exists";"set_code";"increment_nonce"].
Definition auth_table:=fold_left add_with_ticks auth_helpers auth_seed.
Local Opaque normal_lookup ready_table sender_table add_with_ticks.
Lemma auth_env {F}:@normal_env F (normal_lookup auth_table).
Proof.
assert(Fn:FLOOKUP guest_table(strlit "recover_authority")=Some([(strlit "auth",One)],(function_body guestFn_recover_authority,One))) by (vm_compute;reflexivity).
pose proof(@normal_quote_sound F _ sender_table_sound _ _ recover_authority_quote) as R.
pose proof(@put_body_bound F _ _ _ _ _ _ ready_table_sound Fn R) as S.
exact(fold_property add_with_ticks (fun t=>@normal_env F (normal_lookup t)) (@add_with_ticks_sound F) auth_helpers auth_seed S).
Qed.
Definition item_quote:=normal_quote(normal_lookup auth_table)auth_item.
Definition authorization_extra (price:N) (g:exp 64) (b:prog 64):=Some((statement_steps (While g b)+price)*window_budget 120).
Definition delegation_quote price:=normal_quote_using (authorization_extra price)(normal_lookup auth_table)(function_body guestFn_set_delegation).
Definition item_price:=25591743792530026171871010946008750840926254800628651894652906.
Definition delegation_price:=6633584315506222343477922255396674188764548999776063479588905761232936.
Example checked_authorizations:(item_quote,delegation_quote item_price)=(Some item_price,Some delegation_price).
Proof. vm_compute;reflexivity. Qed.
Theorem delegation_budget {F}:@fine_budget F statement_steps (function_body guestFn_set_delegation) delegation_price.
Proof.
pose proof(f_equal fst checked_authorizations) as Quote;change(item_quote=Some item_price) in Quote.
pose proof(@normal_quote_sound F (normal_lookup auth_table) auth_env auth_item item_price Quote) as Item.
refine(@normal_quote_using_sound _ _ _ auth_env _ _ _ (f_equal snd checked_authorizations)).
unfold function_body;cbn [guestFn_set_delegation body loop_obligations].
repeat split;intros extra [= <-];exact(auth_window item_price Item).
Qed.
End Qz1b8.

Module Qz1b9.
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
split;[exact(Qz2b.guest_quote_sound statement_steps 3 _ _ frame_handler_quote caught h Cz H)|lia].
Qed.
End Qz1b9.

Module Qz1ba.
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
Definition journal_key:=strlit "journal_n".
Definition journal_guard:=Cmp Lower (Var Local(strlit "snap")) (Var Global journal_key):exp 64.
Definition journal_body:=match function_body guestFn_state_restore with Seq(While _ p)_=>p|_=>panLang.Skip end.
Definition journal_tail:=match journal_body with Seq _ p=>p|_=>panLang.Skip end.
Definition journal_prices f:=if bool_decide(f=strlit "htab_del") then deletion_price else normal_lookup access_leaf_table f.
Import Qz42.
Definition journal_pass_cost:=695403911365791095273.
Lemma journal_analysis:
(globals_check journal_key (routine_keeps_global journal_key 16) journal_tail,normal_quote journal_prices journal_body)
=(true,Some journal_pass_cost).
Proof. vm_compute;reflexivity. Qed.
Lemma journal_env {F}:@normal_env F journal_prices.
Proof.
intros f args p sh n Fn Q;unfold journal_prices in Q;destruct (bool_decide _) eqn:D.
- apply bool_decide_spec in D;subst f;apply (deletion_lookup_sound _ _ _ _ _ Fn);exact Q.
- exact(access_leaf_table_sound _ _ _ _ _ Fn Q).
Qed.


Lemma journal_guard_live {F} (s:state 64 F) v:
eval s journal_guard=Some(ValWord v) -> v<>n2w 0 ->
exists snap n,has_word s (strlit "snap") snap /\ FLOOKUP(globals s)journal_key=Some(ValWord n) /\ w2n snap<w2n n.
Proof.
cbn [journal_guard eval];destruct (FLOOKUP (locals s) _) as [[[snap]| | ]|] eqn:S,(FLOOKUP(globals s)_) as [[[n]| | ]|] eqn:N;try discriminate.
cbn [word_cmp];rewrite word_lo_w2n;destruct (N.ltb_spec (w2n snap) (w2n n));intros [= <-] NZ;[|contradiction].
exists snap,n;split;[exact S|auto].
Qed.



Definition restore_loop:prog 64:=While journal_guard journal_body.
Definition restore_price n:=7+(4+journal_pass_cost)*n.
Local Opaque access_leaf_table normal_lookup journal_prices journal_pass_cost normal_quote.
End Qz1ba.

Module Qz1bb.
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
Import Qz1ba Qz16 Qz42.
Import SourceSemantics Parameters.
Definition journal_base:=strlit "journal".
Definition record_head (base n:word 64):word 64:=(base+(n-n2w 1)*n2w 32)%w.
Lemma journal_record_used {F} (s t:state 64 F) n:
mapped s -> FLOOKUP(globals s)journal_key=Some(ValWord n) ->
evaluate(journal_body,s)=(None,t) ->
exists base,FLOOKUP(globals s)journal_base=Some(ValWord base) /\
FLOOKUP(globals t)journal_base=Some(ValWord base) /\
FLOOKUP(globals t)journal_key=Some(ValWord(n-n2w 1)%w) /\ ordinaryDomain(record_head base n).
Proof.
intros M N Run;destruct(seq_done _ _ _ _ Run) as (mid & Dec & Tail).
assert (Mid:mid=set_global journal_key (ValWord(n-n2w 1)%w) s).
{ rewrite evaluate_eqn in Dec;cbn [evaluate_body] in Dec.
assert (Sub:eval s (Op Sub [Var Global journal_key;Const(n2w 1)])=Some(ValWord(n-n2w 1)%w))
by (cbn [eval extra.OPT_MMAP];rewrite N;reflexivity).
unfold journal_key in Sub;rewrite Sub in Dec;destruct (is_valid_value _ _ _ _) in Dec;[injection Dec as <-;reflexivity|discriminate Dec]. }
subst mid;set (st:=set_global journal_key (ValWord(n-n2w 1)%w) s) in *.
assert (Cn:FLOOKUP(globals st)journal_key=Some(ValWord(n-n2w 1)%w)) by
(unfold st;cbn [set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
assert (Cb:FLOOKUP(globals st)journal_base=FLOOKUP(globals s)journal_base) by
(unfold st;cbn [set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(normal_decl _ _ _ _ _ _ Tail) as (v & u & Read & Body & Last).
assert (Addr:exists base,FLOOKUP(globals s)journal_base=Some(ValWord base) /\ v=ValWord(record_head base n)).
{ cbn [eval extra.OPT_MMAP] in Read;unfold journal_base in Cb;unfold journal_key in Cn;rewrite Cb,Cn in Read.
destruct (FLOOKUP(globals s)(strlit "journal")) as [[[base]| | ]|] eqn:R;try discriminate Read.
change (Some(ValWord(base+((n-n2w 1)*n2w 32+n2w 0))%w)=Some v) in Read;rewrite (proj1 WORD_ADD_0) in Read;injection Read as <-.
exists base;split;[exact R|reflexivity]. }
destruct Addr as (base & Base & ->).
destruct(normal_decl _ _ _ _ _ _ Body) as (cell & z & V & _).
assert (D:memaddrs st (record_head base n)).
{ cbn [eval] in V;rewrite (bind_same st (strlit "r") (record_head base n)) in V.
cbn [ValWord mem_load mem_load_f] in V;destruct(classical_dec _) as [Ok|Bad];try discriminate V;exact Ok. }
assert (Check:globals_check journal_base (routine_keeps_global journal_base 16) journal_tail=true) by (vm_compute;reflexivity).
pose proof(globals_check_sound journal_base _ (@routine_keeps_global_sound F journal_base 16) _ Check st t _ (proj1 M) Tail) as B.
pose proof(globals_check_sound journal_key _ (@routine_keeps_global_sound F journal_key 16) _ (f_equal fst journal_analysis) st t _ (proj1 M) Tail) as K.
exists base;split;[exact Base|split;[rewrite B,Cb;exact Base|split;[rewrite K;exact Cn|]]].
change (memaddrs s (record_head base n)) in D;rewrite (proj2 M) in D;exact D.
Qed.

Definition record_credit (p:word 64):=let x:=w2n p in
if (sourceBase<=?x) && (x+8<=?heapEnd) then 2+(x-sourceBase)/32 else 1.
Definition journal_window {F} (s:state 64 F):=
match FLOOKUP(globals s)journal_base,FLOOKUP(globals s)journal_key with
|Some(Val(panSem.Word base)),Some(Val(panSem.Word n))=>record_credit(record_head base n)
|_,_=>1 end.
Lemma record_credit_step base n:ordinaryDomain(record_head base n) ->
record_credit(record_head base (n-n2w 1)%w)<record_credit(record_head base n).
Proof.
intro D;pose proof(ordinary_cell _ D) as (Lo & Hi).
assert (Next:record_head base (n-n2w 1)%w=(record_head base n-n2w 32)%w)
by (unfold record_head;Galette.cakeml.compiler.backend.proofs.stack_removeProof.wring).
assert (Above:32<=w2n(record_head base n)) by (change (2701131776<=w2n(record_head base n)) in Lo;lia).
unfold record_credit;rewrite Next,word_sub_w2n by (apply WORD_LS;exact Above).
change (w2n(n2w 32:word 64)) with 32.
rewrite (proj2 (N.leb_le _ _) Lo),(proj2 (N.leb_le _ _) Hi).
destruct (N.leb_spec sourceBase (w2n(record_head base n)-32)),(N.leb_spec (w2n(record_head base n)-32+8) heapEnd);
cbn [andb];try lia.

Qed.
Lemma journal_window_bound {F} (s:state 64 F):journal_window s<=972029937.
Proof.
unfold journal_window;destruct(FLOOKUP(globals s)journal_base) as [[[base]| | ]|],(FLOOKUP(globals s)journal_key) as [[[n]| | ]|];try lia.
unfold record_credit;destruct(N.leb_spec sourceBase (w2n(record_head base n))),(N.leb_spec (w2n(record_head base n)+8) heapEnd);cbn [andb];try lia.
change (2701131776<=w2n(record_head base n)) in H;change (w2n(record_head base n)+8<=33806089704) in H0;unfold sourceBase;lia.
Qed.
Lemma journal_window_rank {F} (s t:state 64 F) v:
mapped s -> eval s journal_guard=Some(ValWord v) -> v<>n2w 0 ->
evaluate(journal_body,s)=(None,t) -> journal_window t<journal_window s.
Proof.
intros M Guard Nz Run;destruct(journal_guard_live _ _ Guard Nz) as (_ & n & _ & N & _).
destruct(journal_record_used s t n M N Run) as (base & B & B' & N' & Cell).
unfold journal_window;rewrite B,B',N,N';apply record_credit_step,Cell.
Qed.

Lemma window_positive {F} (s:state 64 F):0<journal_window s.
Proof.
unfold journal_window;destruct(FLOOKUP(globals s)journal_base) as [[[base]| | ]|],(FLOOKUP(globals s)journal_key) as [[[n]| | ]|];try lia.
unfold record_credit;destruct (_ && _)%bool;lia.
Qed.
Local Opaque journal_pass_cost journal_prices normal_quote.
Lemma window_loop_price {F} (s t:state 64 F) r k:
mapped s -> evaluate(restore_loop,s)=(r,t) -> r<>Some TimeOut ->
source_work statement_steps restore_loop s=Some k -> k<=4+(4+journal_pass_cost)*journal_window s.
Proof.
intros M E Good W;refine (ranked_fine_work statement_steps journal_guard journal_body
(fun st n=>mapped st /\ n=journal_window st) journal_pass_cost _ (journal_window s) s r t (conj M eq_refl) E Good k W).
intros st n v res u (Map & ->) Guard Nz Pos Run Nt;split.
- intros j J;exact(normal_quote_sound _ journal_env _ _ (f_equal snd journal_analysis) (dec_clock st) res u j Map Run Nt J).
- destruct res as [res|];[destruct res|];try exact(window_positive st).
+ exfalso;exact(falls_through_sound journal_body eq_refl (dec_clock st) u _ Run).
+ exists(journal_window u);split;[exact(journal_window_rank (dec_clock st) u v Map Guard Nz Run)|split;[exact(mapped_preserved _ _ _ _ Run Map)|reflexivity]].
Qed.
Definition mapped_restore_price:=restore_price 972029937.
Lemma mapped_restore_budget {F}:@fine_budget F statement_steps (function_body guestFn_state_restore) mapped_restore_price.
Proof.
intros s r t k M E Good W;change (evaluate(Seq restore_loop (panLang.Return(Const(n2w 0))),s)=(r,t)) in E.
change (source_work statement_steps (Seq restore_loop (panLang.Return(Const(n2w 0)))) s=Some k) in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite source_work_unfold in W;cbn [work_layer] in W;destruct(evaluate(restore_loop,s)) as [[res|] u] eqn:Loop in E,W.
all:pose proof(N.mul_le_mono_l _ _ (4+journal_pass_cost) (journal_window_bound s)) as Cap.
- injection E as <- <-;rewrite <-source_work_unfold in W;destruct(source_work_total statement_steps restore_loop s) as (j & J);rewrite J in W;injection W as <-.
pose proof(window_loop_price _ _ _ _ M Loop Good J);change (1+j<=7+(4+journal_pass_cost)*972029937);lia.
- rewrite <-source_work_unfold in W;destruct(source_work_total statement_steps restore_loop s) as (j & J);rewrite J in W;injection W as <-.
pose proof(window_loop_price _ _ _ _ M Loop ltac:(discriminate) J);change (1+(j+2)<=7+(4+journal_pass_cost)*972029937);lia.
Qed.
End Qz1bb.

Module Qz1bc.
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
End Qz1bc.

Module Qz1bd.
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
Import Qz1b9.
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
End Qz1bd.

Module Qz1be.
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
Import Qz1bc Qz1bb Qz1ba Qzc8 Qz76.
Definition cleanup_routines:=List.map strlit [
"refill_frame_state_gas";"frame_halt";"charge_state_gas";"jset";"acct_copy";
"set_account";"htab_item";"htab_del";"jdel";"destroy_storage";
"destroy_account";"modify_state_commit";"set_code";"create_finish";"incorporate_child_on_error";
"min";"credit_state_gas_refund";"set_retdata";"lst_push";"log_append";
"htab_union_into";"incorporate_child_on_success";"address_to_u256";"frame_mem_release";"frame_exception";
"frame_epilogue"].
Definition cleanup_base:=access_leaf_table |+ (strlit "state_restore",mapped_restore_price).
Definition cleanup_table:=List.fold_left add_with_ticks cleanup_routines cleanup_base.
Definition priced_rollback repair:=cleanup_table |+ (strlit "rollback_child_access",repair).
Definition finish_quote repair:=normal_quote (normal_lookup (priced_rollback repair)) (function_body guestFn_finish_child).




Import Qzcf Qz162 Qz1bd.
Local Opaque access_leaf_table normal_lookup mapped_restore_price add_with_ticks normal_quote.




Local Opaque cleanup_table.
End Qz1be.

Module Qz1bf.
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
Import Qz4f Qz67 Qza0 Qz4d Qz65.
Import Qza1.
Lemma zero_word_passes {F} origin base size (s:state 64 F) :
size+32<dimword 64 -> chunk_end (chunk_end 0 size 32) size 8=size -> region_cursor origin base size 0 s -> w2n base+size<=dimword 64 ->
clean_post (Seq (chunk (strlit "i") (strlit "n") 32 (wide_block zero_parts))
(chunk (strlit "i") (strlit "n") 8 (word_block zero_parts))) s (region_cursor origin base size size).
Proof.
intros Fit End [C R] room;apply clean_sequence;eapply clean_mono.
- exact (chunk_footprint _ _ 32 (wide_block zero_parts) size (zero_region origin base size) (fun st H=>H) ltac:(lia) ltac:(lia)
(fun x st more cur region=>zero_wide_chunk origin base size st x cur region more room) 0 s ltac:(lia) C R).
- intros u [Cur Region];change (cursor u (strlit "i") (strlit "n") (chunk_end 0 size 32) size) in Cur.
pose proof (chunk_footprint _ _ 8 (word_block zero_parts) size (zero_region origin base size) (fun st H=>H) ltac:(lia) ltac:(lia)
(fun x st more cur region=>zero_word_chunk origin base size st x cur region more room) (chunk_end 0 size 32) u ltac:(apply chunk_end_le;lia) Cur Region) as Done.
rewrite End in Done;exact Done.
Qed.
Lemma cleared_word_block {F} (s t:state 64 F) size base value :
size+32<dimword 64 -> chunk_end (chunk_end 0 size 32) size 8=size ->
has_word s (strlit "dst") base -> has_word s (strlit "n") (n2w size) ->
aligned 3 base -> w2n base+size<=dimword 64 ->
evaluate(function_body guestFn_memzero,s)=(Some(panSem.Return value),t) ->
value=ValWord(n2w 0) /\ globals t=globals s /\ forall a,outside_allocation base size a -> memory t a=memory s a.
Proof.
intros Fit End D N A room E;change (function_body guestFn_memzero) with (scan_program (strlit "i") (strlit "n") zero_parts) in E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (v & u & [= <-] & B & ->).
set (entry:=set_var (strlit "i") (ValWord(n2w 0)) s) in B.
assert (start:region_cursor s base size 0 entry) by
(unfold region_cursor,cursor,zero_region,entry,has_word;cbn [set_var set_locals locals memory globals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity).
pose proof (zero_word_passes s base size entry Fit End start room) as passes.
destruct (after_clean (If (alignment_test zero_parts) (Seq (chunk (strlit "i") (strlit "n") 32 (wide_block zero_parts)) (chunk (strlit "i") (strlit "n") 8 (word_block zero_parts))) panLang.Skip) _ entry _ _ (region_cursor s base size size) ltac:(unfold clean_post;rewrite take_true;[exact passes|apply aligned_test with (base:=base);[exact (proj1 (proj2 start))|exact A]]) B)
as (mid & [cur [dst [glob same]]] & tail).
unfold scan_suffix in tail;do 2 (rewrite (evaluate_eqn (Seq _ _)) in tail;cbn [evaluate_body] in tail;rewrite fix_clock_evaluate in tail;
match type of tail with context [evaluate(?lp,mid)] =>
let skip:=fresh in assert (skip:evaluate(lp,mid)=(None,mid)) by
(apply skipped_loop;first [rewrite (chunk_guard_eval mid _ _ 8 true size size cur ltac:(lia) ltac:(lia) ltac:(discriminate))|rewrite (chunk_guard_eval mid _ _ 1 false size size cur ltac:(lia) ltac:(lia) ltac:(reflexivity))];match goal with |- context [?a <=? ?b]=>destruct (N.leb_spec a b);[lia|reflexivity] end);rewrite skip in tail end).
rewrite evaluate_eqn in tail;cbn [result_expr zero_parts recover_scan guestFn_memzero body evaluate_body eval] in tail;
destruct (_<=?_) in tail;[injection tail as <- <-;repeat split;assumption|discriminate].
Qed.


Lemma clear_word_call {F} (s z:state 64 F) size base pc ls sh value :
size+32<dimword 64 -> chunk_end (chunk_end 0 size 32) size 8=size ->
code s=guest_table -> lookup_code (code s) (strlit "memzero") [ValWord base;ValWord(n2w size)]=Some(pc,(ls,sh)) ->
aligned 3 base -> w2n base+size<=dimword 64 ->
evaluate(pc,set_locals ls (dec_clock s))=(Some(panSem.Return value),z) ->
globals z=globals s /\ forall a,outside_allocation base size a -> memory z a=memory s a.
Proof.
intros Fit End C L A room E;unfold lookup_code in L;rewrite C,memzero_lookup_region in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
apply (cleared_word_block _ _ size base _) in E;[exact (proj2 E)|exact Fit|exact End| | |exact A|exact room].
all:unfold has_word;change (locals (set_locals _ _)) with (FEMPTY |+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w size)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz1bf.
