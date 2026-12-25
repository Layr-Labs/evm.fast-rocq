From Candidate Require Import ProofBatch0013 ProofBatch0009 ProofBatch0006 ProofBatch0004 ProofBatch0000 ProofBatch0003 ProofBatch0005 ProofBatch0020 ProofBatch0014 ProofBatch0012 ProofBatch0001 ProofBatch0008 ProofBatch0002 ProofBatch0011 ProofBatch0010 ProofBatch0007 ProofBatch0016 ProofBatch0019 ProofBatch0015 ProofBatch0017.
From Galette Require Base Classical.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From InitE.Guest Require Ast GasLimit.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list.

Module Qz2a0.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qz1b6 Qz13b Qzc8 Qzc7 Qz80 Qzb Qzcf Qzc Qz7f Qz76 Qz3 Qz5.
Open Scope N_scope.
Import Qzb7.
Import Qz299 Qz81 Qz1dc.
Import Qz19e Qz199 Qz19d Qz29b.
Definition incorporation_effects := fold_left add_marked_routine
(builder_helpers++map strlit ["get_pre_tx_storage";"idx_start_storage";"update_builder_from_tx";
"htab_union_into";"merge_tx_into_block"]) sstore_effects.
End Qz2a0.

Module Qz2a1.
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
Import Qz7 Qz25 Qz7f Qzc7 Qz18 Qz20 Qzc Qz10 Qz3 Qz1 Qzb5 Qz107 Qz40 Qz5 Qz24 Qz51 Qzcb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz19 Qz17f Qz6 Qzf Qz4d Qz2.
Import Qz180 Qz32 Qz151 Qz150.
Import Qz182 Qz183 Qz181 Qz189 Qz16b Qz159 Qz184 Qz67 Qz50 Qz42 Qz54.
Import Qz18a Qz187 Qz4f Qz8c Qz14a Qz152 Qzd4.
Import Qz18b Qz15c Qz14b Qz34 Qz80 Qz12f Qz0 Qz11.
Import Qz18c Qz153 Qz16d Qz157 Qz166 Qz16c Qz167 Qz169.
Import Qz16a Qz14e Qzfd Qz156.
Import Qz1c Qzf0 Qzde.
Import Qz18d Qz9d Qz9e Qz68.
Import Qz18e Qz15e.
Import Qz4a Qz149.
Import Qz18f Qz16.
Import Parameters SourceSemantics.
Definition layout_capacity stride := (2952790016-2701131776-88)/(stride+40)-1.
End Qz2a1.

Module Qz2a2.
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
Import Qz19c.
Import Qz19d.
Import Qz29f Qz2a1 Qz29b.
Definition builder_limits (outer inner:N) i upper :=
if decide ((i,upper)=(strlit "i",strlit "cap")) then Some outer else
if decide ((i,upper)=(strlit "j",strlit "icap")) then Some inner else None.
Definition bounded_builder_quote outer inner :=
scan_quote (builder_limits outer inner) builder_calls 2 (function_body guestFn_update_builder_from_tx).


Import Qz2a0 Qz299 Qz81.


Local Opaque scan_quote program_ranges guest_table builder_table normal_lookup storage_index_work arena_check incorporation_effects.


Definition layout_builder_work:=543911243972329305311567121819378407443896819840524141007344080031659094824853110.
End Qz2a2.

Module Qz2a3.
Import Base.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz29a Qz297 Qz29b Qz29d Qz29f Qz2a0 Qz2a2 Qzc7 Qz81 Qz18 Qz195 Qz3 Qzc Qz80.
Open Scope N_scope.






Local Opaque account_price_table builder_table mapped_index_price.


Definition full_table_builder_price:=293486803080831472088749006331653570459802966806224825713756573228073000.
End Qz2a3.

Module Qz2a4.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qz1b6 Qz13b Qzc8 Qzc7 Qz80 Qzb Qzcf Qzc Qz7f Qz76 Qz3 Qz5.
Open Scope N_scope.
Import Qzb7.
Definition merge_helpers := map strlit ["htab_new";"htab_item";"htab_union_into"].
Definition merge_prices := fold_left add_with_ticks merge_helpers (affine_prices 2).
Definition merge_quote := counted_quote (normal_lookup merge_prices) 2 (function_body guestFn_merge_tx_into_block).
Definition block_merge_work := 6773837220382997435376652345478208597461006057695486526214165273378887374388769.
Example block_merge_quote : merge_quote=Some block_merge_work.
Proof. vm_compute;reflexivity. Qed.
Local Opaque merge_prices affine_prices add_with_ticks normal_lookup counted_quote.
Definition merge_prices_sound {F}:@normal_env F (normal_lookup merge_prices):=
fold_property add_with_ticks (fun m=>@normal_env F (normal_lookup m)) (@add_with_ticks_sound F)
merge_helpers (affine_prices 2) (@affine_prices_sound F 2).
Theorem block_merge_budget {F}:@fine_budget F statement_steps (function_body guestFn_merge_tx_into_block) block_merge_work.
Proof. exact (@counted_quote_sound F (normal_lookup merge_prices) 2 (@merge_prices_sound F) (function_body guestFn_merge_tx_into_block) block_merge_work block_merge_quote). Qed.
End Qz2a4.

Module Qz2a5.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qz208 Qz1e Qz3 Qz18 Qz63 Qz81 Qz218 Qz278 Qz281 Qz285 Qz283.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d Qz5.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Definition full_incorporation_work:=6+full_table_builder_price+block_merge_work.
End Qz2a5.

Module Qz2a6.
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
Import Qz7 Qz1 Qz3 Qz80 Qz107 Qzcb Qzc Qz18 Qz5 Qzb Qzc7 Qz12f Qz147 Qzcd Qz7f Qz9 Qza Qz194 Qz2 Qz12 Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz202 Qz203 Qz201 Qzcc Qz1f9 Qz193 Qz167 Qzb5.
Import Qz204.
Import Qz206 Qz20 Qzc8 Qz27 Qz1f.
Import list.

Import Qz207 Qz37 Qz5c Qz204 Qz81.
Import Qz27e Qz282 Qzb7.
Import Qz283 Qz83 Qz38 Qz76.
Import Qz285 Qz284 Qz27d Qz286.
Import Qz1a6.
Import Qz28b Qz1ee.
Import Qz28c Qz1dc.
Import Qz292 Qz291 Qz290.
Definition bal_helpers:=List.map strlit ["lst_new";"bal_ensure_account";"add_storage_read";"add_touched_account";"htab_keys";"u256_from_be";"bal_sort_gt"].
Definition bal_table:=fold_left add_counted_call bal_helpers ether_table.
Definition bal_fixed f:=match normal_lookup bal_table f with Some n=>Some n|None=>root_basis f end.
Definition bal_sort_calls (sort:N) f:=if bool_decide(f=strlit "sort_elems") then Some sort else bal_fixed f.
Definition bal_keys_quote sort:=normal_quote(bal_sort_calls sort)(function_body guestFn_sorted_keys32).
Definition bal_key_calls sort f:=if bool_decide(f=strlit "sorted_keys32") then bal_keys_quote sort else bal_sort_calls sort f.
Definition bal_account_quote sort:=framed_quote(bal_key_calls sort) 2 (function_body guestFn_bal_encode_account).
Definition bal_calls sort f:=if bool_decide(f=strlit "bal_encode_account") then bal_account_quote sort else bal_key_calls sort f.
Definition bal_quote sort:=framed_quote(bal_calls sort) 2 (function_body guestFn_build_block_access_list_rlp).






Import Qzcf.
Local Opaque ether_table root_basis.
Lemma bal_table_sound {F}:@normal_env F (normal_lookup bal_table).
Proof.
unfold bal_table;refine(fold_selected add_counted_call (fun m=>@normal_env F (normal_lookup m)) bal_helpers _ bal_helpers ether_table (fun b H=>H) ether_lookup_sound).
intros m f Env _;unfold add_counted_call;destruct(FLOOKUP guest_table f) as [[ps [b sh]]|] eqn:D;[|exact Env].
destruct(counted_quote _ _ _) as [j|] eqn:Q;[|exact Env].
exact(put_body_bound m f ps b sh j Env D (counted_quote_sound _ 2 Env b j Q)).
Qed.
Lemma bal_fixed_sound {F}:@normal_env F bal_fixed.
Proof.
intros f ps p sh n D;unfold bal_fixed;destruct(normal_lookup bal_table f) eqn:B;[intros [= <-];exact(bal_table_sound _ _ _ _ _ D B)|exact(root_basis_sound _ _ _ _ _ D)].
Qed.
Local Opaque bal_fixed.
Lemma reached_override {F} root (start:state 64 F) rest name ps p sh quote:
reached_env root start rest -> FLOOKUP guest_table name=Some(ps,(p,sh)) ->
(forall n,quote=Some n ->reached_budget root start p n) ->
reached_env root start (fun f=>if bool_decide(f=name) then quote else rest f).
Proof.
intros Env Decl Body f args b ret n D;destruct(bool_decide(f=name)) eqn:C;[|exact(Env _ _ _ _ _ D)].
apply bool_decide_spec in C;subst f;rewrite Decl in D;injection D as _ <- _;exact(Body _).
Qed.
Theorem access_encoding_price {F} root (start:state 64 F) sort n:
reached_budget root start (function_body guestFn_sort_elems) sort -> bal_quote sort=Some n ->
reached_budget root start (function_body guestFn_build_block_access_list_rlp) n.
Proof.
intros Sort Q.
assert(E:reached_env root start (bal_sort_calls sort)).
{ unfold bal_sort_calls;refine(reached_override root start bal_fixed (strlit "sort_elems")
[(strlit "p",One);(strlit "n",One);(strlit "esz",One);(strlit "kind",One);(strlit "tmp",One)]
(function_body guestFn_sort_elems) One _ _ _ _).
- intros f ps p sh k D P;apply everywhere_reached;exact(bal_fixed_sound _ _ _ _ _ D P).
- vm_compute;reflexivity.
- intros k [= <-];exact Sort. }
assert(K:reached_env root start (bal_key_calls sort)).
{ unfold bal_key_calls;refine(reached_override root start _ (strlit "sorted_keys32") [(strlit "t",One);(strlit "tmp",One)]
(function_body guestFn_sorted_keys32) (Comb [One;One]) _ E _ _).
- vm_compute;reflexivity.
- intros k P;exact(reached_quote_sound root start _ _ E _ _ (default_loops _) P). }
assert(A:reached_env root start (bal_calls sort)).
{ unfold bal_calls;refine(reached_override root start _ (strlit "bal_encode_account") [(strlit "dst",One);(strlit "addr",One);(strlit "ad",One);(strlit "tmp",One)]
(function_body guestFn_bal_encode_account) One _ K _ _).
- vm_compute;reflexivity.
- intros k P;exact(reached_framed_quote root start _ 2 K _ _ P). }
exact(reached_framed_quote root start _ 2 A _ _ Q).
Qed.
End Qz2a6.

Module Qz2a7.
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
Definition euclid_guard:exp 64:=panLang.Const(n2w 1).
Definition euclid_outer:=While euclid_guard euclid_pass.


Definition outer_cost:=statement_steps euclid_outer+(statement_steps euclid_outer+pass_cost)*14.
Lemma divisor_rank_cap {F} (s:state 64 F):divisor_rank s<=13.
Proof. unfold divisor_rank;destruct (FLOOKUP(locals s)(strlit "r1")) as [[[b]|fields|name fields]|];try solve[cbn;lia].
apply polynomial_rank_high;intros j k J K;lia.
Qed.


Local Opaque euclid_pass statement_steps source_work evaluate divisor_rank.
End Qz2a7.

Module Qz2a8.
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
Fixpoint normal_tail (mark:prog 64->bool) (key:mlstring) (p:prog 64):option(prog 64):=
if mark p then Some p else match p with
| Dec k _ _ q|DecCall k _ _ _ q=>if bool_decide(key=k) then None else normal_tail mark key q
| Seq _ q=>normal_tail mark key q
| _=>None end.
Lemma normal_tail_run {F} mark key p target:normal_tail mark key p=Some target ->
forall root (start s t:state 64 F),reached root start p s ->evaluate(p,s)=(None,t) ->
exists u last,caller_path mark target u p s /\reached root start target u /\
evaluate(target,u)=(None,last) /\ memory t=memory last /\
FLOOKUP(locals t)key=FLOOKUP(locals last)key.
Proof.
induction p;intros Q root start st t Reach E;cbn [normal_tail] in Q;
match type of Q with context [if ?m then _ else _]=>destruct m eqn:Mark end;
try solve [injection Q as <-;exists st,t;split;[apply at_mark;exact Mark|auto]];try discriminate Q.
- destruct (bool_decide _) eqn:Different;[discriminate Q|].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval st e) as [val|] eqn:V;[|discriminate E].
match type of E with context [bool_decide ?test]=>destruct (bool_decide test) eqn:Shape end;[apply bool_decide_spec in Shape|discriminate E].
destruct (evaluate(p,_)) as [r z] eqn:Tail;injection E as -> <-.
destruct(IHp Q _ _ _ _ (reached_child _ _ _ _ _ _ Reach (dec_run _ _ _ _ _ _ V Shape)) Tail)
as (u & last & Path & R & Run & Mem & Loc).
exists u,last;split;[eapply after_dec;eassumption|]. split;[exact R|split;[exact Run|split;[exact Mem|]]].
change (FLOOKUP(res_var (locals z) (m,FLOOKUP(locals st)m))key=FLOOKUP(locals last)key);rewrite FLOOKUP_pan_res_var_thm;destruct(decide _) as [Same|];[subst;assert (B:bool_decide(m=m)=true) by (apply bool_decide_spec;reflexivity);congruence|exact Loc].
- destruct(Qz1c.seq_done _ _ _ _ E) as (z & A & Tail).
destruct(IHp2 Q _ _ _ _ (reached_child _ _ _ _ _ _ Reach (seq_right_run _ _ _ _ A)) Tail)
as (u & last & Path & R & Run & Mem & Loc);exists u,last;split;[eapply after_seq;eassumption|auto].
- destruct (bool_decide _) eqn:Different;[discriminate Q|].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate E].
destruct (lookup_code _ _ _) as [[b [ls rt]]|] eqn:Look;[|discriminate E].
destruct (clock st=?0) eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [[r|] z] eqn:Call;[destruct r|];try discriminate E.
destruct (_ && _)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T.
destruct (evaluate(p,_)) as [r endst] eqn:Tail;injection E as -> <-.
assert (Called:entry_call st m0 l b ls rt) by (exists vs;auto).
destruct(IHp Q _ _ _ _ (reached_child _ _ _ _ _ _ Reach (continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T)) Tail)
as (u & last & Path & R & Run & Mem & Loc).
exists u,last;split;[eapply after_bind;eassumption|]. split;[exact R|split;[exact Run|split;[exact Mem|]]].
change (FLOOKUP(res_var (locals endst) (m,FLOOKUP(locals st)m))key=FLOOKUP(locals last)key);rewrite FLOOKUP_pan_res_var_thm;destruct(decide _) as [Same|];[subst;assert (B:bool_decide(m=m)=true) by (apply bool_decide_spec;reflexivity);congruence|exact Loc].
Qed.
Definition reduction_site_mark (p:prog 64):=match reduction_mark p with Some _=>true|None=>false end.
Example inverse_normal_tail:normal_tail reduction_site_mark (strlit "r1") euclid_pass=Some reduce_then_rotate.
Proof. reflexivity. Qed.
Lemma pass_rotation_run {F} root (start s t:state 64 F):
reached root start euclid_pass s ->evaluate(euclid_pass,s)=(None,t) ->
exists u last,caller_path reduction_site_mark reduce_then_rotate u euclid_pass s /\
reached root start reduce_then_rotate u /\ evaluate(reduce_then_rotate,u)=(None,last) /\
divisor_rank t=divisor_rank last.
Proof.
intros R E;destruct(normal_tail_run _ _ _ _ inverse_normal_tail _ _ _ _ R E) as (u & last & Path & Here & Run & Mem & Loc).
exists u,last;repeat split;try assumption;unfold divisor_rank;rewrite Loc.
destruct (FLOOKUP(locals last)(strlit "r1")) as [[[b]|fields|name fields]|];try reflexivity;exact(rank_same_memory _ _ b Mem).
Qed.
End Qz2a8.

Module Qz2a9.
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
Definition guard_falls_through (p:prog 64):=match p with If _ panLang.Break panLang.Skip=>true|_=>false end.
Lemma guarded_fallthrough {F} p (s t:state 64 F):guard_falls_through p=true ->evaluate(p,s)=(None,t) ->t=s.
Proof.
destruct p;try discriminate;destruct p1;try discriminate;destruct p2;try discriminate;intros _ E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e) as [[[w]|fs|nm fs]|];try discriminate E.
destruct (negb _) in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;try discriminate E;congruence.
Qed.
Fixpoint incoming_slot (mark:prog 64->bool) key (p:prog 64):bool:=
if mark p then true else match p with
|Dec k _ _ b|DecCall k _ _ _ b=>negb(bool_decide(key=k)) && incoming_slot mark key b
|Seq a b=>(guard_falls_through a || framed key a) && incoming_slot mark key b
|_=>false end.
Lemma incoming_slot_sound {F} mark key target (u:state 64 F) p s :
caller_path mark target u p s ->incoming_slot mark key p=true ->
FLOOKUP(locals u)key=FLOOKUP(locals s)key.
Proof.
induction 1;intros Check;[reflexivity|..];cbn [incoming_slot] in Check;rewrite H in Check;
apply Bool.andb_true_iff in Check as [Left Tail];rewrite (IHcaller_path Tail).
- cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _) as [Eq|];[subst key;exfalso;apply Bool.negb_true_iff in Left;assert(B:bool_decide(k=k)=true) by (apply bool_decide_spec;reflexivity);congruence|reflexivity].
- apply Bool.orb_true_iff in Left as [G|Fr];[rewrite(guarded_fallthrough _ _ _ G H0);reflexivity|exact(framed_sound _ _ Fr _ _ _ H0 Logic.I)].
- cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _) as [Eq|];[subst key;exfalso;apply Bool.negb_true_iff in Left;assert(B:bool_decide(k=k)=true) by (apply bool_decide_spec;reflexivity);congruence|reflexivity].
Qed.
Definition after_divisor_degree:=match euclid_pass with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example pass_initial_degree:euclid_pass=DecCall(strlit "d1") One (strlit "fq_poly_deg")
[Var Local(strlit "r1");Const(n2w 13)] after_divisor_degree.
Proof. reflexivity. Qed.
Example keeps_initial_degree:incoming_slot reduction_site_mark (strlit "d1") after_divisor_degree=true.
Proof. reflexivity. Qed.
Local Opaque after_divisor_degree reduce_then_rotate guest_table evaluate.
Lemma scanned_pass_degree {F} (s u:state 64 F) base n:
code s=guest_table ->has_word s (strlit "r1") base ->accessible_coefficients s base ->
n<13 ->has_word u (strlit "d1")(n2w n) ->
caller_path reduction_site_mark reduce_then_rotate u euclid_pass s ->n<divisor_rank s.
Proof.
intros C B Access Cap D Path;rewrite pass_initial_degree in Path;inversion Path;subst.
pose proof(incoming_slot_sound _ (strlit "d1") _ _ _ _ H10 keeps_initial_degree) as Same.
unfold has_word in D;rewrite Same in D;cbn [set_var set_locals locals] in D;rewrite FLOOKUP_UPDATE in D;injection D as ->.
destruct H5 as (vs & Args & Look & _);cbn [extra.OPT_MMAP eval] in Args;rewrite B in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(function_body guestFn_fq_poly_deg,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
lazymatch type of H7 with evaluate(_,?entry)=_=>set (ent:=entry) in H7 end.
destruct(fq_degree_exact ent mid base _ C eq_refl eq_refl Access H7) as [[Z _]|(d & Small & V & NZ & _)].
- injection Z as Eq;change(n mod dimword 64=18446744073709551615) in Eq;rewrite N.mod_small in Eq by (change(n<18446744073709551616);lia);lia.
- injection V as Eq;change(n mod 18446744073709551616=d mod 18446744073709551616) in Eq;rewrite !N.mod_small in Eq by lia;subst d.
unfold divisor_rank;rewrite B;exact(polynomial_rank_lower s base n Cap NZ).
Qed.
End Qz2a9.

Module Qz2aa.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz28.
Import Qz43.
Local Opaque evaluate.
Definition digit_nonzero := match digits_head with If g _ _=>g|_=>Const (n2w 0) end.
Lemma digits_step_exit {F} (s t:state 64 F) n exit :
has_word s (strlit "n") n -> evaluate(digits_step,s)=(Some exit,t) -> exit=panSem.Return(ValWord n) \/ exit=Error.
Proof.
intros Nw E;change digits_step with (Seq (If digit_nonzero (panLang.Return (Var Local (strlit "n"))) Skip) (subtract_one (strlit "n"))) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E.
destruct (eval s digit_nonzero) as [[[bit]| | ]|];try solve [injection E as <- <-;auto].
destruct (negb _).
- rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite Nw in E;destruct (_<=?_) in E;injection E as <- <-;auto.
- rewrite (evaluate_eqn Skip) in E;cbn [evaluate_body] in E.
rewrite evaluate_eqn in E;cbn [subtract_one evaluate_body] in E;destruct (eval s _);[destruct (is_valid_value _ _ _ _)| ];try discriminate;injection E as <- <-;auto.
Qed.

Lemma digits_loop_result {F} (s t:state 64 F) n ret :
has_word s (strlit "n") n ->
evaluate(While (positive_guard (strlit "n")) digits_step,s)=(Some(panSem.Return ret),t) ->
exists w,ret=ValWord w /\ w2n w<=w2n n.
Proof.
remember (clock s) as fuel;revert s n Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s n -> Slot E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s _) as [[[bit]| | ]|] eqn:G;try discriminate;destruct (negb _) eqn:Z;[|discriminate].
apply Bool.negb_true_iff in Z;assert (Nz:bit<>n2w 0) by (intro Eq;apply (proj2 (bool_decide_spec _)) in Eq;congruence).
destruct (positive_guard_word _ _ _ G Nz) as (w & W & Pos);unfold has_word in W;rewrite Slot in W;injection W as <-.
destruct (clock s=?0) eqn:C;[discriminate|apply N.eqb_neq in C].
destruct (evaluate(digits_step,dec_clock s)) as [r u] eqn:B.
pose proof (evaluate_clock _ _ _ _ B) as Time;change (clock u<=clock s-1) in Time.
pose proof (digits_effect (dec_clock s) n Slot) as Delta;rewrite B in Delta.
destruct r as [res|].
- destruct (digits_step_exit (dec_clock s) u n res Slot B) as [Good|Bad];subst res;[injection E as <- <-;exists n;split;[reflexivity|lia]|discriminate].
- destruct (IH (clock u) ltac:(lia) u _ eq_refl Delta E) as (v & -> & Bound);exists v;split;[reflexivity|].
all:rewrite word_sub_w2n in Bound;[change (w2n(n2w 1:word 64)) with 1 in Bound;lia|apply WORD_LS;change (1<=w2n n);lia].
Qed.

Theorem digits_length_result {F} (s t:state 64 F) n ret :
has_word s (strlit "n") n -> evaluate(function_body guestFn_digits_len,s)=(Some(panSem.Return ret),t) ->
exists w,ret=ValWord w /\ w2n w<=w2n n.
Proof.
intros Slot E;change (function_body guestFn_digits_len) with (Seq (While (positive_guard (strlit "n")) digits_step) (panLang.Return (Const(n2w 0)))) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(While _ _,s)) as [[res|] u] eqn:L;[destruct res;try discriminate;injection E as -> ->;eapply digits_loop_result;eassumption|].
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;destruct (_<=?_) in E;[injection E as <- <-;exists (n2w 0);split;[reflexivity|apply N.le_0_l]|discriminate].
Qed.

Import Qzc Qz10 Qz84 Qz12.
Example digits_work_coefficients :
loop_prices statement_steps (function_body guestFn_digits_len)=Some(7,22).
Proof. reflexivity. Qed.

Theorem digits_length_work {F} (s t:state 64 F) n r k :
has_word s (strlit "n") n ->
evaluate(function_body guestFn_digits_len,s)=(r,t) -> r<>Some TimeOut ->
source_work statement_steps (function_body guestFn_digits_len) s=Some k ->
k<=7+22*w2n n.
Proof.
intros Slot Run NT Work;pose proof (reflected_loop_work _ _ _ _ s k digits_work_coefficients Work) as Bound.
rewrite Run in Bound;cbn [snd] in Bound.
assert (Ticks:clock s<=w2n n+clock t).
{ change (function_body guestFn_digits_len) with (Seq (While (positive_guard (strlit "n")) digits_step) (panLang.Return (Const(n2w 0)))) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct (evaluate(While _ _,s)) as [o u] eqn:L.
assert (Good:o<>Some TimeOut) by (intro Eq;subst o;injection Run as <- <-;contradiction).
pose proof (digits_scan _ _ _ L Good) as B;rewrite (ordered_index_word w2n _ _ _ Slot) in B.
destruct o;[injection Run as <- <-;exact B|].
rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;destruct (_<=?_) in Run;injection Run as <- <-;exact B. }
lia.
Qed.

Import Qz81.
Local Opaque guest_table function_body.
Lemma length_lookup (tab:fmap mlstring (list (mlstring*shape)*(prog 64*shape))) body ptr (n:word 64) prog ls rt :
FLOOKUP tab (strlit "digits_len")=Some([(strlit "p",One);(strlit "n",One)],(body,One)) ->
lookup_code tab (strlit "digits_len") [ptr;ValWord n]=Some(prog,(ls,rt)) ->
prog=body /\ FLOOKUP ls (strlit "n")=Some(ValWord n).
Proof.
intros Decl Look;unfold lookup_code in Look;rewrite Decl in Look.
destruct (_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
split;[reflexivity|]. change (FLOOKUP ((FEMPTY |+ (strlit "p",ptr)) |+ (strlit "n",ValWord n)) (strlit "n")=Some(ValWord n)).
rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma digits_length_entry {F} (s:state 64 F) ptr len n prog ls rt :
code s=guest_table -> eval s len=Some(ValWord n) ->
entry_call s (strlit "digits_len") [ptr;len] prog ls rt ->
prog=function_body guestFn_digits_len /\ has_word (set_locals ls (dec_clock s)) (strlit "n") n.
Proof.
intros Code Len (args & Read & Look & _);cbn [extra.OPT_MMAP] in Read;rewrite Len in Read.
destruct (eval s ptr);[injection Read as <-|discriminate].
assert (Decl:FLOOKUP guest_table (strlit "digits_len")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_digits_len,One))) by (vm_compute;reflexivity).
rewrite Code in Look;exact (length_lookup _ _ _ _ _ _ _ Decl Look).
Qed.
End Qz2aa.

Module Qz2ab.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qz2aa Qze0 Qze6 Qzdf Qz1 Qz81 Qz3 Qz5 Qzf7 Qzc Qz10 Qz11.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition scan_body:=function_body guestFn_digits_divmod.
Definition scan_suffix:=match find_binding (strlit "mm") scan_body with
|Some(DecCall _ _ _ _ p)=>p|_=>Skip end.
Definition local_arg k:exp 64:=Var Local (strlit k).
Definition length_bind k ptr len p:prog 64:=
DecCall (strlit k) One (strlit "digits_len") [local_arg ptr;len] p.
Definition scan_pair:=length_bind "n" "v" (Const(n2w 8))
(length_bind "mm" "u" (local_arg "m") scan_suffix).
Definition first_scan (p:prog 64) := match p with DecCall key _ _ _ _=>bool_decide(key=strlit "n")|_=>false end.
Example scan_prefix : prefix_target first_scan [strlit "m"] scan_body=Some scan_pair.
Proof. reflexivity. Qed.







Definition scan_keys:=map strlit ["mm";"n"].
Definition split_site (p:prog 64) := match p with Seq (If _ _ _) _=>true|_=>false end.
Definition below:=Cmp Lower (local_arg "mm") (local_arg "n").
Definition shorter:=If below (Call None (strlit "digits_to_u256") [local_arg "u"]) Skip.
Definition division_tail:=match scan_suffix with Dec _ _ _ (Seq _ (Seq _ p))=>p|_=>Skip end.
Example guard_path : prefix_target split_site scan_keys scan_suffix=Some(Seq shorter division_tail).
Proof. reflexivity. Qed.
Definition division_args:=map local_arg ["q";"r";"u";"mm";"v";"n"].


Definition divide_call:=Call (Some(None,None)) (strlit "divmnu") division_args.
Definition finish_digits:=Call None (strlit "digits_to_u256") [local_arg "r"].


Definition div_params:=map (fun k=>(strlit k,One)) ["q";"r";"u";"m";"v";"n"].
Lemma division_lookup (tab:fmap mlstring (list(mlstring*shape)*(prog 64*shape))) body q r u (mm:word 64) v (n:word 64) pc ls rt :
FLOOKUP tab (strlit "divmnu")=Some(div_params,(body,One)) ->
lookup_code tab (strlit "divmnu") [q;r;u;ValWord mm;v;ValWord n]=Some(pc,(ls,rt)) ->
pc=body /\ FLOOKUP ls (strlit "m")=Some(ValWord mm) /\ FLOOKUP ls (strlit "n")=Some(ValWord n).
Proof.
intros D L;unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate].
set (slots:=((((((FEMPTY |+ (strlit "q",q)) |+ (strlit "r",r)) |+ (strlit "u",u)) |+ (strlit "m",ValWord mm)) |+ (strlit "v",v)) |+ (strlit "n",ValWord n))).
split;[reflexivity|];change (FLOOKUP slots (strlit "m")=Some(ValWord mm) /\ FLOOKUP slots (strlit "n")=Some(ValWord n));unfold slots;rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.

Lemma divide_arguments {F} (s:state 64 F) n m args :
has_word s (strlit "n") n -> has_word s (strlit "mm") m ->
extra.OPT_MMAP (eval s) division_args=Some args ->
exists q r u v,args=[q;r;u;ValWord m;v;ValWord n].
Proof.
intros N M A;change (eval s (local_arg "n")=Some(ValWord n)) in N;change (eval s (local_arg "mm")=Some(ValWord m)) in M.
cbn [division_args map extra.OPT_MMAP] in A;rewrite M,N in A.
destruct (eval s (local_arg "q")), (eval s (local_arg "r")), (eval s (local_arg "u")), (eval s (local_arg "v"));try discriminate.
injection A as <-;eauto 8.
Qed.



Definition scan_params:=[(strlit "u",One);(strlit "m",One);(strlit "d",Comb[One;One;One;One])].
Lemma scan_lookup (tab:fmap mlstring (list(mlstring*shape)*(prog 64*shape))) body u (m:word 64) d pc ls rt :
FLOOKUP tab (strlit "digits_divmod")=Some(scan_params,(body,Comb[One;One;One;One])) ->
lookup_code tab (strlit "digits_divmod") [u;ValWord m;d]=Some(pc,(ls,rt)) ->
pc=body /\ FLOOKUP ls (strlit "m")=Some(ValWord m).
Proof.
intros D L;unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate].
split;[reflexivity|];change (FLOOKUP (((FEMPTY |+ (strlit "u",u)) |+ (strlit "m",ValWord m)) |+ (strlit "d",d)) (strlit "m")=Some(ValWord m)).
rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Definition packed_args:=[local_arg "u";Const(n2w 8);local_arg "b"].


Lemma packed_values {F} (s:state 64 F) args :
extra.OPT_MMAP (eval s) packed_args=Some args ->
exists u d,args=[u;ValWord(n2w 8);d].
Proof.
intro A;cbn [packed_args extra.OPT_MMAP] in A.
change (eval s (Const(n2w 8))) with (Some(ValWord(n2w 8:word 64))) in A.
destruct (eval s (local_arg "u")), (eval s (local_arg "b"));try discriminate.
injection A as <-;eauto.
Qed.
End Qz2ab.

Module Qz2ac.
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
Import Qz1c Qzbb Qz2ab Qzcb Qz107 Qz11 Qz61 Qz64 Qz40.
Local Opaque evaluate.
Definition short_test:exp 64:=Cmp Equal (local_arg "n") (panLang.Const(n2w 1)).
Definition short_assign:prog 64:=Assign Local (strlit "j") (local_arg "m").
Definition short_finish:prog 64:=Seq (panLang.Store (local_arg "r") (local_arg "k")) (panLang.Return (panLang.Const(n2w 0))).
Definition short_case:prog 64:=Dec (strlit "d") One (panLang.Load One (local_arg "v"))
(Dec (strlit "k") One (panLang.Const(n2w 0))
(Seq short_assign (Seq short_division_loop short_finish))).
Definition long_case:=match function_body guestFn_divmnu with Dec _ _ _ (Dec _ _ _ (Seq _ p))=>p|_=>panLang.Skip end.
Definition div_dispatch:=Seq (If short_test short_case panLang.Skip) long_case.
Example div_dispatch_shape : function_body guestFn_divmnu=
Dec (strlit "i") One (panLang.Const(n2w 0)) (Dec (strlit "j") One (panLang.Const(n2w 0)) div_dispatch).
Proof. reflexivity. Qed.

Fixpoint ends_with_return (p:prog 64) := match p with
|panLang.Return _=>true |Dec _ _ _ b|Seq _ b=>ends_with_return b| _=>false end.
Lemma ends_with_return_sound {F} p : ends_with_return p=true -> forall s t:state 64 F,
evaluate(p,s)<>(None,t).
Proof.
induction p;try discriminate;intros Check st fin E.
- destruct (normal_decl _ _ _ _ _ _ E) as (val & u & _ & Body & _);exact (IHp Check _ _ Body).
- destruct (seq_done _ _ _ _ E) as (u & _ & Body);exact (IHp2 Check _ _ Body).
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval st e);[destruct (_<=?_)|];discriminate.
Qed.

















Import Qz81.
Lemma path_mapped {F} root (s:state 64 F) p t :
mapped s -> reached root s p t -> mapped t.
Proof.
intros M R;induction R;[exact M|];destruct H;try exact IHR;
match goal with E:evaluate(_,?src)=(_,?dst) |- _=>exact (mapped_preserved _ src dst _ E IHR) end.
Qed.
End Qz2ac.

Module Qz2ad.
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
Import Qz2a7 Qz80.
Definition inverse_body:=function_body guestFn_fq12_inv.
Definition inverse_marks (post:N)(p:prog 64):option N:=match p with
| While (panLang.Const _) _=>Some outer_cost | While _ _=>Some post|_=>None end.
Definition post_loop:=match marked_regions (inverse_marks 0) inverse_body with _::(p,_)::_=>p|_=>panLang.Skip end.


Abbreviation final_loop_quote := (counted_quote (normal_lookup scalar_table) 2 post_loop).
Definition post_cost:=37876.


Abbreviation inverse_quote := (region_quote (inverse_marks post_cost) (fun _ _=>None) (normal_lookup scalar_table) inverse_body).
Definition inverse_cost:=177627395532729877925206767894319362694054.


Local Opaque post_loop euclid_outer outer_cost region_quote normal_lookup scalar_table inverse_body.
End Qz2ad.

Module Qz2ae.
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
Definition rotation_inputs {F} (s:state 64 F) n:=exists a b qb x y tmp lead inv v,
n<13 /\lead<bn_prime /\fq_inv_result lead inv /\array_disjoint a b /\array_disjoint qb a /\array_disjoint qb b /\
division_context s a b qb n lead inv /\FLOOKUP(locals s)(strlit "d0")=Some v /\degree_certificate s a 13 v /\
has_word s (strlit "s0") x /\has_word s (strlit "s1") y /\has_word s (strlit "tmp") tmp /\
w2n tmp+416<dimword 64 /\w2n a+416<dimword 64 /\separated_ranges tmp a.




Definition continuing_free (p:prog 64):Prop:=forall F (s t:state 64 F),evaluate(p,s)<>(Some panSem.Continue,t).
Lemma bind_cont_free key sh f args p:continuing_free p ->continuing_free(DecCall key sh f args p).
Proof. intros Free F s t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _) as [[b [ls rt]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as [[r|] z];[destruct r|];try discriminate E.
destruct(_ && _)%bool in E;[|discriminate E];destruct(evaluate(p,_)) as [r u] eqn:Run;injection E as -> _;exact(Free _ _ _ Run).
Qed.
Lemma decl_cont_free key sh e p:continuing_free p ->continuing_free(Dec key sh e p).
Proof. intros Free F s t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e);[|discriminate E];destruct(bool_decide _) in E;[|discriminate E].
destruct(evaluate(p,_)) as [r u] eqn:Run;injection E as -> _;exact(Free _ _ _ Run).
Qed.
Lemma seq_cont_free a b:continuing_free a ->continuing_free b ->continuing_free(Seq a b).
Proof. intros A B F;exact(@seq_no_continue F a b (A F)(B F)). Qed.
Lemma pass_cont_free:continuing_free euclid_pass.
Proof.
repeat first [apply bind_cont_free|apply decl_cont_free|apply seq_cont_free|
solve[intros F;apply while_catches_continue]|solve[intros F;apply no_continue_checked;reflexivity]|
solve[intros F s t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s _) as [[[w]|vs|nm vs]|];try discriminate E;destruct(negb _) in E;rewrite evaluate_eqn in E;discriminate E]].
Qed.

Import Qze3 Qz2ac Qz2ad.
End Qz2ae.

Module Qz2af.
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
Import Qz1 Qz25 Qz19 Qz3 Qz5 Qz42 Qz28f Qz7c Qz40 Qz1c Qze7.
Open Scope N_scope.
Definition loop_parts(i:nat)(p:prog 64):=List.nth i (outer_loops p) (Const(n2w 0),panLang.Skip).
Definition width_parts:=loop_parts 0 (function_body guestFn_sort_elems).
Definition left_parts:=loop_parts 0 (snd width_parts).
Definition merge_parts:=loop_parts 0 (snd left_parts).
Definition copy_i_parts:=loop_parts 1 (snd left_parts).
Definition copy_j_parts:=loop_parts 2 (snd left_parts).
Definition cursor:=strlit "k".


Definition width_prefix:=match snd width_parts with Dec _ _ _ (Seq p _) =>p|_=>panLang.Skip end.
Definition double_width:=Assign Local (strlit "width") (Panop Mul [loc "width";Const(n2w 2)]).
Definition swap_tail:=Dec(strlit "swap") One (loc "src")
(Seq (Assign Local(strlit "src")(loc "dst"))(Seq(Assign Local(strlit "dst")(loc "swap")) double_width)).
Lemma width_row_shape:snd width_parts=Dec(strlit "left") One (Const(n2w 0)) (Seq width_prefix swap_tail).
Proof. reflexivity. Qed.
Lemma kept_word {F} key p (s t:state 64 F) w:
Qz42.framed key p=true ->evaluate(p,s)=(None,t) ->has_word s key w ->has_word t key w.
Proof. intros Safe E W;unfold has_word;rewrite(framed_sound _ _ Safe _ _ _ E I);exact W. Qed.
Lemma assigned_value {F} key e (s t:state 64 F) w:
eval s e=Some(ValWord w) ->evaluate(Assign Local key e,s)=(None,t) ->has_word t key w.
Proof.
intros W E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite W in E.
destruct(is_valid_value _ _ _ _);[injection E as <-|discriminate].
unfold has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
Qed.
Lemma sort_width_step {F} (s t:state 64 F) width:
has_word s (strlit "width") width ->evaluate(snd width_parts,s)=(None,t) ->
has_word t (strlit "width") (width*n2w 2)%w.
Proof.
intros W Run;rewrite width_row_shape in Run.
destruct(normal_decl _ _ _ _ _ _ Run) as (v & out & V & SeqRun & ->);apply leave_word;[discriminate|].
destruct(seq_done _ _ _ _ SeqRun) as (mid & Pre & Tail).
assert(Wm:has_word mid(strlit "width") width).
{ eapply kept_word;[|exact Pre|];[vm_compute;reflexivity|].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact W. }
destruct(normal_decl _ _ _ _ _ _ Tail) as (tmp & end_ & Tmp & Swaps & ->);apply leave_word;[discriminate|].
destruct(seq_done _ _ _ _ Swaps) as (a & A & Next).
destruct(seq_done _ _ _ _ Next) as (b & B & Double).
assert(Wb:has_word b(strlit "width") width).
{ eapply kept_word;[|exact B|];[reflexivity|];eapply kept_word;[|exact A|];[reflexivity|].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Wm. }
eapply assigned_value;[|exact Double];cbn [loc eval extra.OPT_MMAP];rewrite Wb;reflexivity.
Qed.
Definition clamp_to_n key:=If (Cmp Lower (loc "n") (Var Local key))
(Assign Local key (loc "n")) panLang.Skip.
Definition add_clamped key x y tail:=Dec key One (Op Add[Var Local x;Var Local y])
(Seq(clamp_to_n key) tail).
Lemma choose_clamp {F} key (s t:state 64 F) limit value:key<>strlit "n" ->
has_word s (strlit "n") limit ->has_word s key value ->
evaluate(clamp_to_n key,s)=(None,t) ->
has_word t key (if w2n limit <? w2n value then limit else value) /\
(forall k,k<>key ->FLOOKUP(locals t) k=FLOOKUP(locals s) k).
Proof.
intros Diff N V E;unfold clamp_to_n in E;rewrite evaluate_eqn in E;cbn [evaluate_body eval loc] in E;rewrite N,V in E;
cbn [ValWord word_cmp] in E;rewrite word_lo_w2n in E;destruct(w2n limit<?w2n value).
- change (evaluate(Assign Local key (loc "n"),s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body loc eval] in E;rewrite N in E.
destruct(is_valid_value _ _ _ _);[injection E as <-|discriminate].
unfold has_word;cbn [set_kvar set_var set_locals locals];split;rewrite FLOOKUP_UPDATE || idtac.
+ destruct(decide(key=key));congruence.
+ intros k K;rewrite FLOOKUP_UPDATE;destruct(decide(key=k));congruence.
- change(evaluate(panLang.Skip,s)=(None,t)) in E;rewrite evaluate_eqn in E;injection E as <-;auto.
Qed.
Lemma clamped_entry {F} key x y body (s t:state 64 F) a b n:
key<>strlit "n" ->has_word s x a ->has_word s y b ->has_word s (strlit "n") n ->
evaluate(add_clamped key x y body,s)=(None,t) ->exists mid out,
evaluate(body,mid)=(None,out) /\ t=leave_local s out key /\
has_word mid key (if w2n n<?w2n (a+b)%w then n else (a+b)%w) /\
(forall k,k<>key ->FLOOKUP(locals mid) k=FLOOKUP(locals s) k).
Proof.
intros Diff A B N E;destruct(normal_decl _ _ _ _ _ _ E) as (v & z & V & SQ & End).
cbn [eval extra.OPT_MMAP] in V;rewrite A,B in V.
change(Some(ValWord(a+(b+n2w 0))%w)=Some v) in V;rewrite(proj1 WORD_ADD_0) in V;injection V as <-.
destruct(seq_done _ _ _ _ SQ) as (mid & C & Tail).
set(entry:=set_var key (ValWord(a+b)%w) s) in *.
assert(Kept:forall k,k<>key ->FLOOKUP(locals entry) k=FLOOKUP(locals s) k)
by(intros k K;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=k));congruence).
assert(Ne:has_word entry(strlit "n") n) by(unfold has_word;rewrite Kept by congruence;exact N).
assert(Ve:has_word entry key (a+b)%w) by(unfold has_word,entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
destruct(choose_clamp key entry mid n _ Diff Ne Ve C) as (Vm & Rest).
exists mid,z;split;[exact Tail|split;[exact End|split;[exact Vm|intros k K;rewrite Rest,Kept by exact K;reflexivity]]].
Qed.
Definition left_tail:=match snd left_parts with
Dec _ _ _ (Seq _ (Dec _ _ _ (Seq _ tail)))=>tail|_=>panLang.Skip end.
Lemma left_row_shape:snd left_parts=add_clamped (strlit "mid")(strlit "left")(strlit "width")
(add_clamped (strlit "right")(strlit "mid")(strlit "width") left_tail).
Proof. reflexivity. Qed.

Definition sort_loop (parts:exp 64*prog 64):=While(fst parts)(snd parts).
Definition finish_left:=Assign Local(strlit "left")(loc "right").
Lemma left_tail_commit {F} (s t:state 64 F) right:
has_word s(strlit "right") right ->evaluate(left_tail,s)=(None,t) ->
has_word t(strlit "left") right.
Proof.
intros R Run;change left_tail with (Dec(strlit "i") One (loc "left")
(Dec(strlit "j") One (loc "mid") (Dec(strlit "k") One (loc "left")
(Seq(sort_loop merge_parts)(Seq(sort_loop copy_i_parts)(Seq(sort_loop copy_j_parts) finish_left)))))) in Run.
do 3 (lazymatch type of Run with evaluate(Dec ?key _ _ _,?st)=_ =>
let v:=fresh "v" in let out:=fresh "out" in let V:=fresh "V" in let Next:=fresh "Next" in
destruct(normal_decl _ _ _ _ _ _ Run) as (v & out & V & Next & ->);
apply leave_word;[discriminate|];
assert (Rn:has_word(set_var key v st)(strlit "right") right)
by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R);
clear R;rename Rn into R;clear Run;rename Next into Run end).
do 3 (let mid:=fresh "middle" in destruct(seq_done _ _ _ _ Run) as (mid & Pre & Tail);
assert(Rn:has_word mid(strlit "right") right) by
(eapply kept_word;[|exact Pre|exact R];vm_compute;reflexivity);
clear R Pre;rename Rn into R;clear Run;rename Tail into Run).
eapply assigned_value;[|exact Run];exact R.
Qed.

Definition clipped n a b : word 64:=if w2n n<?w2n (a+b)%w then n else (a+b)%w.
Lemma sort_left_step {F} (s t:state 64 F) left width n:
has_word s(strlit "left") left ->has_word s(strlit "width") width ->has_word s(strlit "n") n ->
evaluate(snd left_parts,s)=(None,t) ->
has_word t(strlit "left")(clipped n (clipped n left width) width).
Proof.
intros L W N Run;rewrite left_row_shape in Run.
destruct(clamped_entry (strlit "mid") _ _ _ _ _ _ _ _ ltac:(discriminate) L W N Run) as (a & b & Next & -> & Mid & Frame).
assert(Wa:has_word a(strlit "width") width) by(unfold has_word;rewrite Frame by discriminate;exact W).
assert(Na:has_word a(strlit "n") n) by(unfold has_word;rewrite Frame by discriminate;exact N).
destruct(clamped_entry (strlit "right") _ _ _ _ _ _ _ _ ltac:(discriminate) Mid Wa Na Next) as (c & d & End & -> & Right & _).
apply leave_word;[discriminate|];apply leave_word;[discriminate|];exact(left_tail_commit _ _ _ Right End).
Qed.

Lemma clipped_value n a b:w2n a+w2n b<18446744073709551616 ->
w2n(clipped n a b)=N.min(w2n n)(w2n a+w2n b).
Proof.
intro Fit;assert(V:w2n(a+b)%w=w2n a+w2n b) by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;exact Fit).
unfold clipped;rewrite V;destruct(N.ltb_spec (w2n n)(w2n a+w2n b));rewrite ?V;lia.
Qed.
Theorem sort_left_advances {F} (s t:state 64 F) left width n:
has_word s(strlit "left") left ->has_word s(strlit "width") width ->has_word s(strlit "n") n ->
w2n left<w2n n ->0<w2n width<=4294967296 ->w2n n<=4294967296 ->
evaluate(snd left_parts,s)=(None,t) ->exists next,has_word t(strlit "left") next /\
w2n next=N.min(w2n n)(w2n left+2*w2n width) /\ w2n left<w2n next.
Proof.
intros L W N Less Width Size Run; eexists;split;[exact(sort_left_step _ _ _ _ _ L W N Run)|].
assert(M:w2n(clipped n left width)=N.min(w2n n)(w2n left+w2n width)) by(apply clipped_value;lia).
rewrite clipped_value by lia;rewrite M;lia.
Qed.
End Qz2af.

Module Qz2b0.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qz208 Qz1e Qz3 Qz18 Qz63 Qz81 Qz218 Qz278 Qz281 Qz285 Qz283.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d Qz5.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz29d Qz1b7 Qz106 Qz290 Qz173.
Import Qz1db Qz1a5 Qz1d7 Qz1ee.
Import Qz7c Qz7b Qzb3 Qz7e Qz207 Qz80 Qzc7 Qzc Qzb.
Import words.
Import Qz2 Qz1 Qz2ae Qz2af Qz7f Qz18 Qzf.
Import Parameters.
Definition trie_loop_on {F} (g:exp 64)(s:state 64 F):=exists w,eval s g=Some(ValWord w) /\ w<>n2w 0.


Definition trie_iter_bound:=2^64.


Definition local_index {F} (s:state 64 F) key:=ordered_index w2n s (strlit key).


Definition address_rank {F} key (s:state 64 F):=trie_iter_bound-local_index s key.
Definition scratch_index n:=N.min(scratchEnd-scratchStart)(n-scratchStart).
End Qz2b0.

Module Qz2b1.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz5 Qz81 Qz7f Qzc7 Qz80 Qz1db Qz1ee Qz7c Qz7e Qz7b Qzb3 Qz207 Qzc Qzb.
Open Scope N_scope.
Definition trie_ops_helpers:=List.map strlit ["key_to_nibbles";"mpt_nibble_key";"mpt_fail";"scratch_mark";"scratch_release";"node_hash_cached"].
Definition trie_ops_table:=fold_left add_counted_call trie_ops_helpers depth_table.








Definition outer_quote tab extra f:=normal_quote_using (fun _ _=>Some extra) (normal_lookup tab)(function_body f).






Import Qz2b0 Qz2af Qz2 Qz2ae Qz7f Qz18 Qz7b.
Definition ins_cost:=4621034552769848181339238339137038637334541.
Definition del_cost:=9242069085572688670675209568354012160327698.
Definition fill_cost:=207414727900823564752229649694701785248421386722984913.




Definition trie_wrappers:=List.map strlit ["_mpt_delete_node";"node_rlp";"node_hash";"mpt_set";"mpt_root"].


Import Qzb7 Qz1dc Qz76 Qz1d6 Qz28.
Local Opaque guest_table ins_cost del_cost fill_cost.
Lemma trie_base_env {F} root (start:state 64 F):reached_env root start (normal_lookup trie_ops_table).
Proof.
apply(fold_property add_counted_call (fun m=>reached_env root start(normal_lookup m)) (add_counted_reached root start)).
intros f ps p sh n D Q;apply everywhere_reached;exact(depth_env _ _ _ _ _ D Q).
Qed.
Definition insert_row:=outer_step guestFn__mpt_insert_node.
Lemma insert_fine_row {F}:@fine_budget F statement_steps insert_row (segment_price insert_row insert_step_ticks).
Proof. apply tick_work;[vm_compute;reflexivity|exact(proj1 (@traversal_step_budgets F))]. Qed.
Lemma erase_fine_row {F}:@fine_budget F statement_steps erase_step (segment_price erase_step erase_step_ticks).
Proof. apply tick_work;[vm_compute;reflexivity|exact(proj1(proj2 (@traversal_step_budgets F)))]. Qed.
Lemma unwind_fine_row {F}:@fine_budget F statement_steps erase_unwind (segment_price erase_unwind unwind_step_ticks).
Proof. apply tick_work;[vm_compute;reflexivity|exact(proj1(proj2(proj2 (@traversal_step_budgets F))))]. Qed.
Lemma fill_fine_row {F}:@fine_budget F statement_steps rlp_walk (segment_price rlp_walk fill_step_ticks).
Proof. apply tick_work;[vm_compute;reflexivity|exact(proj2(proj2(proj2 (@traversal_step_budgets F))))]. Qed.
End Qz2b1.

Module Qz2b2.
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
Definition completed (r:option(result 64)):=r=None \/ exists v,r=Some(panSem.Return v).


Lemma if_zero_enter {F} (g:exp 64) yes no (s t:state 64 F) r :
eval s g=Some(ValWord(n2w 0)) -> evaluate(If g yes no,s)=(r,t) -> evaluate(no,s)=(r,t).
Proof. intros G E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite G in E;exact E. Qed.

Definition incorporate_success_call:prog 64:=Call (Some(None,None)) (strlit "incorporate_child_on_success") [Var Local(strlit "child")].
Definition success_entry {F} (s:state 64 F) child :=
set_locals (FEMPTY |+ (strlit "child",ValWord child)) (dec_clock s).
End Qz2b2.

Module Qz2b3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import extra.
Import Ast.
Import Qze1 ProtectedGlobal Qz179 Qz17a Qz5 Qz3 Qz49 Qz16f Qz81 Qzf7 Qz8c Qz1.
Open Scope N_scope.



Section Preserve.
Context {F:Type} (root:prog 64) (start:state 64 F) (addr:word 64).




Hypothesis Code:code start=guest_table.
Hypothesis Layout:table_writes_separate root start addr.



Definition ordinary_atom (p:prog 64):=match p with
| panLang.Skip|Assign Local _ _|Store _ _|StoreByte _ _|Primitive _ _ _|Raise _ _|panLang.Return _|panLang.Break|panLang.Continue=>true
| Assign Global k _=>bool_decide(k<>strlit "ev")
| _=>false end.



Fixpoint observation_check (allow:mlstring->bool) (p:prog 64):bool:=
match p with
| Seq a b|If _ a b=>observation_check allow a && observation_check allow b
| Dec _ _ _ b|While _ b=>observation_check allow b
| DecCall _ _ f _ b=>allow f && observation_check allow b
| Call (Some(Some(Global,_),_)) _ _=>false
| Call (Some(_,Some(_,(_,b)))) f _=>allow f && observation_check allow b
| Call _ f _=>allow f
| _=>ordinary_atom p end.
Local Opaque evaluate guest_table.





End Preserve.
Local Opaque evaluate guest_table.

Fixpoint helper_routine (depth:nat) (f:mlstring):bool:=
if bool_decide(f=strlit "trap_with") then true else match depth with O=>false|S d=>
match FLOOKUP guest_table f with Some(_,(p,_))=>observation_check (helper_routine d) p|None=>false end end.







Definition access_helpers:=List.map strlit ["warm_address";"ext_code_of";"calculate_delegation_cost"].



Definition helper_write_layout {F} root (start:state 64 F):=forall f (vs:list(panSem.v 64)) p ls rt entry ev,
List.In f access_helpers ->lookup_code guest_table f vs=Some(p,(ls,rt)) ->reached root start p entry ->
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord ev) ->table_writes_separate p entry (ev+n2w 64)%w.





Import Qz176 Qz177.
End Qz2b3.

Module Qz2b4.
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
Import Qz2b2 Qz2b3 Qz17a Qz81.

Definition cleanup_release := match finish_dispatch with Seq _ q=>q|_=>panLang.Skip end.
Definition cleanup_copy := match finish_dispatch with Seq (If _ _ (Seq _ q)) _=>q|_=>panLang.Skip end.
Definition cleanup_result := match finish_dispatch with Seq (If _ _ (Seq (If _ _ (Seq _ q)) _)) _=>q|_=>panLang.Skip end.
End Qz2b4.

Module Qz2b5.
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
Import Qz54.
Import ProtectedGlobal.
Section CallGlobals.
Variable key:mlstring.
Context {F:Type}.
Fixpoint call_global_check (key:mlstring) (allow:mlstring->bool) (p:prog 64):bool:=
match p with
| Seq a b|If _ a b=>call_global_check key allow a && call_global_check key allow b
| Dec _ _ _ b|While _ b=>call_global_check key allow b
| DecCall _ _ f _ b=>allow f && call_global_check key allow b
| Call (Some(Some(Global,_),_)) _ _=>false
| Call (Some(_,Some(_,(_,b)))) f _=>allow f && call_global_check key allow b
| Call _ f _=>allow f
| Primitive _ _ _=>true| _=>elementary_global_frame key p end.
Local Opaque evaluate guest_table.

Lemma full_call_globals kind name args allow:@global_env key F allow ->
(match kind with Some(Some(Global,_),_)=>false|Some(_,Some(_,(_,b)))=>allow name && call_global_check key allow b|_=>allow name end)=true ->
(forall dst tag k b,kind=Some(dst,Some(tag,(k,b))) ->call_global_check key allow b=true ->@global_frame key F b) ->
@global_frame key F (Call kind name args).
Proof.
intros Env Check Handler s t r C E.
assert(A:allow name=true) by (destruct kind as [[[ [k nm]|] [ [tag [x body]]|]]|];try destruct k;try discriminate Check;try apply Bool.andb_true_iff in Check;tauto).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|injection E as <- <-;reflexivity].
rewrite C in E;destruct(lookup_code _ _ _) as [[p [ls rt]]|] eqn:Look;[|injection E as <- <-;reflexivity].
destruct(clock s=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,_)) as [o u] eqn:Run;pose proof(Env _ A _ _ _ _ Look (set_locals ls (dec_clock s)) _ _ C Run) as G.
destruct o as [[| | | |val|tag exn|event]|];try solve [injection E as <- <-;exact G].
- destruct(negb _) in E;[injection E as <- <-;exact G|].
destruct kind as [[[ [k nm]|] handler]|];try solve [injection E as <- <-;exact G].
destruct k;[destruct(is_valid_value _ _ _ _) in E;injection E as <- <-;exact G|discriminate Check].
- destruct kind as [[dst [[label [k body]]|]]|];try solve [injection E as <- <-;exact G].
destruct(bool_decide(tag=label));[|injection E as <- <-;exact G].
destruct(FLOOKUP(eshapes s)tag);[|injection E as <- <-;exact G].
destruct(_ && _)%bool in E;[|injection E as <- <-;exact G].
assert(B:call_global_check key allow body=true) by (destruct dst as [[vk nm]|];try destruct vk;try discriminate Check;apply Bool.andb_true_iff in Check;tauto).
lazymatch type of E with evaluate(_,?entry)=_=>exact(eq_trans (Handler _ _ _ _ eq_refl B entry t r (eq_trans (evaluate_code_invariant _ _ _ _ Run) C) E) G) end.
Qed.
Lemma full_globals_sound allow:@global_env key F allow ->forall p,call_global_check key allow p=true ->@global_frame key F p.
Proof.
intro Env;fix IH 1;intro p;destruct p;try solve [apply elementary_globals|intros Q;apply while_keeps_global,IH,Q].
all:try lazymatch goal with |- _ ->global_frame _ (Call ?kind ?name ?args)=>
intros Q;refine(full_call_globals kind name args allow Env _ _);[exact Q|];
destruct kind as [[dst [[tag [k body]]|]]|];intros d tag' k' b Eq B;
[injection Eq as _ _ _ <-;exact(IH body B)|discriminate Eq|discriminate Eq] end.
all:cbn [call_global_check];intros Check st t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct (eval st e);[|injection E as <- <-;reflexivity];destruct (bool_decide _);[|injection E as <- <-;reflexivity].
destruct (evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;match type of B with evaluate(_,?x)=_=>exact (IH p Check x _ _ C B) end.
- destruct(extra.OPT_MMAP _ _);[destruct(pan_primop _ _);[destruct(is_valid_value _ _ _ _)|]|];injection E as <- <-;reflexivity.
- apply Bool.andb_true_iff in Check as [L R];destruct (evaluate(p1,st)) as [[res|] u] eqn:B;
[injection E as <- <-;exact (IH p1 L _ _ _ C B)|].
rewrite (IH p2 R _ _ _ (eq_trans (evaluate_code_invariant _ _ _ _ B) C) E);exact (IH p1 L _ _ _ C B).
- apply Bool.andb_true_iff in Check as [L R];destruct (eval st e) as [[[w]| | ]|];try solve [injection E as <- <-;reflexivity].
destruct (negb _);[exact (IH p1 L _ _ _ C E)|exact (IH p2 R _ _ _ C E)].
- apply Bool.andb_true_iff in Check as [Cf Cp];destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;reflexivity];rewrite C in E;
destruct (lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct (clock st=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];pose proof (Env _ Cf _ _ _ _ L (set_locals ls (dec_clock st)) _ _ C B) as G;
try solve [injection E as <- <-;exact G].
destruct (_ && _)%bool;[|injection E as <- <-;exact G];destruct (evaluate(p,_)) as [o z] eqn:T;injection E as <- <-.
match type of T with evaluate(_,?x)=_=>exact (eq_trans (IH p Cp x _ _ (eq_trans (evaluate_code_invariant _ _ _ _ B) C) T) G) end.
Qed.
End CallGlobals.
Fixpoint preserves_key (key:mlstring) (depth:nat) f:=match depth with O=>false|S d=>match FLOOKUP guest_table f with
|Some(_,(p,_))=>call_global_check key (preserves_key key d) p|None=>false end end.
Local Opaque guest_table evaluate.
Lemma preserves_key_sound {F} key d:@global_env key F (preserves_key key d).
Proof.
induction d as [|d IH];intros f Q;[discriminate Q|].
cbn [preserves_key] in Q;destruct(FLOOKUP guest_table f) as [[params [b sh]]|] eqn:D;[|discriminate Q].
intros vs p ls rt L;unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(full_globals_sound key _ IH _ Q).
Qed.
Example checked_open_helpers:forallb (preserves_key(strlit "cur_cont") 12)
(List.map strlit ["frame_new";"scratch_alloc";"memzero"])=true.
Proof. vm_compute;reflexivity. Qed.

Import Qz1c Qzf2 Qzde Qz4d Qz51 Qzd4.
Lemma open_helper {F} f:List.In f (List.map strlit ["frame_new";"scratch_alloc";"memzero"]) ->
@global_call (strlit "cur_cont") F f.
Proof. intro H;apply(preserves_key_sound _ 12);pose proof checked_open_helpers as Q;apply forallb_forall with (x:=f) in Q;auto. Qed.
Lemma open_saved_binding {F} (s t:state 64 F) key f args tail ret prev:
code s=guest_table ->@global_call (strlit "cur_cont") F f ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
evaluate(DecCall key One f args tail,s)=(Some(panSem.Return ret),t) ->
exists w (entry last:state 64 F),locals entry=locals s |+ (key,ValWord w) /\
FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord prev) /\code entry=guest_table /\
evaluate(tail,entry)=(Some(panSem.Return ret),last) /\memory t=memory last /\globals t=globals last.
Proof.
intros Code Global Cont E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|];try discriminate E;destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:Look;try discriminate E.
destruct (clock s=?0);try discriminate E;rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[r|] u] eqn:Call;try discriminate E;destruct r;try discriminate E.
destruct (_ && _)%bool eqn:Shapes;try discriminate E;apply Bool.andb_true_iff in Shapes as [OneVal _];apply bool_decide_spec in OneVal.
destruct v as [[w]|fs|name fs];try discriminate OneVal.
destruct (evaluate(tail,_)) as [o last] eqn:Tail;injection E as -> <-.
exists w,(set_var key (ValWord w) (set_locals (locals s) u)),last.
split;[reflexivity|];rewrite Code in Look;pose proof(Global _ _ _ _ Look (set_locals ls (dec_clock s)) _ _ Code Call) as G.
split;[change(FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord prev));rewrite G;exact Cont|].
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Call) Code)|auto].
Qed.
Theorem frame_open_saved_link {F} (s t:state 64 F) parent prev kind msg ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->has_word s (strlit "kind") kind ->has_word s (strlit "msg") msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\frame_link t rec parent prev kind msg.
Proof.
intros Code Ev Cont K M E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (pv & z & Parent & Body & ->).
change (FLOOKUP (globals s) (strlit "ev")=Some pv) in Parent;rewrite Ev in Parent;injection Parent as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set (start:=st) in * end.
destruct (open_saved_binding start z _ (strlit "frame_new") _ _ _ prev Code (open_helper (strlit "frame_new") ltac:(cbn;auto)) Cont Body) as (child & u & v & Lu & Cu & CodeU & Call & Mv & Gv).
destruct (open_saved_binding _ _ _ (strlit "scratch_alloc") _ _ _ prev CodeU (open_helper (strlit "scratch_alloc") ltac:(cbn;auto)) Cu Call) as (rec & a & b & La & Ca & CodeA & Clear & Mb & Gb).
rewrite evaluate_eqn in Clear;cbn [evaluate_body] in Clear;rewrite fix_clock_evaluate in Clear.
lazymatch type of Clear with context [evaluate(?p,a)]=>destruct (evaluate(p,a)) as [[r|] d] eqn:Zero end.
{ injection Clear as -> ->;exfalso;lazymatch type of Zero with evaluate(?p,_)=_=>exact (frame_statement_exit p eq_refl _ _ _ Zero) end. }
destruct (discard_done _ _ _ _ Zero) as (Ld & _).
assert(Current:FLOOKUP(globals d)(strlit "cur_cont")=Some(ValWord prev)).
{ lazymatch type of Zero with evaluate(?p,_)=_=>assert(Check:ProtectedGlobal.globals_check (strlit "cur_cont") (preserves_key (strlit "cur_cont") 12) p=true) by (vm_compute;reflexivity);
pose proof(ProtectedGlobal.globals_check_sound (strlit "cur_cont") (preserves_key (strlit "cur_cont") 12)
(preserves_key_sound _ _) p Check a d None CodeA Zero) as G end.
rewrite G;exact Ca. }
assert (D:forall key,FLOOKUP (locals d) key=FLOOKUP (((locals start |+ (strlit "child",ValWord child)) |+ (strlit "rec",ValWord rec))) key)
by (intro key;rewrite Ld,La,Lu;reflexivity).
destruct (install_continuation_return d b rec parent prev child kind msg ret) as (-> & EvB & RecB & Link);
try exact Current;try exact Clear;
try solve [unfold has_word;rewrite D;unfold start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;first [reflexivity|exact K|exact M]].
exists child,rec;split;[reflexivity|];cbn [set_locals globals];rewrite Gv,Gb.
split;[exact EvB|split;[exact RecB|]];unfold frame_link,gas_cell in *;cbn [set_locals memory];rewrite Mv,Mb;exact Link.
Qed.
End Qz2b5.

Module Qz2b6.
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
Import Qz5 Qz1 Qz4d Qz4e Qz67 Qz9e Qz50.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition scratch_key:=strlit "scratch_ptr".
Definition frame_key:=strlit "frame_mem_ptr".
Definition scratch_state {F} (s:state 64 F) orig fp sp:=
globals s=orig |+ (scratch_key,ValWord sp) /\ FLOOKUP orig frame_key=Some(ValWord fp) /\ w2n fp<=w2n sp.
Definition word_arg (e:exp 64):=match e with panLang.Const _|Op _ _|Panop _ _=>true|_=>false end.
Lemma word_arg_value {F} e (s:state 64 F) v : word_arg e=true -> eval s e=Some v -> exists w,v=ValWord w.
Proof.
destruct e;try discriminate;cbn [word_arg];intros _ E.
- injection E as <-;eauto.
- exact (op_returns_word _ _ _ _ E).
- cbn [eval] in E;destruct (extra.OPT_MMAP _ _) in E;try discriminate E;destruct (list.EVERY _ _) in E;try discriminate E.
lazymatch type of E with context [option_map _ ?o]=>destruct o in E end;try discriminate E;injection E as <-;eauto.
Qed.
Lemma scratch_scope {F} name expr tail (s t:state 64 F) fp sp ret :
code s=guest_table -> FLOOKUP (globals s) frame_key=Some(ValWord fp) ->
FLOOKUP (globals s) scratch_key=Some(ValWord sp) -> w2n fp<=w2n sp -> word_arg expr=true ->
evaluate(DecCall name One (strlit "scratch_alloc") [expr] tail,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F) ptr bytes,eval s expr=Some(ValWord bytes) /\
locals u=locals s |+ (name,ValWord ptr) /\ memory u=memory s /\ code u=guest_table /\
globals u=globals s |+ (scratch_key,ValWord ptr) /\ w2n fp<=w2n ptr /\ w2n ptr+w2n bytes<=w2n sp /\
memory t=memory last /\ globals t=globals last /\ evaluate(tail,u)=(Some(panSem.Return ret),last).
Proof.
intros C Fp Sp Order Arg E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & last & A & L & Alloc & Run & ->).
cbn [extra.OPT_MMAP] in A;destruct (eval s expr) as [v|] eqn:V in A;try discriminate A;injection A as <-.
destruct (word_arg_value _ _ _ Arg V) as [bytes ->];unfold lookup_code in L;rewrite C,scratch_lookup_sized in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cz.
apply (scratch_sized_return bytes _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as (p & low & S0 & F0 & Low & Room & -> & Mem & Gl).
change (FLOOKUP (globals s) scratch_key=Some(ValWord p)) in S0;rewrite Sp in S0;injection S0 as <-.
change (FLOOKUP (globals s) frame_key=Some(ValWord low)) in F0;rewrite Fp in F0;injection F0 as <-.
lazymatch type of Run with evaluate(_,?st)=_=>exists st,last,(scratch_base bytes sp),bytes end.
repeat split;try assumption;try reflexivity;[exact (eq_trans Cz C)|apply Room,Order].
Qed.
Definition scratch_field key size names (a rhs:exp 64):=match a with
|Op Add [Var Local k;panLang.Const off]=>bool_decide(k=key) && (w2n off+8<=?size) && scalar_field names rhs
|_=>false end.
Fixpoint scratch_fields key size names (p:prog 64):bool:=
match p with
| Seq (Store a e) q=>scratch_field key size names a e && scratch_fields key size names q
| DecCall k One f [e] q=>bool_decide(k<>key) && bool_decide(f=strlit "scratch_alloc") && word_arg e && scratch_fields key size (k::names) q
| panLang.Return (Var Local k)=>bool_decide(k=key)
|_=>false end.
Lemma scratch_field_run {F} key size names a rhs tail (s t:state 64 F) base ret :
scratch_field key size names a rhs=true -> has_word s key base -> scalar_bindings names s -> w2n base+size<=dimword 64 ->
evaluate(Seq (Store a rhs) tail,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s /\ globals u=globals s /\ code u=code s /\
(forall x,outside_allocation base size x -> memory u x=memory s x) /\ evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
destruct a;try discriminate;destruct b;try discriminate;destruct l as [|ea [|eb [|ec rest]]];try discriminate;destruct ea;try discriminate;destruct v;try discriminate;destruct eb;try discriminate.
cbn [scratch_field];intros Check W S Room E;repeat rewrite Bool.andb_true_iff in Check;destruct Check as [[K Off] Scalar];apply bool_decide_spec in K;subst;apply N.leb_le in Off.
destruct (scalar_value _ _ _ Scalar S) as (val & V).
destruct (single_store_tail _ _ _ _ _ _ _ _ (increment_eval s key base w W) V E) as (u & Lu & Gu & Other & Run).
exists u;repeat split;try assumption.
- pose proof (evaluate_code_invariant _ _ _ _ E) as Ct;pose proof (evaluate_code_invariant _ _ _ _ Run) as Cu;congruence.
- intros x Outside;apply Other;intro Eq;subst x;unfold outside_allocation in Outside;unfold word_add in Outside;rewrite w2n_n2w,N.mod_small in Outside by lia;lia.
Qed.
Definition header_result {F} (s t:state 64 F) orig (fp sp base:word 64) size ret:=
ret=ValWord base /\ (exists low,scratch_state t orig fp low /\ w2n low<=w2n sp) /\
forall a,outside_allocation base size a -> memory t a=memory s a.
Theorem scratch_fields_sound {F} key size : forall p names,scratch_fields key size names p=true ->
forall (s t:state 64 F) orig fp sp base ret,code s=guest_table -> scratch_state s orig fp sp ->
has_word s key base -> scalar_bindings names s -> w2n base+size<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return ret),t) -> header_result s t orig fp sp base size ret.
Proof.
fix IH 1;intros p names Check s t orig fp sp base ret C Arena W Scalars Room E.
destruct p;cbn [scratch_fields] in Check;try discriminate Check.
- destruct p1;try discriminate Check;apply Bool.andb_true_iff in Check as [Field Rest].
destruct (scratch_field_run _ _ _ _ _ _ _ _ _ _ Field W Scalars Room E) as (u & L & G & Cu & Mem & Run).
assert (A:scratch_state u orig fp sp) by (unfold scratch_state;rewrite G;exact Arena).
assert (K:has_word u key base) by (unfold has_word;rewrite L;exact W).
assert (S:scalar_bindings names u) by (intros k In;rewrite L;apply Scalars,In).
destruct (IH _ _ Rest u t orig fp sp base ret (eq_trans Cu C) A K S Room Run) as (-> & Low & Out).
split;[reflexivity|split;[exact Low|intros a O;rewrite Out,Mem by exact O;reflexivity]].
- destruct s0;try discriminate Check;destruct l as [|e [|b rest]];try discriminate Check.
repeat rewrite Bool.andb_true_iff in Check;destruct Check as [[[Diff Fn] Arg] Q];apply bool_decide_spec in Diff,Fn;subst m0.
destruct Arena as (Gs & F0 & Order).
assert (Ptrs:FLOOKUP (globals s) frame_key=Some(ValWord fp) /\ FLOOKUP (globals s) scratch_key=Some(ValWord sp))
by (rewrite Gs,!FLOOKUP_UPDATE;split;[exact F0|reflexivity]).
destruct Ptrs as [Fp Sp];destruct (scratch_scope _ _ _ _ _ _ _ _ C Fp Sp Order Arg E) as (u & last & ptr & bytes & V & L & M & Cu & Gu & Low & Space & Mt & Gt & Run).
assert (Au:scratch_state u orig fp ptr) by (unfold scratch_state;rewrite Gu,Gs,FUPDATE_EQ;auto).
assert (K:has_word u key base) by (unfold has_word;rewrite L,FLOOKUP_UPDATE;destruct (decide _);congruence || exact W).
assert (S:scalar_bindings (m::names) u).
{ intros k In;rewrite L,FLOOKUP_UPDATE;destruct (decide _) as [Eq|Ne];[eexists;reflexivity|].
destruct In as [Eq|I];[congruence|apply Scalars,I]. }
destruct (IH _ _ Q u last orig fp ptr base ret Cu Au K S Room Run) as (-> & (low & Al & Le) & Out).
split;[reflexivity|split;[exists low;split;[unfold scratch_state;rewrite Gt;exact Al|lia]|intros a O;rewrite Mt,Out,M by exact O;reflexivity]].
- destruct e;try discriminate Check;destruct v;try discriminate Check;apply bool_decide_spec in Check;subst.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite W in E;destruct (_<=?_) in E;[injection E as <- <-|discriminate E].
split;[reflexivity|split;[exists sp;split;[exact Arena|lia]|intros;reflexivity]].
Qed.
End Qz2b6.

Module Qz2b7.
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
Definition destination_slot n:=Qz1.increment (strlit "e") (n2w n).
Definition source_slot n:=Qz1.increment (strlit "msg") (n2w n).
Fixpoint copy_message_fields (fields:list(N*N)) (tail:prog 64) :=
match fields with []=>tail|(dst,src)::rest=>
Seq (Store (destination_slot dst) (panLang.Load One (source_slot src))) (copy_message_fields rest tail) end.
Definition copy_fields_memory (e msg:word 64) (fields:list(N*N)) :=
fun (mem:word 64->word_lab 64) =>
List.fold_left (fun m f=>fun a=>if decide(a=(e+n2w(fst f))%w) then m (msg+n2w(snd f))%w else m a) fields mem.
Lemma message_copy_step {F} (s t:state 64 F) e msg dst src :
has_word s (strlit "e") e -> has_word s (strlit "msg") msg ->
evaluate(Store (destination_slot dst) (panLang.Load One (source_slot src)),s)=(None,t) ->
memory t=copy_fields_memory e msg [(dst,src)] (memory s).
Proof.
intros De Sr E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
unfold destination_slot,source_slot in E;rewrite (increment_eval _ _ _ _ De) in E.
cbn [eval] in E;rewrite (increment_eval _ _ _ _ Sr) in E.
cbn [ValWord mem_load mem_load_f is_wf_shape] in E;destruct (classical_dec _) in E;try discriminate E.
cbn [flatten mem_stores] in E;unfold mem_store in E;destruct (classical_dec _) in E;try discriminate E.
injection E as <-;apply functional_extensionality;intro a.
cbn [set_memory memory copy_fields_memory List.fold_left fst snd];rewrite combin.APPLY_UPDATE_THM;repeat destruct (decide _);congruence.
Qed.
Lemma message_copies_run {F} fields tail (s t:state 64 F) e msg ret :
has_word s (strlit "e") e -> has_word s (strlit "msg") msg ->
evaluate(copy_message_fields fields tail,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s /\ globals u=globals s /\ memory u=copy_fields_memory e msg fields (memory s) /\
evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
revert s;induction fields as [|[dst src] rest IH];intros s De Sr E.
- exists s;auto.
- destruct (return_after_store _ _ _ _ _ _ E) as (v & W & T).
destruct (store_keeps_bindings _ _ _ _ W) as (L & G).
pose proof (message_copy_step _ _ _ _ _ _ De Sr W) as M.
assert (V:has_word v (strlit "e") e /\ has_word v (strlit "msg") msg) by (unfold has_word;rewrite L;auto).
destruct V as [V1 V2];destruct (IH _ V1 V2 T) as (u & Lu & Gu & Mu & Finish).
exists u;rewrite Lu,Gu,Mu,L,G,M;auto.
Qed.

Fixpoint after_memory_allocation (p:prog 64):prog 64:=
match p with DecCall k _ _ _ q => if bool_decide(k=strlit "mem") then q else after_memory_allocation q
| Seq _ q | Dec _ _ _ q => after_memory_allocation q | _ => Skip end.
Definition copied_header:=after_stores 3 (after_memory_allocation (function_body guestFn_frame_new)).
Definition after_header:=after_stores 4 copied_header.
Definition header_offsets:list(N*N):=[(48,112);(56,120);(64,40);(72,48)].
Lemma actual_header_copies : copied_header=copy_message_fields header_offsets after_header.
Proof. reflexivity. Qed.
Theorem installed_header_disjoint {F} (s t:state 64 F) e msg gas bank ret :
has_word s (strlit "e") e -> has_word s (strlit "msg") msg ->
w2n e+280<=dimword 64 ->
(w2n msg+176<=w2n e \/ w2n e+280<=w2n msg) -> w2n msg+176<=dimword 64 ->
gas_cell s msg 40=panSem.Word gas -> gas_cell s msg 48=panSem.Word bank ->
evaluate(copied_header,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s /\ globals u=globals s /\
gas_cell u e 64=panSem.Word gas /\ gas_cell u e 72=panSem.Word bank /\
(forall addr,(w2n addr<w2n e \/ w2n e+280<=w2n addr) -> memory u addr=memory s addr) /\
evaluate(after_header,u)=(Some(panSem.Return ret),t).
Proof.
intros E M Bounds Sep Room G B;rewrite actual_header_copies;intro Run.
destruct (message_copies_run header_offsets after_header s t e msg ret E M Run) as (u & L & Gl & Mem & Tail).
exists u;split;[exact L|split;[exact Gl|]].
assert (Eoff:forall i,i<=72 -> w2n(e+n2w i)%w=w2n e+i) by (intros;apply frame_slot_offset;lia).
assert (Moff:forall i,i<=120 -> w2n(msg+n2w i)%w=w2n msg+i) by (intros;apply frame_slot_offset;lia).
unfold gas_cell in *;rewrite Mem.
cbn [copy_fields_memory header_offsets List.fold_left fst snd].
Ltac slot_decide Eoff Moff := repeat match goal with
| |- context [decide (?a = ?b)] => let Eq:=fresh in let Ne:=fresh in destruct (decide(a=b)) as [Eq|Ne];
[try solve [pose proof (f_equal w2n Eq) as Bad;repeat rewrite Eoff in Bad by lia;repeat rewrite Moff in Bad by lia;lia]|try contradiction]
end.
split;[slot_decide Eoff Moff;exact G|split;[slot_decide Eoff Moff;exact B|]].
split;[intros addr Above;slot_decide Eoff Moff;reflexivity|exact Tail].
Qed.



Import Qzc Qz10 Qz11 Qz7f Qzcd.
Fixpoint copy_steps (fields:list(N*N)) : N:=
match fields with []=>0 |(dst,src)::rest=>
1+statement_steps (Store (destination_slot dst) (panLang.Load One (source_slot src)))+copy_steps rest end.
End Qz2b7.

Module Qz2b8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz4e Qzb3.
Open Scope N_scope.













Lemma release_updates_pointer {F} (s t:state 64 F) key mark value :
has_word s (strlit "m") mark ->
evaluate(Seq (Assign Global key (Var Local (strlit "m"))) (panLang.Return (Const (n2w 0))),s)=
(Some(panSem.Return value),t) ->
globals t=globals s |+ (key,ValWord mark).
Proof.
intros arg E;rewrite (evaluate_eqn (Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (Assign _ _ _)) in E;cbn [evaluate_body eval] in E;rewrite arg in E.
destruct (is_valid_value _ _ _ _);[|discriminate E].
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;destruct (_<=?_) in E;[injection E as _ <-;reflexivity|discriminate E].
Qed.







Import Qz4f Qz49 Qz4a Qz4c Qz4d.
Import alignment.
Import lemmas.
Lemma arena_pointer_finish {F} field (s t:state 64 F) p q value :
has_word s (strlit "p") p -> has_word s (strlit "q") q ->
evaluate(Seq (Assign Global (field) (Var Local (strlit "q")))
(panLang.Return (Var Local (strlit "p"))),s)=(Some(panSem.Return value),t) ->
value=ValWord p /\ memory t=memory s /\ globals t=globals s |+ (field,ValWord q).
Proof.
intros P Q E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (Assign _ _ _)) in E;cbn [evaluate_body eval] in E;rewrite Q in E.
destruct (is_valid_value _ _ _ _);[|discriminate E].
rewrite (evaluate_eqn (panLang.Return _)) in E;cbn [evaluate_body eval set_kvar set_global globals locals set_globals] in E.
rewrite P in E;destruct (_<=?_) in E;[injection E as <- <-;auto|discriminate E].
Qed.
End Qz2b8.

Module Qz2b9.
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
Import Qz1a4 Qz106.
Lemma jd_pc_delta {F} (s t:state 64 F) idx : has_word s (strlit "pc") idx ->
evaluate(jd_body,s)=(None,t) ->
exists d,1<=w2n d<=33 /\ has_word t (strlit "pc") (idx+d)%w.
Proof.
intros Idx E;destruct (normal_decl _ _ _ _ _ _ E) as (byte & u & Read & Inner & ->).
change (eval s (LoadByte jd_addr)=Some byte) in Read;cbn [eval] in Read;destruct (eval s jd_addr) as [[[addr]| | ]|] in Read;try discriminate Read;
destruct (mem_load_byte _ _ _ _) in Read;try discriminate Read;injection Read as <-.
match type of Inner with evaluate(_,?u0)=_=>set (opst:=u0) in * end.
destruct (normal_decl _ _ _ _ _ _ Inner) as (init & final & [= <-] & Run & ->).
match type of Run with evaluate(_,?u0)=_=>set (entry:=u0) in * end.
destruct (seq_done _ _ _ _ Run) as (mid & Choice & Inc).
change (evaluate(jd_choice,entry)=(None,mid)) in Choice.
assert (O:exists op,has_word entry (strlit "op") op) by (unfold entry,opst,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;eexists;reflexivity).
destruct O as [op O].
assert (A:adv_ok entry) by (exists (n2w 1);split;[unfold entry,opst,adv_key;msg_locals|change (1<=1<=33);lia]).
destruct (jd_choice_width entry mid op O A Choice) as (d & D & Small).
assert (I:has_word entry (strlit "pc") idx) by (unfold entry,opst;msg_locals).
pose proof (counter_effect_sound (strlit "pc") jd_choice 0 eq_refl entry idx I) as Same;rewrite Choice,(proj1 WORD_ADD_0) in Same.
destruct (assignment_state _ _ _ _ Inc) as (next & Val & ->).
pose proof (sum_of_loads mid (Var Local (strlit "pc")) (Var Local adv_key) idx d Same D) as Sum.
unfold adv_key in Sum;rewrite Sum in Val;injection Val as <-.
set (endst:=set_var (strlit "pc") (ValWord(idx+d)%w) mid).
assert (Pc:has_word (leave_local s (leave_local opst endst (strlit "adv")) (strlit "op")) (strlit "pc") (idx+d)%w).
{ apply leave_word;[discriminate|apply leave_word;[discriminate|unfold endst;msg_locals]]. }
exists d;auto.
Qed.


Lemma jd_live_index {F} (s:state 64 F) pc n flag :
has_word s (strlit "pc") pc -> has_word s (strlit "n") n ->
eval s jd_test=Some(ValWord flag) -> flag<>n2w 0 -> w2n pc<w2n n.
Proof.
intros P N G NZ;cbn [jd_test eval] in G;rewrite P,N in G.
change (Some(ValWord(if word_lo pc n then n2w 1 else n2w 0))=Some(ValWord flag)) in G.
rewrite word_lo_w2n in G;destruct (N.ltb_spec (w2n pc) (w2n n));[assumption|injection G as <-;contradiction].
Qed.
End Qz2b9.

Module Qz2ba.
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
Lemma ordered_frame_mem_return {F} (s t:state 64 F) ret :
code s=guest_table ->
evaluate(function_body guestFn_frame_mem_alloc,s)=(Some(panSem.Return ret),t) ->
exists p q,ret=ValWord p /\ FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord p) /\
memory t=memory s /\ globals t=globals s |+ (strlit "frame_mem_ptr",ValWord q) /\
exists sp,FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord sp) /\ w2n q<=w2n sp.
Proof.
intros C E;destruct (returned_decl _ _ _ _ _ _ _ E) as (pv & u & P & First & ->).
apply after_trap_guard in First;[|exact C];destruct First as (Test & Next).
destruct (cmp_lower_false _ _ _ Test) as (avail & n & Diff & Narg & Enough).
destruct (subtract_inputs _ _ _ _ Diff) as (lim & p & High & Plocal & _).
cbn [eval set_var set_locals locals] in Plocal;rewrite FLOOKUP_UPDATE in Plocal;injection Plocal as ->.
destruct (returned_decl _ _ _ _ _ _ _ Next) as (qv & v & Calc & Second & ->).
apply after_trap_guard in Second;[|exact C];destruct Second as (Test2 & End).
destruct (cmp_lower_false _ _ _ Test2) as (sp & q & High2 & Qlocal & Order).
cbn [eval set_var set_locals locals] in Qlocal;rewrite FLOOKUP_UPDATE in Qlocal;injection Qlocal as ->.
apply (arena_pointer_finish _ _ _ p q _) in End;try solve [unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity].
exists p,q;destruct End as (-> & M & G);repeat split;try assumption;try reflexivity;exists sp;auto.
Qed.


Definition before_header:=after_memory_allocation (function_body guestFn_frame_new).
Definition frame_memory_binding := DecCall (strlit "mem") One (strlit "frame_mem_alloc") [panLang.Const(n2w 1024)] before_header.


Lemma header_setup_store {F} dst rhs tail (s t:state 64 F) e val ret :
has_word s (strlit "e") e -> eval s rhs=Some(ValWord val) ->
evaluate(Seq (Store (destination_slot dst) rhs) tail,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s /\ globals u=globals s /\
(forall a,a<>(e+n2w dst)%w -> memory u a=memory s a) /\ evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros De R E;destruct (return_after_store _ _ _ _ _ _ E) as (u & Put & End).
destruct (store_keeps_bindings _ _ _ _ Put) as [L G].
destruct (stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ De) R Put) as (_ & _ & Other).
exists u;auto.
Qed.
Definition header_arena_change {F} (s u:state 64 F):=exists q sp,globals u=globals s |+ (strlit "frame_mem_ptr",ValWord q) /\ FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord sp) /\ w2n q<=w2n sp.
Theorem frame_memory_to_gas_disjoint {F} (s t:state 64 F) e msg mark gas bank ret :
code s=guest_table -> has_word s (strlit "e") e -> has_word s (strlit "msg") msg ->
has_word s (strlit "mem_mark") mark -> w2n e+280<=dimword 64 -> (w2n msg+176<=w2n e \/ w2n e+280<=w2n msg) -> w2n msg+176<=dimword 64 ->
gas_cell s msg 40=panSem.Word gas -> gas_cell s msg 48=panSem.Word bank ->
evaluate(frame_memory_binding,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F),gas_cell u e 64=panSem.Word gas /\ gas_cell u e 72=panSem.Word bank /\
has_word u (strlit "msg") msg /\ has_word u (strlit "e") e /\
(forall a,(w2n a<w2n e \/w2n e+280<=w2n a) -> memory u a=memory s a) /\ t=leave_local s last (strlit "mem") /\ header_arena_change s u /\ (mapped s -> mapped u) /\ evaluate(after_header,u)=(Some(panSem.Return ret),last).
Proof.
intros C De Sr Mark Bounds Sep Room G B E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & last & A & L & Call & Body & Finish).
injection A as <-;unfold lookup_code in L;rewrite C in L.
assert (Fn:FLOOKUP guest_table (strlit "frame_mem_alloc")=Some([(strlit "n",One)],(function_body guestFn_frame_mem_alloc,One))) by (vm_compute;reflexivity).
rewrite Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof (evaluate_code_invariant _ _ _ _ E) as Ct;pose proof (proj1 (evaluate_invariants _ _ _ _ E)) as Dt.
apply ordered_frame_mem_return in Call;[|exact C];destruct Call as (p & q & -> & Prev & M & Gl & sp & High & Order).
lazymatch type of Body with evaluate(_,?st)=_=>set (entry:=st) in Body end.
assert (Bind:has_word entry (strlit "e") e /\ has_word entry (strlit "msg") msg /\ has_word entry (strlit "mem_mark") mark /\ has_word entry (strlit "mem") p)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Bind as (De0 & Sr0 & Mk & Mp).
destruct (header_setup_store 224 (local_arg "mem_mark") _ _ _ e mark ret De0 Mk Body) as (v & Lv & Gv & Ov & T1).
assert (Dev:has_word v (strlit "e") e /\ has_word v (strlit "mem") p) by (unfold has_word;rewrite Lv;auto).
destruct Dev as (Dev & Pv).
destruct (header_setup_store 24 (local_arg "mem") _ _ _ e p ret Dev Pv T1) as (w & Lw & Gw & Ow & T2).
assert (Dew:has_word w (strlit "e") e) by (unfold has_word;rewrite Lw;exact Dev).
destruct (header_setup_store 40 (panLang.Const(n2w 1024)) _ _ _ e (n2w 1024) ret Dew eq_refl T2) as (y & Ly & Gy & Oy & T3).
assert (Keys:has_word y (strlit "e") e /\ has_word y (strlit "msg") msg) by (unfold has_word;rewrite Ly,Lw,Lv;auto).
destruct Keys as [DeY SrY].
assert (Far:forall a,(w2n a<w2n e \/w2n e+280<=w2n a) -> memory y a=memory s a).
{ intros a Above;rewrite Oy,Ow,Ov;[exact (f_equal (fun f=>f a) M)|..];intro Eq;subst a;rewrite !frame_slot_offset in Above by lia;lia. }
assert (Offset:forall i,i<=48 -> (w2n(msg+n2w i)%w<w2n e \/w2n e+280<=w2n(msg+n2w i)%w)) by (intros;rewrite frame_slot_offset by lia;lia).
destruct (installed_header_disjoint y last e msg gas bank ret DeY SrY Bounds Sep Room) as (u & Lu & Gu & Reg & Bank & Outside & End);
[unfold gas_cell;rewrite Far by (apply Offset;lia);exact G|unfold gas_cell;rewrite Far by (apply Offset;lia);exact B|exact T3|].
assert (Change:header_arena_change s u) by (exists q,sp;rewrite Gu,Gy,Gw,Gv;repeat split;assumption).
assert (Map:mapped s -> mapped u).
{ intros [Code Dom];rewrite Finish in Ct,Dt;change (code last=code s) in Ct;change (memaddrs last=memaddrs s) in Dt.
pose proof (evaluate_code_invariant _ _ _ _ End) as Cl;pose proof (proj1 (evaluate_invariants _ _ _ _ End)) as Dl;split;congruence. }
exists u,last;repeat first [assumption|reflexivity|split];try solve [unfold has_word;rewrite Lu;assumption].
intros a Above;rewrite Outside,Far by exact Above;reflexivity.
Qed.
End Qz2ba.

Module Qz2bb.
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
Import Qz1a4 Qz106.
Import Qz2b9 Qzcd Qz107 Qzcb Qzb5 Qz11 Qz4c.
Lemma declaration_work_with_locals {F} key sh f args tail a b (s:state 64 F) (post:state 64 F -> Prop) :
mapped s ->
(forall params body ret ls, FLOOKUP guest_table f=Some(params,(body,ret)) ->
let entry:=set_locals ls (dec_clock s) in work_at entry body a /\
forall v u,evaluate(body,entry)=(Some(panSem.Return v),u) -> post u) ->
(forall (u:state 64 F) v, mapped u -> post u -> work_at (set_var key v (set_locals (locals s) u)) tail b) ->
work_at s (DecCall key sh f args tail) (statement_steps (DecCall key sh f args tail)+(a+b)).
Proof.
intros M call cont r t k E good W.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|];[|injection W as <-;lia].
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


Definition bitmap_size_expr:=match function_body guestFn_compute_jumpdests with DecCall _ _ _ [a] _=>a|_=>panLang.Const(n2w 0) end.
Definition bitmap_clear:=panLang.Call (Some(None,None)) (strlit "memzero") [Var Local(strlit "bm");bitmap_size_expr].
Definition bitmap_finish:=panLang.Return (Var Local(strlit "bm")):prog 64.
Definition bitmap_run:=Seq bitmap_clear (Dec (strlit "pc") One (panLang.Const(n2w 0)) (Seq jd_loop bitmap_finish)).
Lemma compute_jumpdests_shape : function_body guestFn_compute_jumpdests=
DecCall (strlit "bm") One (strlit "scratch_alloc") [bitmap_size_expr] bitmap_run.
Proof. reflexivity. Qed.








Local Opaque hash_precompile_table normal_lookup.
End Qz2bb.

Module Qz2bc.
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
Import Qz1a4 Qz106.
Import Qz4a Qz50 Qz8c Qz51 Qz67 Qz2b9 Qz55 Qz56.
Definition bitmap_word_offset (pc:word 64):=8*(w2n pc/64).
Definition bitmap_bytes (len:word 64):=8*((w2n len+63)/64)+8.
Definition bitmap_address:=match jd_choice with If _ (Store a _) _=>a|_=>panLang.Const(n2w 0) end.
Lemma bitmap_address_value {F} (s:state 64 F) bm pc :
has_word s (strlit "bm") bm -> has_word s (strlit "pc") pc ->
eval s bitmap_address=Some(ValWord(bm+n2w(bitmap_word_offset pc))%w).
Proof.
intros B P;cbn [bitmap_address jd_choice jd_body jd_loop function_body guestFn_compute_jumpdests body eval extra.OPT_MMAP];rewrite B,P.
change (Some(ValWord(bm+((word_lsr pc 6*n2w 8)+n2w 0))%w)=Some(ValWord(bm+n2w(bitmap_word_offset pc))%w)).
rewrite (proj1 WORD_ADD_0);rewrite <-(n2w_w2n (word_lsr pc 6)) at 1.
rewrite word_mul_n2w,w2n_lsr;unfold bitmap_word_offset;rewrite N.mul_comm;reflexivity.
Qed.
Lemma bitmap_offset_in_range pc len : w2n pc<w2n len -> bitmap_word_offset pc+8<=bitmap_bytes len.
Proof.
intros Less;unfold bitmap_bytes,bitmap_word_offset.
assert (w2n pc/64<=(w2n len+63)/64) by (apply N.Div0.div_le_mono;lia);lia.
Qed.
Import Qz9e Qzf0 Qz2ba Qz2b7.
Definition bitmap_decision:=match jd_choice with If g _ _=>g|_=>panLang.Const(n2w 0) end.
Definition bitmap_mark:=match jd_choice with If _ p _=>p|_=>panLang.Skip end.
Definition bitmap_no_mark:=match jd_choice with If _ _ p=>p|_=>panLang.Skip end.
Definition bitmap_frame {F} (s t:state 64 F) bm len :=
globals t=globals s /\ forall a,outside_allocation bm (bitmap_bytes len) a -> memory t a=memory s a.
Lemma bitmap_choice_frame {F} (s t:state 64 F) bm pc len :
code s=guest_table -> has_word s (strlit "bm") bm -> has_word s (strlit "pc") pc ->
w2n pc<w2n len -> w2n bm+bitmap_bytes len<=dimword 64 ->
evaluate(jd_choice,s)=(None,t) -> bitmap_frame s t bm len.
Proof.
intros C B P Active Room E.
change (evaluate(If bitmap_decision bitmap_mark bitmap_no_mark,s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval s bitmap_decision) as [[[flag]| | ]|] in E;try discriminate E.
destruct (negb _) in E.
- destruct (stored_value _ _ _ _ E) as (v & V);destruct (op_returns_word _ _ _ _ V) as (w & ->).
destruct (stored_word _ _ _ _ _ _ (bitmap_address_value s bm pc B P) V E) as (_ & Put & Other).
destruct (store_keeps_bindings _ _ _ _ E) as (_ & G);split;[exact G|].
intros a Out;apply Other;intro Eq;subst a;pose proof (bitmap_offset_in_range _ _ Active) as Offset.
unfold outside_allocation in Out;rewrite frame_slot_offset in Out by lia;lia.
- pose proof (read_only_sound no_reads (@no_reads_sound F) bitmap_no_mark eq_refl s t None C E) as Equal.
split;[exact (f_equal snd Equal)|intros a _;exact (f_equal (fun pair=>fst pair a) Equal)].
Qed.
Lemma bitmap_body_frame {F} (s t:state 64 F) bm pc len :
code s=guest_table -> has_word s (strlit "bm") bm -> has_word s (strlit "pc") pc ->
w2n pc<w2n len -> w2n bm+bitmap_bytes len<=dimword 64 ->
evaluate(jd_body,s)=(None,t) -> bitmap_frame s t bm len.
Proof.
intros C B P Active Room E.
destruct (normal_decl _ _ _ _ _ _ E) as (byte & u & Read & Inner & ->).
destruct (normal_decl _ _ _ _ _ _ Inner) as (init & v & _ & Body & ->).
destruct (seq_done _ _ _ _ Body) as (mid & Choice & Inc).
lazymatch type of Choice with evaluate(_,?st)=_=>set (entry:=st) in Choice end.
assert (Ke:has_word entry (strlit "bm") bm /\ has_word entry (strlit "pc") pc)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ke as [Be Pe];destruct (bitmap_choice_frame entry mid _ _ _ C Be Pe Active Room Choice) as [G Mem].
destruct (assignment_state _ _ _ _ Inc) as (next & Val & ->);split;[exact G|exact Mem].
Qed.
Lemma bitmap_loop_frame {F} (s t:state 64 F) bm len pc r :
code s=guest_table -> has_word s (strlit "pc") pc -> has_word s (strlit "bm") bm ->
has_word s (strlit "n") len -> w2n bm+bitmap_bytes len<=dimword 64 ->
evaluate(jd_loop,s)=(r,t) ->
(r=None -> bitmap_frame s t bm len /\ has_word t (strlit "bm") bm) /\
(forall v,r<>Some(panSem.Return v)).
Proof.
revert pc r t;remember (clock s) as k eqn:K;revert s K.
induction k as [k IH] using (well_founded_induction N.lt_wf_0).
intros s -> pc r t C P B N Room Run.
change (evaluate(While jd_test jd_body,s)=(r,t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct (eval s jd_test) as [[[flag]| | ]|] eqn:G;try solve [injection Run as <- <-;split;discriminate].
destruct (bool_decide(flag=n2w 0)) eqn:Z;cbn [negb] in Run.
{ injection Run as <- <-;split;[intros _;split;[split;auto|exact B]|discriminate]. }
destruct (clock s=?0) eqn:Zero;[injection Run as <- <-;split;discriminate|apply N.eqb_neq in Zero].
destruct (evaluate(jd_body,dec_clock s)) as [[exit|] u] eqn:Step.
{ pose proof (falls_through_sound jd_body eq_refl _ _ _ Step) as Fall.
destruct exit;try contradiction;injection Run as <- <-;split;discriminate. }
assert (Active:w2n pc<w2n len) by (eapply jd_live_index;[exact P|exact N|exact G|intro Eq;apply (proj2 (bool_decide_spec _)) in Eq;congruence]).
destruct (bitmap_body_frame (dec_clock s) u bm pc len C B P Active Room Step) as (Gl & Mem).
assert (Next:has_word u (strlit "n") len /\ has_word u (strlit "bm") bm).
{ split;[pose proof (counter_effect_sound (strlit "n") jd_body 0 eq_refl (dec_clock s) len N) as V|
pose proof (counter_effect_sound (strlit "bm") jd_body 0 eq_refl (dec_clock s) bm B) as V];rewrite Step,(proj1 WORD_ADD_0) in V;exact V. }
destruct Next as [Nu Bu];destruct (jd_pc_delta (dec_clock s) u pc P Step) as (d & Width & Pu).
assert (Sm:clock u<clock s) by (pose proof (evaluate_clock _ _ _ _ Step) as H;cbn [clock dec_clock set_clock] in H;lia).
destruct (IH _ Sm u eq_refl _ r t (eq_trans (evaluate_code_invariant _ _ _ _ Step) C) Pu Bu Nu Room Run) as [Done NoRet].
split;[|exact NoRet];intros ->;destruct (Done eq_refl) as ([Gt Mt] & Bt);split;[split;[exact (eq_trans Gt Gl)|intros a Out;rewrite Mt by exact Out;apply Mem,Out]|exact Bt].
Qed.
Import Qz2bb Qzf5 Qz1bf Qz4e Qza1.
Import alignment.
Lemma bitmap_size_value {F} (s:state 64 F) len :
has_word s (strlit "n") len -> w2n len+63<dimword 64 ->
eval s bitmap_size_expr=Some(ValWord(n2w(bitmap_bytes len))).
Proof.
intros N Fit;cbn [bitmap_size_expr function_body guestFn_compute_jumpdests body eval extra.OPT_MMAP];rewrite N.
change (Some(ValWord ((word_lsr (len+(n2w 63+n2w 0))%w 6*n2w 8)+(n2w 8+n2w 0))%w)=Some(ValWord(n2w(bitmap_bytes len)))).
rewrite !(proj1 WORD_ADD_0);rewrite <-(n2w_w2n (word_lsr (len+n2w 63)%w 6)) at 1.
rewrite word_mul_n2w,word_add_n2w,w2n_lsr,frame_slot_offset by exact Fit.
unfold bitmap_bytes;change (2^6) with 64;rewrite N.mul_comm;reflexivity.
Qed.
Lemma bitmap_bytes_fit len : w2n len+63<dimword 64 -> bitmap_bytes len+32<dimword 64.
Proof. intro H;unfold bitmap_bytes;change (dimword 64) with 18446744073709551616 in *;lia. Qed.
Lemma bitmap_clear_chunks len : chunk_end (chunk_end 0 (bitmap_bytes len) 32) (bitmap_bytes len) 8=bitmap_bytes len.
Proof.
unfold bitmap_bytes,chunk_end,chunk_count;set (k:=(w2n len+63)/64);lia.
Qed.
Theorem compute_jumpdest_footprint {F} (s t:state 64 F) len fp sp ret :
code s=guest_table -> has_word s (strlit "n") len -> w2n len+63<dimword 64 ->
FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord sp) -> w2n fp<=w2n sp ->
evaluate(function_body guestFn_compute_jumpdests,s)=(Some(panSem.Return ret),t) ->
exists bm,ret=ValWord bm /\ w2n fp<=w2n bm /\ w2n bm+bitmap_bytes len<=w2n sp /\
globals t=globals s |+ (strlit "scratch_ptr",ValWord bm) /\
forall a,outside_allocation bm (bitmap_bytes len) a -> memory t a=memory s a.
Proof.
intros C N Fit Fp Sp Order Run;rewrite compute_jumpdests_shape in Run.
pose proof (bitmap_bytes_fit len Fit) as Small.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & rv & u & last & A & L & Alloc & Body & ->).
cbn [extra.OPT_MMAP] in A;rewrite (bitmap_size_value s len N Fit) in A;injection A as <-.
unfold lookup_code in L;rewrite C,scratch_lookup_sized in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cu.
apply (scratch_sized_return (n2w(bitmap_bytes len)) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as (p & low & S0 & F0 & Low & Room & -> & Mem & Gl).
change (globals (set_locals _ (dec_clock s))) with (globals s) in S0,F0.
rewrite Fp in F0;injection F0 as <-;rewrite Sp in S0;injection S0 as <-.
set (bm:=scratch_base (n2w(bitmap_bytes len)) sp) in *;specialize (Room Order);rewrite w2n_n2w,N.mod_small in Room by lia.
assert (Al:aligned 3 bm=true) by (unfold bm,scratch_base;change (n2w 0-n2w 8:word 64)%w with ((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align).
lazymatch type of Body with evaluate(_,?st)=_=>set (entry:=st) in Body end.
assert (Keys:has_word entry (strlit "bm") bm /\ has_word entry (strlit "n") len)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Keys as [Bm Ne];destruct (call_then_return _ _ _ _ _ _ Body) as (vs & b & lc & sh & res & z & Args & L & Clear & Scan).
change (extra.OPT_MMAP (eval entry) [Var Local(strlit "bm");bitmap_size_expr]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;change (eval entry (Var Local(strlit "bm"))) with (FLOOKUP(locals entry)(strlit "bm")) in Args;rewrite Bm,(bitmap_size_value entry len Ne Fit) in Args;injection Args as <-.
destruct (clear_word_call entry z (bitmap_bytes len) bm _ _ _ _ Small (bitmap_clear_chunks len) (eq_trans Cu C) L Al ltac:(pose proof (w2n_lt sp);lia) Clear) as (Gz & Outside).
destruct (returned_decl _ _ _ _ _ _ _ Scan) as (init & v & [= <-] & Loop & ->).
lazymatch type of Loop with evaluate(_,?st)=_=>set (start:=st) in Loop end.
assert (K:has_word start (strlit "pc") (n2w 0) /\ has_word start (strlit "n") len /\ has_word start (strlit "bm") bm)
by (unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct K as (P0 & Ns & Bs).
change (evaluate(Seq jd_loop bitmap_finish,start)=(Some(panSem.Return ret),v)) in Loop.
rewrite evaluate_eqn in Loop;cbn [evaluate_body] in Loop;rewrite fix_clock_evaluate in Loop.
destruct (evaluate(jd_loop,start)) as [r mid] eqn:ScanLoop.
destruct (bitmap_loop_frame start mid bm len (n2w 0) r (eq_trans (evaluate_code_invariant _ _ _ _ Clear) (eq_trans Cu C)) P0 Bs Ns ltac:(pose proof (w2n_lt sp);lia) ScanLoop) as [Frame NoRet].
destruct r as [exit|];[injection Loop as -> ->;contradiction (NoRet ret eq_refl)|].
destruct (Frame eq_refl) as ([Gmid High] & Ptr).
pose proof (returned_expression _ _ _ _ Loop) as V;change (FLOOKUP (locals mid) (strlit "bm")=Some ret) in V;rewrite Ptr in V;injection V as <-.
apply return_local_state in Loop;subst v.
exists bm;repeat split;try assumption;try reflexivity.
- change (globals mid=globals s |+ (strlit "scratch_ptr",ValWord bm));rewrite Gmid;change (globals z=globals s |+ (strlit "scratch_ptr",ValWord bm));rewrite Gz;exact Gl.
- intros a Out;change (memory mid a=memory s a);rewrite High by exact Out;change (memory z a=memory s a);rewrite Outside by exact Out;exact (f_equal (fun m=>m a) Mem).
Qed.
End Qz2bc.

Module Qz2bd.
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
Theorem frame_bitmap_footprint {F} (s t:state 64 F) e msg fp sp len gas bank ret :
code s=guest_table -> has_word s (strlit "e") e -> has_word s (strlit "msg") msg ->
FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp -> w2n sp<=w2n e -> w2n e+280<=dimword 64 ->
gas_cell s msg 120=panSem.Word len -> w2n len+63<dimword 64 ->
gas_cell s e 64=panSem.Word gas -> gas_cell s e 72=panSem.Word bank ->
evaluate(after_header,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F) bm,(forall a,w2n e+280<=w2n a ->memory u a=memory s a) /\gas_cell u e 64=panSem.Word gas /\ gas_cell u e 72=panSem.Word bank /\
gas_cell u e 80=panSem.Word bm /\ has_word u (strlit "e") e /\ has_word u (strlit "msg") msg /\
w2n fp<=w2n bm /\ w2n bm+bitmap_bytes len<=w2n sp /\
globals u=globals s |+ (strlit "scratch_ptr",ValWord bm) /\
(mapped s -> mapped u) /\ memory t=memory last /\ globals t=globals last /\ evaluate(after_bitmap,u)=(Some(panSem.Return ret),last).
Proof.
intros C De Sr Fp Sp Order Below Room Len Fit G B E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & last & Args & L & Call & Tail & ->).
change (extra.OPT_MMAP (eval s) [panLang.Load One (source_slot 112);panLang.Load One (source_slot 120)]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;destruct (eval s (panLang.Load One (source_slot 112))) as [codeval|] in Args;try discriminate Args.
cbn [eval] in Args;unfold source_slot in Args;rewrite (increment_eval s _ _ (n2w 120) Sr) in Args;cbn [ValWord mem_load mem_load_f is_wf_shape] in Args.
destruct (classical_dec _) as [Accessible|] in Args;try discriminate Args;unfold gas_cell in Len;rewrite Len in Args;injection Args as <-.
assert (Fn:FLOOKUP guest_table (strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(function_body guestFn_compute_jumpdests,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set (entry:=st) in Call end.
destruct (compute_jumpdest_footprint entry z len fp sp rv C ltac:(reflexivity) Fit Fp Sp Order Call)
as (bm & -> & Low & Size & Gl & Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set (next:=st) in Tail end.
assert (Ptrs:has_word next (strlit "e") e /\ has_word next (strlit "msg") msg /\ has_word next (strlit "jd") bm)
by (unfold next,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Ptrs as [En [Mn Jd]];destruct (return_after_store _ _ _ _ _ _ Tail) as (u & Put & End).
destruct (stored_word next u _ (local_arg "jd") _ bm (increment_eval next _ _ (n2w 80) En) Jd Put) as (_ & New & Other).
destruct (store_keeps_bindings _ _ _ _ Put) as (Lu & Gu).
assert (Transfer:forall i,i<80 -> gas_cell u e i=gas_cell s e i).
{ intros i Small;unfold gas_cell;rewrite Other;[change (memory z (e+n2w i)%w=memory s (e+n2w i)%w);apply Mem;right;rewrite frame_slot_offset by lia;lia|].
intro Eq;apply (f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
assert (MapU:mapped s -> mapped u) by (intro Map;apply (mapped_preserved _ _ _ _ Put);exact (mapped_preserved _ _ _ _ Call Map)).
assert(Far:forall a,w2n e+280<=w2n a ->memory u a=memory s a).
{ intros a Above;rewrite Other;[change(memory z a=memory s a);apply Mem;right;lia|intro Eq;subst a;rewrite frame_slot_offset in Above by lia;lia]. }
exists u,last,bm;repeat first [assumption|reflexivity|split];try solve [unfold has_word;rewrite Lu;assumption].
- rewrite Transfer by lia;exact G.
- rewrite Transfer by lia;exact B.
- rewrite Gu;exact Gl.
Qed.
Theorem frame_gas_after_bitmap_mapped {F} (s t:state 64 F) e msg fp sp len gas bank ret :
code s=guest_table -> has_word s (strlit "e") e -> has_word s (strlit "msg") msg ->
FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp -> w2n sp<=w2n e -> w2n e+280<=dimword 64 ->
gas_cell s msg 120=panSem.Word len -> w2n len+63<dimword 64 ->
gas_cell s e 64=panSem.Word gas -> gas_cell s e 72=panSem.Word bank ->
evaluate(after_header,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F) bm,gas_cell u e 64=panSem.Word gas /\ gas_cell u e 72=panSem.Word bank /\
gas_cell u e 80=panSem.Word bm /\ has_word u (strlit "e") e /\ has_word u (strlit "msg") msg /\
w2n fp<=w2n bm /\ w2n bm+bitmap_bytes len<=w2n sp /\
globals u=globals s |+ (strlit "scratch_ptr",ValWord bm) /\
(mapped s -> mapped u) /\ memory t=memory last /\ globals t=globals last /\ evaluate(after_bitmap,u)=(Some(panSem.Return ret),last).
Proof. intros C De Sr Fp Sp Order Below Room Len Fit G B E.
destruct(frame_bitmap_footprint s t e msg fp sp len gas bank ret C De Sr Fp Sp Order Below Room Len Fit G B E)
as (u & last & bm & _ & Rest);exists u,last,bm;exact Rest. Qed.
End Qz2bd.

Module Qz2be.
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
Import Qz3 Qz5 Qz1 Qz4d Qz67 Qz2b6 Qz9e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition scratch_constructor_post {F} (s t:state 64 F) (fp sp:word 64) bytes (ret:panSem.v 64):=
exists base low,ret=ValWord base /\ w2n fp<=w2n low /\ w2n low<=w2n base /\ w2n base+bytes<=w2n sp /\
globals t=globals s |+ (scratch_key,ValWord low) /\
forall a,outside_allocation base bytes a -> memory t a=memory s a.
Lemma header_allocation {F} key bytes tail (s t:state 64 F) fp sp ret :
code s=guest_table -> FLOOKUP (globals s) frame_key=Some(ValWord fp) ->
FLOOKUP (globals s) scratch_key=Some(ValWord sp) -> w2n fp<=w2n sp -> bytes<dimword 64 ->
(forall (entry last:state 64 F) base,code entry=guest_table -> locals entry=locals s |+ (key,ValWord base) ->
scratch_state entry (globals s) fp base -> w2n base+bytes<=dimword 64 ->
evaluate(tail,entry)=(Some(panSem.Return ret),last) ->
header_result entry last (globals s) fp base base bytes ret) ->
evaluate(DecCall key One (strlit "scratch_alloc") [panLang.Const(n2w bytes)] tail,s)=(Some(panSem.Return ret),t) ->
scratch_constructor_post s t fp sp bytes ret.
Proof.
intros C Fp Sp Ord Fit Finish E.
destruct (scratch_scope key (panLang.Const(n2w bytes)) tail s t fp sp ret C Fp Sp Ord eq_refl E) as (u & last & base & b & V & L & M & Cu & Gu & Low & Room & Mt & Gt & Tail).
injection V as <-;rewrite w2n_n2w,N.mod_small in Room by exact Fit.
destruct (Finish u last base Cu L (conj Gu (conj Fp Low)) ltac:(pose proof (w2n_lt sp);lia) Tail) as (-> & (low & (G & F0 & Order) & Le) & Out).
exists base,low;repeat split;try assumption;try congruence;try reflexivity.
intros a O;rewrite Mt,Out,M by exact O;reflexivity.
Qed.
Definition log_header:=match function_body guestFn_lst_new_scratch with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Theorem scratch_list_region {F} (s t:state 64 F) fp sp cap ret :
code s=guest_table -> has_word s (strlit "cap") cap ->
FLOOKUP (globals s) frame_key=Some(ValWord fp) -> FLOOKUP (globals s) scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp -> evaluate(function_body guestFn_lst_new_scratch,s)=(Some(panSem.Return ret),t) ->
scratch_constructor_post s t fp sp 24 ret.
Proof.
intros C Cap Fp Sp Ord E;refine (header_allocation (strlit "l") 24 log_header s t fp sp ret C Fp Sp Ord ltac:(vm_compute;reflexivity) _ E).
intros entry last base Cu L A Room Tail.
apply (scratch_fields_sound (strlit "l") 24 log_header [strlit "cap"] eq_refl entry last _ _ _ _ _ Cu A);[| |exact Room|exact Tail].
- unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity.
- intros k [<-|[]];rewrite L,FLOOKUP_UPDATE;exists (panSem.Word cap);exact Cap.
Qed.
Definition table_header:=match function_body guestFn_htab_new_scratch with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition table_fields:=match table_header with Dec _ _ _ (Dec _ _ _ (Seq _ q))=>q|_=>panLang.Skip end.
Definition table_names:=List.map strlit ["key_len";"stride";"cap";"ncap"].
Lemma table_fields_checked:scratch_fields (strlit "t") 88 table_names table_fields=true.
Proof. reflexivity. Qed.
Theorem scratch_table_region {F} (s t:state 64 F) fp sp keylen cap ret :
code s=guest_table -> has_word s (strlit "key_len") keylen -> has_word s (strlit "cap") cap ->
FLOOKUP (globals s) frame_key=Some(ValWord fp) -> FLOOKUP (globals s) scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp -> evaluate(function_body guestFn_htab_new_scratch,s)=(Some(panSem.Return ret),t) ->
scratch_constructor_post s t fp sp 88 ret.
Proof.
intros C Key Cap Fp Sp Ord E;refine (header_allocation (strlit "t") 88 table_header s t fp sp ret C Fp Sp Ord ltac:(vm_compute;reflexivity) _ E).
intros entry last base Cu L A Room Tail.
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & u & V & T & ->).
destruct (op_returns_word _ _ _ _ V) as (stride & ->).
destruct (returned_decl _ _ _ _ _ _ _ T) as (v & z & Vc & Guard & ->).
cbn [eval set_var set_locals locals] in Vc;rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE,Cap in Vc;injection Vc as <-.
lazymatch type of Guard with evaluate(_,?st)=_=>set (before:=st) in Guard end.
assert (Ncap:has_word before (strlit "ncap") cap) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Guard.
cbn [evaluate_body eval] in Guard;rewrite Ncap in Guard;cbn [ValWord] in Guard.
assert (Fields:exists (st:state 64 F),code st=code entry /\ globals st=globals entry /\ memory st=memory entry /\
has_word st (strlit "t") base /\ scalar_bindings table_names st /\ evaluate(table_fields,st)=(Some(panSem.Return ret),z)).
{ lazymatch type of Guard with context [if negb ?b then _ else _]=>destruct (negb b) in Guard end.
- rewrite (evaluate_eqn (Assign _ _ _)) in Guard;cbn [evaluate_body eval] in Guard.
lazymatch type of Guard with context [is_valid_value ?x ?y ?z ?w]=>destruct (is_valid_value x y z w) in Guard end;try discriminate Guard.
lazymatch type of Guard with evaluate(_,?st)=_=>exists st end.
repeat split;try reflexivity;try exact Guard.
+ unfold before,has_word;cbn [set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;reflexivity.
+ intros key In;cbn [table_names List.map List.In] in In;repeat destruct In as [<-|In];try contradiction;
unfold before;cbn [set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
eexists;first [reflexivity|exact Key|exact Cap].
- rewrite (evaluate_eqn panLang.Skip) in Guard.
exists before;repeat split;try reflexivity;try exact Guard.
+ unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;reflexivity.
+ intros key In;cbn [table_names List.map List.In] in In;repeat destruct In as [<-|In];try contradiction;
unfold before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
eexists;first [reflexivity|exact Key|exact Cap]. }
destruct Fields as (st & Cst & Gst & Mst & Base & Scalars & Done).
assert (Ast:scratch_state st (globals s) fp base) by (unfold scratch_state;rewrite Gst;exact A).
destruct (scratch_fields_sound _ _ _ _ table_fields_checked st z _ _ _ _ _ (eq_trans Cst Cu) Ast Base Scalars Room Done)
as (-> & Low & Outside);split;[reflexivity|split;[exact Low|intros a O;change (memory z a=memory entry a);rewrite Outside,Mst by exact O;reflexivity]].
Qed.
End Qz2be.

Module Qz2bf.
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
Definition scratch_below {F} (s:state 64 F) fp (e:word 64):=
exists sp,FLOOKUP (globals s) frame_key=Some(ValWord fp) /\ FLOOKUP (globals s) scratch_key=Some(ValWord sp) /\ w2n fp<=w2n sp<=w2n e.
Definition safe_below_offset {F} (limit:N) (p:prog 64):=forall (s t:state 64 F) fp e a ret,
mapped s -> scratch_below s fp e -> has_word s (strlit "e") e -> w2n e+280<=dimword 64 ->
w2n e<=w2n a<w2n e+limit -> evaluate(p,s)=(Some(panSem.Return ret),t) -> scratch_below t fp e /\ memory t a=memory s a.
Lemma store_safe_below {F limit} off rhs p : limit<=w2n off<280 -> @safe_below_offset F limit p ->
@safe_below_offset F limit (Seq (Store (Qz1.increment (strlit "e") off) rhs) p).
Proof.
intros Off Safe s t fp e a ret M A E Room Band Run.
destruct (return_after_store _ _ _ _ _ _ Run) as (u & Put & Tail).
destruct (store_keeps_bindings _ _ _ _ Put) as (L & G).
assert (Au:scratch_below u fp e) by (unfold scratch_below;rewrite G;exact A).
assert (Eu:has_word u (strlit "e") e) by (unfold has_word;rewrite L;exact E).
destruct (Safe u t fp e a ret (mapped_preserved _ _ _ _ Put M) Au Eu Room Band Tail) as (At & Eq).
split;[exact At|rewrite Eq].
apply (store_above s u (Qz1.increment (strlit "e") off) rhs (e+off)%w (w2n e+limit) M (increment_eval _ _ _ _ E));[unfold word_add;rewrite w2n_n2w,N.mod_small;lia|exact Put|lia].
Qed.
Lemma return_safe_below {F limit} : @safe_below_offset F limit (panLang.Return (Var Local (strlit "e"))).
Proof. intros s t fp e a ret M A E Room Band Run;apply return_local_state in Run;subst t;split;[exact A|reflexivity]. Qed.
Lemma containers_below {F} (s t:state 64 F) fp sp e sz a ret :
w2n sp<=w2n e -> w2n e<=w2n a -> scratch_constructor_post s t fp sp sz ret ->
FLOOKUP (globals s) frame_key=Some(ValWord fp) -> scratch_below t fp e /\ memory t a=memory s a.
Proof.
intros Bound Hi (base & low & _ & Order & Below & Size & G & Mem) Fp;split.
- exists low;rewrite G,!FLOOKUP_UPDATE;repeat split;auto;lia.
- apply Mem;right;lia.
Qed.
Definition child_callee_safe {F} f args:=forall (s t:state 64 F) vs p ls sh fp e a ret,
mapped s -> scratch_below s fp e -> w2n e<=w2n a ->
extra.OPT_MMAP (eval s) args=Some vs -> lookup_code (code s) f vs=Some(p,(ls,sh)) ->
evaluate(p,set_locals ls (dec_clock s))=(Some(panSem.Return ret),t) -> scratch_below t fp e /\ memory t a=memory s a.
Lemma bind_safe_below {F limit} k f args tail : k<>strlit "e" -> @child_callee_safe F f args -> @safe_below_offset F limit tail ->
@safe_below_offset F limit (DecCall k One f args tail).
Proof.
intros Diff Call Safe s t fp e a ret M A E Room Band Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & v & u & last & V & L & B & Tail & ->).
destruct (Call s u vs pc ls sh fp e a v M A (proj1 Band) V L B) as (Au & Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set (entry:=st) in Tail end.
assert (Eu:has_word entry (strlit "e") e) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence || exact E).
destruct (Safe entry last fp e a ret (mapped_preserved _ _ _ _ B M) Au Eu Room Band Tail) as (At & Eq).
split;[exact At|exact (eq_trans Eq Mem)].
Qed.
Lemma child_list_safe {F} : @child_callee_safe F (strlit "lst_new_scratch") [panLang.Const(n2w 8);panLang.Const(n2w 4)].
Proof.
intros s t vs pc ls sh fp e a ret M (sp & Fp & Sp & Order & Below) Hi [= <-] L B.
assert (Fn:FLOOKUP guest_table (strlit "lst_new_scratch")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new_scratch,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set (entry:=st) in B end.
exact (containers_below entry t fp sp e 24 a ret Below Hi
(scratch_list_region entry t fp sp (n2w 4) ret (proj1 M) eq_refl Fp Sp Order B) Fp).
Qed.
Lemma child_table_safe {F} : @child_callee_safe F (strlit "htab_new_scratch") [panLang.Const(n2w 20);panLang.Const(n2w 4)].
Proof.
intros s t vs pc ls sh fp e a ret M (sp & Fp & Sp & Order & Below) Hi [= <-] L B.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_scratch")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new_scratch,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set (entry:=st) in B end.
exact (containers_below entry t fp sp e 88 a ret Below Hi
(scratch_table_region entry t fp sp (n2w 20) (n2w 4) ret (proj1 M) eq_refl eq_refl Fp Sp Order B) Fp).
Qed.
Definition count_reads:=read_grant no_reads (strlit "htab_count").
Lemma count_checked:count_reads (strlit "htab_count")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma count_call_safe {F} args:@child_callee_safe F (strlit "htab_count") args.
Proof.
intros s t vs p ls sh fp e a ret M A Hi V L B;rewrite (proj1 M) in L.
pose proof (read_grant_sound _ _ (@no_reads_sound F) _ count_checked _ _ _ _ L _ _ _ (proj1 M:code (set_locals ls (dec_clock s))=guest_table) B) as Eq.
pose proof (f_equal snd Eq) as G;change (globals t=globals s) in G;split;[unfold scratch_below;rewrite G;exact A|exact (f_equal (fun d=>fst d a) Eq)].
Qed.
Lemma count_safe_below {F limit} k args tail : k<>strlit "e" -> @safe_below_offset F limit tail ->
@safe_below_offset F limit (Seq (Call (Some(Some(Local,k),None)) (strlit "htab_count") args) tail).
Proof.
intros Diff Safe s t fp e a ret M A E Room Band Run.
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
pose proof (assigned_call_keeps (strlit "e") k (strlit "htab_count") args ltac:(congruence) s e E) as Keep;unfold Qz25.acts in Keep;fold p in Keep;rewrite Call in Keep.
destruct (Safe u t fp e a ret (mapped_preserved _ _ _ _ Call M) Au Keep Room Band Run) as (At & Last).
split;[exact At|exact (eq_trans Last (f_equal (fun d=>fst d a) Eq))].
Qed.
Definition header_tail_safe {F}:=@safe_below_offset F 88.
Definition tail_store_safe {F}:=@store_safe_below F 88.
Definition child_bind_safe {F}:=@bind_safe_below F 88.
Definition assigned_count_safe {F}:=@count_safe_below F 88.
Definition tail_return_safe {F}:=@return_safe_below F 88.

Theorem frame_constructor_tail_safe {F}:@header_tail_safe F after_bitmap.
Proof.
apply (child_bind_safe (strlit "logs") (strlit "lst_new_scratch") _ _ ltac:(discriminate) (@child_list_safe F)).
do 3 (apply tail_store_safe;[split;vm_compute;congruence|]).
apply (child_bind_safe (strlit "del") (strlit "htab_new_scratch") _ _ ltac:(discriminate) (@child_table_safe F)).
do 3 (apply tail_store_safe;[split;vm_compute;congruence|]).
apply (child_bind_safe (strlit "acc_n") (strlit "htab_count") _ _ ltac:(discriminate) (@count_call_safe F _)).
apply tail_store_safe;[split;vm_compute;congruence|].
apply assigned_count_safe;[discriminate|].
do 4 (apply tail_store_safe;[split;vm_compute;congruence|]).
apply tail_return_safe.
Qed.

Definition after_message_pointer:=match after_bitmap with DecCall _ _ _ _ (Seq _ (Seq _ (Seq _ p)))=>p|_=>panLang.Skip end.
Theorem after_message_pointer_safe {F}:@safe_below_offset F 120 after_message_pointer.
Proof.
apply(bind_safe_below (strlit "del") (strlit "htab_new_scratch") _ _ ltac:(discriminate) (@child_table_safe F)).
do 3 (apply store_safe_below;[split;vm_compute;congruence|]).
apply(bind_safe_below (strlit "acc_n") (strlit "htab_count") _ _ ltac:(discriminate) (@count_call_safe F _)).
apply store_safe_below;[split;vm_compute;congruence|].
apply count_safe_below;[discriminate|].
do 4 (apply store_safe_below;[split;vm_compute;congruence|]).
apply return_safe_below.
Qed.
End Qz2bf.
