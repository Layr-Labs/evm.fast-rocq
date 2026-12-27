From Candidate Require Import ProofBatch0000 ProofBatch0007 ProofBatch0018 ProofBatch0029 ProofBatch0022 ProofBatch0005 ProofBatch0003 ProofBatch0006 ProofBatch0015 ProofBatch0009 ProofBatch0019 ProofBatch0004 ProofBatch0014 ProofBatch0001 ProofBatch0024 ProofBatch0008 ProofBatch0016 ProofBatch0011 ProofBatch0026 ProofBatch0023 ProofBatch0013 ProofBatch0012 ProofBatch0010.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module QgC.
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
Import QN QT.
Open Scope N_scope.
Import QbV QaW ProtectedGlobal Qd2 QaS Qag QaF QaO.
 
Definition checked_names:=List.map strlit ["trap_with";"alloc";"htab_new";"htab_find_leaf";"memcpy";"htab_grow";
"htab_new_node";"htab_new_leaf";"memeq";"htab_first_diff";"htab_new_internal";"htab_set";
"u256_is_zero";"u256_fits_word";"u256_lt";"u256_gt";"heap_mark";"bit_length64";
"u256_bit_length";"u256_byte_length";"u256_limb";"u256_to_be_min";"rlp_be_len";"rlp_put_be";
"rlp_write_header";"rlp_encode_bytes";"heap_release";"rlp_put_u256";"rlp_encode_word";"rlp_header_len";
"rlp_list_header_len";"rlp_encode_list_header";"memzero";"keccak_f1600";"keccak_absorb_block";"keccak256";
"u256_add_carry";"u256_add";"u256_sub";"fp_reduce";"fp_sqr";"fp_mul";
"fp_add";"u256_bit";"fp_pow";"fp_sqrt";"u256_eq";"fp_neg";
"ec_set_affine";"secp256k1_decompress_r";"bswap64";"u256_from_be";"mod_half";"mod_sub";
"modinv_bin";"fn_inv";"mul64x64";"udivmod";"u256_to_digits";"digits_len";
"digits_to_u256";"div64by32";"nlz32";"divmnu";"digits_divmod";"u256_divmod";
"u256_mod";"u256_mul_full";"u256_mulmod";"fn_mul";"ec_set_infinity";"max";
"fp_sub";"ec_double";"ec_add_affine";"ec_is_infinity";"fp_inv";"ec_to_affine";
"ec_mul2";"st_be32";"st_be64";"u256_to_be32";"secp256k1_recover";"recover_authority";
"warm_address";"htab_get";"record_pre_state_read";"key_to_nibbles";"mpt_fail";"trie_walk";
"trie_lookup";"ws_account_leaf";"rlp_fail";"rlp_read_length";"rlp_item_header";"scratch_mark";
"scratch_release";"scratch_alloc";"_rlp_validate_items_body";"rlp_validate_items";"rlp_item_total";"rlp_list_count";
"rlp_item";"rlp_decode_fully";"rlp_item_total_unchecked";"rlp_list_to_slices";"decode_account_from_leaf";"ws_get_account_optional";
"get_pre_state_account_optional";"get_account_optional";"acct_new";"acct_empty";"get_account";"sk_make";
"nodedb_lookup";"ws_get_code";"get_code";"is_valid_delegation";"validate_authorization_checks";"account_exists";
"add_sat";"charge_state_gas";"htab_has";"charge_gas";"get_pre_state_account";"jset";
"acct_copy";"set_account";"acct_is_empty";"htab_item";"htab_del";"jdel";
"destroy_storage";"destroy_account";"modify_state_commit";"set_code";"increment_nonce";"set_delegation";
"frame_state_gas_used";"is_account_alive";"ext_code_of";"get_delegated_code_address";"is_warm_address";"compute_jumpdests";
"prepare_dispatch"].
Definition key_names:=fmap mlstring bool.
Definition enabled (tab:key_names) f:=match FLOOKUP tab f with Some b=>b|None=>false end.
Definition check_name key (tab:key_names) name:=match FLOOKUP guest_table name with
|Some(_,(p,_))=>tab |+ (name,call_global_check key (enabled tab) p)|None=>tab end.
Definition checked_keys key:=List.fold_left(check_name key)checked_names FEMPTY.
Local Opaque guest_table evaluate.
Lemma check_name_sound {F} key tab name:@global_env key F (enabled tab) ->@global_env key F (enabled(check_name key tab name)).
Proof.
intros Env f;unfold check_name;destruct (FLOOKUP guest_table name) as [[args [p sh]]|] eqn:L;[|exact(Env f)].
unfold enabled at 1;rewrite FLOOKUP_UPDATE;destruct(decide _) as [->|N];[|exact(Env f)].
intros Q vs pc ls rt Look;unfold lookup_code in Look;rewrite L in Look;destruct(_ && _)%bool in Look;
[injection Look as <- _ _|discriminate Look];exact(full_globals_sound key _ Env p Q).
Qed.
Lemma checked_keys_sound {F} key:@global_env key F (enabled(checked_keys key)).
Proof.
unfold checked_keys;apply (QbV.fold_property (check_name key) (fun tab=>@global_env key F (enabled tab)));[apply check_name_sound|intros f Bad;discriminate Bad].
Qed.
Example depth_frame_keys:
call_global_check (strlit "ev") (enabled(checked_keys(strlit "ev"))) depth_prepare=true /\
call_global_check (strlit "cur_cont") (enabled(checked_keys(strlit "cur_cont"))) depth_prepare=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque checked_keys checked_names depth_prepare.
Lemma normal_preparation_keys {F} (s t:state 64 F):
code s=guest_table ->evaluate(preparation,s)=(None,t) ->
forall key,key=strlit "ev" \/key=strlit "cur_cont" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key Key;destruct(source_work_total statement_steps preparation s) as (j & J).
destruct(normal_preparation_trace _ _ _ C Run J) as [(MG & _)|(u & v & value & k & Cu & Mu & E & W & Mt & _)].
- injection MG as _ G;rewrite G;reflexivity.
- injection Mu as _ Gu;injection Mt as _ Gt;rewrite Gt,<-Gu.
destruct Key as [->| ->].
+ exact(full_globals_sound _ _ (@checked_keys_sound F _) _ (proj1 depth_frame_keys) u v _ Cu E).
+ exact(full_globals_sound _ _ (@checked_keys_sound F _) _ (proj2 depth_frame_keys) u v _ Cu E).
Qed.
End QgC.

Module QSU.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Definition access_key:=strlit "access_list_cost".
Definition tokens_key:=strlit "tokens_in_access_list".


Definition count_address:exp 64:=Op asm.Add[loc "recs";Panop Mul[loc "i";Const(n2w 24)];Const(n2w 16)].
Definition price_loop:=match recipient_tail with Dec _ _ _ (Dec _ _ _ (Seq (If _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ l))) _) _))=>l|_=>Skip end.
Definition price_row:=match price_loop with While _ b=>b|_=>Skip end.
Example price_loop_form:price_loop=While (Cmp asm.Lower(loc "i")(loc "n")) price_row.
Proof. reflexivity. Qed.
Definition row_field (p i:word 64):=(p+(i*n2w 24+n2w 16))%w.
Lemma count_address_value {F} (s:state 64 F) p i:
has_word s(strlit "recs")p ->has_word s(strlit "i")i ->eval s count_address=Some(ValWord(row_field p i)).
Proof. intros P I;cbn [count_address loc eval OPT_MMAP];rewrite P,I;unfold row_field;reflexivity. Qed.
Lemma priced_row {F} (s t:state 64 F) p i a b:
mapped s ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->has_word s access_key(n2w a) ->has_word s tokens_key(n2w b) ->
evaluate(price_row,s)=(None,t) ->exists ns,
sourceBase<=w2n(row_field p i)<heapEnd /\memory s(row_field p i)=panSem.Word ns /\has_word t(strlit "i")(i+n2w 1)%w /\
has_word t access_key(n2w(a+(2900+2000*w2n ns))) /\has_word t tokens_key(n2w(b+(80+128*w2n ns))) /\memory t=memory s.
Proof.
intros M P I A B E;destruct(normal_decl _ _ _ _ _ _ E) as (v & last & V & Body & ->).
change(eval s(panLang.Load One count_address)=Some v) in V;destruct(scalar_load_word _ _ _ V) as (ns & ->).
pose proof(read_cell_word _ _ _ _ (count_address_value _ _ _ P I) V) as Cell.
destruct(loaded_inside false count_address s _ (proj2 M) V) as (addr & Addr & Inside);rewrite(count_address_value _ _ _ P I) in Addr;injection Addr as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st) in * end.
destruct(seq_done _ _ _ _ Body) as (u & Raw & More);destruct(seq_done _ _ _ _ More) as (z & Tok & Advance).
destruct(assignment_state _ _ _ _ Raw) as (v & R & ->);destruct(assignment_state _ _ _ _ Tok) as (w & T & ->).
cbn [eval OPT_MMAP set_var set_locals locals] in R;unfold start in R;cbn [set_var set_locals locals] in R;rewrite !FLOOKUP_UPDATE in R;rewrite A in R.
change(Some(ValWord(n2w a+(n2w 2900+(ns*n2w 2000+n2w 0)))%w)=Some v) in R;injection R as <-.
unfold start in T;cbn [eval OPT_MMAP set_var set_locals locals] in T;rewrite !FLOOKUP_UPDATE in T;rewrite B in T.
change(Some(ValWord(n2w b+(n2w 80+(ns*n2w 128+n2w 0)))%w)=Some w) in T;injection T as <-.
destruct(assignment_state _ _ _ _ Advance) as (x & Inc & ->);unfold start in Inc;cbn [eval OPT_MMAP set_var set_locals locals] in Inc;rewrite !FLOOKUP_UPDATE in Inc;rewrite I in Inc.
change(Some(ValWord(i+(n2w 1+n2w 0))%w)=Some x) in Inc;injection Inc as <-.
exists ns;split;[exact Inside|split;[exact Cell|]];repeat rewrite (proj1 WORD_ADD_0).
split;[apply leave_word;[discriminate|unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|].
split;[apply leave_word;[discriminate|]|split;[apply leave_word;[discriminate|]|reflexivity]];
unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
rewrite !N.mul_comm with (m:=w2n ns);rewrite <-!word_add_n2w,<-!word_mul_n2w,n2w_w2n;reflexivity.
Qed.
Inductive counted_rows (m:word 64->word_lab 64) (p:word 64) (limit:N):N->list N->Prop:=
|rows_end:counted_rows m p limit limit []
|rows_next j w ws:j<limit ->sourceBase<=w2n(row_field p(n2w j))<heapEnd ->m(row_field p(n2w j))=panSem.Word w ->
counted_rows m p limit (j+1) ws ->counted_rows m p limit j (w2n w::ws).
Definition slots (ws:list N):=fold_right N.add 0 ws.
Definition raw_price ws:=2900*list.LENGTH ws+2000*slots ws.
Definition list_tokens ws:=80*list.LENGTH ws+128*slots ws.
Definition access_price ws:=raw_price ws+16*list_tokens ws.


Lemma priced_loop {F} (s t:state 64 F) p i n a b:
mapped s ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->has_word s(strlit "n")n ->
has_word s access_key(n2w a) ->has_word s tokens_key(n2w b) ->w2n i<=w2n n ->evaluate(price_loop,s)=(None,t) ->
exists ws,counted_rows(memory s)p(w2n n)(w2n i)ws /\
has_word t access_key(n2w(a+raw_price ws)) /\has_word t tokens_key(n2w(b+list_tokens ws)).
Proof.
remember(clock s) as fuel;revert s t i a b Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t i a b -> M P I Nn A B In E;rewrite price_loop_form,evaluate_eqn in E;cbn [evaluate_body eval loc] in E;rewrite I,Nn in E.
cbn [ValWord asm.word_cmp] in E;rewrite word_lo_w2n in E;destruct(N.ltb_spec(w2n i)(w2n n)) as [Lt|Ge].
2:{ injection E as <-;exists [];split;[replace(w2n i) with(w2n n) by lia;constructor|];change(raw_price []) with 0;change(list_tokens []) with 0;rewrite !N.add_0_r;auto. }
destruct(clock s=?0) eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock;rewrite fix_clock_evaluate in E.
destruct(evaluate(price_row,dec_clock s)) as [[r|] u] eqn:Step.
{ pose proof(falls_through_sound price_row eq_refl _ _ _ Step) as Flow;destruct r;contradiction || discriminate E. }
destruct(priced_row (dec_clock s) u p i a b M P I A B Step) as (w & Inside & Read & Next & Raw & Tok & Mem).
assert(Pu:has_word u(strlit "recs")p) by (unfold has_word;rewrite(QaM.framed_sound (strlit "recs") price_row eq_refl _ _ _ Step Logic.I);exact P).
assert(Nu:has_word u(strlit "n")n) by (unfold has_word;rewrite(QaM.framed_sound (strlit "n") price_row eq_refl _ _ _ Step Logic.I);exact Nn).
assert(Inc:w2n(i+n2w 1)%w=w2n i+1) by (apply frame_slot_offset;pose proof(w2n_lt n);lia).
pose proof(evaluate_clock _ _ _ _ Step) as Cl;cbn [clock set_clock dec_clock] in Cl.
destruct(IH(clock u) ltac:(lia) u t (i+n2w 1)%w _ _ eq_refl (mapped_preserved _ (dec_clock s) _ _ Step M) Pu Next Nu Raw Tok ltac:(lia) E) as (ws & Rows & EndA & EndB).
exists(w2n w::ws);split.
- constructor;[exact Lt|rewrite n2w_w2n;exact Inside|rewrite n2w_w2n;exact Read|rewrite <-Inc;change(memory u=memory s) in Mem;rewrite <-Mem;exact Rows].
- unfold raw_price,list_tokens,slots in *;cbn [list.LENGTH fold_right];split;
lazymatch goal with |- has_word _ ?key (n2w ?k)=>lazymatch goal with H:has_word t key (n2w ?v) |- _=>replace k with v by lia;exact H end end.
Qed.
Definition table_arm:=match recipient_tail with Dec _ _ _ (Dec _ _ _ (Seq(If _ p _) _))=>p|_=>Skip end.
Definition table_test:=Cmp asm.NotEqual(tx_field 0)(Const(n2w 0)).
Definition apply_tokens:prog 64:=Assign Local access_key (Op asm.Add[Var Local access_key;Panop Mul[Var Local tokens_key;Const(n2w 16)]]).
Definition table_receipt {F} (s:state 64 F) ws:=
(ws=[] /\eval s(tx_field 0)=Some(ValWord(n2w 0))) \/
exists p n,eval s(tx_field 208)=Some(ValWord p) /\eval s(tx_field 216)=Some(ValWord n) /\
counted_rows(memory s)p(w2n n)0 ws.
Lemma table_arm_prices {F} (s t:state 64 F):
mapped s ->has_word s access_key(n2w 0) ->has_word s tokens_key(n2w 0) ->evaluate(table_arm,s)=(None,t) ->
exists p n ws,eval s(tx_field 208)=Some(ValWord p) /\eval s(tx_field 216)=Some(ValWord n) /\
counted_rows(memory s)p(w2n n)0 ws /\has_word t access_key(n2w(raw_price ws)) /\has_word t tokens_key(n2w(list_tokens ws)).
Proof.
intros M A B E;destruct(normal_decl _ _ _ _ _ _ E) as (pv & u & P & U & ->);destruct(scalar_load_word _ _ _ P) as (p & ->).
destruct(normal_decl _ _ _ _ _ _ U) as (nv & v & Nn & V & ->);destruct(scalar_load_word _ _ _ Nn) as (n & ->).
destruct(normal_decl _ _ _ _ _ _ V) as (iv & last & [= <-] & Loop & ->).
lazymatch type of Loop with evaluate(_,?st)=_=>set(start:=st) in * end.
assert(Ns:eval s(tx_field 216)=Some(ValWord n)).
{ change(eval(set_var(strlit "recs")(ValWord p)s)(tx_field 216)=Some(ValWord n)) in Nn;rewrite(same_tx_fields (set_var(strlit "recs")(ValWord p)s) s ltac:(cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) eq_refl eq_refl) in Nn;exact Nn. }
assert(Prices:exists ws,counted_rows(memory s)p(w2n n)0 ws /\has_word last access_key(n2w(raw_price ws)) /\has_word last tokens_key(n2w(list_tokens ws))).
{ apply (priced_loop start last p (n2w 0) n 0 0);try exact Loop;try exact M;try apply N.le_0_l;
unfold has_word,start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact A || exact B || reflexivity. }
destruct Prices as (ws & Rows & Raw & Tok);exists p,n,ws;split;[exact P|split;[exact Ns|split;[exact Rows|]]].
split;repeat (apply leave_word;[discriminate|]);assumption.
Qed.
Definition authorization_decl:=Dec(strlit "auth_regular_gas") One (Const(n2w 0)) auth_path.
Example access_segment_shape:recipient_tail=Dec access_key One (Const(n2w 0))(Dec tokens_key One (Const(n2w 0))
(Seq(If table_test table_arm Skip)(Seq apply_tokens authorization_decl))).
Proof. reflexivity. Qed.
Theorem access_segment_price {F} (s t:state 64 F) ret:
mapped s ->evaluate(recipient_tail,s)=(Some(panSem.Return ret),t) ->
exists ws charge last,table_receipt s ws /\caller_path fee_mark auth_path charge recipient_tail s /\reached recipient_tail s auth_path charge /\
evaluate(auth_path,charge)=(Some(panSem.Return ret),last) /\has_word charge access_key(n2w(access_price ws)) /\
has_word charge tokens_key(n2w(list_tokens ws)).
Proof.
intros M E;rewrite access_segment_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E) as (a & end_ & [= <-] & A & _).
destruct(returned_decl _ _ _ _ _ _ _ A) as (b & z & [= <-] & B & _).
lazymatch type of B with evaluate(_,?st)=_=>set(start:=st) in * end.
rewrite evaluate_eqn in B;cbn [evaluate_body] in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(If table_test table_arm Skip,start)) as [[r0|] mid] eqn:Branch.
{ injection B as -> _;exfalso;eapply(all_returns_sound (fun _=>false) (fun _=>False) ltac:(intros;discriminate) (If table_test table_arm Skip) eq_refl);exact Branch. }
rename B into More0.
destruct(returning_sequence apply_tokens _ _ _ _ eq_refl More0) as (after & Pay & Tail).
assert(Fields:forall off,eval start(tx_field off)=eval s(tx_field off)).
{ apply same_tx_fields;[unfold start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|reflexivity|reflexivity]. }
assert(ZeroA:has_word start access_key(n2w 0)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(ZeroB:has_word start tokens_key(n2w 0)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Priced:exists ws,table_receipt s ws /\has_word mid access_key(n2w(raw_price ws)) /\has_word mid tokens_key(n2w(list_tokens ws))).
{ pose proof Branch as Test;rewrite evaluate_eqn in Test;cbn [evaluate_body table_test eval] in Test;fold(eval start(tx_field 0)) in Test.
destruct(eval start(tx_field 0)) as [[[tag]| |]|] eqn:Tag;try discriminate Test.
cbn [ValWord asm.word_cmp] in Test;destruct(bool_decide(tag=n2w 0)) eqn:Zero.
- apply bool_decide_spec in Zero;subst tag;change(evaluate(Skip,start)=(None,mid)) in Test;rewrite evaluate_eqn in Test;injection Test as <-.
exists [];split;[left;split;[reflexivity|rewrite <-Fields;exact Tag]|split;assumption].
- change(evaluate(table_arm,start)=(None,mid)) in Test;destruct(table_arm_prices start mid M ZeroA ZeroB Test) as (p & n & ws & P & Nn & Rows & Raw & Tok).
exists ws;split;[right;exists p,n;rewrite <-!Fields;auto|auto]. }
destruct Priced as (ws & Receipt & Raw & Tok).
pose proof Pay as Paid;destruct(assignment_state _ _ _ _ Pay) as (v & V & ->);cbn [eval OPT_MMAP] in V;rewrite Raw,Tok in V.
change(Some(ValWord(n2w(raw_price ws)+(n2w(list_tokens ws)*n2w 16+n2w 0))%w)=Some v) in V.
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w,N.mul_comm in V;injection V as <-.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (v & last & [= <-] & End & _).
eexists ws,_,last;split;[exact Receipt|split;[|split;[|split;[exact End|]]]].
- rewrite access_segment_shape;unfold start in *.
eapply after_dec;[reflexivity|reflexivity|reflexivity|];eapply after_dec;[reflexivity|reflexivity|reflexivity|].
eapply after_seq;[reflexivity|exact Branch|];eapply after_seq;[reflexivity|exact Paid|].
eapply after_dec;[reflexivity|reflexivity|reflexivity|];apply at_mark;reflexivity.
- rewrite access_segment_shape.
eapply reached_child;[|apply (dec_run _ One (Const(n2w 0)) _ _ (ValWord(n2w 0)));reflexivity].
eapply reached_child;[|exact(seq_right_run _ _ _ _ Paid)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ Branch)].
unfold start;eapply reached_child;[|apply (dec_run _ One (Const(n2w 0)) _ _ (ValWord(n2w 0)));reflexivity].
eapply reached_child;[apply reached_root|apply (dec_run _ One (Const(n2w 0)) _ _ (ValWord(n2w 0)));reflexivity].

- split;unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tok || reflexivity.
Qed.
Lemma caller_mark_unique {F} mark q (u:state 64 F) p s:caller_path mark q u p s ->
forall v,caller_path mark q v p s ->u=v.
Proof.
induction 1;intros v0 Path;inversion Path;subst;try congruence;apply IHcaller_path;
repeat match goal with
| A:eval ?s ?e=Some ?x,B:eval ?s ?e=Some ?y |- _=>rewrite A in B;injection B as <-
| A:evaluate(?p,?s)=(?r,?x),B:evaluate(?p,?s)=(?r,?y) |- _=>rewrite A in B;injection B as <-
end;try assumption.
unfold entry_call in *.
repeat match goal with H:exists _,_ |- _=>destruct H as (? & ? & ? & ?) end.
repeat match goal with
| A:OPT_MMAP ?f ?es=Some ?x,B:OPT_MMAP ?f ?es=Some ?y |- _=>rewrite A in B;injection B as <-
| A:lookup_code ?c ?f ?vs=Some _,B:lookup_code ?c ?f ?vs=Some _ |- _=>rewrite A in B;injection B as <- <- ?Hsh
| A:evaluate(?p,?s)=(Some(panSem.Return ?x),?u),B:evaluate(?p,?s)=(Some(panSem.Return ?y),?z) |- _=>rewrite A in B;injection B as <- <-
end;assumption.
Qed.
Lemma row_stride p j:row_field p(n2w(j+1))=(row_field p(n2w j)+n2w 24)%w.
Proof. unfold row_field;rewrite <-word_add_n2w;stack_removeProof.wring. Qed.
Lemma rows_rank m p limit j ws:counted_rows m p limit j ws ->
list.LENGTH ws<=arena_rank(row_field p(n2w j))24.
Proof.
induction 1;[apply N.le_0_l|];cbn [list.LENGTH];rewrite row_stride in IHcounted_rows.
pose proof(arena_rank_decreases (row_field p(n2w j)) 24 ltac:(split;reflexivity || discriminate) H0);lia.
Qed.
Lemma receipt_address_limit {F} (s:state 64 F) ws:table_receipt s ws ->list.LENGTH ws<=window_budget 24.
Proof.
intros [(-> & _)|(p & n & _ & _ & Rows)];[apply N.le_0_l|].
pose proof(rows_rank _ _ _ _ _ Rows) as H;eapply N.le_trans;[exact H|].
unfold window_budget,arena_rank;apply N.le_trans with ((heapEnd-sourceBase+(24-1))/24);[apply N.Div0.div_le_mono;lia|lia].
Qed.
End QSU.

Module Qag9.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ Qgb QaM.
Open Scope N_scope.

Import QaL.
Lemma normal_prefix_path {F} mark keys p target : prefix_target mark keys p=Some target ->
forall (root:prog 64) (start s t:state 64 F),reached root start p s ->
evaluate(p,s)=(None,t) ->
exists u last,caller_path mark target u p s /\ reached root start target u /\ same_slots keys s u /\
evaluate(target,u)=(None,last).
Proof.
induction p;intros Q root start st t Reach E;cbn [prefix_target] in Q;
match type of Q with context [if ?m then _ else _]=>destruct m eqn:Mark end;
try solve [injection Q as <-;exists st,t;split;[apply at_mark;exact Mark|repeat split;assumption || reflexivity]];try discriminate Q.
- destruct (existsb _ keys) eqn:Keys;[discriminate Q|].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval st e) as [val|] eqn:V;[|discriminate].
destruct (bool_decide _) eqn:Shape;[apply bool_decide_spec in Shape|discriminate].
destruct (evaluate(p,_)) as [r z] eqn:Tail;injection E as -> _.
pose proof (reached_child _ _ _ _ _ _ Reach (dec_run _ _ _ _ _ _ V Shape)) as R.
destruct (IHp Q _ _ _ _ R Tail) as (u & last & Path & T & Slots & Run).
exists u,last;split;[eapply after_dec;eassumption|];split;[exact T|];split;[|exact Run];intros k H;rewrite (Slots k H);exact (unshadowed keys m st st val Keys k H).
- destruct (_ && _)%bool eqn:Check;[|discriminate Q];apply Bool.andb_true_iff in Check as [No Fr].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p1,st)) as [[r|] z] eqn:A.
+ discriminate E.
+ pose proof (reached_child _ _ _ _ _ _ Reach (seq_right_run _ _ _ _ A)) as R.
destruct (IHp2 Q _ _ _ _ R E) as (u & last & Path & T & Slots & Run).
exists u,last;split;[eapply after_seq;eassumption|];split;[exact T|];split;[|exact Run];intros k H;rewrite (Slots k H).
apply forallb_forall with (x:=k) in Fr;[exact (framed_sound _ _ Fr _ _ _ A Logic.I)|exact H].
- destruct (existsb _ keys) eqn:Keys;[discriminate Q|].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate].
destruct (lookup_code _ _ _) as [[b [ls rt]]|] eqn:Look;[|discriminate].
destruct (clock st=?0) eqn:Clock;[discriminate|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [[r|] z] eqn:Call;[destruct r|];try discriminate E.
destruct (_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as [S T].
apply bool_decide_spec in S,T.
destruct (evaluate(p,_)) as [r endst] eqn:Tail;injection E as -> _.
assert (Called:entry_call st m0 l b ls rt) by (exists vs;auto).
pose proof (reached_child _ _ _ _ _ _ Reach (continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T)) as R.
destruct (IHp Q _ _ _ _ R Tail) as (u & last & Path & Target & Slots & Run).
exists u,last;split;[eapply after_bind;eassumption|];split;[exact Target|];split;[|exact Run];intros k H;rewrite (Slots k H);eapply unshadowed; eassumption.
Qed.
End Qag9.

Module Q3b.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Definition heap_key:=strlit "heap_ptr".
Definition slot_key:=strlit "slots".
Definition slot_count:exp 64:=RField 1(Var Local slot_key).
Definition key_bytes:exp 64:=Panop Mul[slot_count;Const(n2w 32)].
Definition key_tail:=match find_binding(strlit "keys") access_outer with Some(DecCall _ _ _ _ q)=>q|_=>Skip end.
Definition keys_bind:=DecCall(strlit "keys")One(strlit "alloc")[key_bytes]key_tail.
Definition copy_keys:=While(Cmp asm.Lower(loc "j")slot_count)access_inner.
Definition finish_record:=match key_tail with Dec _ _ _ (Seq _ q)=>q|_=>Skip end.
Example keys_shape:key_tail=Dec(strlit "j")One(Const(n2w 0))(Seq copy_keys finish_record).
Proof. reflexivity. Qed.
Definition heap_callees:=map strlit ["trap_with";"rlp_fail";"rlp_read_length";"rlp_item_header";"scratch_alloc";"scratch_mark";"scratch_release";
"_rlp_validate_items_body";"rlp_validate_items";"rlp_item_total";"rlp_list_count";"rlp_item";"tx_fixed_bytes";"memcpy"].
Definition heap_readers:=fold_left(check_name heap_key)heap_callees FEMPTY.
Lemma heap_readers_sound {F}:@global_env heap_key F (enabled heap_readers).
Proof. unfold heap_readers;apply (fold_property (check_name heap_key)(fun tab=>@global_env heap_key F (enabled tab)));[apply check_name_sound|intros f Bad;discriminate Bad]. Qed.
Example keys_keep_heap:call_global_check heap_key(enabled heap_readers)key_tail=true.
Proof. vm_compute;reflexivity. Qed.
Lemma copied_slot_count {F} (s t:state 64 F) count:
mapped s ->eval s slot_count=Some(ValWord count) ->evaluate(key_tail,s)=(None,t) ->
w2n count<=window_budget 16.
Proof.
intros M Nn E;rewrite keys_shape in E;destruct(normal_decl _ _ _ _ _ _ E) as (v & u & [= <-] & Body & _).
destruct(seq_done _ _ _ _ Body) as (z & Loop & _).
set(start:=set_var(strlit "j")(ValWord(n2w 0))s) in *.
assert(I:has_word start(strlit "j")(n2w 0)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Count:eval start slot_count=Some(ValWord count)) by (unfold slot_count,start in *;cbn [eval set_var set_locals locals] in *;rewrite FLOOKUP_UPDATE;exact Nn).
pose proof(completed_descriptor_table slot_key(strlit "j")access_inner start z (n2w 0) count eq_refl eq_refl eq_refl access_inner_inside M I Count Loop) as Bound.
change(w2n(n2w 0:word 64)) with 0 in Bound;unfold descriptor_table_rank in Bound;unfold window_budget.
destruct(eval start(table_address slot_key(strlit "j"))) as [[[w]| |]|];try lia;unfold arena_rank in Bound;rewrite N.add_0_l in Bound;apply (N.le_trans _ _ _ Bound),N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
Theorem keys_heap_debit {F} (s t:state 64 F):
mapped s ->evaluate(keys_bind,s)=(None,t) ->
exists count old next,eval s slot_count=Some(ValWord count) /\w2n count<=window_budget 16 /\
FLOOKUP(globals s)heap_key=Some(ValWord old) /\FLOOKUP(globals t)heap_key=Some(ValWord next) /\
w2n next<=w2n heap_limit /\(w2n old<=w2n heap_limit ->w2n old+32*w2n count<=w2n next).
Proof.
intros M E;destruct(normal_bind _ _ _ _ _ _ _ E) as (args & pc & ls & sh & val & mid & last & Args & L & Call & Body & ->).
cbn [key_bytes OPT_MMAP eval] in Args;fold(eval s slot_count) in Args;destruct(eval s slot_count) as [[[count]| |]|] eqn:Count;try discriminate Args;injection Args as <-.
pose proof(proj1 M) as C;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(child:=st) in * end.
assert(Size:has_word child(strlit "n")(count*n2w 32)%w) by (unfold child,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return child mid _ val C Size Call) as (old & At & Room & Limit & -> & Mem & G).
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st) in * end.
assert(Ms:mapped start) by exact(mapped_preserved _ child _ _ Call M).
assert(Nn:eval start slot_count=Some(ValWord count)).
{ unfold slot_count,start in *;cbn [eval set_var set_locals locals] in Count |- *;rewrite FLOOKUP_UPDATE;exact Count. }
pose proof(copied_slot_count _ _ _ Ms Nn Body) as Cap.
pose proof(full_globals_sound heap_key _ (@heap_readers_sound F) key_tail keys_keep_heap start last _ (proj1 Ms) Body) as Kept.
exists count,old,(heap_next old(count*n2w 32)%w);split;[reflexivity|split;[exact Cap|split;[exact At|split;[|split;[exact Limit|]]]]].
- change(FLOOKUP(globals last)heap_key=Some(ValWord(heap_next old(count*n2w 32)%w)));rewrite Kept;change(FLOOKUP(globals mid)heap_key=Some(ValWord(heap_next old(count*n2w 32)%w)));rewrite G,FLOOKUP_UPDATE;reflexivity.
- intro Ok;specialize(Room Ok);unfold word_mul in Room;rewrite w2n_n2w in Room;change(w2n(n2w 32:word 64)) with 32 in Room.
rewrite N.mod_small in Room by (change(w2n count<=1944059872) in Cap;change(w2n count*32<2^64);lia);rewrite N.mul_comm;exact Room.
Qed.
Import QSU QaC QaI.
Lemma same_count_field {F} (a b:state 64 F):
FLOOKUP(locals a)slot_key=FLOOKUP(locals b)slot_key ->eval a slot_count=eval b slot_count.
Proof. intro G;cbn [slot_count eval];rewrite G;reflexivity. Qed.
Lemma write_row_count {F} (s t:state 64 F) p i count:
has_word s(strlit "recs")p ->has_word s(strlit "i")i ->eval s slot_count=Some(ValWord count) ->
evaluate(finish_record,s)=(None,t) ->memory t(row_field p i)=panSem.Word count.
Proof.
intros P I Count E;destruct(normal_decl _ _ _ _ _ _ E) as (addr & last & A & Rest & ->).
change(eval s(indexed_address(strlit "recs")(strlit "i")24)=Some addr) in A;rewrite(indexed_eval _ _ _ _ _ _ P I) in A;injection A as <-.
destruct(seq_done _ _ _ _ Rest) as (u & W & T);destruct(seq_done _ _ _ _ T) as (v & X & Remaining).
destruct(seq_done _ _ _ _ Remaining) as (z & Y & End).
assert(Loc:forall key,FLOOKUP(locals v)key=FLOOKUP(locals(set_var(strlit "rec")(ValWord(indexed_word p i 24))s))key) by
(intro key;rewrite(proj1(store_keeps_bindings _ _ _ _ X)),(proj1(store_keeps_bindings _ _ _ _ W));reflexivity).
assert(Ptr:has_word v(strlit "rec")(indexed_word p i 24)) by (unfold has_word;rewrite Loc;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Value:eval v slot_count=Some(ValWord count)) by (rewrite(same_count_field v s ltac:(rewrite Loc;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity));exact Count).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ (n2w 16) Ptr) Value Y) as (_ & Write & _).
destruct(assignment_state _ _ _ _ End) as (new & _ & ->).
unfold indexed_word in Write;rewrite <-WORD_ADD_ASSOC in Write;exact Write.
Qed.
Theorem allocated_row_count {F} (s t:state 64 F) p i:
mapped s ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->evaluate(keys_bind,s)=(None,t) ->
exists count old next,eval s slot_count=Some(ValWord count) /\memory t(row_field p i)=panSem.Word count /\w2n count<=window_budget 16 /\
FLOOKUP(globals s)heap_key=Some(ValWord old) /\FLOOKUP(globals t)heap_key=Some(ValWord next) /\
w2n next<=w2n heap_limit /\(w2n old<=w2n heap_limit ->w2n old+32*w2n count<=w2n next).
Proof.
intros M P I E;destruct(keys_heap_debit _ _ M E) as (count & old & next & Count & Cap & At & Final & Limit & Debit).
exists count,old,next;split;[exact Count|split;[|auto]].
destruct(normal_bind _ _ _ _ _ _ _ E) as (args & pc & ls & sh & val & mid & last & _ & _ & _ & Body & ->).
rewrite keys_shape in Body;destruct(normal_decl _ _ _ _ _ _ Body) as (j & u & _ & More & ->).
destruct(seq_done _ _ _ _ More) as (z & Loop & End).
lazymatch type of Loop with evaluate(_,?st)=_=>set(start:=st) in * end.
assert(Same:forall k,k<>strlit "j" ->k<>strlit "keys" ->QaM.framed k copy_keys=true ->
FLOOKUP(locals z)k=FLOOKUP(locals s)k).
{ intros k J K Frame;rewrite(QaM.framed_sound k copy_keys Frame _ _ _ Loop Logic.I).
unfold start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;destruct(decide _);[congruence|];destruct(decide _);congruence. }
apply(write_row_count z u p i count);try exact End.
- unfold has_word;rewrite(Same (strlit "recs") ltac:(discriminate) ltac:(discriminate) eq_refl);exact P.
- unfold has_word;rewrite(Same (strlit "i") ltac:(discriminate) ltac:(discriminate) eq_refl);exact I.
- rewrite(same_count_field z s (Same slot_key ltac:(discriminate) ltac:(discriminate) eq_refl));exact Count.
Qed.
Import Qag9.
Example key_row_path:prefix_target(binding_name "keys")[strlit "recs";strlit "i"] access_outer=Some keys_bind.
Proof. reflexivity. Qed.
Theorem decoded_row_allocation {F} (s t:state 64 F) p i:
mapped s ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->evaluate(access_outer,s)=(None,t) ->
exists at_keys count old next,caller_path(binding_name "keys")keys_bind at_keys access_outer s /\
eval at_keys slot_count=Some(ValWord count) /\memory t(row_field p i)=panSem.Word count /\
w2n count<=window_budget 16 /\FLOOKUP(globals at_keys)heap_key=Some(ValWord old) /\FLOOKUP(globals t)heap_key=Some(ValWord next) /\
w2n next<=w2n heap_limit /\(w2n old<=w2n heap_limit ->w2n old+32*w2n count<=w2n next).
Proof.
intros M P I E;destruct(normal_prefix_path _ _ _ _ key_row_path _ _ _ _ (reached_root _ s) E) as (k & last & Path & R & Slots & Body).
assert(Mk:mapped k) by (split;[rewrite(reached_code _ _ _ _ R);apply M|rewrite(reached_domain _ _ _ _ R);apply M]).
assert(Pk:has_word k(strlit "recs")p) by (unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact P).
assert(Ik:has_word k(strlit "i")i) by (unfold has_word;rewrite(Slots _ (or_intror(or_introl eq_refl)));exact I).
destruct(allocated_row_count _ _ _ _ Mk Pk Ik Body) as (count & old & next & Count & Cell & Bound & At & End & Limit & Debit).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body) as (exit & Exit & MG);rewrite E in Exit;injection Exit as <-.
pose proof(f_equal fst MG) as Mem;change(memory t=memory last) in Mem.
pose proof(f_equal snd MG) as G;change(globals t=globals last) in G.
exists k,count,old,next;rewrite Mem,G;repeat split;try assumption.
Qed.
End Q3b.

Module Qb0l.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import QSU.
Definition init_cap n:=2*((n+31)/32).
Lemma init_from_length {F} (s:state 64 F) n v:
has_word s(strlit "data_n")n ->w2n n<=window_budget 1 ->eval s init_expr=Some v ->
exists w,v=ValWord w /\w2n w=init_cap(w2n n).
Proof.
intros Nn Cap V;cbn [init_expr eval OPT_MMAP option.OPTION_BIND] in V;rewrite(increment_eval _ _ _ _ Nn) in V.
change(Some(ValWord(n2w 2*word_lsr (n+n2w 31) 5)%w)=Some v) in V;injection V as <-.
eexists;split;[reflexivity|];unfold word_mul;rewrite w2n_n2w,w2n_lsr,frame_slot_offset.
- change((2*((w2n n+31)/32)) mod (2^64)=2*((w2n n+31)/32));apply N.mod_small;change(w2n n<=31104957929) in Cap;lia.
- change(w2n n<=31104957929) in Cap;change(w2n n+31<2^64);lia.
Qed.
Lemma init_priced {F} (s t:state 64 F) n:
has_word s(strlit "data_n")n ->w2n n<=window_budget 1 ->has_word s init_code(n2w 0) ->
evaluate(recipient_choice,s)=(None,t) ->exists i,has_word t init_code i /\ w2n i<=init_cap(w2n n).
Proof.
intros Nn Cap Zero E.
change(evaluate(If recipient_test (Seq(Assign Local recipient(Const(n2w 12000)))(Assign Local init_code init_expr)) transfer_choice,s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s _) as [[[w]| |]|];try discriminate E;destruct(negb _) in E.
- destruct(seq_done _ _ _ _ E) as (m & A & B).
assert(Nm:has_word m(strlit "data_n")n) by (unfold has_word;rewrite(QaM.framed_sound (strlit "data_n") (Assign Local recipient(Const(n2w 12000))) eq_refl _ _ _ A Logic.I);exact Nn).
destruct(assignment_state _ _ _ _ B) as (v & Val & ->).
destruct(init_from_length _ _ _ Nm Cap Val) as (i & -> & Cost).
exists i;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|lia].
- exists(n2w 0);split;[unfold has_word;rewrite(QaM.framed_sound init_code transfer_choice eq_refl _ _ _ E Logic.I);exact Zero|apply N.le_0_l].
Qed.
Definition dkey:=strlit "data_cost".
Definition nkey:=strlit "data_n".
Definition price_keys:=[recipient;init_code;dkey;nkey].
Definition segment_prices {F} (s:state 64 F) n d r i:=
has_word s nkey n /\has_word s dkey d /\has_word s recipient r /\has_word s init_code i /\
w2n n<=window_budget 1 /\w2n d<=16*w2n n /\w2n r<=12000 /\w2n i<=init_cap(w2n n).


Example data_recipient_path:prefix_target(decl_name "recipient_regular_gas")[nkey;dkey;tx_key] data_tail=Some recipient_site.
Proof. reflexivity. Qed.
Local Lemma read_segment {F} mark p q (s t u last:state 64 F) ret:
code s=guest_table ->code u=guest_table ->read_only intrinsic_reads p=true ->read_only intrinsic_reads q=true ->
caller_path mark q u p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
evaluate(q,u)=(Some(panSem.Return ret),last) ->memory_globals u=memory_globals s.
Proof.
intros C Cu P Q Path E Tail;destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Tail) as (z & Z & Same);rewrite E in Z;injection Z as <-.
assert(Env:@read_env F intrinsic_reads) by exact(fold_property read_grant (@read_env F) (@read_grant_sound F) _ _ (@no_reads_sound F)).
rewrite <-(read_only_sound _ Env q Q _ _ _ Cu Tail),<-Same;exact(read_only_sound _ Env p P _ _ _ C E).
Qed.
Theorem calldata_recipient_segment {F} (s t:state 64 F) ret:
mapped s ->evaluate(intrinsic_body,s)=(Some(panSem.Return ret),t) ->
exists after last n d r i,reached intrinsic_body s recipient_tail after /\evaluate(recipient_tail,after)=(Some(panSem.Return ret),last) /\FLOOKUP(locals after)tx_key=FLOOKUP(locals s)tx_key /\memory_globals after=memory_globals s /\segment_prices after n d r i.
Proof.
intros M Run;destruct(priced_data_tail _ _ _ M Run) as (a & z & d & n & R & A & TxA & MemA & Nn & Cap & D & Cost).
destruct(checked_prefix_path _ _ _ _ data_recipient_path _ _ _ _ _ R A) as (entry & fin & Path & At & Slots & Site).
destruct(returned_decl _ _ _ _ _ _ _ Site) as (v & mid & [= <-] & B & _).
destruct(returned_decl _ _ _ _ _ _ _ B) as (v & last & [= <-] & Body & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st) in * end.
destruct(returning_sequence recipient_choice recipient_tail start last ret eq_refl Body) as (after & Charge & Tail).
assert(R0:has_word start recipient(n2w 0)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I0:has_word start init_code(n2w 0)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(N0:has_word start nkey n) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;rewrite(Slots nkey (or_introl eq_refl));exact Nn).
assert(D0:has_word start dkey d) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;rewrite(Slots dkey (or_intror(or_introl eq_refl)));exact D).
destruct(recipient_priced _ _ R0 I0 Charge) as (r & _i & Rec & _ & Small & _).
destruct(init_priced _ _ _ N0 Cap I0 Charge) as (i & Init & Ceil).
exists after,last,n,d,r,i;split.
- eapply reached_child;[|apply seq_right_run,Charge].
eapply reached_child;[|apply (dec_run _ One (Const(n2w 0)) _ _ (ValWord(n2w 0)));reflexivity].
eapply reached_child;[exact At|apply (dec_run _ One (Const(n2w 0)) _ _ (ValWord(n2w 0)));reflexivity].
- split;[exact Tail|].
split;[unfold start in *;rewrite(QaM.framed_sound tx_key recipient_choice eq_refl _ _ _ Charge Logic.I);cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,(Slots tx_key (or_intror(or_intror(or_introl eq_refl))));exact TxA|].
assert(Ca:code a=guest_table) by (rewrite(reached_code _ _ _ _ R);exact(proj1 M)).
assert(Ce:code entry=guest_table) by (rewrite(reached_code _ _ _ _ At);exact(proj1 M)).
pose proof(read_segment _ data_tail recipient_site a z entry fin ret Ca Ce ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Path A Site) as MemE.
assert(Env:@read_env F intrinsic_reads) by exact(fold_property read_grant (@read_env F) (@read_grant_sound F) _ _ (@no_reads_sound F)).
split;[rewrite(read_only_sound _ Env recipient_choice ltac:(vm_compute;reflexivity) start after _ Ce Charge);exact(eq_trans MemE MemA)|].
unfold segment_prices,has_word;
rewrite(QaM.framed_sound nkey recipient_choice eq_refl _ _ _ Charge Logic.I),(QaM.framed_sound dkey recipient_choice eq_refl _ _ _ Charge Logic.I);repeat split;assumption.
Qed.
Definition gas_keys:=tx_key::price_keys.
Example fees_after_recipient:prefix_target fee_mark gas_keys recipient_tail=Some auth_path.
Proof. reflexivity. Qed.
End Qb0l.

Module Q50.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Definition heap_at {F} (s:state 64 F) p:=FLOOKUP(globals s)heap_key=Some(ValWord p) /\w2n p<=w2n heap_limit.
Definition heap_grows {F} (s t:state 64 F):=forall p,heap_at s p ->exists q,heap_at t q /\w2n p<=w2n q.
Lemma heap_kept {F} (s t:state 64 F):FLOOKUP(globals t)heap_key=FLOOKUP(globals s)heap_key ->heap_grows s t.
Proof. intros G p (P & Limit);exists p;split;[split;[rewrite G;exact P|exact Limit]|lia]. Qed.
Lemma heap_grows_trans {F} (s u t:state 64 F):heap_grows s u ->heap_grows u t ->heap_grows s t.
Proof. intros A B p P;destruct(A _ P) as (q & Q & L);destruct(B _ Q) as (r & R & H);exists r;split;[exact R|lia]. Qed.
Definition slices_tail:=match function_body guestFn_rlp_list_to_slices with DecCall _ _ _ _ (DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition slice_readers:=check_name heap_key heap_readers (strlit "rlp_item_total_unchecked").
Lemma slices_heap_grows {F} (s t:state 64 F) ret:code s=guest_table ->
evaluate(function_body guestFn_rlp_list_to_slices,s)=(Some(panSem.Return ret),t) ->heap_grows s t.
Proof.
intros C E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & v & mid & last & Args & L & Call & Body & ->).
assert(Keep:enabled heap_readers(strlit "rlp_list_count")=true) by (vm_compute;reflexivity).
rewrite C in L;pose proof(heap_readers_sound _ Keep _ _ _ _ L (set_locals ls(dec_clock s)) mid _ C Call) as G.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Cb:code bound=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call) C).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as (argv & pc' & ls' & sh' & result & done_ & finish & Args' & L' & Alloc & Tail & ->).
cbn [OPT_MMAP eval] in Args';unfold bound in Args';cbn [set_var set_locals locals] in Args';rewrite FLOOKUP_UPDATE in Args';destruct v as [[w]| |];try discriminate Args';injection Args' as <-.
unfold lookup_code in L';rewrite Cb,alloc_lookup_fields in L';destruct(_ && _)%bool in L';[injection L' as <- <- <-|discriminate L'].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(child:=st) in * end.
assert(Size:has_word child(strlit "n")(w*n2w 16)%w) by (unfold child,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return child done_ _ _ Cb Size Alloc) as (old & Read & Room & Lim & Val & Mem & Saved).
lazymatch type of Tail with evaluate(_,?st)=_=>set(post:=st) in * end.
assert(Env:@global_env heap_key F (enabled slice_readers)) by (apply check_name_sound,heap_readers_sound).
pose proof(full_globals_sound heap_key _ Env slices_tail ltac:(vm_compute;reflexivity) post finish _ (eq_trans(evaluate_code_invariant _ _ _ _ Alloc) Cb) Tail) as Finish.
intros p (Hp & Ok);change(FLOOKUP(globals mid)heap_key=Some(ValWord old)) in Read.
change(FLOOKUP(globals mid)heap_key=FLOOKUP(globals s)heap_key) in G;rewrite G,Hp in Read;injection Read as <-.
exists(heap_next p(w*n2w 16)%w);split;[split;[|exact Lim]|specialize(Room Ok);lia].
change(FLOOKUP(globals finish)heap_key=Some(ValWord(heap_next p(w*n2w 16)%w)));rewrite Finish.
change(FLOOKUP(globals done_)heap_key=Some(ValWord(heap_next p(w*n2w 16)%w)));rewrite Saved,FLOOKUP_UPDATE;reflexivity.
Qed.
Definition row_readers:=check_name heap_key heap_readers (strlit "tx_list_item").
Definition slices_name:=strlit "rlp_list_to_slices".
Fixpoint heap_prefix (mark:prog 64->bool) (p:prog 64):bool:=
if mark p then true else match p with
|Dec _ _ _ q=>heap_prefix mark q
|Seq a b=>call_global_check heap_key(enabled row_readers)a && heap_prefix mark b
|DecCall _ _ f _ q=>(bool_decide(f=slices_name) || enabled row_readers f) && heap_prefix mark q
|_=>false end.
Lemma heap_prefix_sound {F} mark q (v:state 64 F) p s:caller_path mark q v p s ->
heap_prefix mark p=true ->code s=guest_table ->heap_grows s v.
Proof.
intro Path;induction Path;intros Hcheck C.
- apply heap_kept;reflexivity.
- cbn [heap_prefix] in Hcheck;rewrite H in Hcheck;exact(IHPath Hcheck C).
- cbn [heap_prefix] in Hcheck;rewrite H in Hcheck;apply Bool.andb_true_iff in Hcheck as [Safe Rest].
eapply heap_grows_trans;[apply heap_kept;exact(full_globals_sound heap_key _ (check_name_sound _ _ _ (@heap_readers_sound F)) a Safe s mid _ C H0)|].
exact(IHPath Rest (eq_trans(evaluate_code_invariant _ _ _ _ H0) C)).
- cbn [heap_prefix] in Hcheck;rewrite H in Hcheck;apply Bool.andb_true_iff in Hcheck as [Safe Rest].
destruct H0 as (vs & A & L & Clock).
assert(Grow:heap_grows s mid).
{ apply Bool.orb_true_iff in Safe as [Is|Keep].
- apply bool_decide_spec in Is;subst f.
assert(Fn:FLOOKUP guest_table slices_name=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->.
exact(slices_heap_grows (set_locals ls(dec_clock s)) mid _ C H1).
- rewrite C in L;apply heap_kept.
exact(check_name_sound _ _ _ (@heap_readers_sound F) _ Keep _ _ _ _ L (set_locals ls(dec_clock s)) mid _ C H1). }
eapply heap_grows_trans;[exact Grow|exact(IHPath Rest (eq_trans(evaluate_code_invariant _ _ _ _ H1) C))].
Qed.
Example decoded_row_grows:heap_prefix(binding_name "keys")access_outer=true.
Proof. vm_compute;reflexivity. Qed.
Theorem row_key_debit {F} (s t:state 64 F) p i hp:
mapped s ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->heap_at s hp ->
evaluate(access_outer,s)=(None,t) ->exists count next,
memory t(QSU.row_field p i)=panSem.Word count /\heap_at t next /\w2n hp+32*w2n count<=w2n next.
Proof.
intros M P I Heap E;destruct(decoded_row_allocation _ _ _ _ M P I E) as (k & count & old & next & Path & Read & Cell & Size & At & End & Limit & Debit).
destruct(heap_prefix_sound _ _ _ _ _ Path decoded_row_grows (proj1 M) hp Heap) as (q & (Q & Good) & Lower).
rewrite At in Q;injection Q as <-;specialize(Debit Good).
exists count,next;split;[exact Cell|split;[split;assumption|lia]].
Qed.
Import QSU Qau.
Inductive decoded_rows {F} (p:word 64):state 64 F ->word 64->list N->state 64 F->Prop:=
|rows_done s i:decoded_rows p s i [] s
|row_written s i u w rest t:evaluate(access_outer,dec_clock s)=(None,u) ->
memory u(row_field p i)=panSem.Word w ->
decoded_rows p u (i+n2w 1)%w rest t ->decoded_rows p s i (w2n w::rest)t.
Theorem decoded_keys_budget {F} (s t:state 64 F) p i hp:
mapped s ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->heap_at s hp ->forall n,eval s list_count_expr=Some(ValWord n) ->w2n i<=w2n n ->
evaluate(While list_guard access_outer,s)=(None,t) ->
exists ws next,decoded_rows p s i ws t /\heap_at t next /\w2n hp+32*slots ws<=w2n next /\ w2n i+list.LENGTH ws=w2n n.
Proof.
remember(clock s) as fuel;revert s t i hp Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t i hp -> M P I Heap n Count Fits E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
assert(G:eval s list_guard=Some(ValWord(if w2n i <? w2n n then n2w 1 else n2w 0))) by (unfold list_guard;cbn [eval];rewrite I;fold(eval s list_count_expr);rewrite Count;cbn [ValWord asm.word_cmp];rewrite word_lo_w2n;reflexivity).
rewrite G in E;destruct(N.ltb_spec(w2n i)(w2n n)) as [Lt|Ge].
2:{ injection E as <-;exists [],hp;split;[constructor|split;[exact Heap|cbn [slots fold_right list.LENGTH];lia]]. }
destruct(clock s=?0) eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock;rewrite fix_clock_evaluate in E.
destruct(evaluate(access_outer,dec_clock s)) as [[r|] u] eqn:Step.
{ pose proof(ordinary_or_raise_sound access_outer eq_refl _ _ _ Step) as Flow;destruct r;contradiction || discriminate E. }
destruct(row_key_debit (dec_clock s) u p i hp M P I Heap Step) as (count & mid & W & Hm & Debit).
assert(Pu:has_word u(strlit "recs")p) by (unfold has_word;rewrite(QaM.framed_sound (strlit "recs") access_outer eq_refl _ _ _ Step Logic.I);exact P).
pose proof(nested_stride_sound (strlit "i") access_outer 1 eq_refl (dec_clock s) i I) as Next;rewrite Step in Next.
pose proof(evaluate_clock _ _ _ _ Step) as Cl;cbn [clock set_clock dec_clock] in Cl.
assert(Inc:w2n(i+n2w 1)%w=w2n i+1) by (apply frame_slot_offset;pose proof(w2n_lt n);lia).
assert(Cu:eval u list_count_expr=Some(ValWord n)) by (unfold list_count_expr in *;cbn [eval] in Count |- *;rewrite(QaM.framed_sound(strlit "lst") access_outer eq_refl _ _ _ Step Logic.I);exact Count).
destruct(IH (clock u) ltac:(lia) u t (i+n2w 1)%w mid eq_refl (mapped_preserved _ (dec_clock s) _ _ Step M) Pu Next Hm n Cu ltac:(lia) E) as (ws & fin & Rows & Hf & Total & Nr).
exists(w2n count::ws),fin;split;[eapply row_written;eassumption|split;[exact Hf|split;[change(w2n hp+32*(w2n count+slots ws)<=w2n fin);lia|cbn [list.LENGTH];lia]]].
Qed.
Definition access_decoder:=function_body guestFn_decode_access_list.
Definition access_loop:=While list_guard access_outer.



Inductive row_prefix {F}:state 64 F->word 64->state 64 F->word 64->Prop:=
|prefix_empty s i:row_prefix s i s i
|prefix_write s i u j v:row_prefix s i u j ->evaluate(access_outer,dec_clock u)=(None,v) ->
row_prefix s i v (j+n2w 1)%w.




Import Qb0l.
End Q50.

Module Q2C.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import Qci QdQ.
Import QZD Qcp QaC QY QhC QaA Qcs Qat Qgu QkS Qbs.
Import QQ Qg7 QaB QbQ QaZ Qbu Qb7 Qau.
Import Qag Qcc.
Section ReturningFrame.
Context {F:Type} (allow:mlstring->bool) (reject:exp 64->bool) (selected:panSem.v 64->Prop).
Hypothesis Env:@read_env F allow.
Hypothesis Reject:forall e,reject e=true ->forall (s:state 64 F) v,eval s e=Some v ->~selected v.
Fixpoint returning_frame (p:prog 64):bool:=
if read_only allow p then true else if all_returns reject p then true else
match p with Seq a b=>read_only allow a && returning_frame b
|Dec _ _ _ b=>returning_frame b|_=>false end.
Lemma returning_frame_sound p:returning_frame p=true ->forall (s t:state 64 F) v,code s=guest_table ->
evaluate(p,s)=(Some(panSem.Return v),t) ->selected v ->memory_globals t=memory_globals s.
Proof.
induction p;cbn [returning_frame];intros Check st fin val C Run Sel;
repeat match type of Check with context[if ?b then true else _]=>destruct b eqn:? in Check;
[solve [eapply read_only_sound;eassumption|exfalso;eapply(all_returns_sound reject (fun v=>~selected v) Reject);eassumption]|] end;
try discriminate Check.
- destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & u & _ & Body & ->);exact(IHp Check (set_var m v st) u val C Body Sel).
- apply Bool.andb_true_iff in Check as [A B];rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st)) as [[r|] u] eqn:L.
+ injection Run as -> ->;exact(read_only_sound _ Env _ A _ _ _ C L).
+ rewrite(IHp2 B _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ L) C) Run Sel);exact(read_only_sound _ Env _ A _ _ _ C L).
Qed.
End ReturningFrame.
Definition list_return (e:exp 64):=match e with panLang.RStruct(Const w::_)=>bool_decide(w=n2w 1)|_=>false end.


Example scalar_item_check:returning_frame rlp_length_env list_return (function_body guestFn_rlp_item)=true.
Proof. vm_compute;reflexivity. Qed.





Definition list_result (v:panSem.v 64):=exists tail,v=panSem.RStruct(ValWord(n2w 1)::tail).
Local Lemma list_return_tag {F} e:list_return e=true ->forall (s:state 64 F) v,eval s e=Some v ->list_result v.
Proof.
destruct e;try discriminate;destruct l as [|h tl];try discriminate;destruct h;try discriminate.
cbn [list_return];intro H;apply bool_decide_spec in H;subst;intros s v E.
cbn [eval OPT_MMAP option.OPTION_BIND] in E;destruct(OPT_MMAP(eval s)tl) as [vs|];[injection E as <-|discriminate E];exists vs;reflexivity.
Qed.
Lemma nonlist_item_preserves {F} (s t:state 64 F) v:
code s=guest_table ->evaluate(function_body guestFn_rlp_item,s)=(Some(panSem.Return v),t) ->
~list_result v ->memory_globals t=memory_globals s.
Proof. apply(returning_frame_sound rlp_length_env list_return (fun v=>~list_result v) rlp_length_read_only);[intros e Q u w V No;apply No;exact(list_return_tag _ Q u _ V)|exact scalar_item_check]. Qed.
Definition scalar_tail:=match function_body guestFn_tx_scalar_item with DecCall _ _ _ _ q=>q|_=>Skip end.
Lemma scalar_decoder_preserves {F} (s t:state 64 F) out:
code s=guest_table ->evaluate(function_body guestFn_tx_scalar_item,s)=(Some(panSem.Return out),t) ->memory_globals t=memory_globals s.
Proof.
intros C E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & z & u & Args & L & Call & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_item,Comb[One;One;One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->.
destruct(after_raise_guard _ _ _ _ _ _ _ Body) as (Guard & _).
assert(No:~list_result val).
{ intros(tail & ->);cbn [eval set_var set_locals locals] in Guard;rewrite FLOOKUP_UPDATE in Guard;destruct(decide(strlit "it"=strlit "it"));[|congruence].
assert(Len:(0 <? list.LENGTH(ValWord(n2w 1:word 64)::tail))=true) by (apply N.ltb_lt;unfold list.LENGTH;cbn [List.length];lia).
rewrite Len in Guard;discriminate Guard. }
pose proof(nonlist_item_preserves (set_locals ls(dec_clock s)) _ _ C Call No) as MG.
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st) in * end.
assert(Pure:read_only no_reads scalar_tail=true) by reflexivity.
pose proof(read_only_sound _ (@no_reads_sound F) _ Pure start u _ (eq_trans(evaluate_code_invariant _ _ _ _ Call) C) Body) as Finish.
exact(eq_trans Finish MG).
Qed.
End Q2C.

Module Q13.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Lemma descriptor_store_inside {F} (s t:state 64 F) arr i:
mapped s ->has_word s(strlit "arr")arr ->has_word s(strlit "i")i ->evaluate(slice_iteration,s)=(None,t) ->
sourceBase<=w2n(indexed_word arr i 16)<heapEnd.
Proof.
intros M A I E;destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & v & mid & last & _ & _ & Call & Write & _).
lazymatch type of Write with evaluate(_,?st)=_=>set(start:=st) in * end.
destruct(seq_done _ _ _ _ Write) as (u & First & _);destruct(stored_value _ _ _ _ First) as (value & V).
destruct(op_returns_word _ _ _ _ V) as (w & ->).
assert(Keep:forall k,k<>strlit "total" ->FLOOKUP(locals start)k=FLOOKUP(locals s)k) by
(intros k Ne;unfold start;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(A':has_word start(strlit "arr")arr) by (unfold has_word;rewrite Keep by discriminate;exact A).
assert(I':has_word start(strlit "i")i) by (unfold has_word;rewrite Keep by discriminate;exact I).
destruct(stored_word _ _ _ _ _ _ (indexed_eval _ _ _ _ _ 16 A' I') V First) as (Inside & _).
change(memaddrs mid(indexed_word arr i 16)) in Inside.
rewrite(proj1(evaluate_invariants _ _ _ _ Call)) in Inside;change(memaddrs s(indexed_word arr i 16)) in Inside;rewrite(proj2 M) in Inside.
destruct(ordinary_cell _ Inside);lia.
Qed.
Lemma slice_writes_limit {F} (s t:state 64 F) arr i count:
mapped s ->has_word s(strlit "arr")arr ->has_word s(strlit "i")i ->has_word s(strlit "count")count ->
evaluate(slices_loop,s)=(None,t) ->w2n count<=w2n i+arena_rank(indexed_word arr i 16)16.
Proof.
remember(clock s) as fuel;revert s t i Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t i -> M A I C E;unfold slices_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite C,I in E;cbn [ValWord asm.word_cmp] in E;rewrite word_lo_w2n in E.
destruct(N.ltb_spec(w2n i)(w2n count)) as [Lt|Ge];[|lia].
destruct(clock s=?0) eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock;rewrite fix_clock_evaluate in E.
destruct(evaluate(slice_iteration,dec_clock s)) as [[r|] u] eqn:Step.
{ pose proof(ordinary_code_sound slice_iteration eq_refl _ _ _ Step) as Flow;destruct r;contradiction || discriminate E. }
pose proof(descriptor_store_inside (dec_clock s) u arr i M A I Step) as Valid.
destruct(descriptor_step_write (dec_clock s) u arr i (proj1 M) A I Step) as (_ & Next & _).
assert(Au:has_word u(strlit "arr")arr) by (unfold has_word;rewrite(QaM.framed_sound (strlit "arr") slice_iteration eq_refl _ _ _ Step Logic.I);exact A).
assert(Cu:has_word u(strlit "count")count) by (unfold has_word;rewrite(QaM.framed_sound (strlit "count") slice_iteration eq_refl _ _ _ Step Logic.I);exact C).
pose proof(evaluate_clock _ _ _ _ Step) as Cl;cbn [clock set_clock dec_clock] in Cl.
pose proof(IH(clock u) ltac:(lia) u t _ eq_refl (mapped_preserved _ (dec_clock s) _ _ Step M) Au Next Cu E) as Bound.
rewrite indexed_addr_advance,N.mul_1_l in Bound;rewrite frame_slot_offset in Bound by (pose proof(w2n_lt count);lia).
pose proof(arena_rank_decreases (indexed_word arr i 16) 16 ltac:(split;reflexivity || discriminate) Valid);lia.
Qed.
Definition write_slices:=Seq slices_loop(panLang.Return(panLang.RStruct[loc "arr";loc "count"])).
Definition init_slices:=Dec(strlit "i")One(Const(n2w 0))(Dec(strlit "off")One(Const(n2w 0)) write_slices).
Example writes_path:prefix_target (decl_name "i") [] (function_body guestFn_rlp_list_to_slices)=Some init_slices.
Proof. reflexivity. Qed.
Lemma returned_slice_capacity {F} (s t:state 64 F) arr count:
mapped s ->evaluate(function_body guestFn_rlp_list_to_slices,s)=(Some(panSem.Return(panSem.RStruct[ValWord arr;ValWord count])),t) ->
w2n count<=window_budget 16.
Proof.
intros M E;destruct(checked_prefix _ _ _ _ writes_path _ _ _ _ _ (reached_root _ s) E) as (b & fin & R & _ & B).
destruct(returned_decl _ _ _ _ _ _ _ B) as (v & u & [= <-] & U & _).
destruct(returned_decl _ _ _ _ _ _ _ U) as (v & z & [= <-] & Both & _).
lazymatch type of Both with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(seq_return_after _ _ _ _ _ (while_without_return _ slice_iteration eq_refl) Both) as (last & Loop & Ret).
apply returned_expression in Ret;cbn [eval OPT_MMAP loc] in Ret.
destruct(FLOOKUP(locals last)(strlit "arr")) as [a|] eqn:A;[|discriminate Ret];destruct(FLOOKUP(locals last)(strlit "count")) as [n|] eqn:N;[|discriminate Ret];injection Ret as -> ->.
assert(Mb:mapped b) by (split;[rewrite(reached_code _ _ _ _ R);apply M|rewrite(reached_domain _ _ _ _ R);apply M]).
assert(I:has_word entry(strlit "i")(n2w 0)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite(QaM.framed_sound (strlit "arr") slices_loop eq_refl _ _ _ Loop Logic.I) in A.
rewrite(QaM.framed_sound (strlit "count") slices_loop eq_refl _ _ _ Loop Logic.I) in N.
pose proof(slice_writes_limit entry last arr (n2w 0) count Mb A I N Loop) as Bound.
change(w2n(n2w 0:word 64)) with 0 in Bound;rewrite N.add_0_l in Bound.
eapply N.le_trans;[exact Bound|];unfold arena_rank,window_budget;apply N.le_trans with ((heapEnd-sourceBase+(16-1))/16);[apply N.Div0.div_le_mono;lia|lia].
Qed.
Theorem bounded_slices_frame {F} (s t:state 64 F) hp fp sp out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(function_body guestFn_rlp_list_to_slices,s)=(Some(panSem.Return out),t) ->
exists count,out=panSem.RStruct[ValWord hp;ValWord count] /\w2n count<=window_budget 16 /\slices_frame s t hp fp sp(w2n count).
Proof.
intros M P O E;destruct(slices_return_frame _ _ _ _ _ _ M P O E) as (count & -> & Frame).
pose proof(returned_slice_capacity _ _ _ _ M E) as Size.
exists count;split;[reflexivity|split;[exact Size|apply Frame;change(w2n count<=1944059872) in Size;change(w2n count*16<2^64);lia]].
Qed.
End Q13.

Module QYF.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Lemma earlier_count_separate p j i off:
w2n j<w2n i ->w2n i<=window_budget 16 ->off<=16 ->
row_field p j<>(indexed_word p i 24+n2w off)%w.
Proof.
intros Lt Cap Off E;unfold row_field,indexed_word in E.
replace j with (n2w(w2n j):word 64) in E by apply n2w_w2n.
replace i with (n2w(w2n i):word 64) in E by apply n2w_w2n.
rewrite <-WORD_ADD_ASSOC,!word_mul_n2w,!word_add_n2w in E.
change(window_budget 16) with 1944059872 in Cap.
apply (proj1(offset_equal p (w2n j*24+16) (w2n i*24+off) ltac:(change(dimword 64) with (2^64);lia) ltac:(change(dimword 64) with (2^64);lia))) in E;lia.
Qed.
Lemma finish_record_outside {F} (s t:state 64 F) p i cell addr keys count:
has_word s(strlit "recs")p ->has_word s(strlit "i")i ->has_word s(strlit "addr")addr ->
has_word s(strlit "keys")keys ->eval s slot_count=Some(ValWord count) ->
(forall off,In off [0;8;16] ->cell<>(indexed_word p i 24+n2w off)%w) ->evaluate(finish_record,s)=(None,t) ->
memory t cell=memory s cell.
Proof.
intros P I Address Keys Count Sep E;destruct(normal_decl _ _ _ _ _ _ E) as (base & last & A & Rest & ->).
change(eval s(indexed_address(strlit "recs")(strlit "i")24)=Some base) in A;rewrite(indexed_eval _ _ _ _ _ _ P I) in A;injection A as <-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(start:=st) in * end.
destruct(seq_done _ _ _ _ Rest) as (u & First & T);destruct(seq_done _ _ _ _ T) as (v & Second & Remaining).
destruct(seq_done _ _ _ _ Remaining) as (z & Third & End).
assert(R:has_word start(strlit "rec")(indexed_word p i 24)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Addr:has_word start(strlit "addr")addr) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Address).
pose proof(proj1(store_keeps_bindings _ _ _ _ First)) as Lu;pose proof(proj1(store_keeps_bindings _ _ _ _ Second)) as Lv.
assert(Ru:has_word u(strlit "rec")(indexed_word p i 24)) by (unfold has_word;rewrite Lu;exact R).
assert(Rv:has_word v(strlit "rec")(indexed_word p i 24)) by (unfold has_word;rewrite Lv;exact Ru).
assert(K:has_word u(strlit "keys")keys) by (unfold has_word;rewrite Lu;unfold start;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Keys).
assert(Ct:eval v slot_count=Some(ValWord count)) by (rewrite(same_count_field v s ltac:(rewrite Lv,Lu;unfold start;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity));exact Count).
destruct(stored_word _ _ _ (loc "addr") _ addr (increment_eval _ _ _ (n2w 0) R) Addr First) as (_ & _ & F0).
destruct(stored_word _ _ _ (loc "keys") _ keys (increment_eval _ _ _ (n2w 8) Ru) K Second) as (_ & _ & F8).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ (n2w 16) Rv) Ct Third) as (_ & _ & F16).
destruct(assignment_state _ _ _ _ End) as (new & _ & ->).
change(memory z cell=memory start cell).
rewrite F16,F8,F0;try reflexivity;apply Sep;cbn;auto.
Qed.


Theorem fixed_bytes_frame {F} (s t:state 64 F) out:
code s=guest_table ->evaluate(function_body guestFn_tx_fixed_bytes,s)=(Some(panSem.Return out),t) ->memory_globals t=memory_globals s.
Proof.
intros C E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & z & u & Args & L & Call & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_item,Comb[One;One;One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->.
destruct(after_raise_guard _ _ _ _ _ _ _ Body) as (Guard & _).
assert(No:~list_result val).
{ intros(tail & ->);cbn [eval set_var set_locals locals] in Guard;rewrite FLOOKUP_UPDATE in Guard;destruct(decide(strlit "it"=strlit "it"));[|congruence].
assert(Len:(0 <? list.LENGTH(ValWord(n2w 1:word 64)::tail))=true) by (apply N.ltb_lt;unfold list.LENGTH;cbn [List.length];lia).
rewrite Len in Guard;discriminate Guard. }
pose proof(nonlist_item_preserves (set_locals ls(dec_clock s)) z _ C Call No) as Pure.
lazymatch type of Body with evaluate(?p,?st)=_=>pose proof(read_only_sound _ (@no_reads_sound F) p eq_refl st u _ (eq_trans(evaluate_code_invariant _ _ _ _ Call) C) Body) as Tail end.
exact(eq_trans Tail Pure).
Qed.
Import QlC Qau Qa8.
Lemma copied_key_preserves {F} (s t:state 64 F) keys j a:
code s=guest_table ->has_word s(strlit "keys")keys ->has_word s(strlit "j")j ->
w2n keys+32*w2n j+32<=dimword 64 ->w2n a+8<=w2n keys ->
evaluate(access_inner,s)=(None,t) ->memory t a=memory s a.
Proof.
intros C Keys J Room Below E;destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & mid & last & _ & L & Call & Body & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C fixed_bytes_lookup L) as ->.
pose proof(fixed_bytes_frame (set_locals ls(dec_clock s)) _ _ C Call) as Data.
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st) in * end.
destruct(seq_done _ _ _ _ Body) as (u & Copy & Advance);destruct(assignment_state _ _ _ _ Advance) as (x & _ & ->).
assert(K:has_word start(strlit "keys")keys) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Keys).
assert(I:has_word start(strlit "j")j) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact J).
assert(S:FLOOKUP(locals start)(strlit "k")=Some val) by (unfold start;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(ordinary_call_exit _ _ _ _ _ Copy Logic.I) as (args & fn & params & sh & rv & fin & Args & Look & Run & _ & ->).
change(OPT_MMAP(eval start)[indexed_address(strlit "keys")(strlit "j")32;loc "k";Const(n2w 32)]=Some args) in Args.
cbn [OPT_MMAP eval loc] in Args;rewrite(indexed_eval _ _ _ _ _ 32 K I),S in Args;injection Args as <-.
assert(Cs:code start=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call) C).
assert(D:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cs,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(child:=st) in * end.
assert(Dst:has_word child(strlit "dst")(indexed_word keys j 32)) by (unfold child,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(N:has_word child(strlit "n")(n2w 32)) by (unfold child,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Addr:w2n(indexed_word keys j 32)=w2n keys+32*w2n j).
{ unfold indexed_word,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 32:word 64)) with 32;rewrite (N.mod_small(w2n j*32)) by lia;rewrite N.mod_small by lia;lia. }
pose proof(copied_range child fin _ 32 rv Dst N ltac:(vm_compute;reflexivity) ltac:(rewrite Addr;lia) Run a ltac:(left;rewrite Addr;lia)) as Clean.
exact(eq_trans Clean (f_equal(fun mg=>fst mg a)Data)).
Qed.
Theorem key_loop_preserves {F} (s t:state 64 F) keys j count a:
code s=guest_table ->has_word s(strlit "keys")keys ->has_word s(strlit "j")j ->
eval s slot_count=Some(ValWord count) ->w2n keys+32*w2n count<=dimword 64 ->
w2n a+8<=w2n keys ->evaluate(copy_keys,s)=(None,t) ->memory t a=memory s a.
Proof.
remember(clock s) as fuel;revert s t j Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t j -> C K J Count Room Below E;unfold copy_keys in E;rewrite evaluate_eqn in E;cbn [evaluate_body loc eval] in E;rewrite J in E;fold(eval s slot_count) in E;rewrite Count in E.
cbn [ValWord asm.word_cmp] in E;rewrite word_lo_w2n in E;destruct(N.ltb_spec(w2n j)(w2n count)) as [Lt|Ge];[|injection E as <-;reflexivity].
destruct(clock s=?0) eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock;rewrite fix_clock_evaluate in E.
destruct(evaluate(access_inner,dec_clock s)) as [[res|] u] eqn:Step.
{ pose proof(ordinary_or_raise_sound access_inner eq_refl _ _ _ Step) as Flow;destruct res;contradiction || discriminate E. }
pose proof(copied_key_preserves (dec_clock s) u keys j a C K J ltac:(lia) Below Step) as Here.
pose proof(nested_stride_sound (strlit "j") access_inner 1 eq_refl (dec_clock s) j J) as Next;rewrite Step in Next.
assert(Ku:has_word u(strlit "keys")keys) by (unfold has_word;rewrite(QaM.framed_sound (strlit "keys") access_inner eq_refl _ _ _ Step Logic.I);exact K).
assert(Cu:eval u slot_count=Some(ValWord count)) by (rewrite(same_count_field u (dec_clock s) (QaM.framed_sound slot_key access_inner eq_refl _ _ _ Step Logic.I));exact Count).
pose proof(evaluate_clock _ _ _ _ Step) as Used;cbn [clock set_clock dec_clock] in Used.
exact(eq_trans(IH(clock u) ltac:(lia) u t _ eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Step) C) Ku Next Cu Room Below E) Here).
Qed.
Theorem allocated_keys_outside {F} (s t:state 64 F) p i cell addr hp:
mapped s ->heap_at s hp ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->has_word s(strlit "addr")addr ->
(forall off,In off [0;8;16] ->cell<>(indexed_word p i 24+n2w off)%w) ->w2n cell+8<=w2n hp ->
evaluate(keys_bind,s)=(None,t) ->memory t cell=memory s cell.
Proof.
intros M (Hp & Good) P I Address Sep Below E.
destruct(keys_heap_debit _ _ M E) as (count & old & next & Count & SizeCap & At & End & Limit & Debit).
rewrite Hp in At;injection At as <-;specialize(Debit Good).
assert(Room:w2n hp+32*w2n count<=dimword 64) by (pose proof(w2n_lt next);lia).
destruct(normal_bind _ _ _ _ _ _ _ E) as (args & pc & ls & sh & val & mid & last & Args & Look & Call & Body & ->).
change(OPT_MMAP(eval s)[Panop Mul[slot_count;Const(n2w 32)]]=Some args) in Args;cbn [OPT_MMAP eval] in Args;rewrite Count in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(child:=st) in * end.
assert(Size:has_word child(strlit "n")(count*n2w 32)%w) by (unfold child,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return child mid _ _ (proj1 M) Size Call) as (base & Read & _ & _ & -> & Mem & _).
change(FLOOKUP(globals s)heap_key=Some(ValWord base)) in Read;rewrite Hp in Read;injection Read as <-.
rewrite keys_shape in Body;destruct(normal_decl _ _ _ _ _ _ Body) as (v & u & [= <-] & Both & ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(start:=st) in * end.
destruct(seq_done _ _ _ _ Both) as (z & Loop & Finish).
assert(J0:has_word start(strlit "j")(n2w 0)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(K:has_word start(strlit "keys")hp) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Ns:eval start slot_count=Some(ValWord count)) by (rewrite(same_count_field start s ltac:(unfold start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity));exact Count).
pose proof(key_loop_preserves start z hp _ count _ (eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)) K J0 Ns Room Below Loop) as Clean.
assert(Kept:forall k,QaM.framed k copy_keys=true ->FLOOKUP(locals z)k=FLOOKUP(locals start)k) by (intros k Ok;exact(QaM.framed_sound k copy_keys Ok _ _ _ Loop Logic.I)).
change(memory u cell=memory s cell);rewrite(finish_record_outside z u p i cell addr hp count);try assumption.
- rewrite Clean;exact(f_equal(fun m=>m cell)Mem).
- unfold has_word;rewrite(Kept (strlit "recs") eq_refl);unfold start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P.
- unfold has_word;rewrite(Kept (strlit "i") eq_refl);unfold start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact I.
- unfold has_word;rewrite(Kept (strlit "addr") eq_refl);unfold start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Address.
- unfold has_word;rewrite(Kept (strlit "keys") eq_refl);exact K.
- rewrite(same_count_field z start (Kept slot_key eq_refl));exact Ns.
Qed.
End QYF.

Module Qk0.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Definition protected_transition {F} (s t:state 64 F) a:=forall hp fp sp,
arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->w2n a+8<=w2n hp ->
exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n hp<=w2n next /\memory t a=memory s a.
Lemma transitive_protection {F} (s u t:state 64 F) a:protected_transition s u a ->protected_transition u t a ->protected_transition s t a.
Proof.
intros A B hp fp sp Ptr Ok Low;destruct(A _ _ _ Ptr Ok Low) as (q & Q & O & Grow & Mem).
destruct(B _ _ _ Q O ltac:(lia)) as (r & R & O' & Grow' & Mem');exists r;split;[exact R|split;[exact O'|split;[lia|congruence]]].
Qed.
Local Lemma same_protection {F} (s t:state 64 F) a:memory_globals t=memory_globals s ->protected_transition s t a.
Proof.
intros G hp fp sp P O Low;unfold memory_globals in G;injection G as Mem G.
exists hp;split;[unfold arena_pointers;rewrite G;exact P|split;[exact O|split;[lia|rewrite Mem;reflexivity]]].
Qed.
Lemma list_item_frame {F}:@frame_call F (strlit "tx_list_item").
Proof.
apply(frame_entry _ [(strlit "arr",One);(strlit "i",One)] (function_body guestFn_tx_list_item) (Comb[One;One])).
- vm_compute;reflexivity.
- unfold function_body;cbn [guestFn_tx_list_item body];rlp_frame_effect (@item_framed F).
Qed.
Lemma fixed_item_frame {F}:@frame_call F (strlit "tx_fixed_bytes").
Proof.
apply(frame_entry _ [(strlit "arr",One);(strlit "i",One);(strlit "width",One)] (function_body guestFn_tx_fixed_bytes) One).
- exact fixed_bytes_lookup.
- unfold function_body;cbn [guestFn_tx_fixed_bytes body];rlp_frame_effect (@item_framed F).
Qed.
Definition prefix_callee f:=bool_decide(f=strlit "rlp_item" \/f=strlit "tx_fixed_bytes" \/f=strlit "tx_list_item" \/f=slices_name).
Lemma protected_callee {F} f (vs:list(panSem.v 64)) pc ls sh (s t:state 64 F) v a:
prefix_callee f=true ->lookup_code guest_table f vs=Some(pc,(ls,sh)) ->mapped s ->
evaluate(pc,s)=(Some(panSem.Return v),t) ->protected_transition s t a.
Proof.
intros Check L M E hp fp sp P O Low;unfold prefix_callee in Check;apply bool_decide_spec in Check.
destruct Check as [->|[->|[->| ->]]].
all:try solve [
assert(Pre:QpE.framed s s hp fp sp) by (split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]);
first [pose proof(item_framed _ _ _ _ L s s t hp fp sp v Pre E) as Fm|pose proof(fixed_item_frame _ _ _ _ L s s t hp fp sp v Pre E) as Fm|pose proof(list_item_frame _ _ _ _ L s s t hp fp sp v Pre E) as Fm];
destruct Fm as (_ & _ & Ptr & (_ & _ & Below) & _);exists hp;split;[exact Ptr|split;[exact O|split;[lia|apply Below;destruct O as (_ & H & H' & _);lia]]]].
assert(Fn:FLOOKUP guest_table slices_name=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One]))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
destruct(bounded_slices_frame _ _ _ _ _ _ M P O E) as (n & _ & Cap & Room & Ptr & Ord & (_ & _ & Below) & _).
eexists;split;[exact Ptr|split;[exact Ord|split;[lia|apply Below;lia]]].
Qed.
Fixpoint prefix_protects (mark:prog 64->bool) (p:prog 64):bool:=
if mark p then true else match p with
|Dec _ _ _ q=>prefix_protects mark q
|Seq a b=>read_only no_reads a && prefix_protects mark b
|DecCall _ _ f _ q=>prefix_callee f && prefix_protects mark q
|_=>false end.
Lemma checked_protection {F} mark q (v:state 64 F) p s a:caller_path mark q v p s ->
prefix_protects mark p=true ->mapped s ->protected_transition s v a.
Proof.
intro Path;induction Path;intros Check M.
- apply same_protection;reflexivity.
- cbn [prefix_protects] in Check;rewrite H in Check;exact(IHPath Check M).
- cbn [prefix_protects] in Check;rewrite H in Check;apply Bool.andb_true_iff in Check as (Safe & Rest).
apply(transitive_protection _ mid _ _);[apply same_protection;exact(read_only_sound _ (@no_reads_sound F) _ Safe _ _ _ (proj1 M) H0)|exact(IHPath Rest (mapped_preserved _ _ _ _ H0 M))].
- cbn [prefix_protects] in Check;rewrite H in Check;apply Bool.andb_true_iff in Check as (Safe & Rest).
destruct H0 as (vs & Args & L & Cl);rewrite(proj1 M) in L.
apply(transitive_protection _ mid _ _);[exact(protected_callee _ _ _ _ _ (set_locals ls(dec_clock s)) mid _ _ Safe L M H1)|exact(IHPath Rest (mapped_preserved _ (set_locals ls(dec_clock s)) _ _ H1 M))].
Qed.
Example key_prefix_frame:prefix_protects(binding_name "keys")access_outer=true.
Proof. reflexivity. Qed.
Fixpoint ends_with_word (mark:prog 64->bool) key known (p:prog 64):bool:=
if mark p then known else match p with
|Dec x sh _ q |DecCall x sh _ _ q=>ends_with_word mark key (if decide(x=key) then bool_decide(sh=One) else known) q
|Seq a b=>ends_with_word mark key (known && QaM.framed key a) b
|_=>false end.
Lemma path_word {F} mark key q (v:state 64 F) p s:caller_path mark q v p s ->
forall known,ends_with_word mark key known p=true ->(known=true ->exists w,has_word s key w) ->
exists w,has_word v key w.
Proof.
intro Path;induction Path;intros known Check Prev;cbn [ends_with_word] in Check.
- destruct q;cbn [ends_with_word] in Check;rewrite H in Check;apply Prev,Check.
- rewrite H in Check;eapply IHPath;[exact Check|];destruct(decide(k=key)) as [->|Ne].
+ intro Sh;apply bool_decide_spec in Sh;subst sh;destruct(shaped_one _ Sh) as (w & ->).
exists w;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+ intro Good;destruct(Prev Good) as (w & W);exists w;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact W.
- rewrite H in Check;eapply IHPath;[exact Check|];intro Both;apply Bool.andb_true_iff in Both as (Good & Frame).
destruct(Prev Good) as (w & W);exists w;unfold has_word;rewrite(QaM.framed_sound key a Frame _ _ _ H0 Logic.I);exact W.
- rewrite H in Check;eapply IHPath;[exact Check|];destruct(decide(k=key)) as [->|Ne].
+ intro Sh;apply bool_decide_spec in Sh;subst sh;destruct(shaped_one _ Sh) as (w & ->).
exists w;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+ intro Good;destruct(Prev Good) as (w & W);exists w;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact W.
Qed.
Example address_at_keys:ends_with_word(binding_name "keys")(strlit "addr")false access_outer=true.
Proof. change(bool_decide(One=One)=true);apply bool_decide_spec;reflexivity. Qed.
Import Qag9.
Theorem access_row_disjoint_cell {F} (s t:state 64 F) hp fp sp p i cell:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->
(forall off,In off [0;8;16] ->cell<>(indexed_word p i 24+n2w off)%w) ->w2n cell+8<=w2n hp ->
evaluate(access_outer,s)=(None,t) ->memory t cell=memory s cell.
Proof.
intros M Ptr O P I Sep Low E;destruct(normal_prefix_path _ _ _ _ key_row_path _ _ _ _ (reached_root _ s) E) as (k & last & Path & R & Slots & Body).
destruct(checked_protection _ _ _ _ _ _ Path key_prefix_frame M _ _ _ Ptr O Low) as (h & Pk & Ok & Grow & Clean).
destruct(path_word _ _ _ _ _ _ Path false address_at_keys ltac:(discriminate)) as (addr & Addr).
assert(Mk:mapped k) by (split;[rewrite(reached_code _ _ _ _ R);apply M|rewrite(reached_domain _ _ _ _ R);apply M]).
assert(Heap:heap_at k h) by (split;[apply Pk|exact(proj1(proj2 Ok))]).
assert(Pk':has_word k(strlit "recs")p) by (unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact P).
assert(Ik:has_word k(strlit "i")i) by (unfold has_word;rewrite(Slots _ (or_intror(or_introl eq_refl)));exact I).
pose proof(allocated_keys_outside k last p i cell addr h Mk Heap Pk' Ik Addr Sep ltac:(lia) Body) as Kept.
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body) as (end_ & Run & Mem);rewrite E in Run;injection Run as <-.
exact(eq_trans (f_equal(fun mg=>fst mg cell) Mem)(eq_trans Kept Clean)).
Qed.
Theorem access_row_keeps_earlier_count {F} (s t:state 64 F) hp fp sp p i j:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->
w2n j<w2n i ->w2n i<=window_budget 16 ->w2n(row_field p j)+8<=w2n hp ->
evaluate(access_outer,s)=(None,t) ->memory t(row_field p j)=memory s(row_field p j).
Proof.
intros M Ptr O P I Lt Cap Low E;apply(access_row_disjoint_cell _ _ _ _ _ _ _ _ M Ptr O P I);[|exact Low|exact E].
intros off [<-|[<-|[<-|[]]]];apply earlier_count_separate;assumption || discriminate || reflexivity.
Qed.
Import QcP.
Lemma copied_key_globals {F} (s t:state 64 F):code s=guest_table ->
evaluate(access_inner,s)=(None,t) ->globals t=globals s.
Proof.
intros C E;destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & mid & last & _ & L & Call & Body & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C fixed_bytes_lookup L) as ->.
pose proof(fixed_bytes_frame (set_locals ls(dec_clock s)) _ _ C Call) as Data.
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st) in * end.
destruct(seq_done _ _ _ _ Body) as (u & Copy & Advance);destruct(assignment_state _ _ _ _ Advance) as (x & _ & ->).
destruct(ordinary_call_exit _ _ _ _ _ Copy Logic.I) as (args & fn & params & sh & rv & fin & Args & Look & Run & _ & ->).
assert(Cs:code start=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call) C).
assert(D:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs D Look) as ->.
exact(eq_trans(memcpy_globals (set_locals params(dec_clock start)) fin _ Cs Run)(f_equal snd Data)).
Qed.
Lemma copied_loop_globals {F} (s t:state 64 F):code s=guest_table ->evaluate(copy_keys,s)=(None,t) ->globals t=globals s.
Proof.
remember(clock s) as fuel;revert s t Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t -> C E;unfold copy_keys in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s _) as [[[w]| |]|];try discriminate E;destruct(negb _) in E;[|injection E as <-;reflexivity].
destruct(clock s=?0) eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock;rewrite fix_clock_evaluate in E.
destruct(evaluate(access_inner,dec_clock s)) as [[res|] u] eqn:Step.
{ pose proof(ordinary_or_raise_sound access_inner eq_refl _ _ _ Step) as Flow;destruct res;contradiction || discriminate E. }
pose proof(evaluate_clock _ _ _ _ Step) as Used;cbn [clock set_clock dec_clock] in Used.
exact(eq_trans(IH(clock u) ltac:(lia) u t eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Step) C) E)(copied_key_globals (dec_clock s) _ C Step)).
Qed.
Lemma record_globals {F} (s t:state 64 F):evaluate(finish_record,s)=(None,t) ->globals t=globals s.
Proof.
intro E;destruct(normal_decl _ _ _ _ _ _ E) as (b & last & _ & Body & ->).
destruct(seq_done _ _ _ _ Body) as (u & A & T);destruct(seq_done _ _ _ _ T) as (v & B & Rest).
destruct(seq_done _ _ _ _ Rest) as (z & D & End);destruct(assignment_state _ _ _ _ End) as (w & _ & ->).
exact(eq_trans(proj2(store_keeps_bindings _ _ _ _ D))(eq_trans(proj2(store_keeps_bindings _ _ _ _ B))(proj2(store_keeps_bindings _ _ _ _ A)))).
Qed.
Lemma keys_arenas {F} (s t:state 64 F) hp fp sp:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->evaluate(keys_bind,s)=(None,t) ->
exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n hp<=w2n next.
Proof.
intros M P O E;destruct(normal_bind _ _ _ _ _ _ _ E) as (args & pc & ls & sh & val & mid & last & Args & Look & Call & Body & ->).
change(OPT_MMAP(eval s)[Panop Mul[slot_count;Const(n2w 32)]]=Some args) in Args;cbn [OPT_MMAP eval] in Args;destruct(eval s slot_count) as [[[count]| |]|];try discriminate Args;injection Args as <-.
rewrite(proj1 M) in Look.
destruct(alloc_array_call _ _ _ _ (dec_clock s) mid hp fp sp val (proj1 M) P O Look Call) as (-> & Room & Ptr & Ok & _).
rewrite keys_shape in Body;destruct(normal_decl _ _ _ _ _ _ Body) as (w & z & _ & Both & ->).
destruct(seq_done _ _ _ _ Both) as (u & Loop & Finish).
lazymatch type of Loop with evaluate(_,?st)=_=>pose proof(copied_loop_globals st u (eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)) Loop) as G end.
exists(heap_next hp(count*n2w 32)%w);split;[|split;[exact Ok|lia]].
change(arena_pointers z (heap_next hp(count*n2w 32)%w) fp sp);unfold arena_pointers;rewrite(record_globals _ _ Finish),G;exact Ptr.
Qed.
Lemma outer_arenas {F} (s t:state 64 F) hp fp sp:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->evaluate(access_outer,s)=(None,t) ->
exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n hp<=w2n next.
Proof.
intros M Ptr O E;destruct(normal_prefix_path _ _ _ _ key_row_path _ _ _ _ (reached_root _ s) E) as (k & last & Path & R & Slots & Body).
assert(Low:w2n(n2w 0:word 64)+8<=w2n hp) by (change(8<=w2n hp);pose proof(proj1 O) as H;unfold sourceBase in H;lia).
destruct(checked_protection _ _ _ _ _ (n2w 0) Path key_prefix_frame M _ _ _ Ptr O Low) as (h & Pk & Ok & Grow & _).
assert(Mk:mapped k) by (split;[rewrite(reached_code _ _ _ _ R);apply M|rewrite(reached_domain _ _ _ _ R);apply M]).
destruct(keys_arenas _ _ _ _ _ Mk Pk Ok Body) as (q & Q & Ord & Larger).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body) as (end_ & Run & Mem);rewrite E in Run;injection Run as <-.
exists q;split;[unfold arena_pointers;rewrite(f_equal snd Mem : globals t=globals last);exact Q|split;[exact Ord|lia]].
Qed.

 
Fixpoint stored_widths (m:word 64->word_lab 64) (p:word 64) (idx:N) (ws:list N):Prop:=
match ws with
| []=>True
| x::xs=>(exists w,m(row_field p(n2w idx))=panSem.Word w /\w2n w=x) /\stored_widths m p(idx+1)xs
end.
Theorem decoded_rows_contents {F} p (s t:state 64 F) i ws:
decoded_rows p s i ws t ->forall hp fp sp limit,
mapped s ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->
arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n i+list.LENGTH ws<=limit ->limit<=window_budget 16 ->
(forall j,w2n j<limit ->w2n(row_field p j)+8<=w2n hp) ->
stored_widths(memory t)p(w2n i)ws /\
(forall j,w2n j<w2n i ->memory t(row_field p j)=memory s(row_field p j)).
Proof.
intro History;induction History;intros hp fp sp limit M P I Ptr O Size Cap Region.
- split;[exact Logic.I|reflexivity].
- cbn [list.LENGTH] in Size.
assert(Small:window_budget 16<dimword 64) by (vm_compute;reflexivity).
assert(Inc:w2n(i+n2w 1)%w=w2n i+1) by (apply frame_slot_offset;lia).
destruct(outer_arenas(dec_clock s) _ _ _ _ M Ptr O H) as (next & At & Ord & Grow).
assert(Pu:has_word u(strlit "recs")p) by (unfold has_word;rewrite(QaM.framed_sound (strlit "recs") access_outer eq_refl _ _ _ H Logic.I);exact P).
pose proof(nested_stride_sound (strlit "i") access_outer 1 eq_refl (dec_clock s) i I) as Next;rewrite H in Next.
destruct(IHHistory next fp sp limit (mapped_preserved _ (dec_clock s) _ _ H M) Pu Next At Ord ltac:(lia) Cap ltac:(intros j J;specialize(Region j J);lia)) as (Tail & Earlier).
rewrite Inc in Tail,Earlier;split.
+ split;[exists w;rewrite n2w_w2n,(Earlier i ltac:(lia));auto|exact Tail].
+ intros j J;rewrite(Earlier j ltac:(lia));exact(access_row_keeps_earlier_count(dec_clock s) _ _ _ _ _ _ _ M Ptr O P I J ltac:(lia) (Region j ltac:(lia)) H).
Qed.

Lemma record_after_base p i off:
w2n p+w2n i*24+24<=dimword 64 ->off<24 ->
w2n(indexed_word p i 24+n2w off)%w=w2n p+w2n i*24+off.
Proof.
intros Room Small;assert(Prod:w2n(i*n2w 24)%w=w2n i*24) by
(unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 24:word 64)) with 24;apply N.mod_small;lia).
assert(Base:w2n(indexed_word p i 24)=w2n p+w2n i*24).
{ unfold indexed_word,word_add;rewrite w2n_n2w,Prod;apply N.mod_small;lia. }
rewrite frame_slot_offset by (rewrite Base;lia);rewrite Base;reflexivity.
Qed.
Theorem decoded_rows_prior_heap {F} p (s t:state 64 F) i ws:
decoded_rows p s i ws t ->forall hp fp sp limit,
mapped s ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->
arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n i+list.LENGTH ws<=limit ->w2n p+limit*24<=w2n hp ->
forall a,w2n a+8<=w2n p ->memory t a=memory s a.
Proof.
intro History;induction History;intros hp fp sp limit M P I Ptr O Size Region a Low;[reflexivity|].
cbn [list.LENGTH] in Size;pose proof(w2n_lt hp) as Fit.
assert(Inc:w2n(i+n2w 1)%w=w2n i+1) by (apply frame_slot_offset;lia).
destruct(outer_arenas(dec_clock s) _ _ _ _ M Ptr O H) as (next & At & Ord & Grow).
assert(Pu:has_word u(strlit "recs")p) by (unfold has_word;rewrite(QaM.framed_sound (strlit "recs") access_outer eq_refl _ _ _ H Logic.I);exact P).
pose proof(nested_stride_sound (strlit "i") access_outer 1 eq_refl (dec_clock s) i I) as Next;rewrite H in Next.
rewrite(IHHistory next fp sp limit (mapped_preserved _ (dec_clock s) _ _ H M) Pu Next At Ord ltac:(lia) ltac:(lia) a Low).
apply(access_row_disjoint_cell (dec_clock s) _ _ _ _ _ _ _ M Ptr O P I);[|lia|exact H].
intros off Off Eq;assert(Small:off<24) by (destruct Off as [<-|[<-|[<-|[]]]];lia).
pose proof(record_after_base p i off ltac:(lia) Small) as Addr;rewrite <-Eq in Addr;lia.
Qed.
End Qk0.

Module Q6o.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import Qci QdQ.
Import QZD Qcp QaC QY QhC QaA Qcs Qat Qgu QkS Qbs.
Import QQ Qg7 QaB QbQ QaZ Qbu Qb7 Qau.
Definition au_key:=strlit "au".
Definition tx_slot off:=increment(strlit "tx")(n2w off).
Definition result_store off idx:prog 64:=Store(tx_slot off)(RField idx(Var Local au_key)).
Definition advance_arg:prog 64:=Assign Local(strlit "k")(increment(strlit "k")(n2w 1)).
Definition store_result:=Seq(result_store 272 0)(Seq(result_store 280 1)advance_arg).
Definition read_au:=DecCall au_key (Comb[One;One])(strlit "decode_authorizations")
[RField 0(Var Local(strlit "aul"));RField 1(Var Local(strlit "aul"))] store_result.
Definition list_arm:=DecCall(strlit "aul")(Comb[One;One])(strlit "tx_list_item")
[Var Local(strlit "arr");Var Local(strlit "k")] read_au.
Definition tag_test:exp 64:=Cmp asm.Equal(Var Local(strlit "t"))(Const(n2w 4)).
Definition tagged_arm:=If tag_test list_arm Skip.
Definition mark_list (p:prog 64):=match p with Seq(If _ (DecCall key _ _ _ _) _) _=>bool_decide(key=strlit "aul")|_=>false end.
Definition rlp_decoder:=function_body guestFn_decode_transaction_rlp.
Definition signature_fields:=match prefix_target mark_list [] rlp_decoder with Some(Seq _ q)=>q|_=>Skip end.



Local Opaque evaluate guest_table signature_fields.
End Q6o.

Module QaG.
Import Base Classical.
Import words.
Import panSem.
Open Scope N_scope.

 
Definition word_heap := word 64 -> word_lab 64.
Definition footprint := word 64 -> Prop.
Definition disjoint_cells (a b:footprint) := forall x,a x ->b x ->False.
Record heap_assertion := {
cells : footprint;
holds : word_heap ->Prop;
holds_local : forall m m', (forall a,cells a ->m' a=m a) ->holds m ->holds m'
}.

Definition word_points_to (addr:word 64) (value:word_lab 64):heap_assertion.
Proof.
refine {|cells:=fun a=>a=addr;holds:=fun m=>m addr=value|}.
intros m m' Same H;rewrite(Same addr eq_refl);exact H.
Defined.

Definition separating_conjunction (p q:heap_assertion):heap_assertion.
Proof.
refine {|cells:=fun a=>cells p a \/ cells q a;
holds:=fun m=> disjoint_cells(cells p)(cells q) /\holds p m /\holds q m|}.
intros m m' Same (D & P & Q);split;[exact D|split].
- apply(holds_local p m m');[intros a H;apply Same;left;exact H|exact P].
- apply(holds_local q m m');[intros a H;apply Same;right;exact H|exact Q].
Defined.

Definition writes_within (w:footprint) (m m':word_heap):=forall a,~w a ->m' a=m a.
Lemma heap_frame (p:heap_assertion) w m m':
writes_within w m m' ->disjoint_cells(cells p)w ->holds p m ->holds p m'.
Proof. intros W D;apply holds_local;intros a Read;apply W;exact(D a Read). Qed.



Definition above_frontier (base:word 64):footprint:=fun a=>w2n base<w2n a+8.
Definition owned_below (p:heap_assertion)(base:word 64):=forall a,cells p a ->w2n a+8<=w2n base.
Lemma frame_below (p:heap_assertion) base m m':
(forall a,w2n a+8<=w2n base ->m' a=m a) ->owned_below p base ->holds p m ->holds p m'.
Proof.
intros W Below;apply(heap_frame p (above_frontier base) m m');[intros a H;apply W;unfold above_frontier in H;lia|].
intros a H;unfold above_frontier;specialize(Below a H);lia.
Qed.
End QaG.

Module Q5t.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Definition access_layout {F} (t:state 64 F) (initial fp sp p count:word 64) :=
exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n initial<=w2n p<=w2n next /\
forall j,w2n j<w2n count ->w2n p<=w2n(row_field p j) /\w2n(row_field p j)+8<=w2n next.

Lemma decoded_rows_arenas {F} p (s t:state 64 F) i ws:
decoded_rows p s i ws t ->forall hp fp sp,mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n hp<=w2n next.
Proof.
induction 1;intros hp fp sp M Ptr O;[exists hp;split;[exact Ptr|split;[exact O|lia]]|].
destruct(outer_arenas(dec_clock s) u hp fp sp M Ptr O H) as (q & Q & Ok & Grow).
destruct(IHdecoded_rows q fp sp (mapped_preserved _ (dec_clock s) _ _ H M) Q Ok) as (last & End & Good & G).
exists last;split;[assumption|split;[assumption|lia]].
Qed.
Import QaG.
Theorem decoded_access_frame {F} (s t:state 64 F) ret hp fp sp:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(access_decoder,s)=(Some(panSem.Return ret),t) ->
(forall frame,owned_below frame hp ->holds frame(memory s) ->holds frame(memory t)) /\
exists p count ws,ret=panSem.RStruct[ValWord p;ValWord count] /\
list.LENGTH ws=w2n count /\ slots ws<=92274688 /\ stored_widths(memory t)p 0 ws /\access_layout t hp fp sp p count.
Proof.
intros M P0 O0 E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & slices & mid & last & A & L & Call & Body & ->).
assert(Fn:FLOOKUP guest_table slices_name=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L) as ->.
destruct(bounded_slices_frame (set_locals ls(dec_clock s)) mid _ _ _ _ M P0 O0 Call) as (n & -> & Bnd & Start & At & Ord & (_ & _ & SlicesLow) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(C:code bound=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as (args & pc' & ls' & sh & array & allocated & last' & Args & Look & Alloc & Tail & ->).
change(OPT_MMAP(eval bound)[Panop Mul[list_count_expr;Const(n2w 24)]]=Some args) in Args;cbn [OPT_MMAP eval] in Args;destruct(eval bound list_count_expr) as [[[count]| |]|] eqn:Cnt;try discriminate Args;injection Args as <-.
assert(Eq:eval bound list_count_expr=Some(ValWord n)) by (unfold bound,list_count_expr;cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Cnt in Eq;injection Eq as <-.
rewrite C in Look;set(p:=heap_next hp(n2w(w2n count*16))) in *.
destruct(alloc_array_call _ _ _ _ (dec_clock bound) allocated p fp sp array C At Ord Look Alloc) as (-> & Room & Ptr & Ok & AllocMem).
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (v & end_ & [= <-] & B & ->).
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st) in * end.
change(evaluate(Seq access_loop decoder_return,entry)=(Some(panSem.Return ret),end_)) in B.
assert(No:@return_spec F (fun _=>False) access_loop) by (intros st fin val Q;exact(ordinary_or_raise_sound access_loop eq_refl _ _ _ Q)).
destruct(seq_return_after access_loop decoder_return entry end_ ret No B) as (finish & Loop & Done).
assert(P:has_word entry(strlit "recs")p) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I:has_word entry(strlit "i")(n2w 0)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Hp:heap_at entry(heap_next p(count*n2w 24)%w)) by (split;[apply Ptr|apply Ok]).
assert(MapB:mapped bound) by exact(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Call M).
assert(Map:mapped entry) by exact(mapped_preserved _ (set_locals ls'(dec_clock bound)) _ _ Alloc MapB).
assert(Ne:eval entry list_count_expr=Some(ValWord count)) by (unfold list_count_expr in *;unfold entry;cbn [eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt).
destruct(decoded_keys_budget entry finish _ _ _ Map P I Hp count Ne (N.le_0_l _) Loop) as (ws & q & Rows & (_ & Cap) & Paid & Length).
assert(Pf:has_word finish(strlit "recs")p) by (unfold has_word;rewrite(QaM.framed_sound (strlit "recs") access_loop eq_refl _ _ _ Loop Logic.I);exact P).
assert(Nf:eval finish list_count_expr=Some(ValWord count)).
{ unfold list_count_expr in *;cbn [eval] in Cnt |- *;rewrite(QaM.framed_sound (strlit "lst") access_loop eq_refl _ _ _ Loop Logic.I);unfold entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt. }
pose proof(returned_expression _ _ _ _ Done) as V;cbn [decoder_return eval OPT_MMAP] in V;fold(eval finish list_count_expr) in V;rewrite Pf,Nf in V;injection V as <-.
assert(Size:w2n(count*n2w 24)%w=w2n count*24).
{ unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n count*24<18446744073709551616);change(w2n count<=1944059872) in Bnd;lia. }
rewrite Size in Room.
assert(Exact:forall j,w2n j<w2n count ->w2n(row_field p j)=w2n p+w2n j*24+16).
{ intros j J;pose proof(w2n_lt (heap_next p(count*n2w 24)%w)) as Max.
assert(Idx:w2n(j*n2w 24)%w=w2n j*24) by (unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n j*24<dimword 64);lia).
pose proof(frame_slot_offset (j*n2w 24)%w 16 ltac:(rewrite Idx;lia)) as Offset.
unfold row_field,word_add at 1;rewrite w2n_n2w;fold ((j*n2w 24+n2w 16)%w:word 64).
rewrite N.mod_small by (rewrite Offset,Idx;lia);rewrite Offset,Idx;lia. }
assert(Region:forall j,w2n j<w2n count ->w2n(row_field p j)+8<=w2n(heap_next p(count*n2w 24)%w)) by (intros j J;rewrite Exact by assumption;lia).
pose proof(proj1(decoded_rows_contents _ _ _ _ _ Rows _ _ _ _ Map P I Ptr Ok ltac:(rewrite Length;apply N.le_refl) Bnd Region)) as Stored.
destruct(decoded_rows_arenas _ _ _ _ _ Rows _ _ _ Map Ptr Ok) as (last & Final & Ordered & Grow).
assert(Mem:memory_globals end_=memory_globals finish).
{ rewrite evaluate_eqn in Done;cbn [decoder_return evaluate_body] in Done;destruct(eval finish _) in Done;[|discriminate Done];destruct(_ <=? _) in Done;[injection Done as _ <-;reflexivity|discriminate Done]. }
split.
{ intros frame Below;apply(frame_below frame hp);[|exact Below].
intros a Low;change(memory end_ a=memory s a);rewrite(f_equal fst Mem:memory end_=memory finish).
rewrite(decoded_rows_prior_heap _ _ _ _ _ Rows _ _ _ (w2n count) Map P I Ptr Ok ltac:(rewrite Length;lia) Room a ltac:(lia)).
change(memory allocated a=memory s a);rewrite AllocMem;apply SlicesLow;lia. }
exists p,count,ws;split;[reflexivity|split;[exact Length|split;[change(w2n q<=2952790016) in Cap;lia|split;[change(stored_widths(memory end_)p 0 ws);rewrite(f_equal fst Mem : memory end_=memory finish);exact Stored|]]]].
exists last;split;[change(arena_pointers end_ last fp sp);unfold arena_pointers;rewrite(f_equal snd Mem : globals end_=globals finish);exact Final|].
split;[exact Ordered|split;[lia|intros j J;specialize(Region j J);rewrite(Exact _ J) in *;lia]].
Qed.
Theorem decoded_access_layout {F} (s t:state 64 F) ret hp fp sp:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(access_decoder,s)=(Some(panSem.Return ret),t) ->
exists p count ws,ret=panSem.RStruct[ValWord p;ValWord count] /\
list.LENGTH ws=w2n count /\ slots ws<=92274688 /\ stored_widths(memory t)p 0 ws /\access_layout t hp fp sp p count.
Proof. intros M P O E;exact(proj2(decoded_access_frame _ _ _ _ _ _ M P O E)). Qed.



Lemma read_stored_widths m m' p limit idx observed:
counted_rows m' p limit idx observed ->forall ws,
stored_widths m p idx ws ->idx+list.LENGTH ws=limit ->
(forall j,idx<=j<limit ->m'(row_field p(n2w j))=m(row_field p(n2w j))) ->
ws=observed.
Proof.
induction 1;intros widths Stored Len Same;destruct widths as [|x xs];cbn [list.LENGTH] in Len.
- reflexivity.
- lia.
- lia.
- destruct Stored as ((v & Cell & <-) & Tail).
rewrite(Same j ltac:(lia)),Cell in H1;injection H1 as <-.
f_equal;apply IHcounted_rows;[exact Tail|lia|intros;apply Same;lia].
Qed.




Import Qb0l.
End Q5t.

Module QaRp.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import Qci QdQ.
Import QZD Qcp QaC QY QhC QaA Qcs Qat Qgu QkS Qbs.
Import QQ Qg7 QaB QbQ QaZ Qbu Qb7 Qau.
Import Qag Qcc.
Import Q2C.
Local Lemma bswap_reader {F}: @read_env F (grant (strlit "bswap64") no_reads).
Proof.
apply grant_sound;[apply no_reads_sound|].
eapply (read_only_entry no_reads _ [(strlit "x",One)] (function_body guestFn_bswap64) One);
[vm_compute;reflexivity|apply no_reads_sound|reflexivity].
Qed.
Lemma u256_from_be_reader {F}: @preserves_call F (strlit "u256_from_be").
Proof.
eapply (read_only_entry (grant (strlit "bswap64") no_reads) _ [(strlit "p",One);(strlit "n",One)]
(function_body guestFn_u256_from_be) (Comb[One;One;One;One]));
[vm_compute;reflexivity|apply bswap_reader|vm_compute;reflexivity].
Qed.
Lemma tail_reader {F} (s t:state 64 F) fn es ret:
@preserves_call F fn -> code s=guest_table ->
evaluate(panLang.Call None fn es,s)=(Some(panSem.Return ret),t) ->memory_globals t=memory_globals s.
Proof.
intros Pure C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(OPT_MMAP _ _) as [vs|];[|discriminate E].
destruct(lookup_code _ _ _) as [[p [ls sh]]|] eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s))) as [[r|] u] eqn:Call;try destruct r;try discriminate E.
destruct(negb _) in E;[discriminate E|];injection E as _ <-.
rewrite C in L;exact(Pure _ _ _ _ L (set_locals ls(dec_clock s)) u _ C Call).
Qed.
Theorem signature_scalar_preserves {F} (s t:state 64 F) out:
code s=guest_table ->evaluate(function_body guestFn_tx_scalar_u256,s)=(Some(panSem.Return out),t) ->
memory_globals t=memory_globals s.
Proof.
intros C E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & z & u & Args & L & Call & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "tx_scalar_item")=Some([(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)],(function_body guestFn_tx_scalar_item,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->.
destruct(after_raise_guard _ _ _ _ _ _ _ Body) as (_ & Tail).
lazymatch type of Tail with evaluate(_,?st)=_=>set(start:=st) in * end.
pose proof(tail_reader start u _ _ _ u256_from_be_reader (eq_trans(evaluate_code_invariant _ _ _ _ Call) C) Tail) as Finish.
exact(eq_trans Finish (scalar_decoder_preserves (set_locals ls(dec_clock s)) z _ C Call)).
Qed.
End QaRp.

Module Q7b.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import Qci QdQ.
Import QZD Qcp QaC QY QhC QaA Qcs Qat Qgu QkS Qbs.
Import QQ Qg7 QaB QbQ QaZ Qbu Qb7 Qau.
Import Qag Qcc.
Import Q2C.
Import QaRp Q6o QbG Qa6.
Definition signature_call es:prog 64:=Call(Some(Some(Local,strlit "v"),None))(strlit "tx_scalar_u256")es.
Definition signature_write off:prog 64:=Store(tx_slot off)(Var Local(strlit "v")).
Lemma signature_value {F} es (s t:state 64 F) tx:
code s=guest_table ->has_word s(strlit "tx") tx ->evaluate(signature_call es,s)=(None,t) ->
has_word t(strlit "tx") tx /\ memory_globals t=memory_globals s /\
exists v,eval t (Var Local(strlit "v"))=Some v /\ list.LENGTH(flatten v)=4.
Proof.
intros C Tx E;unfold signature_call in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(OPT_MMAP _ _) as [vs|];[|discriminate E].
destruct(lookup_code _ _ _) as [[p [ls sh]]|] eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s))) as [[r|] u] eqn:Run;try destruct r;try discriminate E.
destruct(bool_decide(shape_of v=sh)) eqn:Sh;cbn in E;[|discriminate E].
destruct(is_valid_value _ _ _ _) eqn:Valid;[|discriminate E];injection E as <-.
assert(D:FLOOKUP guest_table(strlit "tx_scalar_u256")=Some([(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)],(function_body guestFn_tx_scalar_u256,Comb[One;One;One;One]))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
apply bool_decide_spec in Sh.
split;[unfold has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx|].
split;[exact(signature_scalar_preserves (set_locals ls(dec_clock s)) u v C Run)|].
exists v;split;[cbn [eval set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
rewrite length_flatten_eq_size_of_shape,Sh;[reflexivity|rewrite Sh;reflexivity].
Qed.
Lemma outside_words_miss tx off ws cell:
(forall d,off<=d<off+8*list.LENGTH ws ->cell<>(tx+n2w d)%w) ->
misses_words cell (tx+n2w off)%w ws.
Proof.
revert off;induction ws as [|w ws IH];intros off Outside;cbn [misses_words];[exact Logic.I|].
cbn [list.LENGTH] in Outside;split.
- first [apply Outside;lia|intro Eq;apply(Outside off ltac:(lia));symmetry;exact Eq].
- change(misses_words cell ((tx+n2w off)+n2w 8)%w ws).
rewrite <-WORD_ADD_ASSOC,word_add_n2w;apply IH;intros;apply Outside;lia.
Qed.
Lemma signature_row {F} es off tail (s t:state 64 F) tx ret cell:
(forall d,off<=d<off+32 ->cell<>(tx+n2w d)%w) ->code s=guest_table ->has_word s(strlit "tx")tx ->
evaluate(Seq(signature_call es)(Seq(signature_write off)tail),s)=(Some(panSem.Return ret),t) ->
exists u,code u=guest_table /\has_word u(strlit "tx")tx /\memory u cell=memory s cell /\evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros Outside C Tx E;destruct(returning_sequence (signature_call es) _ _ _ _ eq_refl E) as (a & Call & Rest).
destruct(returning_sequence (signature_write off) _ _ _ _ eq_refl Rest) as (u & Put & Tail).
destruct(signature_value _ _ _ _ C Tx Call) as (Ta & MG & val & V & Len).
exists u;split;[rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Call);exact C|].
split;[unfold has_word;rewrite(QaM.framed_sound (strlit "tx") (signature_write off) eq_refl _ _ _ Put Logic.I);exact Ta|].
split;[|exact Tail].
unfold signature_write,tx_slot in Put;rewrite evaluate_eqn in Put;cbn [evaluate_body] in Put;rewrite(increment_eval _ _ _ _ Ta),V in Put.
cbn [ValWord] in Put;destruct(mem_stores (tx+n2w off)%w (flatten val) (memaddrs a) (memory a)) as [m|] eqn:Write;[injection Put as <-|discriminate Put].
unfold gas_cell;cbn [set_memory memory];rewrite(misses_words_sound _ _ _ _ _ _ (outside_words_miss tx off (flatten val) cell ltac:(rewrite Len;exact Outside)) Write).
exact(f_equal (fun mg=>fst mg cell) MG).
Qed.
Definition signature_index i :exp 64:=match i with
|0=>Var Local(strlit "k")|_=>increment (strlit "k")(n2w i) end.
Definition signature_entry i off tail:=Seq(signature_call [Var Local(strlit "arr");signature_index i;Const(n2w 32)])
(Seq(signature_write off)tail).
Theorem signature_record_outside {F} (s t:state 64 F) tx ret cell:
(forall d,288<=d<384 ->cell<>(tx+n2w d)%w) ->
code s=guest_table ->has_word s(strlit "tx")tx ->
evaluate(signature_fields,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tx /\ memory t cell=memory s cell.
Proof.
intros Outside C Tx E.
change(evaluate(signature_entry 0 288(signature_entry 1 320(signature_entry 2 352
(panLang.Return(Var Local(strlit "tx"))))),s)=(Some(panSem.Return ret),t)) in E.
unfold signature_entry in E.
repeat lazymatch goal with
| H:evaluate(Seq(signature_call ?args)(Seq(signature_write ?off)?p),?u)=_ |- _ =>
let z:=fresh "next" in let Cz:=fresh "Code" in let Tz:=fresh "Tx" in let G:=fresh "Cell" in let R:=fresh "Tail" in
destruct(signature_row args off p u t tx ret cell ltac:(intros;apply Outside;lia)
ltac:(assumption) ltac:(assumption) H) as (z & Cz & Tz & G & R);clear H
end.
lazymatch goal with H:evaluate(panLang.Return _,?u)=_ , Tx':has_word ?u _ tx |- _=>
rewrite evaluate_eqn in H;cbn [evaluate_body eval] in H;rewrite Tx' in H;injection H as <- <- end.
split;[reflexivity|cbn [empty_locals set_locals memory];congruence].
Qed.
Theorem signature_record {F} (s t:state 64 F) tx ret:
code s=guest_table ->has_word s(strlit "tx")tx ->
evaluate(signature_fields,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tx /\ gas_cell t tx 280=gas_cell s tx 280.
Proof.
intros C Tx E;apply(signature_record_outside _ _ _ _ (tx+n2w 280)%w);try assumption.
intros d Range Eq;apply(proj1(offset_equal tx 280 d ltac:(vm_compute;reflexivity) ltac:(change(d<18446744073709551616);lia))) in Eq;lia.
Qed.
Import Qem.
End Q7b.

Module QYG.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Definition acc_slot off idx:prog 64:=Store(tx_slot off)(RField idx(Var Local(strlit "acc"))).
Definition install_access:=Seq(acc_slot 208 0)(Seq(acc_slot 216 1)advance_arg).
Definition access_binding:=DecCall(strlit "acc")(Comb[One;One])(strlit "decode_access_list")
[RField 0(Var Local(strlit "al"));RField 1(Var Local(strlit "al"))] install_access.
Definition access_list_arm:=DecCall(strlit "al")(Comb[One;One])(strlit "tx_list_item")
[Var Local(strlit "arr");Var Local(strlit "k")] access_binding.
Definition optional_access:=If(Cmp asm.NotEqual(Var Local(strlit "t"))(Const(n2w 0)))access_list_arm Skip.
Definition mark_access (pr:prog 64):=match pr with Seq(If _ (DecCall k _ _ _ _) _) _=>bool_decide(k=strlit "al")|_=>false end.
Definition after_access:=match prefix_target mark_access [] rlp_decoder with Some(Seq _ q)=>q|_=>Skip end.



Lemma transport_widths m m' p idx ws:
stored_widths m p idx ws ->
(forall j,idx<=j<idx+list.LENGTH ws ->m'(row_field p(n2w j))=m(row_field p(n2w j))) ->
stored_widths m' p idx ws.
Proof.
revert idx;induction ws as [|x xs IH];intros idx S Cells;[exact Logic.I|].
destruct S as ((w & W & Q) & Tail);cbn [list.LENGTH] in Cells;split.
- exists w;rewrite Cells by lia;auto.
- apply IH;[exact Tail|intros;apply Cells;lia].
Qed.

Lemma install_access_result {F} (s t:state 64 F) tx p count:
has_word s(strlit "tx")tx ->
FLOOKUP(locals s)(strlit "acc")=Some(panSem.RStruct[ValWord p;ValWord count]) ->
evaluate(install_access,s)=(None,t) ->
gas_cell t tx 208=panSem.Word p /\gas_cell t tx 216=panSem.Word count /\
globals t=globals s /\forall a,a<>(tx+n2w 208)%w ->a<>(tx+n2w 216)%w ->memory t a=memory s a.
Proof.
intros Tx Pair E;destruct(seq_done _ _ _ _ E) as (u & A & Tail);destruct(seq_done _ _ _ _ Tail) as (v & B & End).
destruct(assignment_state _ _ _ _ End) as (x & _ & ->).
destruct(store_keeps_bindings _ _ _ _ A) as (Lu & Gu);destruct(store_keeps_bindings _ _ _ _ B) as (_ & Gv).
assert(V:eval s (RField 0(Var Local(strlit "acc")))=Some(ValWord p)) by (cbn [eval];rewrite Pair;reflexivity).
assert(Tu:has_word u(strlit "tx")tx) by (unfold has_word;rewrite Lu;exact Tx).
assert(W:eval u (RField 1(Var Local(strlit "acc")))=Some(ValWord count)) by (cbn [eval];rewrite Lu,Pair;reflexivity).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Tx) V A) as (_ & Ap & Af).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Tu) W B) as (_ & Bn & Bf).
assert(Ne:(tx+n2w 208)%w<>(tx+n2w 216)%w) by (intro Eq;apply(proj1(offset_equal tx 208 216 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity))) in Eq;discriminate).
split;[exact(eq_trans(Bf _ Ne)Ap)|split;[exact Bn|split;[exact(eq_trans Gv Gu)|intros a X Y;exact(eq_trans(Bf a Y)(Af a X))]]].
Qed.

Theorem access_binding_table {F} (s t:state 64 F) hp fp sp tx:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "tx")tx ->
w2n tx+400<=w2n hp ->evaluate(access_binding,s)=(None,t) ->
exists p count ws,gas_cell t tx 208=panSem.Word p /\gas_cell t tx 216=panSem.Word count /\
list.LENGTH ws=w2n count /\slots ws<=92274688 /\stored_widths(memory t)p 0 ws /\access_layout t hp fp sp p count.
Proof.
intros M P O Tx Before E;destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & ret & mid & last & _ & L & Call & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "decode_access_list")=Some([(strlit "p",One);(strlit "len",One)],(access_decoder,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L) as ->.
destruct(decoded_access_layout (set_locals ls(dec_clock s)) mid _ hp fp sp M P O Call) as (p & n & ws & -> & Len & Size & Stored & next & Ptr & Ord & Start & Region).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Tb:has_word bound(strlit "tx")tx) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
assert(Pair:FLOOKUP(locals bound)(strlit "acc")=Some(panSem.RStruct[ValWord p;ValWord n])) by (unfold bound;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(install_access_result _ _ _ _ _ Tb Pair Body) as (Base & Count & G & Clean).
exists p,n,ws;split;[exact Base|split;[exact Count|split;[exact Len|split;[exact Size|split]]]].
- change(stored_widths(memory last)p 0 ws);apply(transport_widths(memory mid));[exact Stored|].
intros j J;assert(Jn:j<w2n n) by lia;assert(Id:w2n(n2w j:word 64)=j) by (rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt n);lia).
pose proof(Region(n2w j) ltac:(rewrite Id;exact Jn)) as [Low _].
apply Clean;intro Eq;rewrite Eq in Low;rewrite frame_slot_offset in Low by (pose proof(w2n_lt hp);lia);lia.
- exists next;split;[change(arena_pointers last next fp sp);unfold arena_pointers;rewrite G;exact Ptr|auto].
Qed.

Definition installed_table {F} (s:state 64 F) (tx hp fp sp:word 64):=
exists p count ws,gas_cell s tx 208=panSem.Word p /\gas_cell s tx 216=panSem.Word count /\
list.LENGTH ws=w2n count /\slots ws<=92274688 /\stored_widths(memory s)p 0 ws /\access_layout s hp fp sp p count.







Theorem signed_access_table {F} (s t:state 64 F) tx hp fp sp ret:
code s=guest_table ->has_word s(strlit "tx")tx ->w2n tx+400<=w2n hp ->
installed_table s tx hp fp sp ->evaluate(signature_fields,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tx /\gas_cell t tx 280=gas_cell s tx 280 /\
exists p n ws,gas_cell t tx 208=panSem.Word p /\gas_cell t tx 216=panSem.Word n /\
list.LENGTH ws=w2n n /\slots ws<=92274688 /\stored_widths(memory t)p 0 ws.
Proof.
intros C Tx Before (p & n & ws & Base & Count & Len & Size & Stored & next & Ptr & Ord & Start & Region) End.
destruct(signature_record _ _ _ _ C Tx End) as (-> & Auth);split;[reflexivity|split;[exact Auth|]].
assert(Field:forall k,k<288 ->gas_cell t tx k=gas_cell s tx k).
{ intros k K;eapply(proj2(signature_record_outside _ _ _ _ (tx+n2w k)%w _ C Tx End)).
Unshelve. intros d D Eq;apply(proj1(offset_equal tx k d ltac:(change(k<18446744073709551616);lia) ltac:(change(d<18446744073709551616);lia))) in Eq;lia. }
exists p,n,ws;split;[rewrite Field by lia;exact Base|split;[rewrite Field by lia;exact Count|split;[exact Len|split;[exact Size|]]]].
apply(transport_widths(memory s));[exact Stored|intros j J].
assert(Id:w2n(n2w j:word 64)=j) by (rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt n);lia).
pose proof(Region(n2w j) ltac:(rewrite Id;lia)) as (Low & High).
eapply(proj2(signature_record_outside _ _ _ _ _ _ C Tx End)).
Unshelve. intros d D Eq;rewrite Eq in Low;rewrite frame_slot_offset in Low by (pose proof(w2n_lt hp);lia);lia.
Qed.
End QYG.

Module QacI.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QaRp QcD QbgS Qer.
Definition auth_fields:=match prefix_target (decl_name "a") [] (list_decoder_body guestFn_decode_authorizations) with
|Some(Dec _ _ _ q)=>q|_=>Skip end.
Definition auth_base_key:=strlit "a".
Definition field_reader (f:mlstring):=bool_decide(f=strlit "tx_scalar_u256" \/f=strlit "tx_scalar_word" \/f=strlit "tx_fixed_bytes").
Definition write_offset (e:exp 64):option N:=match e with
|Op asm.Add [Var Local key;Const off]=>if decide(key=auth_base_key) then Some(w2n off) else None
|_=>None end.
Fixpoint writes_record (p:prog 64):bool:=match p with
|Seq l r=>QaM.framed auth_base_key l && writes_record l && writes_record r
|DecCall k _ f _ q=>bool_decide(k<>auth_base_key) && field_reader f && writes_record q
|Call (Some(Some(Local,_),None)) f _=>field_reader f
|Store dst _=>match write_offset dst with Some k=>k <? 120|None=>false end
|Assign Local _ _=>true|_=>false end.
Example checked_auth_fields:writes_record auth_fields=true.
Proof. vm_compute;reflexivity. Qed.
Lemma scalar_word_preserves {F} (s t:state 64 F) ret:
code s=guest_table ->evaluate(function_body guestFn_tx_scalar_word,s)=(Some(panSem.Return ret),t) ->memory_globals t=memory_globals s.
Proof.
intros C E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & v & z & u & _ & L & Call & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "tx_scalar_item")=Some([(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)],(function_body guestFn_tx_scalar_item,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->.
lazymatch type of Body with evaluate(?q,?st)=_=>pose proof(read_only_sound _ (@no_reads_sound F) q eq_refl st u _ (eq_trans(evaluate_code_invariant _ _ _ _ Call) C) Body) as Tail end.
exact(eq_trans Tail (scalar_decoder_preserves (set_locals ls(dec_clock s)) z _ C Call)).
Qed.
Lemma field_reader_frame {F} f (vs:list(panSem.v 64)) pc ls sh (s t:state 64 F) ret:
field_reader f=true ->lookup_code guest_table f vs=Some(pc,(ls,sh)) ->code s=guest_table ->
evaluate(pc,s)=(Some(panSem.Return ret),t) ->memory_globals t=memory_globals s.
Proof.
intros Read L C E;unfold field_reader in Read;apply bool_decide_spec in Read;destruct Read as [->|[->| ->]].
all:rewrite <-C in L.
- assert(Fn:FLOOKUP guest_table(strlit "tx_scalar_u256")=Some([(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)],(function_body guestFn_tx_scalar_u256,Comb[One;One;One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->;exact(signature_scalar_preserves s t ret C E).
- assert(Fn:FLOOKUP guest_table(strlit "tx_scalar_word")=Some([(strlit "arr",One);(strlit "i",One);(strlit "maxb",One);(strlit "envcode",One)],(function_body guestFn_tx_scalar_word,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->;exact(scalar_word_preserves s t ret C E).
- pose proof(mapped_body _ _ _ _ _ _ _ _ _ C fixed_bytes_lookup L) as ->;exact(fixed_bytes_frame s t ret C E).
Qed.

Lemma write_offset_value {F} (s:state 64 F) e off base:
write_offset e=Some off ->has_word s auth_base_key base ->eval s e=Some(ValWord(base+n2w off)%w).
Proof.
intro E;unfold write_offset in E.
repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;try discriminate E end.
injection E as <-;subst;rewrite n2w_w2n;apply increment_eval.
Qed.

Definition below_record {F} (s t:state 64 F) (base:word 64):=globals t=globals s /\
forall a,w2n a<w2n base ->memory t a=memory s a.
Lemma data_below_record {F} (s t:state 64 F) (base:word 64):
memory_globals t=memory_globals s ->below_record s t base.
Proof. intros H;unfold memory_globals in H;injection H as G M;split;[congruence|intros;congruence]. Qed.
Lemma below_trans {F} (s u t:state 64 F) (base:word 64):
below_record s u base ->below_record u t base ->below_record s t base.
Proof. intros (Gu & Mu) (Gt & Mt);split;[congruence|intros a A;rewrite Mt,Mu by assumption;reflexivity]. Qed.
Theorem checked_writes_record {F} pr:writes_record pr=true ->forall (s t:state 64 F) base,
mapped s ->has_word s auth_base_key base ->w2n base+120<=dimword 64 ->
evaluate(pr,s)=(None,t) ->below_record s t base.
Proof.
induction pr;cbn [writes_record];intros Check s0 t base M A Room Run;try discriminate Check.
- destruct v;try discriminate Check;destruct(assignment_state _ _ _ _ Run) as (x & _ & ->);apply data_below_record;reflexivity.
- destruct(write_offset e) as [off|] eqn:Of;[|discriminate Check];apply N.ltb_lt in Check.
split;[exact(proj2(store_keeps_bindings _ _ _ _ Run))|eapply store_above;[exact M|eapply write_offset_value;eassumption|rewrite frame_slot_offset by lia;lia|exact Run]].
- apply Bool.andb_true_iff in Check as (Both & R);apply Bool.andb_true_iff in Both as (Frame & L).
destruct(seq_done _ _ _ _ Run) as (u & E & End);apply(below_trans _ u _ _).
+ exact(IHpr1 L _ _ _ M A Room E).
+ apply(IHpr2 R _ _ _ (mapped_preserved _ _ _ _ E M));[unfold has_word;rewrite(QaM.framed_sound _ _ Frame _ _ _ E Logic.I);exact A|exact Room|exact End].
- destruct o as [[[[kind dst]|] [handler|]]|];try discriminate Check;destruct kind;try discriminate Check.
destruct(assignment_call _ _ _ _ _ Run) as (vs & pc & ls & sh & val & z & _ & L & Call & ->).
rewrite(proj1 M) in L;apply data_below_record;exact(field_reader_frame _ _ _ _ _ (set_locals ls(dec_clock s0)) _ _ Check L (proj1 M) Call).
- apply Bool.andb_true_iff in Check as (Both & Rest);apply Bool.andb_true_iff in Both as (Ne & Read);apply bool_decide_spec in Ne.
destruct(normal_bind _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & val & z & last & _ & L & Call & Body & ->);rewrite(proj1 M) in L.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Mb:mapped bound) by exact(mapped_preserved _ (set_locals ls(dec_clock s0)) _ _ Call M).
assert(Ab:has_word bound auth_base_key base) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact A).
apply(below_trans s0 bound last base);[apply data_below_record;exact(field_reader_frame _ _ _ _ _ (set_locals ls(dec_clock s0)) _ _ Read L (proj1 M) Call)|exact(IHpr Rest _ _ _ Mb Ab Room Body)].
Qed.

Definition auth_row:=list_decoder_body guestFn_decode_authorizations.
Definition bind_row:=Dec auth_base_key One (indexed_address(strlit "recs")(strlit "i")120) auth_fields.
Example auth_row_path:prefix_target(decl_name "a")[strlit "recs";strlit "i"] auth_row=Some bind_row.
Proof. reflexivity. Qed.
Example auth_row_prefix:prefix_protects(decl_name "a")auth_row=true.
Proof. reflexivity. Qed.
Import Qag9.
Theorem auth_row_preserves {F} (s t:state 64 F) p i n cell:
mapped s ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->w2n i<n ->
w2n p+120*n<=dimword 64 ->w2n cell+8<=w2n p ->
evaluate(auth_row,s)=(None,t) ->protected_transition s t cell.
Proof.
intros M P I Lt Fit Low Run hp fp sp Ptr O Below.
destruct(normal_prefix_path _ _ _ _ auth_row_path _ _ _ _ (reached_root _ s) Run) as (k & last & Path & R & Slots & Body).
destruct(checked_protection _ _ _ _ _ _ Path auth_row_prefix M _ _ _ Ptr O Below) as (q & Q & Ok & Grow & Mem).
assert(Mk:mapped k) by (split;[rewrite(reached_code _ _ _ _ R);apply M|rewrite(reached_domain _ _ _ _ R);apply M]).
assert(Pk:has_word k(strlit "recs")p) by (unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact P).
assert(Ik:has_word k(strlit "i")i) by (unfold has_word;rewrite(Slots _ (or_intror(or_introl eq_refl)));exact I).
pose proof(indexed_eval k _ _ p i 120 Pk Ik) as Value.
destruct(normal_decl _ _ _ _ _ _ Body) as (v & u & V & Fields & End);rewrite Value in V;injection V as <-.
set(base:=indexed_word p i 120).
assert(Addr:w2n base=w2n p+w2n i*120).
{ assert(Mul:w2n(i*n2w 120)%w=w2n i*120) by (unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n i*120<dimword 64);lia).
unfold base,indexed_word,word_add;rewrite w2n_n2w,Mul,N.mod_small by lia;reflexivity. }
assert(A:has_word(set_var auth_base_key(ValWord base)k)auth_base_key base) by (unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(checked_writes_record _ checked_auth_fields (set_var auth_base_key(ValWord base)k) u base Mk A ltac:(rewrite Addr;lia) Fields) as (G & Kept).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body) as (z & E & Exit);rewrite Run in E;injection E as <-;subst last.
assert(Gt:globals t=globals u) by exact(f_equal snd Exit).
exists q;split;[unfold arena_pointers;rewrite Gt,G;exact Q|split;[exact Ok|split;[exact Grow|]]].
exact(eq_trans(f_equal(fun mg=>fst mg cell)Exit)(eq_trans(Kept cell ltac:(rewrite Addr;lia))Mem)).
Qed.

Lemma auth_loop_preserves {F} (s t:state 64 F) p i n cell:
mapped s ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->
eval s list_count_expr=Some(ValWord n) ->w2n p+120*w2n n<=dimword 64 ->w2n cell+8<=w2n p ->
evaluate(While list_guard auth_row,s)=(None,t) ->protected_transition s t cell.
Proof.
remember(clock s) as fuel;revert s t i Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t i -> M P I Count Fit Low Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
assert(G:eval s list_guard=Some(ValWord(if w2n i <? w2n n then n2w 1 else n2w 0))) by (unfold list_guard;cbn [eval];rewrite I;fold(eval s list_count_expr);rewrite Count;cbn [ValWord asm.word_cmp];rewrite word_lo_w2n;reflexivity).
rewrite G in Run;destruct(N.ltb_spec(w2n i)(w2n n)) as [Lt|Ge].
2:{ injection Run as <-;intros hp fp sp Ptr O B;exists hp;split;[exact Ptr|split;[exact O|split;reflexivity]]. }
cbn [ValWord] in Run;destruct(clock s=?0) eqn:Zero;[discriminate Run|];apply N.eqb_neq in Zero;rewrite fix_clock_evaluate in Run.
destruct(evaluate(auth_row,dec_clock s)) as [[res|] u] eqn:Row.
{ pose proof(ordinary_or_raise_sound auth_row eq_refl _ _ _ Row) as Flow;destruct res;contradiction || discriminate Run. }
pose proof(evaluate_clock _ _ _ _ Row) as Used;cbn [dec_clock set_clock clock] in Used.
assert(Pu:has_word u(strlit "recs")p) by (unfold has_word;rewrite(QaM.framed_sound (strlit "recs") auth_row eq_refl _ _ _ Row Logic.I);exact P).
pose proof(nested_stride_sound (strlit "i") auth_row 1 eq_refl (dec_clock s) i I) as Inc;rewrite Row in Inc.
assert(Cu:eval u list_count_expr=Some(ValWord n)) by (unfold list_count_expr in *;cbn [eval] in Count |- *;rewrite(QaM.framed_sound(strlit "lst") auth_row eq_refl _ _ _ Row Logic.I);exact Count).
eapply(transitive_protection s u t);[exact(auth_row_preserves(dec_clock s) _ _ _ _ _ M P I Lt Fit Low Row)|].
exact(IH(clock u) ltac:(lia) u t _ eq_refl (mapped_preserved _ (dec_clock s) _ _ Row M) Pu Inc Cu Fit Low Run).
Qed.

Theorem decoded_authorizations_protect {F} (s t:state 64 F) ret cell:
mapped s ->evaluate(function_body guestFn_decode_authorizations,s)=(Some(panSem.Return ret),t) ->
protected_transition s t cell.
Proof.
intros M E hp fp sp P0 O0 Low;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & slices & mid & last & A & L & Call & Body & ->).
assert(Fn:FLOOKUP guest_table slices_name=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L) as ->.
destruct(bounded_slices_frame (set_locals ls(dec_clock s)) mid _ _ _ _ M P0 O0 Call) as (n & -> & Bnd & Start & At & Ord & (_ & _ & Prefix) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(C:code bound=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as (args & pc' & ls' & sh & array & allocated & last' & Args & Look & Alloc & Tail & ->).
change(OPT_MMAP(eval bound)[Panop Mul[list_count_expr;Const(n2w 120)]]=Some args) in Args;cbn [OPT_MMAP eval] in Args;destruct(eval bound list_count_expr) as [[[count]| |]|] eqn:Cnt;try discriminate Args;injection Args as <-.
assert(Eq:eval bound list_count_expr=Some(ValWord n)) by (unfold bound,list_count_expr;cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Cnt in Eq;injection Eq as <-.
rewrite C in Look;set(p:=heap_next hp(n2w(w2n count*16))) in *.
destruct(alloc_array_call _ _ _ _ (dec_clock bound) allocated p fp sp array C At Ord Look Alloc) as (-> & Room & Ptr & Ok & AllocMem).
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (v & end_ & [= <-] & B & ->).
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st) in * end.
change(evaluate(Seq (While list_guard auth_row) decoder_return,entry)=(Some(panSem.Return ret),end_)) in B.
assert(No:@return_spec F (fun _=>False) (While list_guard auth_row)) by (intros st fin val Q;exact(ordinary_or_raise_sound (While list_guard auth_row) eq_refl _ _ _ Q)).
destruct(seq_return_after (While list_guard auth_row) decoder_return entry end_ ret No B) as (finish & Loop & Done).
assert(P:has_word entry(strlit "recs")p) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I:has_word entry(strlit "i")(n2w 0)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(MapB:mapped bound) by exact(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Call M).
assert(Map:mapped entry) by exact(mapped_preserved _ (set_locals ls'(dec_clock bound)) _ _ Alloc MapB).
assert(Ne:eval entry list_count_expr=Some(ValWord count)) by (unfold list_count_expr in *;unfold entry;cbn [eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt).
assert(Size:w2n(count*n2w 120)%w=w2n count*120).
{ unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n count*120<18446744073709551616);change(w2n count<=1944059872) in Bnd;lia. }
rewrite Size in Room;pose proof(w2n_lt(heap_next p(count*n2w 120)%w)) as Max.
destruct(auth_loop_preserves entry finish p (n2w 0) count cell Map P I Ne ltac:(lia) ltac:(lia) Loop _ _ _ Ptr Ok ltac:(lia)) as (next & Final & Ordered & Grow & Safe).
assert(Mem:memory_globals end_=memory_globals finish).
{ rewrite evaluate_eqn in Done;cbn [decoder_return evaluate_body] in Done;destruct(eval finish _) in Done;[|discriminate Done];destruct(_ <=? _) in Done;[injection Done as _ <-;reflexivity|discriminate Done]. }
exists next;split;[change(arena_pointers end_ next fp sp);unfold arena_pointers;rewrite(f_equal snd Mem : globals end_=globals finish);exact Final|split;[exact Ordered|split;[lia|]]].
change(memory end_ cell=memory s cell);rewrite(f_equal fst Mem : memory end_=memory finish),Safe;change(memory allocated cell=memory s cell).
rewrite AllocMem;apply Prefix;lia.
Qed.
End QacI.

Module QV6.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG QacI.
Lemma install_authorization_result {F} (s t:state 64 F) tx p count:
has_word s(strlit "tx")tx ->
FLOOKUP(locals s)(au_key)=Some(panSem.RStruct[ValWord p;ValWord count]) ->
evaluate(store_result,s)=(None,t) ->
gas_cell t tx 272=panSem.Word p /\gas_cell t tx 280=panSem.Word count /\
globals t=globals s /\forall a,a<>(tx+n2w 272)%w ->a<>(tx+n2w 280)%w ->memory t a=memory s a.
Proof.
intros Tx Pair E;destruct(seq_done _ _ _ _ E) as (u & A & Tail);destruct(seq_done _ _ _ _ Tail) as (v & B & End).
destruct(assignment_state _ _ _ _ End) as (x & _ & ->).
destruct(store_keeps_bindings _ _ _ _ A) as (Lu & Gu);destruct(store_keeps_bindings _ _ _ _ B) as (_ & Gv).
assert(V:eval s (RField 0(Var Local(au_key)))=Some(ValWord p)) by (cbn [eval];rewrite Pair;reflexivity).
assert(Tu:has_word u(strlit "tx")tx) by (unfold has_word;rewrite Lu;exact Tx).
assert(W:eval u (RField 1(Var Local(au_key)))=Some(ValWord count)) by (cbn [eval];rewrite Lu,Pair;reflexivity).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Tx) V A) as (_ & Ap & Af).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Tu) W B) as (_ & Bn & Bf).
assert(Ne:(tx+n2w 272)%w<>(tx+n2w 280)%w) by (intro Eq;apply(proj1(offset_equal tx 272 280 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity))) in Eq;discriminate).
split;[exact(eq_trans(Bf _ Ne)Ap)|split;[exact Bn|split;[exact(eq_trans Gv Gu)|intros a X Y;exact(eq_trans(Bf a Y)(Af a X))]]].
Qed.


Theorem authorizations_preserve_cell {F} (s t:state 64 F) cell tx:
mapped s ->has_word s(strlit "tx")tx ->has_word s(strlit "t")(n2w 4) ->
cell<>(tx+n2w 272)%w ->cell<>(tx+n2w 280)%w ->evaluate(tagged_arm,s)=(None,t) ->
protected_transition s t cell.
Proof.
intros M Tx Tag N1 N2 E;unfold tagged_arm in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
assert(G:eval s tag_test=Some(ValWord(n2w 1))) by (unfold tag_test;cbn [eval];rewrite Tag;reflexivity).
rewrite G in E;change(evaluate(list_arm,s)=(None,t)) in E.
destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & val & mid & last & _ & L & Call & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(au:=st) in * end.
assert(Ma:mapped au) by exact(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Call M).
rewrite(proj1 M) in L;pose proof(protected_callee (strlit "tx_list_item") _ _ _ _ (set_locals ls(dec_clock s)) mid _ cell ltac:(unfold prefix_callee;apply bool_decide_spec;auto) L M Call) as Prefix.
destruct(normal_bind _ _ _ _ _ _ _ Body) as (args & b & ls' & rt & pair & z & u & Args & Look & Decode & Writes & ->).
assert(Fn:FLOOKUP guest_table(strlit "decode_authorizations")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_decode_authorizations,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ma) Fn Look) as ->.
lazymatch type of Decode with evaluate(_,?child)=_=>pose proof(decoded_authorizations_protect child z pair cell Ma Decode) as Protect;
idtac end.
assert(Shape:shape_of pair=Comb[One;One]).
{ pose proof Body as Check;unfold read_au in Check;rewrite evaluate_eqn in Check;cbn [evaluate_body] in Check;rewrite Args,Look in Check;destruct(clock au=?0);[discriminate|];rewrite fix_clock_evaluate,Decode in Check.
destruct(_ && _)%bool eqn:Sh in Check;[|discriminate];apply Bool.andb_true_iff in Sh as (Sh & _);apply bool_decide_spec in Sh;exact Sh. }
destruct(shaped_pair _ Shape) as (p & n & ->).
lazymatch type of Writes with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Tb:has_word bound(strlit "tx")tx) by (unfold bound,au,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tx).
assert(Pair:FLOOKUP(locals bound)au_key=Some(panSem.RStruct[ValWord p;ValWord n])) by (unfold bound;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(install_authorization_result _ _ _ _ _ Tb Pair Writes) as (_ & _ & Gt & Keep).
intros hp fp sp Ptr O Low;destruct(Prefix _ _ _ Ptr O Low) as (q & Q & Ok & Grow & Clean).
destruct(Protect _ _ _ Q Ok ltac:(lia)) as (r & Rp & Ord & Grow' & Clean').
exists r;split;[change(arena_pointers u r fp sp);unfold arena_pointers;rewrite Gt;exact Rp|split;[exact Ord|split;[lia|]]].
exact(eq_trans(Keep _ N1 N2)(eq_trans Clean' Clean)).
Qed.

Theorem authorized_table {F} (s t:state 64 F) tx hp fp sp:
mapped s ->has_word s(strlit "tx")tx ->has_word s(strlit "t")(n2w 4) ->
w2n tx+400<=w2n hp ->installed_table s tx hp fp sp ->evaluate(tagged_arm,s)=(None,t) ->
installed_table t tx hp fp sp.
Proof.
intros M Tx Tag Before (p & n & ws & B & Nn & Len & Size & Stored & next & Ptr & Ord & Start & Region) E.
assert(Preserve:forall cell,w2n cell+8<=w2n next ->cell<>(tx+n2w 272)%w ->cell<>(tx+n2w 280)%w ->
exists q,arena_pointers t q fp sp /\ordered_arenas q fp sp /\w2n next<=w2n q /\memory t cell=memory s cell).
{ intros;apply(authorizations_preserve_cell s t cell tx M Tx Tag);assumption. }
assert(Field:forall k,k<272 ->exists q,arena_pointers t q fp sp /\ordered_arenas q fp sp /\w2n next<=w2n q /\gas_cell t tx k=gas_cell s tx k).
{ intros k K;apply Preserve.
- rewrite frame_slot_offset by (pose proof(w2n_lt hp);lia);lia.
- intro Eq;apply(proj1(offset_equal tx k 272 ltac:(change(k<18446744073709551616);lia) ltac:(vm_compute;reflexivity))) in Eq;lia.
- intro Eq;apply(proj1(offset_equal tx k 280 ltac:(change(k<18446744073709551616);lia) ltac:(vm_compute;reflexivity))) in Eq;lia. }
destruct(Field 208 ltac:(lia)) as (q & Q & Ok & Grow & F1);destruct(Field 216 ltac:(lia)) as (_ & _ & _ & _ & F2).
exists p,n,ws;split;[congruence|split;[congruence|split;[exact Len|split;[exact Size|split]]]].
- apply(transport_widths(memory s));[exact Stored|intros j J].
assert(Id:w2n(n2w j:word 64)=j) by (rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt n);lia).
pose proof(Region(n2w j) ltac:(rewrite Id;lia)) as (Lo & Hi).
assert(Ne:forall k,k<=280 ->row_field p(n2w j)<>(tx+n2w k)%w) by (intros k K Eq;rewrite Eq in Lo;rewrite frame_slot_offset in Lo by (pose proof(w2n_lt hp);lia);lia).
destruct(Preserve _ Hi (Ne 272 ltac:(lia))(Ne 280 ltac:(lia))) as (_ & _ & _ & _ & Clean);exact Clean.
- exists q;split;[exact Q|split;[exact Ok|split;[lia|intros j J;specialize(Region j J);lia]]].
Qed.



Definition blob_arm:=match after_access with Seq a _=>a|_=>Skip end.
Example following_access:after_access=Seq blob_arm (Seq tagged_arm signature_fields).
Proof. reflexivity. Qed.




Lemma signature_globals {F} (s t:state 64 F) tx ret:
code s=guest_table ->has_word s(strlit "tx")tx ->
evaluate(signature_fields,s)=(Some(panSem.Return ret),t) ->globals t=globals s.
Proof.
intros C Tx E;change(evaluate(signature_entry 0 288(signature_entry 1 320(signature_entry 2 352
(panLang.Return(Var Local(strlit "tx"))))),s)=(Some(panSem.Return ret),t)) in E.
unfold signature_entry in E.
repeat lazymatch type of E with evaluate(Seq(signature_call ?es)(Seq(signature_write ?off)?tail),?st)=_ =>
let a:=fresh in let b:=fresh in let A:=fresh in let B:=fresh in let K:=fresh in let X:=fresh in
let M:=fresh in let N:=fresh in let Tb:=fresh in let Cb:=fresh in
destruct(returning_sequence(signature_call es)_ _ _ _ eq_refl E) as (a & A & K);
clear E;destruct(returning_sequence(signature_write off)_ _ _ _ eq_refl K) as (b & B & E);
destruct(signature_value es st a tx ltac:(assumption) ltac:(assumption) A) as (X & M & _);
pose proof(eq_trans(proj2(store_keeps_bindings _ _ _ _ B))(f_equal snd M):globals b=globals st) as N;
assert(Tb:has_word b(strlit "tx")tx) by (unfold has_word;rewrite(QaM.framed_sound (strlit "tx")(signature_write off)eq_refl _ _ _ B Logic.I);exact X);
assert(Cb:code b=guest_table) by (rewrite(evaluate_code_invariant _ _ _ _ B),(evaluate_code_invariant _ _ _ _ A);assumption)
end.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval _ _) in E;[|discriminate E];destruct(_ <=? _) in E;[injection E as _ <-|discriminate E].
cbn [empty_locals set_locals globals];congruence.
Qed.
Definition table_heap_location {F} (s:state 64 F) (tx p n:word 64):=
exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\w2n tx+400<=w2n hp /\
forall j,w2n j<w2n n ->w2n(row_field p j)+8<=w2n hp.















Import Qb0l.



Lemma table_field_read {F} (s:state 64 F) tx off w:
has_word s(strlit "tx")tx ->eval s(tx_field off)=Some(ValWord w) ->gas_cell s tx off=panSem.Word w.
Proof. intros Tx E;exact(read_cell_word _ _ _ _ (increment_eval _ _ _ _ Tx) E). Qed.
End QV6.

Module QvW.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaO QgT QaF Qhm QT QN QQ QcG Qq1.
Open Scope N_scope.

Import Qax Qf4 QdG.
Import Q1u.
Import Ast.
Import QL6 QbV QrR QgF.
Import QU4 Qaid QtW.
Local Opaque guest_table.
Import Qa2D Qy8.
Import Qa1p.
Import QDl.
Import QaL Qbu QJ.
Lemma caller_path_arenas {F} allow mark target (u:state 64 F) p s :
@arena_env F allow -> caller_path mark target u p s ->
arena_check allow (before_mark mark p)=true -> mapped s -> guest_arenas s -> guest_arenas u.
Proof.
intros Env Path;induction Path as [On|k sh e b s v Off V Sh P IH|a b s mid Off Run P IH|
k sh f args q s pc ls rt v mid Off Enter Run Sh Rt P IH];intros Check M A;[exact A| | |].
all:cbn [before_mark] in Check;rewrite Off in Check;cbn [arena_check] in Check.
- exact (IH Check M A).
- apply Bool.andb_true_iff in Check as [Left Right].
exact (IH Right (mapped_preserved _ _ _ _ Run M) (arena_check_sound _ Env _ Left s mid None M A Run I)).
- apply Bool.andb_true_iff in Check as [Call Tail];destruct Enter as (vs & Args & Lookup & Clock).
rewrite (proj1 M) in Lookup.
apply (IH Tail);[exact (mapped_preserved _ _ _ _ Run (M:mapped(set_locals ls (dec_clock s))))|].
exact (Env _ Call _ _ _ _ Lookup (dec_clock s) mid v M A Run).
Qed.
End QvW.

Module QkP.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG QacI.
Import QV6 Q2r QvW Qbu Qbh.
Definition decoder_arenas:=fold_left add_arena_routine (map strlit
["tx_scalar_item";"tx_scalar_word";"tx_scalar_u256";"tx_fixed_bytes";"tx_to_item";"tx_bytes_item"]) setup_arena_env.
Lemma decoder_arenas_sound {F}:@arena_env F decoder_arenas.
Proof. exact(@fold_arena_env F _ _ (@setup_arena_checked F)). Qed.
Definition decoder_heap_readers:=fold_left(check_name heap_key)(map strlit
["rlp_decode_fully";"memzero";"bswap64";"u256_from_be";"tx_scalar_item";"tx_scalar_word";"tx_scalar_u256";"tx_to_item";"tx_bytes_item"]) heap_readers.
Lemma decoder_heap_sound {F}:@global_env heap_key F(enabled decoder_heap_readers).
Proof. apply(fold_property(check_name heap_key)(fun tab=>@global_env heap_key F(enabled tab)));[apply check_name_sound|apply heap_readers_sound]. Qed.

Definition binding_continuation (pr:prog 64):=match pr with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition transaction_alloc:=match prefix_target(binding_name "tx")[] rlp_decoder with Some q=>q|_=>Skip end.
Definition after_tx_alloc:=binding_continuation transaction_alloc.
Definition slices_binding:=match prefix_target(binding_name "lst")[strlit "tx"]after_tx_alloc with Some q=>q|_=>Skip end.
Definition after_slices:=binding_continuation slices_binding.
Example tx_alloc_path:prefix_target(binding_name "tx")[]rlp_decoder=Some(DecCall(strlit "tx")One(strlit "alloc")[Const(n2w 400)]after_tx_alloc).
Proof. reflexivity. Qed.
Example slices_decoder_path:prefix_target(binding_name "lst")[strlit "tx"]after_tx_alloc=
Some(DecCall(strlit "lst")(Comb[One;One])slices_name[RField 1(Var Local(strlit "top"));RField 2(Var Local(strlit "top"))]after_slices).
Proof. reflexivity. Qed.
Example after_slices_path:prefix_target mark_access [strlit "tx"] after_slices=Some(Seq optional_access after_access).
Proof. reflexivity. Qed.
Example decoder_prefix_checks:
arena_check decoder_arenas (before_mark(binding_name "tx")rlp_decoder)=true /\
arena_check decoder_arenas (before_mark(binding_name "lst")after_tx_alloc)=true /\
arena_check decoder_arenas (before_mark mark_access after_slices)=true /\
call_global_check heap_key(enabled decoder_heap_readers)(before_mark(binding_name "lst")after_tx_alloc)=true /\
call_global_check heap_key(enabled decoder_heap_readers)(before_mark mark_access after_slices)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma prefix_heap_slot {F} mark q (u:state 64 F) p s:
caller_path mark q u p s ->code s=guest_table ->
call_global_check heap_key(enabled decoder_heap_readers)(before_mark mark p)=true ->
FLOOKUP(globals u)heap_key=FLOOKUP(globals s)heap_key.
Proof.
intro Path;induction Path as [Hit|k sh e b s v Off V Sh Path IH|a b s mid Off Step Path IH|k sh f args b s pc ls rt v mid Off Enter Call Sh Rt Path IH];intros C Check.
- reflexivity.
- cbn [before_mark] in Check;rewrite Off in Check;exact(IH C Check).
- cbn [before_mark] in Check;rewrite Off in Check;apply Bool.andb_true_iff in Check as (L & R).
rewrite(IH (eq_trans(evaluate_code_invariant _ _ _ _ Step)C) R);exact(full_globals_sound heap_key _ (@decoder_heap_sound F) _ L _ _ _ C Step).
- cbn [before_mark] in Check;rewrite Off in Check;apply Bool.andb_true_iff in Check as (L & R).
destruct Enter as (vs & _ & Look & _);rewrite C in Look;rewrite(IH (eq_trans(evaluate_code_invariant _ _ _ _ Call)C) R).
exact(decoder_heap_sound f L _ _ _ _ Look (set_locals ls(dec_clock s)) _ _ C Call).
Qed.











Definition tx_decoder_body:=function_body guestFn_decode_transaction.
Theorem transaction_decoder_call_frame {F} (s t:state 64 F) rv:
mapped s ->evaluate(tx_decoder_body,s)=(Some(panSem.Return rv),t) ->
exists (entry finish:state 64 F),evaluate(rlp_decoder,entry)=(Some(panSem.Return rv),finish) /\
mapped entry /\memory_globals entry=memory_globals s /\memory_globals t=memory_globals finish.
Proof.
intros M Run;destruct(returned_decl _ _ _ _ _ _ _ Run) as (tx0 & u & _ & R & ->).
destruct(returned_decl _ _ _ _ _ _ _ R) as (rc & z & _ & T & ->).
lazymatch type of T with evaluate(_,?st)=_=>set(caller:=st) in * end.
rewrite evaluate_eqn in T;cbn [evaluate_body] in T;rewrite fix_clock_evaluate in T.
rewrite (evaluate_eqn (panLang.Call _ _ _)) in T;cbn [evaluate_body] in T.
destruct(OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate T].
assert(C:code caller=guest_table) by apply M.
destruct(lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|discriminate T].
destruct(clock caller=?0);[discriminate T|];rewrite fix_clock_evaluate in T.
assert(Fn:FLOOKUP guest_table(strlit "decode_transaction_rlp")=Some([(strlit "p",One);(strlit "len",One)],(rlp_decoder,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->.
destruct(evaluate(rlp_decoder,set_locals ls(dec_clock caller))) as [[res|] child] eqn:Call;[destruct res|];try discriminate T.
- destruct(negb _) in T;[discriminate T|];destruct(is_valid_value _ _ _ _) in T;[|discriminate T].
rewrite evaluate_eqn in T;cbn [evaluate_body eval set_kvar set_var set_locals locals] in T;rewrite FLOOKUP_UPDATE in T;destruct(decide(strlit "tx"=strlit "tx"));[|congruence].
destruct(_ <=? _) in T;[injection T as <- <-|discriminate T].
exists(set_locals ls(dec_clock caller)),child;split;[exact Call|split;[exact M|split;reflexivity]].
- destruct(bool_decide _) in T;[destruct(FLOOKUP _ _) in T|];try discriminate T;destruct(_ && _)%bool in T;[|discriminate T].
rewrite(evaluate_eqn (Raise _ _)) in T;cbn [evaluate_body] in T;destruct(FLOOKUP _ _) in T;[|discriminate T];destruct(eval _ _) in T;[|discriminate T];destruct(_ && _)%bool in T;discriminate T.
Qed.
End QkP.

Module QeZ.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QaRp QcD QbgS Qer.

 
Lemma allocation_protects_cell {F} vs pc ls sh (s t:state 64 F) ret cell:
lookup_code guest_table(strlit "alloc")vs=Some(pc,(ls,sh)) ->mapped s ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return ret),t) ->protected_transition s t cell.
Proof.
intros L M E hp fp sp P O Low;pose proof L as K;unfold lookup_code in K;rewrite alloc_lookup_fields in K.
destruct(_ && _)%bool eqn:B in K;[|discriminate K];apply Bool.andb_true_iff in B as [_ R];apply bool_decide_spec in R.
inversion R as [|? a ? rest A R1];subst;clear R;inversion R1;subst;clear R1.
destruct a as [[size]| |];try discriminate A.
destruct(alloc_array_call _ _ _ _ s t hp fp sp ret (proj1 M) P O L E) as (_ & Fit & Ptr & Ord & Mem).
eexists;split;[exact Ptr|split;[exact Ord|split;[lia|rewrite Mem;reflexivity]]].
Qed.

Definition header_frame {F} (p:prog 64):=forall (s t:state 64 F) tab cell ret,
mapped s ->has_word s(strlit "t")tab ->w2n cell+8<=w2n tab ->w2n tab+88<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->protected_transition s t cell.

Lemma header_return {F} e:@header_frame F (panLang.Return e).
Proof.
intros s t tab cell ret M T Low Fit E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e);[|discriminate E];destruct(_ <=? _) in E;[injection E as _ <-|discriminate E].
intros hp fp sp P O L;exists hp;split;[exact P|split;[exact O|split;reflexivity]].
Qed.
Lemma header_local {F} k sh e q:k<>strlit "t" ->@header_frame F q ->@header_frame F (Dec k sh e q).
Proof.
intros Ne IH s t tab cell ret M T Low Fit E;destruct(returned_decl _ _ _ _ _ _ _ E) as (v & z & _ & Body & ->).
assert(Tb:has_word(set_var k v s)(strlit "t")tab) by (unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact T).
exact(IH (set_var k v s) z tab cell ret M Tb Low Fit Body).
Qed.
Lemma header_allocate {F} k sh f args q:f=strlit "alloc" ->k<>strlit "t" ->
@header_frame F q ->@header_frame F (DecCall k sh f args q).
Proof.
intros -> Ne IH s t tab cell ret M T Low Fit E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & v & mid & last & _ & L & Call & Body & ->).
rewrite(proj1 M) in L;lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Tb:has_word bound(strlit "t")tab) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact T).
assert(Mb:mapped bound) by exact(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Call M).
exact(transitive_protection s bound last cell (allocation_protects_cell _ _ _ _ (dec_clock s) _ _ _ L M Call)(IH bound last tab cell ret Mb Tb Low Fit Body)).
Qed.
Import QfY.
Lemma header_store {F} e off q:off<88 ->@header_frame F q ->
@header_frame F (Seq(Store(increment(strlit "t")(n2w off))e)q).
Proof.
intros Off IH s t tab cell ret M T Low Fit E;destruct(return_after_store _ _ _ _ _ _ E) as (u & Write & End).
destruct(store_keeps_bindings _ _ _ _ Write) as (Lu & Gu).
assert(Tu:has_word u(strlit "t")tab) by (unfold has_word;rewrite Lu;exact T).
assert(Clean:memory u cell=memory s cell) by (eapply(store_above s u (increment(strlit "t")(n2w off)) e (tab+n2w off)%w (w2n tab));[exact M|apply increment_eval;exact T|rewrite frame_slot_offset by lia;lia|exact Write|lia]).
intros hp fp sp P O B;assert(Pu:arena_pointers u hp fp sp) by (unfold arena_pointers;rewrite Gu;exact P).
destruct(IH _ _ _ _ _ (mapped_preserved _ _ _ _ Write M) Tu Low Fit End _ _ _ Pu O B) as (q' & Q & Ord & Grow & Mem).
exists q';split;[exact Q|split;[exact Ord|split;[exact Grow|congruence]]].
Qed.
Lemma header_read {F} a q:falls_through a=true ->read_only no_reads a=true ->QaM.framed(strlit "t")a=true ->
@header_frame F q ->@header_frame F (Seq a q).
Proof.
intros Flow Read Frame IH s t tab cell ret M T Low Fit E;destruct(returning_sequence _ _ _ _ _ Flow E) as (u & A & B).
pose proof(read_only_sound _ (@no_reads_sound F) _ Read _ _ _ (proj1 M) A) as MG.
assert(Tu:has_word u(strlit "t")tab) by (unfold has_word;rewrite(QaM.framed_sound _ _ Frame _ _ _ A Logic.I);exact T).
intros hp fp sp P O H;assert(Pu:arena_pointers u hp fp sp) by (unfold arena_pointers;rewrite(f_equal snd MG:globals u=globals s);exact P).
destruct(IH _ _ _ _ _ (mapped_preserved _ _ _ _ A M) Tu Low Fit B _ _ _ Pu O H) as (r & Q & Ord & Grow & Mem).
exists r;split;[exact Q|split;[exact Ord|split;[exact Grow|rewrite Mem,(f_equal fst MG:memory u=memory s);reflexivity]]].
Qed.
Definition constructor_tail:=match function_body guestFn_htab_new with DecCall _ _ _ _ q=>q|_=>Skip end.
Lemma checked_header_frame {F}:@header_frame F constructor_tail.
Proof.
unfold constructor_tail,function_body;cbn [guestFn_htab_new body].
repeat first [apply header_return|apply header_local;[discriminate|]|eapply header_allocate;[reflexivity|discriminate|]|
lazymatch goal with |- header_frame (Seq(Store(Op asm.Add [_;Const(n2w ?off)])?e)?q)=>
apply(header_store e off q);[vm_compute;reflexivity|] end|apply header_read;[reflexivity|reflexivity|reflexivity|]].
Qed.
Theorem htab_new_preserves {F} (s t:state 64 F) ret cell:mapped s ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->protected_transition s t cell.
Proof.
intros M E hp fp sp P O Low;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & v & mid & last & Args & L & Call & Body & ->).
cbn [OPT_MMAP eval] in Args;injection Args as <-;rewrite(proj1 M) in L.
destruct(alloc_array_call _ _ _ _ (dec_clock s) mid hp fp sp v (proj1 M) P O L Call) as (-> & Room & Ptr & Ord & Mem).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(T:has_word bound(strlit "t")hp) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(w2n(n2w 88:word 64)) with 88 in Room.
destruct(checked_header_frame bound last hp cell ret (mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Call M) T Low ltac:(pose proof(w2n_lt(heap_next hp(n2w 88)));lia) Body _ _ _ Ptr Ord ltac:(lia)) as (r & Q & Ok & Grow & Kept).
exists r;split;[exact Q|split;[exact Ok|split;[lia|exact(eq_trans Kept (f_equal(fun m=>m cell)Mem))]]].
Qed.
End QeZ.

Module Qjb.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QaRp QcD QbgS.

Import QeZ QfY Qer.
Definition ts_key:=strlit "ts".
Definition fresh_tail_frame {F} (p:prog 64):=forall (s t:state 64 F) base cell ret,
mapped s ->FLOOKUP(globals s)ts_key=Some(ValWord base) ->w2n cell+8<=w2n base ->w2n base+72<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->protected_transition s t cell.
Definition ts_address off:exp 64:=Op asm.Add [Var Global ts_key;Const(n2w off)].
Lemma ts_eval {F} (s:state 64 F) base off:FLOOKUP(globals s)ts_key=Some(ValWord base) ->
eval s(ts_address off)=Some(ValWord(base+n2w off)%w).
Proof.
intro V;cbn [ts_address eval OPT_MMAP];rewrite V;change(Some(ValWord(base+(n2w off+n2w 0))%w)=Some(ValWord(base+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma fresh_store {F} off e q:off<72 ->@fresh_tail_frame F q ->
@fresh_tail_frame F (Seq(Store(ts_address off)e)q).
Proof.
intros Off IH s t base cell ret M T Low Fit E;destruct(return_after_store _ _ _ _ _ _ E) as (u & Write & End).
pose proof(proj2(store_keeps_bindings _ _ _ _ Write)) as G.
assert(Clean:memory u cell=memory s cell) by (eapply(store_above s u (ts_address off) e (base+n2w off)%w (w2n base));[exact M|apply ts_eval;exact T|rewrite frame_slot_offset by lia;lia|exact Write|lia]).
intros hp fp sp P O L;assert(Pu:arena_pointers u hp fp sp) by (unfold arena_pointers;rewrite G;exact P).
destruct(IH u t base cell ret (mapped_preserved _ _ _ _ Write M) ltac:(rewrite G;exact T) Low Fit End _ _ _ Pu O L) as (q' & Q & Ok & Grow & Kept).
exists q';split;[exact Q|split;[exact Ok|split;[exact Grow|congruence]]].
Qed.
Definition new_table_name:=strlit "htab_new".
Lemma new_table_effect {F} (s z:state 64 F) vs pc ls rt v cell:
lookup_code(code s)new_table_name vs=Some(pc,(ls,rt)) ->mapped s ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
protected_transition s z cell /\ FLOOKUP(globals z)ts_key=FLOOKUP(globals s)ts_key.
Proof.
intros L M E;assert(Fn:FLOOKUP guest_table new_table_name=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L) as ->.
split;[exact(htab_new_preserves (set_locals ls(dec_clock s)) z v cell M E)|].
rewrite(proj1 M) in L;apply(checked_keys_sound ts_key new_table_name ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) z _ (proj1 M) E).
Qed.
Lemma fresh_bind {F} key es q:@fresh_tail_frame F q ->@fresh_tail_frame F(DecCall key One new_table_name es q).
Proof.
intros IH s t base cell ret M Ts Low Fit E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & v & z & last & _ & L & Call & Body & ->).
destruct(new_table_effect _ _ _ _ _ _ _ cell L M Call) as (Pre & G).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Tb:FLOOKUP(globals bound)ts_key=Some(ValWord base)) by exact(eq_trans G Ts).
exact(transitive_protection s bound last cell Pre (IH bound last base cell ret (mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Call M) Tb Low Fit Body)).
Qed.
Lemma fresh_call {F} key es q:@fresh_tail_frame F q ->
@fresh_tail_frame F(Seq(Call(Some(Some(Local,key),None))new_table_name es)q).
Proof.
intros IH s t base cell ret M Ts Low Fit E;destruct(returning_sequence (Call(Some(Some(Local,key),None))new_table_name es) q s t ret eq_refl E) as (u & Done & Tail).
destruct(assignment_call _ _ _ _ _ Done) as (vs & pc & ls & rt & v & z & _ & L & Call & ->).
destruct(new_table_effect _ _ _ _ _ _ _ cell L M Call) as (Pre & G).
lazymatch type of Tail with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Tb:FLOOKUP(globals bound)ts_key=Some(ValWord base)) by exact(eq_trans G Ts).
exact(transitive_protection s bound t cell Pre (IH bound t base cell ret (mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Call M) Tb Low Fit Tail)).
Qed.
Lemma independent_global_arenas {F} (s:state 64 F) key v hp fp sp:
key<>strlit "heap_ptr" ->key<>strlit "frame_mem_ptr" ->key<>strlit "scratch_ptr" ->
arena_pointers s hp fp sp ->arena_pointers(set_global key v s)hp fp sp.
Proof.
intros H1 H2 H3 (P & Fp & S);unfold arena_pointers;cbn [set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
repeat split;repeat destruct(decide _);congruence.
Qed.
Lemma fresh_return {F}:@fresh_tail_frame F (Seq(Assign Global(strlit "journal_n")(Const(n2w 0)))(panLang.Return(Const(n2w 0)))).
Proof.
intros s t base cell ret M Ts Low Fit E;destruct(returning_sequence (Assign Global(strlit "journal_n")(Const(n2w 0))) _ s t ret eq_refl E) as (u & A & B).
rewrite evaluate_eqn in A;cbn [evaluate_body eval] in A;destruct(is_valid_value _ _ _ _) in A;[injection A as <-|discriminate A].
rewrite evaluate_eqn in B;cbn [evaluate_body eval] in B;injection B as _ <-.
intros hp fp sp P O L;exists hp;split;[apply independent_global_arenas;discriminate || exact P|split;[exact O|split;reflexivity]].
Qed.
Definition fresh_tail:=match function_body guestFn_state_fresh_tx with Seq _ q=>q|_=>Skip end.
Lemma checked_fresh_tail {F}:@fresh_tail_frame F fresh_tail.
Proof.
unfold fresh_tail,function_body;cbn [guestFn_state_fresh_tx body].
repeat first [apply fresh_return|apply fresh_bind|apply fresh_call|
lazymatch goal with |- fresh_tail_frame (Seq(Store(Op asm.Add [_;Const(n2w ?off)])?e)?q)=>
apply(fresh_store off e q);[vm_compute;reflexivity|] end].
Qed.

Theorem fresh_transaction_preserves {F} (s t:state 64 F) ret cell:
mapped s ->evaluate(function_body guestFn_state_fresh_tx,s)=(Some(panSem.Return ret),t) ->protected_transition s t cell.
Proof.
intros M E hp fp sp Ptr O Below;set(first:=Call(Some(Some(Global,ts_key),None))(strlit "alloc")[Const(n2w 72:word 64)]).
change(evaluate(Seq first fresh_tail,s)=(Some(panSem.Return ret),t)) in E.
destruct(returning_sequence first fresh_tail s t ret eq_refl E) as (u & Allocate & Finish).
unfold first in Allocate;rewrite evaluate_eqn in Allocate;cbn [evaluate_body OPT_MMAP eval option.OPTION_BIND] in Allocate.
destruct(lookup_code(code s)(strlit "alloc")[ValWord(n2w 72:word 64)]) as [[pc [ls sh]]|] eqn:L;[|discriminate Allocate];destruct(clock s=?0) in Allocate;[discriminate Allocate|];rewrite fix_clock_evaluate in Allocate.
destruct(evaluate(pc,set_locals ls(dec_clock s))) as [[r|] z] eqn:Call;[destruct r|];try discriminate Allocate.
destruct(negb _) in Allocate;[discriminate Allocate|];destruct(is_valid_value _ _ _ _) in Allocate;[injection Allocate as <-|discriminate Allocate].
rewrite(proj1 M) in L;destruct(alloc_array_call _ _ _ _ (dec_clock s) z hp fp sp v (proj1 M) Ptr O L Call) as (-> & Room & Q & Ok & Mem).
lazymatch type of Finish with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Mb:mapped bound) by exact(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Call M).
assert(Ts:FLOOKUP(globals bound)ts_key=Some(ValWord hp)) by (unfold bound;cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Pb:arena_pointers bound (heap_next hp(n2w 72)) fp sp) by (apply (independent_global_arenas (set_locals(locals s)z) ts_key (ValWord hp));[discriminate|discriminate|discriminate|exact Q]).
change(w2n(n2w 72:word 64)) with 72 in Room.
destruct(checked_fresh_tail bound t hp cell ret Mb Ts Below ltac:(pose proof(w2n_lt(heap_next hp(n2w 72)));lia) Finish _ _ _ Pb Ok ltac:(lia)) as (next & Pt & Ot & Grow & Clean).
exists next;split;[exact Pt|split;[exact Ot|split;[lia|exact(eq_trans Clean(f_equal(fun m=>m cell)Mem))]]].
Qed.
End Qjb.

Module QacJ.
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
Import QN QT QU QsE Qut QbQ Qfn QaZ QaC Qa8 QGC Qcs Qda QZ QaT Qau QaC6 Qae.
Open Scope N_scope.
Local Opaque evaluate.
Definition be_cursor:=strlit "i".
Definition be_address:exp 64:=Op asm.Add [Var Local(strlit "dst");Var Local be_cursor].
Definition be_iteration:=match function_body guestFn_rlp_put_be with Dec _ _ _ (Seq (While _ b) _)=>b|_=>Skip end.

Lemma be_iteration_range {F} (s t:state 64 F) dst i size:
has_word s(strlit "dst")dst ->has_word s be_cursor i ->0<w2n i<=size ->
w2n dst+size<=dimword 64 ->evaluate(be_iteration,s)=(None,t) ->
has_word t(strlit "dst")dst /\has_word t be_cursor (i-n2w 1)%w /\
globals t=globals s /\unchanged_around_bytes s t (w2n dst) size.
Proof.
intros D I Range Fit E.
destruct(seq_done _ _ _ _ E) as (u & Down & Rest).
destruct(assignment_state _ _ _ _ Down) as (v & V & ->).
cbn [eval OPT_MMAP] in V;rewrite I in V;injection V as <-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(u:=st) in * end.
assert(Du:has_word u(strlit "dst")dst) by (unfold has_word,u;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Iu:has_word u be_cursor(i-n2w 1)%w) by (unfold has_word,u;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(seq_done _ _ _ _ Rest) as (z & Store & SetV).
assert(A:eval u be_address=Some(ValWord(dst+(i-n2w 1))%w)) by (cbn [be_address eval OPT_MMAP];rewrite Du,Iu;change (Some(ValWord(dst+((i-n2w 1)+n2w 0))%w)=Some(ValWord(dst+(i-n2w 1))%w));rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Pred:w2n(i-n2w 1)%w=w2n i-1) by (rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(1<=w2n i);lia]).
assert(Bound:w2n dst<=w2n(dst+(i-n2w 1))%w<w2n dst+size).
{ replace (i-n2w 1)%w with (n2w(w2n(i-n2w 1)%w):word 64) by apply n2w_w2n.
rewrite frame_slot_offset by lia;lia. }
destruct(byte_write_range _ _ u z _ _ _ A Bound Store) as (L & G & Mem).
destruct(assignment_state _ _ _ _ SetV) as (w & W & ->).
split;[|split;[|split;[exact G|exact Mem]]];unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;assumption.
Qed.

Lemma be_loop_range {F} size dst:
w2n dst+size<=dimword 64 ->forall i (s t:state 64 F),
has_word s(strlit "dst")dst ->has_word s be_cursor i ->w2n i<=size ->
evaluate(While(positive_guard be_cursor)be_iteration,s)=(None,t) ->
globals t=globals s /\unchanged_around_bytes s t (w2n dst) size.
Proof.
intros Fit i;remember(w2n i) as k eqn:Rank;revert i Rank.
induction k as [k IH] using (well_founded_induction N.lt_wf_0).
intros i -> s t D I Range E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s (positive_guard be_cursor)) as [[[w]| |]|] eqn:Test;try discriminate E.
destruct(negb _) eqn:Taken;[|injection E as <-;split;[reflexivity|intros a _;reflexivity]].
apply Bool.negb_true_iff in Taken.
assert(Nonzero:w<>n2w 0) by (intro Eq;apply(proj2(bool_decide_spec _)) in Eq;congruence).
destruct(positive_guard_word _ _ _ Test Nonzero) as (j & J & Pos).
unfold has_word in J;rewrite I in J;injection J as <-.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(be_iteration,dec_clock s)) as [[r|] u] eqn:Run.
{ pose proof(byte_assign_exit be_iteration eq_refl _ _ _ Run);destruct r;contradiction || discriminate E. }
destruct(be_iteration_range (dec_clock s) u dst i size D I (conj Pos Range) Fit Run) as (Du & Iu & Gu & Mu).
assert(Pred:w2n(i-n2w 1)%w=w2n i-1) by (rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(1<=w2n i);lia]).
destruct(IH (w2n(i-n2w 1)%w) ltac:(rewrite Pred;lia) _ eq_refl u t Du Iu ltac:(lia) E) as (Gt & Mt).
split;[exact(eq_trans Gt Gu)|intros a A;exact(eq_trans(Mt a A)(Mu a A))].
Qed.

Theorem rlp_put_be_output {F} (s t:state 64 F) dst len ret:
has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->
w2n dst+w2n len<=dimword 64 ->
evaluate(function_body guestFn_rlp_put_be,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\unchanged_around_bytes s t (w2n dst) (w2n len).
Proof.
intros D Narg Fit E;destruct(returned_decl _ _ _ _ _ _ _ E) as (v & last & Value & Run & ->).
change(FLOOKUP(locals s)(strlit "n")=Some v) in Value;rewrite Narg in Value;injection Value as <-.
destruct(seq_return_after _ _ _ _ _ (fun a b w=>byte_loop_no_return _ be_iteration a b w eq_refl) Run) as (u & Loop & Ret).
pose proof(return_zero_state _ _ _ Ret) as ->.
eapply(be_loop_range (w2n len) dst Fit len (set_var be_cursor (ValWord len) s) u);[| |lia|exact Loop];
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D || reflexivity.
Qed.

Import QEi QbTV.
Lemma be_length_count {F} fuel:forall (s t:state 64 F) w n,
has_word s(strlit "v")w ->has_word s(strlit "n")(n2w n) ->w2n w<256^fuel ->
evaluate(be_len_loop,s)=(None,t) ->exists len,has_word t(strlit "n")(n2w len) /\len<=n+fuel.
Proof.
induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s t w n W Count Bound E;unfold be_len_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body nonzero_guard eval] in E;rewrite W in E;cbn [ValWord asm.word_cmp] in E.
destruct(bool_decide(w=n2w 0)) eqn:Z;cbn [negb] in E.
- change(negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in E;injection E as <-;exists n;split;[exact Count|lia].
- change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in E.
assert(Nz:0<w2n w) by (destruct(N.eq_dec(w2n w)0) as [Q|];[assert(w=n2w 0) as Eq by (apply word_eq_w2n;exact Q);apply(proj2(bool_decide_spec _)) in Eq;congruence|lia]).
assert(Pos:fuel<>0) by (intros ->;cbn in Bound;lia).
assert(Small:w2n(word_lsr w 8)<256^(fuel-1)).
{ rewrite w2n_lsr;apply N.Div0.div_lt_upper_bound;change(w2n w<256*256^(fuel-1)).
rewrite <-N.pow_succ_r';replace(N.succ(fuel-1)) with fuel by lia;exact Bound. }
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
set(b:=Seq(shift_byte(strlit "v"))(be_tail guestFn_rlp_be_len)) in *.
destruct(evaluate(b,dec_clock s)) as [[r|] u] eqn:Body.
{ pose proof(byte_assign_exit b eq_refl _ _ _ Body);destruct r;contradiction || discriminate E. }
pose proof(shift_byte_step (strlit "v") (be_tail guestFn_rlp_be_len) (dec_clock s) w W eq_refl) as V;fold b in V;rewrite Body in V.
pose proof(counter_effect_sound (strlit "n") b 1 eq_refl (dec_clock s) (n2w n) Count) as Inc;rewrite Body in Inc;cbn [effect_post] in Inc;rewrite word_add_n2w in Inc.
destruct(IH (fuel-1) ltac:(lia) u t _ (n+1) V Inc Small E) as (len & L & B).
exists len;split;[exact L|lia].
Qed.

Theorem rlp_be_length_result {F} (s t:state 64 F) w ret:
has_word s(strlit "v")w ->evaluate(function_body guestFn_rlp_be_len,s)=(Some(panSem.Return ret),t) ->
exists len,ret=ValWord(n2w len) /\len<=8.
Proof.
intros W E;destruct(returned_decl _ _ _ _ _ _ _ E) as (v & last & [= <-] & Run & ->).
destruct(seq_return_after _ _ _ _ _ (fun a b w=>byte_loop_no_return _ (Seq(shift_byte(strlit "v"))(be_tail guestFn_rlp_be_len)) a b w eq_refl) Run) as (u & Loop & Ret).
set(start:=set_var(strlit "n")(ValWord(n2w 0))s) in *.
assert(V:has_word start(strlit "v")w) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact W).
assert(Nn:has_word start(strlit "n")(n2w 0)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(be_length_count 8 start u w 0 V Nn (w2n_lt w) Loop) as (len & L & Bound).
rewrite evaluate_eqn in Ret;cbn [evaluate_body eval] in Ret;rewrite L in Ret;destruct(_ <=? _) in Ret;[injection Ret as <- _|discriminate Ret];exists len;auto.
Qed.
End QacJ.

Module QcJy.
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
Import QN QT QU QsE Qut QbQ Qfn QaZ QaC Qa8 QGC Qcs Qda QZ QaT Qau QaC6 Qae.
Open Scope N_scope.
Local Opaque evaluate.
Import QacJ QEi QbTV QcG QaF QaO QdG QgF QbE3 QtW Qf4 Qq1 Qzi QL6 QdQ Qd0 Qyi Qa0a QQ QrR Qm5.
Definition be_return:prog 64:=panLang.Return(Const(n2w 0)).
Lemma effect_countdown_work {F} key rest b:counter_effect key rest=Some 0 ->
let body:=Seq(subtract_one key)rest in @fine_budget F statement_steps body b ->
let loop:=While(Qzi.positive_guard key)body in forall (s:state 64 F) r t k,mapped s ->
evaluate(loop,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps loop s=Some k ->
k<=statement_steps loop+(statement_steps loop+b)*ordered_index w2n s key.
Proof.
intros Keep body Paid loop s r t k M E Ok W.
eapply(ranked_fine_work statement_steps _ _ (fun st j=>mapped st /\ j=ordered_index w2n st key) b);
[|exact(conj M eq_refl)|exact E|exact Ok|exact W].
intros st j v res u [Map ->] G Nz _ Run Good;split;[intros h H;exact(Paid (dec_clock st) _ _ _ Map Run Good H)|].
destruct(positive_guard_taken _ _ _ G Nz) as (w & Local & Pos);rewrite(ordered_index_word _ _ _ _ Local).
pose proof(countdown_step key rest (dec_clock st) w Local Keep) as Step;fold body in Step;rewrite Run in Step.
assert(Pred:w2n(w-n2w 1)%w=w2n w-1) by (rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(1<=w2n w);lia]).
destruct res as [[]|];try exact Pos;try contradiction.
exists(w2n w-1);split;[lia|split;[exact(mapped_preserved _ _ _ _ Run Map)|rewrite(ordered_index_word _ _ _ _ Step);lia]].
Qed.

Definition be_writer_price n:=2+(1+((4+(4+15)*n)+2)).
Lemma rlp_put_be_work {F} (s:state 64 F) len:
mapped s ->has_word s(strlit "n")len ->
work_at s (function_body guestFn_rlp_put_be) (be_writer_price(w2n len)).
Proof.
intros M Len r t k E ok W;unfold be_writer_price.
change(function_body guestFn_rlp_put_be) with (Dec be_cursor One (Var Local(strlit "n")) (Seq be_put_loop be_return)) in E,W.
refine(fine_decl_at _ _ _ _ _ _ _ _ _ _ E ok W);intros v Init u o h;change(FLOOKUP(locals s)(strlit "n")=Some v) in Init;rewrite Len in Init;injection Init as <-.
set(entry:=set_var be_cursor(ValWord len)s).
apply(sequence_work_at be_put_loop be_return _ 2 entry M).
- intros res last j Run nt J.
pose proof(effect_countdown_work be_cursor (be_tail guestFn_rlp_put_be) 15 eq_refl
(@normal_quote_sound F no_prices empty_prices_sound be_iteration 15 eq_refl) entry res last j M Run nt J) as Cost.
assert(I:has_word entry be_cursor len) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite(ordered_index_word _ _ _ _ I) in Cost;exact Cost.
- exact(@normal_quote_sound F no_prices empty_prices_sound be_return 2 eq_refl).
Qed.
End QcJy.

Module QwZ.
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
Import QN QT QU QsE Qut QbQ Qfn QaZ QaC Qa8 QGC Qcs Qda QZ QaT Qau QaC6 Qae.
Open Scope N_scope.
Local Opaque evaluate.
Import QacJ QEi QbTV QcG QaF QaO QdG QgF QbE3 QtW Qf4 Qq1 Qzi QL6 QdQ Qd0 Qyi Qa0a QQ QrR Qm5.
Import QcJy Qxp QhH QgT.
Definition word_encoder:=function_body guestFn_rlp_encode_word.
Definition word_guards:=match word_encoder with Seq a (Seq b _)=>(a,b)|_=>(Skip,Skip) end.
Definition word_long:=match word_encoder with Seq _ (Seq _ b)=>b|_=>Skip end.
Definition word_payload:=match word_long with DecCall _ _ _ _ b=>b|_=>Skip end.
Definition word_prefix:=match word_payload with Seq a _=>a|_=>Skip end.
Definition word_write:=match word_payload with Seq _ (Seq a _)=>a|_=>Skip end.
Definition word_result:=match word_payload with Seq _ (Seq _ b)=>b|_=>Skip end.
Local Opaque guest_table affine_prices.
Lemma plain_call_price {F} (s:state 64 F) f es price:
(forall vs p ls sh, OPT_MMAP(eval s) es=Some vs ->lookup_code(code s) f vs=Some(p,(ls,sh)) ->
work_at(set_locals ls(dec_clock s)) p price) ->
work_at s (Call(Some(None,None)) f es) (statement_steps(Call(Some(None,None)) f es)+price).
Proof.
intros Paid r t k E Ok W;rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection W as <-;lia].
destruct(lookup_code _ _ _) as [[p [ls sh]]|] eqn:L;[|injection W as <-;lia].
destruct(clock s=?0);[injection W as <-;lia|];rewrite fix_clock_evaluate in E.
set(entry:=set_locals ls(dec_clock s)) in *.
destruct(evaluate(p,entry)) as [res u] eqn:R.
assert(Good:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct(source_work_total statement_steps p entry) as (j & J);rewrite J in W.
pose proof(Paid _ _ _ _ eq_refl L res u j R Good J);destruct res as [[]|];injection W as <-;lia.
Qed.

Lemma length_price {F}:@fine_budget F statement_steps (function_body guestFn_rlp_be_len) 113.
Proof.
eapply (@add_with_ticks_sound F (affine_prices 1) (strlit "rlp_be_len") (@affine_prices_sound F 1) (strlit "rlp_be_len") [(strlit "v",One)] _ One);
vm_compute;reflexivity.
Qed.

Lemma word_writer_site {F} (s:state 64 F) n:mapped s ->has_word s(strlit "ll")(n2w n) ->n<=8 ->
work_at s word_write (6+161).
Proof.
intros M Len Bound;unfold word_write,word_payload,word_long,word_encoder;cbn [function_body guestFn_rlp_encode_word body].
apply plain_call_price;intros vs pc ls sh Args Look.
cbn [OPT_MMAP] in Args;destruct(eval s (Op asm.Add _)) as [dst|] in Args;[|discriminate Args].
destruct(eval s (Var Local(strlit "w"))) as [w|] in Args;[|discriminate Args].
change(eval s (Var Local(strlit "ll"))=Some(ValWord(n2w n))) in Len;rewrite Len in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "rlp_put_be")=Some([(strlit "dst",One);(strlit "v",One);(strlit "n",One)],(function_body guestFn_rlp_put_be,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
intros r t k E Ok W;eapply N.le_trans;[refine(rlp_put_be_work _ (n2w n) _ _ _ _ _ E Ok W);[exact M|]|].
- unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- unfold be_writer_price;rewrite w2n_n2w,N.mod_small by (change(n<18446744073709551616);lia);lia.
Qed.
End QwZ.

Module Qes.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG QacI.
Import QV6 Q2r QvW Qbu Qbh.
Import QkP Qb4.
Import Qjb.
Import QwZ QacJ Qa8 Qc9.
Definition encoded_range {F} (s t:state 64 F) (dst:word 64) (ret:panSem.v 64):=
exists n,1<=n<=9 /\ret=ValWord(n2w n) /\globals t=globals s /\unchanged_around_bytes s t (w2n dst) n.
Lemma encoding_return {F} (s t:state 64 F) e w ret:
eval s e=Some(ValWord w) ->evaluate(panLang.Return e,s)=(Some(panSem.Return ret),t) ->ret=ValWord w /\t=empty_locals s.
Proof. intros V E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite V in E;destruct(_ <=? _) in E;[injection E as <- <-;auto|discriminate E]. Qed.

Lemma short_encoding_arm {F} (s t:state 64 F) g value tail ret dst:
has_word s(strlit "dst")dst ->
evaluate(Seq(If g (Seq(StoreByte(loc "dst")value)(panLang.Return(Const(n2w 1)))) Skip)tail,s)=(Some(panSem.Return ret),t) ->
encoded_range s t dst ret \/ evaluate(tail,s)=(Some(panSem.Return ret),t).
Proof.
intros D E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body] in E.
destruct(eval s g) as [[[w]| |]|];try discriminate E;destruct(negb _).
2:{ rewrite(evaluate_eqn Skip) in E;right;exact E. }
rewrite(evaluate_eqn(Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(StoreByte(loc "dst")value,s)) as [[err|] u] eqn:Store.
{ rewrite evaluate_eqn in Store;cbn [evaluate_body] in Store;change(eval s(loc "dst")=Some(ValWord dst)) in D;rewrite D in Store.
destruct(eval s value) as [[[v]| |]|] in Store;try discriminate E;try (injection Store as <- _;discriminate E).
cbn [ValWord] in Store;destruct(mem_store_byte _ _ _ _ _) in Store;[discriminate Store|injection Store as <- _;discriminate E]. }
rewrite(evaluate_eqn(panLang.Return _)) in E;cbn [evaluate_body eval] in E;injection E as <- <-.
destruct(byte_write_range (loc "dst") value s u dst (w2n dst) 1 D ltac:(lia) Store) as (_ & G & Mem).
left;exists 1;split;[lia|split;[reflexivity|split;[exact G|exact Mem]]].
Qed.

Definition put_be_field key:=Call(Some(None,None))(strlit "rlp_put_be")
[increment(strlit "dst")(n2w 1);Var Local key;loc "ll"].
Definition sized_be_payload prefix key:=Seq(StoreByte(loc "dst")prefix)(Seq(put_be_field key)word_result).
Definition measured_be_payload prefix key:=DecCall(strlit "ll") One (strlit "rlp_be_len")[Var Local key](sized_be_payload prefix key).

Lemma payload_writer_range {F} key (s t:state 64 F) dst n:
code s=guest_table ->has_word s(strlit "dst")dst ->has_word s(strlit "ll")(n2w n) ->
n<=8 ->w2n dst+9<=dimword 64 ->evaluate(put_be_field key,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\unchanged_around_bytes s t (w2n dst+1) n.
Proof.
intros C D Len Small Fit E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & v & z & Args & Look & Run & _ & ->).
change(OPT_MMAP(eval s)[increment(strlit "dst")(n2w 1);Var Local key;loc "ll"]=Some vs) in Args.
cbn [OPT_MMAP] in Args;rewrite(increment_eval _ _ _ _ D) in Args.
destruct(eval s(Var Local key)) as [w|] in Args;[|discriminate Args].
change(eval s(loc "ll")=Some(ValWord(n2w n))) in Len;rewrite Len in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_put_be")=Some([(strlit "dst",One);(strlit "v",One);(strlit "n",One)],(function_body guestFn_rlp_put_be,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(B:has_word entry(strlit "dst")(dst+n2w 1)%w) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")(n2w n)) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Start:w2n(dst+n2w 1)%w=w2n dst+1) by (rewrite frame_slot_offset by lia;reflexivity).
assert(Length:w2n(n2w n:word 64)=n) by (rewrite w2n_n2w,N.mod_small;[reflexivity|change(n<18446744073709551616);lia]).
destruct(rlp_put_be_output entry z _ _ _ B Nn ltac:(rewrite Start,Length;lia) Run) as (G & Outside).
rewrite Start,Length in Outside;split;[reflexivity|split;[exact G|exact Outside]].
Qed.

Lemma encoded_payload_range {F} prefix key (s t:state 64 F) dst n ret:
code s=guest_table ->has_word s(strlit "dst")dst ->has_word s(strlit "ll")(n2w n) ->
n<=8 ->w2n dst+9<=dimword 64 ->evaluate(sized_be_payload prefix key,s)=(Some(panSem.Return ret),t) ->
encoded_range s t dst ret.
Proof.
intros C D Len Small Fit E;destruct(after_byte_store _ _ _ _ _ _ E) as (u & Store & Rest).
destruct(returning_sequence (put_be_field key) word_result u t ret eq_refl Rest) as (z & Write & Ret).
destruct(byte_write_range (loc "dst") _ s u dst (w2n dst) 1 D ltac:(lia) Store) as (Lu & Gu & First).
assert(Du:has_word u(strlit "dst")dst) by (unfold has_word;rewrite Lu;exact D).
assert(Nu:has_word u(strlit "ll")(n2w n)) by (unfold has_word;rewrite Lu;exact Len).
destruct(payload_writer_range key u z dst n (eq_trans(evaluate_code_invariant _ _ _ _ Store) C) Du Nu Small Fit Write) as (Lz & Gz & RestBytes).
assert(Nz:has_word z(strlit "ll")(n2w n)) by (unfold has_word;rewrite Lz;exact Nu).
assert(Rv:eval z (Op asm.Add [Const(n2w 1);loc "ll"])=Some(ValWord(n2w(1+n)))).
{ cbn [eval loc OPT_MMAP];rewrite Nz;change(Some(ValWord((n2w 1:word 64)+(n2w n+n2w 0))%w)=Some(ValWord(n2w(1+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
destruct(encoding_return _ _ _ _ _ Rv Ret) as (-> & ->);exists(1+n);split;[lia|split;[reflexivity|split;[exact(eq_trans Gz Gu)|]]].
intros a Outside;change(memory z a=memory s a);rewrite RestBytes by (destruct Outside;[left|right];lia);apply First;destruct Outside;[left|right];lia.
Qed.

Lemma measured_be_output {F} prefix key (s t:state 64 F) dst w ret:
code s=guest_table ->has_word s(strlit "dst")dst ->has_word s key w ->
w2n dst+9<=dimword 64 ->evaluate(measured_be_payload prefix key,s)=(Some(panSem.Return ret),t) ->encoded_range s t dst ret.
Proof.
intros C D W Fit Long.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Long) as (vs & pc & ls & sh & len & mid & last & Args & Look & Measure & Write & ->).
change(OPT_MMAP(eval s)[Var Local key]=Some vs) in Args;cbn [OPT_MMAP loc eval] in Args;rewrite W in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_be_len")=Some([(strlit "v",One)],(function_body guestFn_rlp_be_len,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(V:has_word entry(strlit "v")w) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(rlp_be_length_result entry mid w len V Measure) as (n & -> & Small).
pose proof(read_only_sound no_reads (@no_reads_sound F) (function_body guestFn_rlp_be_len) eq_refl entry mid _ C Measure) as Data.
lazymatch type of Write with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Db:has_word bound(strlit "dst")dst) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Nb:has_word bound(strlit "ll")(n2w n)) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(encoded_payload_range prefix key bound last dst n ret (eq_trans(evaluate_code_invariant _ _ _ _ Measure) C) Db Nb Small Fit Write) as (k & K & R & G & Outside).
exists k;split;[exact K|split;[exact R|split;[exact(eq_trans G (f_equal snd Data))|]]].
intros a A;change(memory last a=memory s a);rewrite Outside by exact A;change(memory mid a=memory s a);rewrite(f_equal fst Data:memory mid=memory s);reflexivity.
Qed.

Theorem rlp_word_output_range {F} (s t:state 64 F) dst w ret:
code s=guest_table ->has_word s(strlit "dst")dst ->has_word s(strlit "w")w ->
w2n dst+9<=dimword 64 ->evaluate(word_encoder,s)=(Some(panSem.Return ret),t) ->encoded_range s t dst ret.
Proof.
intros C D W Fit E;destruct(short_encoding_arm _ _ _ _ _ _ _ D E) as [Done|Rest];[exact Done|].
destruct(short_encoding_arm _ _ _ _ _ _ _ D Rest) as [Done|Long];[exact Done|].
exact(measured_be_output (Op asm.Add[Const(n2w 128);loc "ll"]) (strlit "w") s t dst w ret C D W Fit Long).
Qed.

Theorem rlp_header_output_range {F} (s t:state 64 F) dst len ret:
code s=guest_table ->has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->
w2n dst+9<=dimword 64 ->evaluate(function_body guestFn_rlp_write_header,s)=(Some(panSem.Return ret),t) ->encoded_range s t dst ret.
Proof.
intros C D Len Fit E;destruct(short_encoding_arm _ _ _ _ _ _ _ D E) as [Done|Long];[exact Done|].
exact(measured_be_output (Op asm.Add[loc "base";Const(n2w 55);loc "ll"]) (strlit "n") s t dst len ret C D Len Fit Long).
Qed.
End Qes.

Module Qkp.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG QacI.
Import QV6 Q2r QvW Qbu Qbh.
Import QkP Qb4.
Import Qjb.
Definition start_fresh : prog 64 := Call (Some(None,None)) (strlit "state_fresh_tx") [].
Definition set_balance_index : prog 64 := Assign Global (strlit "bal_index") (Op asm.Add [loc "index";Const(n2w 1)]).
Definition from_encoding:=match tx_body with Seq _ (Seq _ q)=>q|_=>Skip end.
Lemma setup_shape:tx_body=Seq start_fresh (Seq set_balance_index from_encoding).
Proof. reflexivity. Qed.

Import ProtectedGlobal QaW.
Lemma fresh_block_pointer {F} (s t:state 64 F) ret :
code s=guest_table ->evaluate(function_body guestFn_state_fresh_tx,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "bo")=FLOOKUP(globals s)(strlit "bo").
Proof.
intros C E;set(first:=Call(Some(Some(Global,ts_key),None))(strlit "alloc")[Const(n2w 72:word 64)]).
change(evaluate(Seq first fresh_tail,s)=(Some(panSem.Return ret),t)) in E.
destruct(returning_sequence first fresh_tail s t ret eq_refl E) as (u & A & Tail).
pose proof(full_globals_sound (strlit "bo") _ (@preserves_key_sound F (strlit "bo") 8) fresh_tail ltac:(vm_compute;reflexivity)
u t _ (eq_trans(evaluate_code_invariant _ _ _ _ A) C) Tail) as End;rewrite End.
unfold first in A;rewrite evaluate_eqn in A;cbn [evaluate_body OPT_MMAP eval option.OPTION_BIND] in A.
destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|discriminate A];destruct(clock s=?0);[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(pc,set_locals ls(dec_clock s))) as [[r|] z] eqn:B;[destruct r|];try discriminate A.
destruct(negb _) in A;[discriminate A|];destruct(is_valid_value _ _ _ _) in A;[injection A as <-|discriminate A].
cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;rewrite C in L.
exact(preserves_key_sound (strlit "bo") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) z _ C B).
Qed.
Theorem transaction_encoding_frame {F} (s t:state 64 F) ret:
mapped s -> evaluate(tx_body,s)=(Some(panSem.Return ret),t) ->
exists enc,reached tx_body s from_encoding enc /\
evaluate(from_encoding,enc)=(Some(panSem.Return ret),t) /\ locals enc=locals s /\
FLOOKUP(globals enc)(strlit "bo")=FLOOKUP(globals s)(strlit "bo") /\
(forall cell,protected_transition s enc cell).
Proof.
intros M E;rewrite setup_shape in E.
destruct(returning_sequence start_fresh _ s t ret eq_refl E) as (u & Fresh & Tail).
destruct(returning_sequence set_balance_index _ u t ret eq_refl Tail) as (enc & Wrote & Run).
assert(R:reached tx_body s from_encoding enc).
{ rewrite setup_shape;eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|apply seq_right_run;exact Wrote]. }
destruct(ordinary_call_exit _ _ _ _ _ Fresh Logic.I) as (vs & pc & ls & sh & v & z & Args & L & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "state_fresh_tx")=Some([],(function_body guestFn_state_fresh_tx,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L) as ->.
unfold set_balance_index in Wrote;rewrite evaluate_eqn in Wrote;cbn [evaluate_body] in Wrote.
destruct(eval _ _) as [idx|] in Wrote;[|discriminate Wrote];destruct(is_valid_value _ _ _ _) in Wrote;[injection Wrote as <-|discriminate Wrote].
eexists;split;[exact R|split;[exact Run|split;[reflexivity|split]]].
- cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact(fresh_block_pointer (set_locals ls(dec_clock s)) z v (proj1 M) Body).
-

intro a;intros hp fp sp Ptr Ok Low.
destruct(fresh_transaction_preserves (set_locals ls(dec_clock s)) z v a M Body hp fp sp Ptr Ok Low)
as (next & P & O & Grow & Cell).
exists next;split;[|split;[exact O|split;assumption]].
exact(independent_global_arenas (set_locals(locals s)z) (strlit "bal_index") idx _ _ _ ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) P).
Qed.
End Qkp.

Module QjD.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG QacI.
Import QV6 Q2r QvW Qbu Qbh.
Import QkP Qb4.
Import Qjb.
Fixpoint length_reader allow (p:prog 64):bool:=match p with
| Seq a b=>length_reader allow a && length_reader allow b
| Call None f _=>allow f
| _=>read_only allow p end.

Lemma length_reader_sound {F} allow (Env:@read_env F allow) p:
length_reader allow p=true ->@preserves_data F p.
Proof.
induction p;try solve [apply(read_only_sound _ Env)].
- cbn [length_reader];intros Q s t r C E;apply andb_true_iff in Q as (A & B).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,s)) as [o u] eqn:U;pose proof(IHp1 A _ _ _ C U) as Data.
destruct o;[injection E as <- <-;exact Data|].
exact(eq_trans(IHp2 B _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ U) C) E) Data).
- destruct o;[apply(read_only_sound _ Env)|].
intros Q s t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(OPT_MMAP _ _) as [vs|];[|injection E as <- <-;reflexivity].
rewrite C in E;destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock s=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as [o u] eqn:U;pose proof(Env _ Q _ _ _ _ L (set_locals ls(dec_clock s)) _ _ C U) as Data.
destruct o as [[]|];try solve [injection E as <- <-;exact Data].
destruct(negb _);injection E as <- <-;exact Data.
Qed.

Fixpoint reader_env (names:list mlstring):mlstring->bool:=
match names with []=>no_reads|f::tail=>grant f (reader_env tail) end.
Fixpoint check_readers (names:list mlstring):bool:=
match names with []=>true|f::tail=>check_readers tail &&
match FLOOKUP guest_table f with Some(_,(body,_))=>length_reader(reader_env tail)body|None=>false end end.
Lemma checked_readers_sound {F} names:
check_readers names=true ->@read_env F (reader_env names).
Proof.
induction names as [|f names IH];[intros _;apply no_reads_sound|].
cbn [check_readers reader_env];intros H;apply andb_true_iff in H as (Tail & Head).
apply grant_sound;[auto|];intros vs pc ls sh Look.
unfold lookup_code in Look;destruct(FLOOKUP guest_table f) as [[ps [b shape]]|] eqn:D;[|discriminate Head].
destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
apply(length_reader_sound _ (IH Tail) _ Head).
Qed.
Definition sizing_readers:=map strlit ["auth_list_payload_len";"auth_payload_len";"rlp_word_encoded_len";
"tx_u256_encoded_len";"u256_byte_length";"u256_bit_length";"bit_length64";"access_list_payload_len";
"rlp_list_header_len";"rlp_header_len";"rlp_be_len"].
Lemma sizing_readers_checked:check_readers sizing_readers=true.
Proof. vm_compute;reflexivity. Qed.
Theorem encoding_bound_read_only {F}:@preserves_data F (function_body guestFn_tx_encode_bound).
Proof.
apply(length_reader_sound _ (checked_readers_sound sizing_readers sizing_readers_checked));vm_compute;reflexivity.
Qed.

Definition encoding_program:=function_body guestFn_tx_encode_generic.
Definition encoding_writes:=match encoding_program with DecCall _ _ _ _ (DecCall _ _ _ _ body)=>body|_=>Skip end.
Definition allocate_encoding:=DecCall(strlit "buf") One (strlit "alloc")[loc "bound"] encoding_writes.
Lemma encoding_allocation_shape:
encoding_program=DecCall(strlit "bound") One (strlit "tx_encode_bound")[loc "tx"] allocate_encoding.
Proof. reflexivity. Qed.






Import Qkp Q45.
End QjD.

Module Qux.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG QacI.
Import QV6 Q2r QvW Qbu Qbh.
Import QkP Qb4.
Import Qjb.
Import QwZ QacJ Qa8 Qc9.
Import QjD Qes Qkp.
Import QamW Q6I.
Lemma u256_byte_length_bound {F} (s t:state 64 F) ret:
code s=guest_table ->evaluate(function_body guestFn_u256_byte_length,s)=(Some(panSem.Return ret),t) ->
exists n,ret=ValWord n /\w2n n<=32.
Proof.
intros C E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & bits & mid & last & Args & Look & Call & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "u256_bit_length")=Some([(strlit "a",Comb[One;One;One;One])],(function_body guestFn_u256_bit_length,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look) as ->.
destruct(u256_bit_length_bound (set_locals ls(dec_clock s)) mid bits C Call) as (w & -> & Small).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Nn:has_word entry(strlit "n")w) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(n:=word_lsr (w+n2w 7)%w 3).
assert(Result:eval entry (panLang.Shift ast.Lsr (increment(strlit "n")(n2w 7)) (Const(n2w 3)))=Some(ValWord n)).
{ cbn [eval];rewrite(increment_eval _ _ _ _ Nn);reflexivity. }
destruct(encoding_return _ _ _ _ _ Result Run) as (-> & _);exists n;split;[reflexivity|].
unfold n;rewrite w2n_lsr,frame_slot_offset by (change(dimword 64) with 18446744073709551616;lia);change((w2n w+7)/8<=32);lia.
Qed.

Import QGC QdQ Qd0.
Definition scalar_bytes:=function_body guestFn_u256_to_be_min.
Definition scalar_iteration:=match scalar_bytes with DecCall _ _ _ _ (Dec _ _ _ (Seq(While _ b)_))=>b|_=>Skip end.
Definition scalar_loop:=While(Cmp asm.Lower(loc "i")(loc "len"))scalar_iteration.
Lemma scalar_iteration_ordinary {F} (s t:state 64 F) r:evaluate(scalar_iteration,s)=(r,t) ->ordinary_exit r.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [scalar_iteration scalar_bytes function_body guestFn_u256_to_be_min body evaluate_body] in E.
destruct(eval s _) as [v|];[destruct(bool_decide _)|];try solve[injection E as <- _;exact Logic.I].
lazymatch type of E with context[evaluate(?b,?st)]=>destruct(evaluate(b,st)) as [o u] eqn:Bind end;injection E as <- <-.
rewrite evaluate_eqn in Bind;cbn [evaluate_body] in Bind.
destruct(OPT_MMAP _ _) in Bind;[destruct(lookup_code _ _ _) as [[p [ls sh]]|] in Bind|];try solve[injection Bind as <- _;exact Logic.I].
destruct(clock _=?0) in Bind;[injection Bind as <- _;exact Logic.I|];rewrite fix_clock_evaluate in Bind.
destruct(evaluate(p,_)) as [[res|] z] eqn:Run in Bind;try destruct res;try solve[injection Bind as <- _;exact Logic.I].
destruct(_ && _)%bool in Bind;[|injection Bind as <- _;exact Logic.I].
lazymatch type of Bind with context[evaluate(?b,?st)]=>destruct(evaluate(b,st)) as [a w] eqn:Tail;injection Bind as <- _;exact(byte_assign_exit b eq_refl _ _ _ Tail) end.
Qed.
Lemma scalar_iteration_frame {F} (s t:state 64 F) dst i len:
code s=guest_table ->has_word s(strlit "out")dst ->has_word s(strlit "i")i ->
w2n i<len ->w2n dst+len<=dimword 64 ->evaluate(scalar_iteration,s)=(None,t) ->
globals t=globals s /\unchanged_around_bytes s t (w2n dst) len.
Proof.
intros C D I Inside Fit E;destruct(normal_decl _ _ _ _ _ _ E) as (pos & last & _ & Bind & ->).
destruct(normal_bind _ _ _ _ _ _ _ Bind) as (vs & pc & ls & sh & limb & mid & z & Args & Look & Call & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "u256_limb")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "i",One)],(function_body guestFn_u256_limb,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (C:code(set_var(strlit "pos")pos s)=guest_table) Fn Look) as ->.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(read_only_sound no_reads (@no_reads_sound F) (function_body guestFn_u256_limb) eq_refl entry mid _ C Call) as Data.
lazymatch type of Body with evaluate(_,?st)=_=>set(staged:=st) in * end.
assert(Dst:has_word staged(strlit "out")dst) by (unfold staged,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact D).
assert(Idx:has_word staged(strlit "i")i) by (unfold staged,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact I).
destruct(seq_done _ _ _ _ Body) as (u & Store & End).
assert(A:eval staged(Op asm.Add[loc "out";loc "i"])=Some(ValWord(dst+i)%w)) by
(cbn [eval loc OPT_MMAP];rewrite Dst,Idx;change(Some(ValWord(dst+(i+n2w 0))%w)=Some(ValWord(dst+i)%w));rewrite(proj1 WORD_ADD_0);reflexivity).
assert(R:w2n dst<=w2n(dst+i)%w<w2n dst+len) by (assert(H:w2n(dst+i)%w=w2n dst+w2n i) by (rewrite <-(n2w_w2n i) at 1;apply frame_slot_offset;lia);lia).
destruct(byte_write_range _ _ staged u _ _ _ A R Store) as (_ & G & Mem).
destruct(assignment_state _ _ _ _ End) as (x & _ & ->).
split;[exact(eq_trans G (f_equal snd Data))|intros a Out;change(memory u a=memory s a);rewrite Mem by exact Out;change(memory mid a=memory s a);rewrite(f_equal fst Data:memory mid=memory s);reflexivity].
Qed.

Lemma scalar_loop_frame {F} (s t:state 64 F) dst len:
code s=guest_table ->has_word s(strlit "out")dst ->has_word s(strlit "len")len ->
w2n dst+w2n len<=dimword 64 ->evaluate(scalar_loop,s)=(None,t) ->
has_word t(strlit "len")len /\globals t=globals s /\unchanged_around_bytes s t (w2n dst)(w2n len).
Proof.
remember(clock s) as fuel;revert s t Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t -> C D Len Fit E;unfold scalar_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s _) as [[[w]| |]|] eqn:G;try discriminate E;destruct(negb _) eqn:Test.
2:{ injection E as <-;split;[exact Len|split;[reflexivity|intros a _;reflexivity]]. }
apply Bool.negb_true_iff in Test;assert(Nz:w<>n2w 0) by (intro Eq;apply(proj2(bool_decide_spec _)) in Eq;congruence).
destruct(lower_true _ _ _ _ G Nz) as (i & upper & I & U & Inside);change(FLOOKUP(locals s)(strlit "len")=Some(ValWord upper)) in U;rewrite Len in U;injection U as <-.
destruct(clock s=?0) eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(scalar_iteration,dec_clock s)) as [[r|] u] eqn:Step.
{ pose proof(scalar_iteration_ordinary _ _ _ Step);destruct r;contradiction || discriminate E. }
destruct(scalar_iteration_frame (dec_clock s) u dst i (w2n len) C D I Inside Fit Step) as (G1 & Mem1).
pose proof(nested_stride_sound (strlit "len") scalar_iteration 0 eq_refl (dec_clock s) len Len) as Lu.
pose proof(nested_stride_sound (strlit "out") scalar_iteration 0 eq_refl (dec_clock s) dst D) as Du.
rewrite Step,(proj1 WORD_ADD_0) in Lu,Du.
pose proof(evaluate_clock _ _ _ _ Step) as T;change(clock u<=clock s-1) in T.
destruct(IH (clock u) ltac:(lia) u t eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Step) C) Du Lu Fit E) as (L & G2 & Mem2).
split;[exact L|split;[exact(eq_trans G2 G1)|intros a A;exact(eq_trans(Mem2 a A)(Mem1 a A))]].
Qed.

Theorem scalar_bytes_output {F} (s t:state 64 F) dst ret:
code s=guest_table ->has_word s(strlit "out")dst ->w2n dst+32<=dimword 64 ->
evaluate(scalar_bytes,s)=(Some(panSem.Return ret),t) ->
exists len,ret=ValWord len /\ w2n len<=32 /\globals t=globals s /\unchanged_around_bytes s t (w2n dst)(w2n len).
Proof.
intros C D Fit E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & v & mid & done_ & Args & Look & Call & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "u256_byte_length")=Some([(strlit "a",Comb[One;One;One;One])],(function_body guestFn_u256_byte_length,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look) as ->.
set(entry:=set_locals ls(dec_clock s)) in *.
destruct(u256_byte_length_bound entry mid v C Call) as (len & -> & Small).
pose proof(length_reader_sound _ (@checked_readers_sound F sizing_readers sizing_readers_checked) (function_body guestFn_u256_byte_length) eq_refl entry mid _ C Call) as Data.
destruct(returned_decl _ _ _ _ _ _ _ Body) as (v & last & [= <-] & Both & ->).
destruct(seq_return_after scalar_loop _ _ _ _ (fun a b w H=>ordinary_while _ _ (@scalar_iteration_ordinary F) a b _ H) Both) as (u & Loop & Ret).
lazymatch type of Loop with evaluate(_,?st)=_=>set(start:=st) in * end.
assert(L:has_word start(strlit "len")len) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(P:has_word start(strlit "out")dst) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact D).
destruct(scalar_loop_frame start u dst len (eq_trans(evaluate_code_invariant _ _ _ _ Call) C) P L ltac:(lia) Loop) as (Lu & Gu & Mem).
destruct(encoding_return u last (loc "len") len ret Lu Ret) as (-> & ->).
exists len;split;[reflexivity|split;[exact Small|split;[exact(eq_trans Gu(f_equal snd Data))|]]].
intros a A;change(memory u a=memory s a);rewrite Mem by exact A;change(memory mid a=memory s a);rewrite(f_equal fst Data:memory mid=memory s);reflexivity.
Qed.
End Qux.

Module QGn.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG QacI.
Import QV6 Q2r QvW Qbu Qbh.
Import QkP Qb4.
Import Qjb.
Import QwZ QacJ Qa8 Qc9.
Import QjD Qes Qkp.
Import QamW Q6I.
Import QlC QcP.
Definition small_header_post {F} (s t:state 64 F) dst ret:=
ret=ValWord(n2w 1:word 64) /\globals t=globals s /\unchanged_around_bytes s t (w2n(dst:word 64)) 1.
Lemma return_single_byte {F} value (s t:state 64 F) ret dst:
has_word s(strlit "dst")dst ->
evaluate(Seq(StoreByte(loc "dst")value)(panLang.Return(Const(n2w 1))),s)=(Some(panSem.Return ret),t) ->
small_header_post s t dst ret.
Proof.
intros D E;destruct(after_byte_store _ _ _ _ _ _ E) as (u & B & Ret).
destruct(encoding_return u t (Const(n2w 1)) (n2w 1) ret eq_refl Ret) as (-> & ->).
destruct(byte_write_range (loc "dst") value s u dst (w2n dst) 1 D ltac:(lia) B) as (_ & G & Mem);split;[reflexivity|split;assumption].
Qed.

Lemma short_header_output {F} (s t:state 64 F) dst len ret:
has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->w2n len<=55 ->
evaluate(function_body guestFn_rlp_write_header,s)=(Some(panSem.Return ret),t) ->
small_header_post s t dst ret.
Proof.
intros D Len Small E;rewrite evaluate_eqn in E;cbn [function_body guestFn_rlp_write_header body evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body eval] in E;rewrite Len in E;cbn [ValWord asm.word_cmp] in E;rewrite word_lo_w2n in E;change(w2n(n2w 55:word 64)) with 55 in E.
assert(No:(55 <? w2n len)=false) by (apply N.ltb_ge;lia);rewrite No in E;cbn [negb] in E.
change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in E.
lazymatch type of E with context[evaluate(?p,s)]=>destruct(evaluate(p,s)) as [[r|] u] eqn:B end.
{ injection E as -> ->;eapply return_single_byte;[exact D|exact B]. }
destruct(seq_done _ _ _ _ B) as (z & _ & Impossible);rewrite evaluate_eqn in Impossible;discriminate Impossible.
Qed.

Definition encode_bytes:=function_body guestFn_rlp_encode_bytes.
Definition string_long:=match encode_bytes with Seq _ q=>q|_=>Skip end.
Definition string_copy:=match string_long with DecCall _ _ _ _ (Seq c _)=>c|_=>Skip end.
Lemma string_copy_range {F} (s t:state 64 F) dst len:
code s=guest_table ->has_word s(strlit "dst")dst ->has_word s(strlit "h")(n2w 1) ->
has_word s(strlit "n")len ->w2n len<=55 ->w2n dst+56<=dimword 64 ->
evaluate(string_copy,s)=(None,t) ->locals t=locals s /\globals t=globals s /\unchanged_around_bytes s t (w2n dst+1)(w2n len).
Proof.
intros C D H Len Small Fit E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & val & z & Args & Look & Call & _ & ->).
assert(A:eval s(Op asm.Add[loc "dst";loc "h"])=Some(ValWord(dst+n2w 1)%w)) by
(cbn [eval loc OPT_MMAP];rewrite D,H;reflexivity).
change(OPT_MMAP(eval s)[Op asm.Add[loc "dst";loc "h"];loc "src";loc "n"]=Some vs) in Args.
cbn [OPT_MMAP] in Args;rewrite A in Args;destruct(eval s(loc "src")) as [src|] in Args;[|discriminate Args].
change(eval s(loc "n")=Some(ValWord len)) in Len;rewrite Len in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Base:has_word entry(strlit "dst")(dst+n2w 1)%w) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")(n2w(w2n len))) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST,n2w_w2n;reflexivity).
assert(Start:w2n(dst+n2w 1)%w=w2n dst+1) by (apply frame_slot_offset;lia).
split;[reflexivity|split;[exact(memcpy_globals entry z _ C Call)|]].
rewrite <-Start;exact(copied_range entry z _ (w2n len) val Base Nn ltac:(change(dimword 64) with 18446744073709551616;lia) ltac:(rewrite Start;lia) Call).
Qed.

Lemma short_string_long {F} (s t:state 64 F) dst len ret:
code s=guest_table ->has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->w2n len<=55 ->
w2n dst+56<=dimword 64 ->evaluate(string_long,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(1+w2n len)) /\globals t=globals s /\unchanged_around_bytes s t (w2n dst)(1+w2n len).
Proof.
intros C D Len Small Fit E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & h & mid & last & Args & Look & Header & Tail & ->).
cbn [OPT_MMAP eval] in Args;rewrite D,Len in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(function_body guestFn_rlp_write_header,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Header with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Base:has_word entry(strlit "dst")dst) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")len) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(short_header_output _ _ _ _ _ Base Nn Small Header) as (-> & G & Prefix).
lazymatch type of Tail with evaluate(_,?st)=_=>set(bound:=st) in * end.
destruct(returning_sequence string_copy _ bound last ret eq_refl Tail) as (u & Copy & Ret).
assert(Db:has_word bound(strlit "dst")dst) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Nb:has_word bound(strlit "n")len) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(Hb:has_word bound(strlit "h")(n2w 1)) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(string_copy_range bound u dst len (eq_trans(evaluate_code_invariant _ _ _ _ Header) C) Db Hb Nb Small Fit Copy) as (L & G' & Bytes).
assert(V:eval u(Op asm.Add[loc "h";loc "n"])=Some(ValWord(n2w(1+w2n len)))).
{ cbn [eval loc OPT_MMAP];rewrite L,Hb,Nb;change(Some(ValWord(n2w 1+(len+n2w 0))%w)=Some(ValWord(n2w(1+w2n len))));rewrite(proj1 WORD_ADD_0),<-word_add_n2w,n2w_w2n;reflexivity. }
destruct(encoding_return u last _ _ _ V Ret) as (-> & ->).
split;[reflexivity|split;[exact(eq_trans G' G)|]];intros a Outside;change(memory u a=memory s a);rewrite Bytes by (destruct Outside;[left|right];lia).
apply Prefix;destruct Outside;[left|right];lia.
Qed.

Lemma byte_string_cases {F} (s t:state 64 F) dst len ret (post:Prop):
has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->
(small_header_post s t dst ret ->post) ->
(forall u:state 64 F,code u=code s ->memaddrs u=memaddrs s ->has_word u(strlit "dst")dst ->has_word u(strlit "n")len ->
globals u=globals s ->memory u=memory s ->evaluate(string_long,u)=(Some(panSem.Return ret),t) ->post) ->
evaluate(encode_bytes,s)=(Some(panSem.Return ret),t) ->post.
Proof.
intros D Len Early Fallback E.
rewrite evaluate_eqn in E;cbn [encode_bytes function_body guestFn_rlp_encode_bytes body evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body] in E;destruct(eval s _) as [[[w]| |]|] eqn:Cond;try discriminate E;destruct(negb _).
2:{ rewrite(evaluate_eqn Skip) in E;exact(Fallback s eq_refl eq_refl D Len eq_refl eq_refl E). }
rewrite(evaluate_eqn(Dec _ _ _ _)) in E;cbn [evaluate_body] in E;destruct(eval s (LoadByte(Var Local(strlit "src")))) as [v|] eqn:Byte in E;[|discriminate E];destruct(bool_decide _) in E;[|discriminate E].
set(bound:=set_locals(locals s |+ (strlit "b",v)) s) in *.
assert(Db:has_word bound(strlit "dst")dst) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
rewrite(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body] in E;destruct(eval bound _) as [[[test]| |]|] eqn:Cmp;try discriminate E;destruct(negb _).
- lazymatch type of E with context[evaluate(?p,bound)]=>destruct(evaluate(p,bound)) as [[r|] u] eqn:Arm end.
+ injection E as -> <-;destruct(return_single_byte _ _ _ _ _ Db Arm) as (V & G & Mem);apply Early;exact(conj V(conj G Mem)).
+ destruct(seq_done _ _ _ _ Arm) as (z & _ & Impossible);rewrite evaluate_eqn in Impossible;discriminate Impossible.
- rewrite(evaluate_eqn Skip) in E;cbn [evaluate_body] in E;lazymatch type of E with evaluate(_,?st)=_=>set(resumed:=st) in * end.
apply(Fallback resumed eq_refl eq_refl);[| |reflexivity|reflexivity|exact E].
all:unfold resumed,bound,has_word;cbn [set_var set_locals locals res_var];destruct(FLOOKUP(locals s)(strlit "b"));rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM,?FLOOKUP_UPDATE;exact D || exact Len.
Qed.

Theorem short_bytes_output {F} (s t:state 64 F) dst len ret:
code s=guest_table ->has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->w2n len<=55 ->
w2n dst+56<=dimword 64 ->evaluate(encode_bytes,s)=(Some(panSem.Return ret),t) ->
exists k,1<=k<=1+w2n len /\ret=ValWord(n2w k) /\globals t=globals s /\unchanged_around_bytes s t (w2n dst) k.
Proof.
intros C D Len Small Fit E;eapply(byte_string_cases s t dst len ret);[exact D|exact Len| | |exact E].
- intros (R & G & Mem);exists 1;split;[lia|auto].
- intros u Cu _ Du Nu G M Run;destruct(short_string_long _ _ _ _ _ (eq_trans Cu C) Du Nu Small Fit Run) as (Ret & Gu & Mem).
exists(1+w2n len);split;[lia|split;[exact Ret|split;[congruence|intros a A;rewrite <-M;exact(Mem a A)]]].
Qed.
End QGn.

Module QLZ.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG QacI.
Import QV6 Q2r QvW Qbu Qbh.
Import QkP Qb4.
Import Qjb.
Import QwZ QacJ Qa8 Qc9.
Import QjD Qes Qkp.
Definition cursor_advance:prog 64:=Assign Local(strlit "p")(Op asm.Add[loc "p";loc "w"]).
Definition emit_word e:=Seq(Call(Some(Some(Local,strlit "w"),None))(strlit "rlp_encode_word")[loc "p";e]) cursor_advance.
Lemma word_emission_range {F} (s t:state 64 F) p e:
code s=guest_table ->has_word s(strlit "p")p ->w2n p+9<=dimword 64 ->
evaluate(emit_word e,s)=(None,t) ->
exists n,1<=n<=9 /\has_word t(strlit "p")(p+n2w n)%w /\globals t=globals s /\unchanged_around_bytes s t (w2n p) n.
Proof.
intros C P Fit E;destruct(seq_done _ _ _ _ E) as (u & Call & Advance).
rewrite evaluate_eqn in Call;cbn [evaluate_body] in Call;cbn [OPT_MMAP loc eval] in Call;rewrite P in Call.
destruct(eval s e) as [v|] eqn:V in Call;[|discriminate Call].
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(word_encoder,One))) by (vm_compute;reflexivity).
cbn [OPTION_BIND] in Call;unfold lookup_code in Call;rewrite C,Fn in Call;destruct(_ && _)%bool eqn:Accept in Call;[|discriminate Call].
apply Bool.andb_true_iff in Accept as [_ Types];apply bool_decide_spec in Types;inversion Types as [|? ? ? ? _ Tail];inversion Tail as [|? ? ? ? Shape _];subst;destruct v as [[w]| |];try discriminate Shape.
destruct(clock s=?0) in Call;[discriminate Call|];rewrite fix_clock_evaluate in Call.
lazymatch type of Call with context[evaluate(word_encoder,?st)]=>set(entry:=st) in * end.
destruct(evaluate(word_encoder,entry)) as [[r|] z] eqn:Run in Call;try destruct r;try discriminate Call.
destruct(negb _) in Call;[discriminate Call|];destruct(is_valid_value _ _ _ _) in Call;[injection Call as <-|discriminate Call].
assert(D:has_word entry(strlit "dst")p) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:has_word entry(strlit "w")w) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(rlp_word_output_range entry z p w _ C D W Fit Run) as (n & Bound & -> & Glob & Mem).
destruct(assignment_state _ _ _ _ Advance) as (v & Add & ->).
cbn [eval loc OPT_MMAP set_var set_locals locals] in Add;rewrite !FLOOKUP_UPDATE in Add;cbn in Add;rewrite P in Add;injection Add as <-.
exists n;split;[exact Bound|split;[|split;[exact Glob|exact Mem]]].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,(proj1 WORD_ADD_0);reflexivity.
Qed.

Definition chain_word:=If(Cmp asm.NotEqual(loc "t")(Const(n2w 0))) (emit_word(tx_field 8)) Skip.
Definition after_chain_word:=match encoding_writes with Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq _ rest))))=>rest|_=>Skip end.
End QLZ.

Module Qyz.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG QacI.
Import QV6 Q2r QvW Qbu Qbh.
Import QkP Qb4.
Import Qjb.
Import QwZ QacJ Qa8 Qc9.
Import QjD Qes Qkp.
Import QamW Q6I.
Import QlC QcP.
Import Qux QGn QcX.
Lemma release_heap_state {F} (s t:state 64 F) hp ret:
has_word s(strlit "m")hp ->evaluate(function_body guestFn_heap_release,s)=(Some(panSem.Return ret),t) ->
globals t=globals s |+ (strlit "heap_ptr",ValWord hp) /\memory t=memory s.
Proof.
intros H E;rewrite evaluate_eqn in E;cbn [evaluate_body function_body guestFn_heap_release body] in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(Assign _ _ _)) in E;cbn [evaluate_body eval lookup_kvar] in E;rewrite H in E;destruct(is_valid_value _ _ _ _) in E;[|discriminate E].
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;injection E as _ <-;split;reflexivity.
Qed.

Definition scalar_emitter:=function_body guestFn_tx_put_u256.
Theorem scalar_emitter_output {F} (s t:state 64 F) dst hp ret:
code s=guest_table ->has_word s(strlit "dst")dst ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n heap_limit ->w2n dst+56<=dimword 64 ->
evaluate(scalar_emitter,s)=(Some(panSem.Return ret),t) ->
exists k,1<=k<=33 /\ret=ValWord(n2w k) /\globals t=globals s /\
forall a,(w2n a+8<=w2n dst \/w2n dst+k<=w2n a) ->(w2n a+8<=w2n hp \/w2n hp+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C D Hp Hi Fit E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (v0 & p0 & ls0 & sh0 & mark & z0 & t0 & _ & L0 & Mark & E0 & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry L0) as ->.
destruct(encoding_return (set_locals ls0(dec_clock s)) z0 (Var Global(strlit "heap_ptr")) hp mark Hp Mark) as (-> & ->).
lazymatch type of E0 with evaluate(_,?st)=_=>set(m:=st) in * end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E0) as (vs & p1 & ls1 & sh1 & tmp & z1 & t1 & [= <-] & L1 & Allocate & E1 & ->).
unfold lookup_code in L1;rewrite (C:code m=guest_table),alloc_lookup_fields in L1;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
lazymatch type of Allocate with evaluate(_,?st)=_=>set(alloc:=st) in * end.
assert(Bytes:has_word alloc(strlit "n")(n2w 32)) by (unfold alloc,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return alloc z1 _ tmp C Bytes Allocate) as (base & At & Room & Lim & -> & Mem1 & Gl1).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in At;rewrite Hp in At;injection At as <-.
lazymatch type of E1 with evaluate(_,?st)=_=>set(a1:=st) in * end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E1) as (vs & p2 & ls2 & sh2 & size & z2 & t2 & Args2 & L2 & Convert & E2 & ->).
assert(C1:code a1=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate) C).
assert(D2:FLOOKUP guest_table(strlit "u256_to_be_min")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(scalar_bytes,One))) by (vm_compute;reflexivity).
assert(Tmp:has_word a1(strlit "tmp")hp) by (unfold a1,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn [OPT_MMAP eval] in Args2;destruct(FLOOKUP(locals a1)(strlit "v")) as [arg|] in Args2;[|discriminate Args2];rewrite Tmp in Args2;injection Args2 as <-.
unfold lookup_code in L2;rewrite C1,D2 in L2;destruct(_ && _)%bool in L2;[injection L2 as <- <- <-|discriminate L2].
lazymatch type of Convert with evaluate(_,?st)=_=>set(conv:=st) in * end.
assert(Out:has_word conv(strlit "out")hp) by (unfold conv,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Room32:w2n hp+32<=dimword 64) by (specialize(Room Hi);change(w2n hp+32<=w2n(heap_next hp(n2w 32))) in Room;pose proof(w2n_lt(heap_next hp(n2w 32)));lia).
destruct(scalar_bytes_output conv z2 hp size C1 Out Room32 Convert) as (len & -> & Small & Gl2 & Mem2).
lazymatch type of E2 with evaluate(_,?st)=_=>set(a2:=st) in * end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E2) as (vs & p3 & ls3 & sh3 & width & z3 & t3 & Args3 & L3 & Encode & E3 & ->).
assert(C2:code a2=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Convert) C1).
assert(D3:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One))) by (vm_compute;reflexivity).
assert(Addr:has_word a2(strlit "dst")dst) by (unfold a2,a1,m,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact D).
assert(Source:has_word a2(strlit "tmp")hp) by (unfold a2,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tmp).
assert(Count:has_word a2(strlit "n")len) by (unfold a2,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn [OPT_MMAP eval] in Args3;rewrite Addr,Source,Count in Args3;injection Args3 as <-.
unfold lookup_code in L3;rewrite C2,D3 in L3;destruct(_ && _)%bool in L3;[injection L3 as <- <- <-|discriminate L3].
lazymatch type of Encode with evaluate(_,?st)=_=>set(enc:=st) in * end.
assert(De:has_word enc(strlit "dst")dst) by (unfold enc,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ne:has_word enc(strlit "n")len) by (unfold enc,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(short_bytes_output enc z3 dst len width C2 De Ne ltac:(lia) Fit Encode) as (k & Bound & -> & Gl3 & Mem3).
lazymatch type of E3 with evaluate(_,?st)=_=>set(a3:=st) in * end.
destruct(returning_sequence (Call(Some(None,None))(strlit "heap_release")[loc "mark"]) _ a3 t3 ret eq_refl E3) as (u & Release & Ret).
destruct(ordinary_call_exit _ _ _ _ _ Release Logic.I) as (vs & p4 & ls4 & sh4 & rv & z4 & Args4 & L4 & Exit & _ & ->).
assert(C3:code a3=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Encode) C2).
assert(Saved:has_word a3(strlit "mark")hp) by (unfold a3,a2,a1,m,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
cbn [OPT_MMAP loc eval] in Args4;rewrite Saved in Args4;injection Args4 as <-.
unfold lookup_code in L4;rewrite C3,heap_release_entry in L4;destruct(_ && _)%bool in L4;[injection L4 as <- <- <-|discriminate L4].
lazymatch type of Exit with evaluate(_,?st)=_=>set(rel:=st) in * end.
assert(MarkArg:has_word rel(strlit "m")hp) by (unfold rel,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(release_heap_state rel z4 hp rv MarkArg Exit) as (Gl4 & Mem4).
assert(Width:has_word (set_locals(locals a3)z4)(strlit "w")(n2w k)) by (unfold a3,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(encoding_return _ _ (loc "w") (n2w k) _ Width Ret) as (-> & ->).
exists k;split;[lia|split;[reflexivity|split]].
- change(globals z4=globals s);change(globals z4=globals z3 |+ (strlit "heap_ptr",ValWord hp)) in Gl4.
change(globals z3=globals z2) in Gl3;change(globals z2=globals z1) in Gl2;rewrite Gl4,Gl3,Gl2,Gl1,FUPDATE_EQ.
apply fmap_ext;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _) as [Eq|];[subst key;symmetry;exact Hp|reflexivity].
- intros cell A B;change(memory z4 cell=memory s cell);rewrite Mem4;change(memory z3 cell=memory s cell);rewrite Mem3 by exact A.
change(memory z2 cell=memory s cell);rewrite Mem2 by (destruct B;[left|right];lia);change(memory z1 cell=memory s cell);rewrite Mem1;reflexivity.
Qed.
End Qyz.
