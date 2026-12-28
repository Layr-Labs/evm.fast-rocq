From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0007 ProofBatch0020 ProofBatch0005 ProofBatch0014 ProofBatch0015 ProofBatch0022 ProofBatch0018 ProofBatch0006 ProofBatch0009 ProofBatch0019 ProofBatch0004 ProofBatch0001 ProofBatch0029 ProofBatch0024 ProofBatch0008 ProofBatch0016 ProofBatch0011 ProofBatch0026 ProofBatch0023 ProofBatch0013 ProofBatch0012 ProofBatch0010.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module QdH.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qay QaH QdG Ql4 Qag QaM QJ Qa8 Qc2 Qam QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Lemma YhXF {F} f args tag key handler(s t:state 64 F)k:
ends_in_return handler=true ->
let cmd:=Call(Some(None,Some(tag,(key,handler))))f args in
evaluate(cmd,s)=(None,t) ->source_work YI cmd s=Some k ->
exists pc ls sh value mid j,entry_call s f args pc ls sh /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),mid) /\
source_work YI pc(set_locals ls(dec_clock s))=Some j /\
Yx t=Yx mid /\k=YI cmd+j.
Proof.
intros NoFall;cbn zeta;intros Run Work;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite Ybn in Work;cbn[work_layer]in Work;unfold Yi4 in Work.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0)eqn:Z;[discriminate Run|apply N.eqb_neq in Z].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]mid]eqn:C;[destruct r|];try discriminate Run.
- destruct(negb _)eqn:Good in Run;[discriminate Run|];injection Run as <-.
destruct(source_work YI pc(set_locals ls(dec_clock s)))as[j|]eqn:J;[|discriminate Work].
exists pc,ls,sh,v,mid,j;split;[exists vs;auto|split;[exact C|split;[exact J|split;[reflexivity|]]]].
injection Work as <-;lia.
- destruct(bool_decide _)in Run;[|discriminate Run];destruct(FLOOKUP _ _)in Run;[|discriminate Run].
destruct(_ && _)%bool in Run;[|discriminate Run];exfalso;eapply(Yctb _ NoFall _ _ Run).
Qed.

Local Lemma YfMo {F} key sh e b(s t:state 64 F)k:
evaluate(Dec key sh e b,s)=(None,t) ->source_work YI(Dec key sh e b)s=Some k ->
exists v u j,evaluate(b,set_var key v s)=(None,u) /\source_work YI b(set_var key v s)=Some j /\
Yx t=Yx u /\k=YI(Dec key sh e b)+j /\child_run(Dec key sh e b)s b(set_var key v s).
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ybn in W;cbn[work_layer]in W.
destruct(eval s e)as[v|]eqn:V;[|discriminate E];destruct(bool_decide _)eqn:Shape in E,W;[|discriminate E].
set(st:=set_var key v s);change(set_locals(locals s |+ (key,v))s)with st in *.
destruct(evaluate(b,st))as[r u]eqn:Run;injection E as -> <-.
rewrite <-Ybn in W;destruct(source_work YI b st)as[j|]eqn:J;[|discriminate].
exists v,u,j;split;[exact Run|split;[exact J|split;[reflexivity|split;[injection W as <-;reflexivity|apply dec_run;[exact V|apply bool_decide_spec in Shape;exact Shape]]]]].
Qed.
Definition Yaes:=Yh guestFn_state_snapshot.
Local Lemma Ylfw {F} (s t:state 64 F)rv j:evaluate(Yaes,s)=(Some(panSem.Return rv),t) ->
source_work YI Yaes s=Some j ->Yx t=Yx s /\j=2.
Proof.
intros E W;change(evaluate(panLang.Return(Var Global(strlit "journal_n")),s)=(Some(panSem.Return rv),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP _ _)in E;[|discriminate E].
destruct(_<=?_)in E;[injection E as _ <-|discriminate E].
unfold Yaes in W;rewrite Ybn in W;change(Some 2=Some j)in W;congruence || (injection W as <-;split;reflexivity).
Qed.
Local Lemma Ylfs {F} b(s t:state 64 F)k:code s=Yi ->
let cmd:=DecCall(strlit "prep_snapshot")One(strlit "state_snapshot")[]b in
evaluate(cmd,s)=(None,t) ->source_work YI cmd s=Some k ->
exists(u last:state 64 F)j,code u=Yi /\Yx u=Yx s /\evaluate(b,u)=(None,last) /\
source_work YI b u=Some j /\Yx t=Yx last /\k=3+j /\memaddrs u=memaddrs s /\child_run cmd s b u.
Proof.
intros C;cbn zeta;intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
cbn[OPT_MMAP option.OPTION_BIND]in E,W.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(Yaes,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(clock s=?0)eqn:Clk;[discriminate E|];rewrite fix_clock_evaluate in E.
set(en:=set_locals ls(dec_clock s))in *.
destruct(evaluate(Yaes,en))as[[r|]mid]eqn:S;[destruct r|];try discriminate E.
destruct(_ && _)%bool eqn:Shapes in E,W;[|discriminate E].
set(u:=set_var(strlit "prep_snapshot")v(set_locals(locals s)mid))in *.
destruct(evaluate(b,u))as[r last]eqn:End_;injection E as -> <-.
destruct(YaQ YI Yaes en)as[p P];destruct(Ylfw _ _ _ _ S P)as(Mem & ->).
destruct(YaQ YI b u)as[j J];rewrite P,J in W.
exists u,last,j;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ S)C)|split;[exact Mem|split;[exact End_|split;[exact J|split;[reflexivity|split;[injection W as <-;change(1+(2+j)=3+j);lia|split;[exact(proj1(evaluate_invariants _ _ _ _ S))|]]]]]]].
apply Bool.andb_true_iff in Shapes as[Sh Rt];apply bool_decide_spec in Sh;apply bool_decide_spec in Rt.
eapply continuation_run with(body:=Yaes) (ls:=ls) (rt:=sh);[exists[];split;[reflexivity|split;[exact L|apply N.eqb_neq,Clk]]|exact S|exact Sh|exact Rt].
Qed.

Definition YaQo:=match preparation with If g _ _=>g|_=>Const(n2w 0)end.
Definition Ykev:=match preparation with If _(DecCall _ _ _ _(Dec _ _ e _))_=>e|_=>Const(n2w 0)end.
Definition YjZ:=match preparation with If _(DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Call(Some(_,Some(_,(_,h))))_ _))))_=>h|_=>Skip end.
Definition YI7:prog 64:=Call(Some(None,Some(strlit "EvmErr",(strlit "perr",YjZ))))(strlit "depth0_prepare")[].
Definition Ybeq:=Dec(strlit "perr")One(Const(n2w 0))YI7.
Definition YaZg:=Dec(strlit "prep_reservoir")One Ykev Ybeq.
Definition Yaer:=DecCall(strlit "prep_snapshot")One(strlit "state_snapshot")[]YaZg.
Example prep_shape:preparation=If YaQo Yaer Skip /\ends_in_return YjZ=true.
Proof. split;reflexivity. Qed.
Definition YaX:=Yh guestFn_depth0_prepare.
Definition Yc2k:=YI preparation+3+YI YaZg+YI Ybeq+YI YI7.
Definition Yc9T:=YI preparation+1.
Theorem YCh {F} (s t:state 64 F)k:
code s=Yi ->evaluate(preparation,s)=(None,t) ->source_work YI preparation s=Some k ->
(Yx t=Yx s /\k=Yc9T) \/
exists(entry finish:state 64 F)value j,code entry=Yi /\Yx entry=Yx s /\
evaluate(YaX,entry)=(Some(panSem.Return value),finish) /\source_work YI YaX entry=Some j /\
Yx t=Yx finish /\k=Yc2k+j /\memaddrs entry=memaddrs s /\reached preparation s YaX entry.
Proof.
intros C E W;rewrite(proj1 prep_shape)in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite Ybn in W;cbn[work_layer]in W;destruct(eval s YaQo)as[[[v]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:Test.
2:{ rewrite(evaluate_eqn Skip)in E;injection E as <-;left;split;[reflexivity|injection W as <-;reflexivity]. }
rewrite <-Ybn in W;destruct(source_work YI Yaer s)as[a|]eqn:A;[|discriminate W].
injection W as <-;destruct(Ylfs YaZg s t a C E A)as(u & last & b & Cu & Mu & Run & B & Mt & -> & Dom & Snap).
destruct(YfMo _ _ _ _ _ _ _ Run B)as(v1 & z & c & Run1 & P & Ml & -> & Res).
destruct(YfMo _ _ _ _ _ _ _ Run1 P)as(v2 & end_ & d & Run2 & Q & Mz & -> & Err).
destruct(YhXF _ _ _ _ _ _ _ _(proj2 prep_shape)Run2 Q)
as(pc & ls & sh & value & mid & j & (vs & Args & Look & Clock) & Call & J & End & ->).
assert(Fn:FLOOKUP Yi(strlit "depth0_prepare")=Some([],(YaX,One)))by(vm_compute;reflexivity).
lazymatch type of Look with lookup_code(code ?st)_ _=_=>pose proof(Yai st _ _ _ _ _ _ _ _ Cu Fn Look)as Eq end.
subst pc;lazymatch type of Call with evaluate(_,?en)=_=>right;exists en,mid,value,j end.
split;[exact Cu|split;[exact Mu|split;[exact Call|split;[exact J|split;[etransitivity;[exact Mt|etransitivity;[exact Ml|etransitivity;eassumption]]|]]]]].
split;[change(7+(3+(5+(2+(1+j))))=18+j);lia|split;[exact Dom|]].
assert(Arm:reached preparation s Yaer s).
{ rewrite(proj1 prep_shape);pose proof(branch_run YaQo Yaer Skip s v G)as Ch;rewrite Test in Ch;eapply reached_child;[apply reached_root|exact Ch]. }
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[exact Arm|exact Snap]|exact Res]|exact Err]|].
eapply called_run with(rt:=sh);exists vs;auto.
Qed.



Theorem YjO3 {F} (s t:state 64 F)k:
code s=Yi ->evaluate(preparation,s)=(None,t) ->source_work YI preparation s=Some k ->
(Yx t=Yx s /\k=Yc9T) \/
exists(entry finish:state 64 F)value j,code entry=Yi /\Yx entry=Yx s /\
evaluate(YaX,entry)=(Some(panSem.Return value),finish) /\source_work YI YaX entry=Some j /\
Yx t=Yx finish /\k=Yc2k+j.
Proof.
intros C E W;destruct(YCh _ _ _ C E W)as[Skip|(u & v & value & j & Cu & Mu & Run & Work & Mt & Cost & _)].
- left;exact Skip.
- right;exists u,v,value,j;repeat first[assumption|split].
Qed.
End QdH.

Module QhJ.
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
Import QbP Qa2 ProtectedGlobal QdH QaQ Qag Qay QaH.
 
Definition YfCl:=List.map strlit["trap_with";"alloc";"htab_new";"htab_find_leaf";"memcpy";"htab_grow";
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
Definition Ygft:=fmap mlstring bool.
Definition enabled(tab:Ygft)f:=match FLOOKUP tab f with Some b=>b|None=>false end.
Definition check_name key(tab:Ygft)name:=match FLOOKUP Yi name with
|Some(_,(p,_))=>tab |+ (name,call_global_check key(enabled tab)p)|None=>tab end.
Definition YEu key:=List.fold_left(check_name key)YfCl FEMPTY.
Local Opaque Yi evaluate.
Lemma Ybcu {F} key tab name:@global_env key F(enabled tab) ->@global_env key F(enabled(check_name key tab name)).
Proof.
intros Env f;unfold check_name;destruct(FLOOKUP Yi name)as[[args[p sh]]|]eqn:L;[|exact(Env f)].
unfold enabled at 1;rewrite FLOOKUP_UPDATE;destruct(decide _)as[->|N];[|exact(Env f)].
intros Q vs pc ls rt Look;unfold lookup_code in Look;rewrite L in Look;destruct(_ && _)%bool in Look;
[injection Look as <- _ _|discriminate Look];exact(YbD key _ Env p Q).
Qed.
Lemma Yms {F} key:@global_env key F(enabled(YEu key)).
Proof.
unfold YEu;apply(QbP.YoB(check_name key) (fun tab=>@global_env key F(enabled tab)));[apply Ybcu|intros f Bad;discriminate Bad].
Qed.
Example depth_frame_keys:
call_global_check(strlit "ev") (enabled(YEu(strlit "ev")))YaX=true /\
call_global_check(strlit "cur_cont") (enabled(YEu(strlit "cur_cont")))YaX=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque YEu YfCl YaX.
Lemma YOm {F} (s t:state 64 F):
code s=Yi ->evaluate(preparation,s)=(None,t) ->
forall key,key=strlit "ev" \/key=strlit "cur_cont" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key Key;destruct(YaQ YI preparation s)as(j & J).
destruct(YjO3 _ _ _ C Run J)as[(MG & _)|(u & v & value & k & Cu & Mu & E & W & Mt & _)].
- injection MG as _ G;rewrite G;reflexivity.
- injection Mu as _ Gu;injection Mt as _ Gt;rewrite Gt,<-Gu.
destruct Key as[->| ->].
+ exact(YbD _ _(@Yms F _)_(proj1 depth_frame_keys)u v _ Cu E).
+ exact(YbD _ _(@Yms F _)_(proj2 depth_frame_keys)u v _ Cu E).
Qed.
End QhJ.

Module Q0w.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Definition access_key:=strlit "access_list_cost".
Definition YaeI:=strlit "tokens_in_access_list".


Definition count_address:exp 64:=Op asm.Add[loc "recs";Panop Mul[loc "i";Const(n2w 24)];Const(n2w 16)].
Definition YeSZ:=match YaYQ with Dec _ _ _(Dec _ _ _(Seq(If _(Dec _ _ _(Dec _ _ _(Dec _ _ _ l)))_)_))=>l|_=>Skip end.
Definition Ycwj:=match YeSZ with While _ b=>b|_=>Skip end.
Example price_loop_form:YeSZ=While(Cmp asm.Lower(loc "i")(loc "n"))Ycwj.
Proof. reflexivity. Qed.
Definition YkF(p i:word 64):=(p+(i*n2w 24+n2w 16))%w.
Lemma YfHG {F} (s:state 64 F)p i:
Ya s(strlit "recs")p ->Ya s(strlit "i")i ->eval s count_address=Some(ValWord(YkF p i)).
Proof. intros P I;cbn[count_address loc eval OPT_MMAP];rewrite P,I;unfold YkF;reflexivity. Qed.
Lemma priced_row {F} (s t:state 64 F)p i a b:
mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->Ya s access_key(n2w a) ->Ya s YaeI(n2w b) ->
evaluate(Ycwj,s)=(None,t) ->exists ns,
sourceBase<=w2n(YkF p i)<heapEnd /\memory s(YkF p i)=panSem.Word ns /\Ya t(strlit "i")(i+n2w 1)%w /\
Ya t access_key(n2w(a+(2900+2000*w2n ns))) /\Ya t YaeI(n2w(b+(80+128*w2n ns))) /\memory t=memory s.
Proof.
intros M P I A B E;destruct(YdH _ _ _ _ _ _ E)as(v & last & V & Body & ->).
change(eval s(panLang.Load One count_address)=Some v)in V;destruct(Yhm _ _ _ V)as(ns & ->).
pose proof(Ym5 _ _ _ _(YfHG _ _ _ P I)V)as Cell.
destruct(Y5V false count_address s _(proj2 M)V)as(addr & Addr & Inside);rewrite(YfHG _ _ _ P I)in Addr;injection Addr as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st)in * end.
destruct(Ya3 _ _ _ _ Body)as(u & Raw & More);destruct(Ya3 _ _ _ _ More)as(z & Tok & Advance).
destruct(YcU _ _ _ _ Raw)as(v & R & ->);destruct(YcU _ _ _ _ Tok)as(w & T & ->).
cbn[eval OPT_MMAP set_var set_locals locals]in R;unfold start in R;cbn[set_var set_locals locals]in R;rewrite !FLOOKUP_UPDATE in R;rewrite A in R.
change(Some(ValWord(n2w a+(n2w 2900+(ns*n2w 2000+n2w 0)))%w)=Some v)in R;injection R as <-.
unfold start in T;cbn[eval OPT_MMAP set_var set_locals locals]in T;rewrite !FLOOKUP_UPDATE in T;rewrite B in T.
change(Some(ValWord(n2w b+(n2w 80+(ns*n2w 128+n2w 0)))%w)=Some w)in T;injection T as <-.
destruct(YcU _ _ _ _ Advance)as(x & Inc & ->);unfold start in Inc;cbn[eval OPT_MMAP set_var set_locals locals]in Inc;rewrite !FLOOKUP_UPDATE in Inc;rewrite I in Inc.
change(Some(ValWord(i+(n2w 1+n2w 0))%w)=Some x)in Inc;injection Inc as <-.
exists ns;split;[exact Inside|split;[exact Cell|]];repeat rewrite(proj1 WORD_ADD_0).
split;[apply YcI;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|].
split;[apply YcI;[discriminate|]|split;[apply YcI;[discriminate|]|reflexivity]];
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
rewrite !N.mul_comm with(m:=w2n ns);rewrite <-!word_add_n2w,<-!word_mul_n2w,n2w_w2n;reflexivity.
Qed.
Inductive counted_rows(m:word 64->word_lab 64) (p:word 64) (limit:N):N->list N->Prop:=
|Ycz2:counted_rows m p limit limit[]
|rows_next j w ws:j<limit ->sourceBase<=w2n(YkF p(n2w j))<heapEnd ->m(YkF p(n2w j))=panSem.Word w ->
counted_rows m p limit(j+1)ws ->counted_rows m p limit j(w2n w::ws).
Definition slots(ws:list N):=fold_right N.add 0 ws.
Definition YbM3 ws:=2900*list.LENGTH ws+2000*slots ws.
Definition YarR ws:=80*list.LENGTH ws+128*slots ws.
Definition access_price ws:=YbM3 ws+16*YarR ws.


Lemma priced_loop {F} (s t:state 64 F)p i n a b:
mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->Ya s(strlit "n")n ->
Ya s access_key(n2w a) ->Ya s YaeI(n2w b) ->w2n i<=w2n n ->evaluate(YeSZ,s)=(None,t) ->
exists ws,counted_rows(memory s)p(w2n n)(w2n i)ws /\
Ya t access_key(n2w(a+YbM3 ws)) /\Ya t YaeI(n2w(b+YarR ws)).
Proof.
remember(clock s)as fuel;revert s t i a b Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i a b -> M P I Nn A B In E;rewrite price_loop_form,evaluate_eqn in E;cbn[evaluate_body eval loc]in E;rewrite I,Nn in E.
cbn[ValWord asm.word_cmp]in E;rewrite word_lo_w2n in E;destruct(N.ltb_spec(w2n i)(w2n n))as[Lt|Ge].
2:{ injection E as <-;exists[];split;[replace(w2n i)with(w2n n)by lia;constructor|];change(YbM3[])with 0;change(YarR[])with 0;rewrite !N.add_0_r;auto. }
destruct(clock s=?0)eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock;rewrite fix_clock_evaluate in E.
destruct(evaluate(Ycwj,dec_clock s))as[[r|]u]eqn:Step.
{ pose proof(Yih Ycwj eq_refl _ _ _ Step)as Flow;destruct r;contradiction || discriminate E. }
destruct(priced_row(dec_clock s)u p i a b M P I A B Step)as(w & Inside & Read & Next & Raw & Tok & Mem).
assert(Pu:Ya u(strlit "recs")p)by(unfold Ya;rewrite(QaP.Ybl(strlit "recs")Ycwj eq_refl _ _ _ Step Logic.I);exact P).
assert(Nu:Ya u(strlit "n")n)by(unfold Ya;rewrite(QaP.Ybl(strlit "n")Ycwj eq_refl _ _ _ Step Logic.I);exact Nn).
assert(Inc:w2n(i+n2w 1)%w=w2n i+1)by(apply Yq;pose proof(w2n_lt n);lia).
pose proof(evaluate_clock _ _ _ _ Step)as Cl;cbn[clock set_clock dec_clock]in Cl.
destruct(IH(clock u)ltac:(lia)u t(i+n2w 1)%w _ _ eq_refl(YP _(dec_clock s)_ _ Step M)Pu Next Nu Raw Tok ltac:(lia)E)as(ws & Rows & EndA & EndB).
exists(w2n w::ws);split.
- constructor;[exact Lt|rewrite n2w_w2n;exact Inside|rewrite n2w_w2n;exact Read|rewrite <-Inc;change(memory u=memory s)in Mem;rewrite <-Mem;exact Rows].
- unfold YbM3,YarR,slots in *;cbn[list.LENGTH fold_right];split;
lazymatch goal with |- Ya _ ?key(n2w ?k)=>lazymatch goal with H:Ya t key(n2w ?v) |- _=>replace k with v by lia;exact H end end.
Qed.
Definition Ycct:=match YaYQ with Dec _ _ _(Dec _ _ _(Seq(If _ p _)_))=>p|_=>Skip end.
Definition Yccy:=Cmp asm.NotEqual(YGR 0)(Const(n2w 0)).
Definition YcHC:prog 64:=Assign Local access_key(Op asm.Add[Var Local access_key;Panop Mul[Var Local YaeI;Const(n2w 16)]]).
Definition YcDm {F} (s:state 64 F)ws:=
(ws=[] /\eval s(YGR 0)=Some(ValWord(n2w 0))) \/
exists p n,eval s(YGR 208)=Some(ValWord p) /\eval s(YGR 216)=Some(ValWord n) /\
counted_rows(memory s)p(w2n n)0 ws.
Lemma YluX {F} (s t:state 64 F):
mapped s ->Ya s access_key(n2w 0) ->Ya s YaeI(n2w 0) ->evaluate(Ycct,s)=(None,t) ->
exists p n ws,eval s(YGR 208)=Some(ValWord p) /\eval s(YGR 216)=Some(ValWord n) /\
counted_rows(memory s)p(w2n n)0 ws /\Ya t access_key(n2w(YbM3 ws)) /\Ya t YaeI(n2w(YarR ws)).
Proof.
intros M A B E;destruct(YdH _ _ _ _ _ _ E)as(pv & u & P & U & ->);destruct(Yhm _ _ _ P)as(p & ->).
destruct(YdH _ _ _ _ _ _ U)as(nv & v & Nn & V & ->);destruct(Yhm _ _ _ Nn)as(n & ->).
destruct(YdH _ _ _ _ _ _ V)as(iv & last & [= <-] & Loop & ->).
lazymatch type of Loop with evaluate(_,?st)=_=>set(start:=st)in * end.
assert(Ns:eval s(YGR 216)=Some(ValWord n)).
{ change(eval(set_var(strlit "recs")(ValWord p)s)(YGR 216)=Some(ValWord n))in Nn;rewrite(YcAe(set_var(strlit "recs")(ValWord p)s)s ltac:(cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)eq_refl eq_refl)in Nn;exact Nn. }
assert(Prices:exists ws,counted_rows(memory s)p(w2n n)0 ws /\Ya last access_key(n2w(YbM3 ws)) /\Ya last YaeI(n2w(YarR ws))).
{ apply(priced_loop start last p(n2w 0)n 0 0);try exact Loop;try exact M;try apply N.le_0_l;
unfold Ya,start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact A || exact B || reflexivity. }
destruct Prices as(ws & Rows & Raw & Tok);exists p,n,ws;split;[exact P|split;[exact Ns|split;[exact Rows|]]].
split;repeat(apply YcI;[discriminate|]);assumption.
Qed.
Definition YfrV:=Dec(strlit "auth_regular_gas")One(Const(n2w 0))YbT3.
Example access_segment_shape:YaYQ=Dec access_key One(Const(n2w 0))(Dec YaeI One(Const(n2w 0))
(Seq(If Yccy Ycct Skip)(Seq YcHC YfrV))).
Proof. reflexivity. Qed.
Theorem YhtV {F} (s t:state 64 F)ret:
mapped s ->evaluate(YaYQ,s)=(Some(panSem.Return ret),t) ->
exists ws charge last,YcDm s ws /\caller_path fee_mark YbT3 charge YaYQ s /\reached YaYQ s YbT3 charge /\
evaluate(YbT3,charge)=(Some(panSem.Return ret),last) /\Ya charge access_key(n2w(access_price ws)) /\
Ya charge YaeI(n2w(YarR ws)).
Proof.
intros M E;rewrite access_segment_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(a & end_ & [= <-] & A & _).
destruct(returned_decl _ _ _ _ _ _ _ A)as(b & z & [= <-] & B & _).
lazymatch type of B with evaluate(_,?st)=_=>set(start:=st)in * end.
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(If Yccy Ycct Skip,start))as[[r0|]mid]eqn:Branch.
{ injection B as -> _;exfalso;eapply(YK8(fun _=>false) (fun _=>False)ltac:(intros;discriminate) (If Yccy Ycct Skip)eq_refl);exact Branch. }
rename B into More0.
destruct(YaB YcHC _ _ _ _ eq_refl More0)as(after & Pay & Tail).
assert(Fields:forall off,eval start(YGR off)=eval s(YGR off)).
{ apply YcAe;[unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|reflexivity|reflexivity]. }
assert(ZeroA:Ya start access_key(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(ZeroB:Ya start YaeI(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Priced:exists ws,YcDm s ws /\Ya mid access_key(n2w(YbM3 ws)) /\Ya mid YaeI(n2w(YarR ws))).
{ pose proof Branch as Test;rewrite evaluate_eqn in Test;cbn[evaluate_body Yccy eval]in Test;fold(eval start(YGR 0))in Test.
destruct(eval start(YGR 0))as[[[tag]| |]|]eqn:Tag;try discriminate Test.
cbn[ValWord asm.word_cmp]in Test;destruct(bool_decide(tag=n2w 0))eqn:Zero.
- apply bool_decide_spec in Zero;subst tag;change(evaluate(Skip,start)=(None,mid))in Test;rewrite evaluate_eqn in Test;injection Test as <-.
exists[];split;[left;split;[reflexivity|rewrite <-Fields;exact Tag]|split;assumption].
- change(evaluate(Ycct,start)=(None,mid))in Test;destruct(YluX start mid M ZeroA ZeroB Test)as(p & n & ws & P & Nn & Rows & Raw & Tok).
exists ws;split;[right;exists p,n;rewrite <-!Fields;auto|auto]. }
destruct Priced as(ws & Receipt & Raw & Tok).
pose proof Pay as Paid;destruct(YcU _ _ _ _ Pay)as(v & V & ->);cbn[eval OPT_MMAP]in V;rewrite Raw,Tok in V.
change(Some(ValWord(n2w(YbM3 ws)+(n2w(YarR ws)*n2w 16+n2w 0))%w)=Some v)in V.
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w,N.mul_comm in V;injection V as <-.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & last & [= <-] & End & _).
eexists ws,_,last;split;[exact Receipt|split;[|split;[|split;[exact End|]]]].
- rewrite access_segment_shape;unfold start in *.
eapply after_dec;[reflexivity|reflexivity|reflexivity|];eapply after_dec;[reflexivity|reflexivity|reflexivity|].
eapply after_seq;[reflexivity|exact Branch|];eapply after_seq;[reflexivity|exact Paid|].
eapply after_dec;[reflexivity|reflexivity|reflexivity|];apply at_mark;reflexivity.
- rewrite access_segment_shape.
eapply reached_child;[|apply(dec_run _ One(Const(n2w 0))_ _(ValWord(n2w 0)));reflexivity].
eapply reached_child;[|exact(seq_right_run _ _ _ _ Paid)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ Branch)].
unfold start;eapply reached_child;[|apply(dec_run _ One(Const(n2w 0))_ _(ValWord(n2w 0)));reflexivity].
eapply reached_child;[apply reached_root|apply(dec_run _ One(Const(n2w 0))_ _(ValWord(n2w 0)));reflexivity].

- split;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tok || reflexivity.
Qed.
Lemma YdlM {F} mark q(u:state 64 F)p s:caller_path mark q u p s ->
forall v,caller_path mark q v p s ->u=v.
Proof.
induction 1;intros v0 Path;inversion Path;subst;try congruence;apply IHcaller_path;
repeat match goal with
| A:eval ?s ?e=Some ?x,B:eval ?s ?e=Some ?y |- _=>rewrite A in B;injection B as <-
| A:evaluate(?p,?s)=(?r,?x),B:evaluate(?p,?s)=(?r,?y) |- _=>rewrite A in B;injection B as <-
end;try assumption.
unfold entry_call in *.
repeat match goal with H:exists _,_ |- _=>destruct H as(? & ? & ? & ?)end.
repeat match goal with
| A:OPT_MMAP ?f ?es=Some ?x,B:OPT_MMAP ?f ?es=Some ?y |- _=>rewrite A in B;injection B as <-
| A:lookup_code ?c ?f ?vs=Some _,B:lookup_code ?c ?f ?vs=Some _ |- _=>rewrite A in B;injection B as <- <- ?Hsh
| A:evaluate(?p,?s)=(Some(panSem.Return ?x),?u),B:evaluate(?p,?s)=(Some(panSem.Return ?y),?z) |- _=>rewrite A in B;injection B as <- <-
end;assumption.
Qed.
Lemma YkWo p j:YkF p(n2w(j+1))=(YkF p(n2w j)+n2w 24)%w.
Proof. unfold YkF;rewrite <-word_add_n2w;stack_removeProof.wring. Qed.
Lemma YkWL m p limit j ws:counted_rows m p limit j ws ->
list.LENGTH ws<=Ywx(YkF p(n2w j))24.
Proof.
induction 1;[apply N.le_0_l|];cbn[list.LENGTH];rewrite YkWo in IHcounted_rows.
pose proof(Y9M(YkF p(n2w j))24 ltac:(split;reflexivity || discriminate)H0);lia.
Qed.
Lemma Ykyc {F} (s:state 64 F)ws:YcDm s ws ->list.LENGTH ws<=Yj2 24.
Proof.
intros[(-> & _)|(p & n & _ & _ & Rows)];[apply N.le_0_l|].
pose proof(YkWL _ _ _ _ _ Rows)as H;eapply N.le_trans;[exact H|].
unfold Yj2,Ywx;apply N.le_trans with((heapEnd-sourceBase+(24-1))/24);[apply N.Div0.div_le_mono;lia|lia].
Qed.
End Q0w.

Module Qaoy.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ Qhj QaP.
Open Scope N_scope.

Import QaM.
Lemma YcZd {F} mark keys p target : prefix_target mark keys p=Some target ->
forall(root:prog 64) (start s t:state 64 F),reached root start p s ->
evaluate(p,s)=(None,t) ->
exists u last,caller_path mark target u p s /\ reached root start target u /\ YAr keys s u /\
evaluate(target,u)=(None,last).
Proof.
induction p;intros Q root start st t Reach E;cbn[prefix_target]in Q;
match type of Q with context[if ?m then _ else _]=>destruct m eqn:Mark end;
try solve[injection Q as <-;exists st,t;split;[apply at_mark;exact Mark|repeat split;assumption || reflexivity]];try discriminate Q.
- destruct(existsb _ keys)eqn:Keys;[discriminate Q|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[val|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate].
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as -> _.
pose proof(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ _ _ V Shape))as R.
destruct(IHp Q _ _ _ _ R Tail)as(u & last & Path & T & Slots & Run).
exists u,last;split;[eapply after_dec;eassumption|];split;[exact T|];split;[|exact Run];intros k H;rewrite(Slots k H);exact(unshadowed keys m st st val Keys k H).
- destruct(_ && _)%bool eqn:Check;[|discriminate Q];apply Bool.andb_true_iff in Check as[No Fr].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[r|]z]eqn:A.
+ discriminate E.
+ pose proof(reached_child _ _ _ _ _ _ Reach(seq_right_run _ _ _ _ A))as R.
destruct(IHp2 Q _ _ _ _ R E)as(u & last & Path & T & Slots & Run).
exists u,last;split;[eapply after_seq;eassumption|];split;[exact T|];split;[|exact Run];intros k H;rewrite(Slots k H).
apply forallb_forall with(x:=k)in Fr;[exact(Ybl _ _ Fr _ _ _ A Logic.I)|exact H].
- destruct(existsb _ keys)eqn:Keys;[discriminate Q|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock st=?0)eqn:Clock;[discriminate|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T].
apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r endst]eqn:Tail;injection E as -> _.
assert(Called:entry_call st m0 l b ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Reach(continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T))as R.
destruct(IHp Q _ _ _ _ R Tail)as(u & last & Path & Target & Slots & Run).
exists u,last;split;[eapply after_bind;eassumption|];split;[exact Target|];split;[|exact Run];intros k H;rewrite(Slots k H);eapply unshadowed;eassumption.
Qed.
End Qaoy.

Module Qabb.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Definition heap_key:=strlit "heap_ptr".
Definition Yalq:=strlit "slots".
Definition YTT:exp 64:=RField 1(Var Local Yalq).
Definition Ygfm:exp 64:=Panop Mul[YTT;Const(n2w 32)].
Definition key_tail:=match find_binding(strlit "keys")YNG with Some(DecCall _ _ _ _ q)=>q|_=>Skip end.
Definition YbI2:=DecCall(strlit "keys")One(strlit "alloc")[Ygfm]key_tail.
Definition copy_keys:=While(Cmp asm.Lower(loc "j")YTT)YaE7.
Definition YcQs:=match key_tail with Dec _ _ _(Seq _ q)=>q|_=>Skip end.
Example keys_shape:key_tail=Dec(strlit "j")One(Const(n2w 0))(Seq copy_keys YcQs).
Proof. reflexivity. Qed.
Definition Yi29:=map strlit["trap_with";"rlp_fail";"rlp_read_length";"rlp_item_header";"scratch_alloc";"scratch_mark";"scratch_release";
"_rlp_validate_items_body";"rlp_validate_items";"rlp_item_total";"rlp_list_count";"rlp_item";"tx_fixed_bytes";"memcpy"].
Definition Yb0y:=fold_left(check_name heap_key)Yi29 FEMPTY.
Lemma YcoJ {F}:@global_env heap_key F(enabled Yb0y).
Proof. unfold Yb0y;apply(YoB(check_name heap_key)(fun tab=>@global_env heap_key F(enabled tab)));[apply Ybcu|intros f Bad;discriminate Bad]. Qed.
Example keys_keep_heap:call_global_check heap_key(enabled Yb0y)key_tail=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yh88 {F} (s t:state 64 F)count:
mapped s ->eval s YTT=Some(ValWord count) ->evaluate(key_tail,s)=(None,t) ->
w2n count<=Yj2 16.
Proof.
intros M Nn E;rewrite keys_shape in E;destruct(YdH _ _ _ _ _ _ E)as(v & u & [= <-] & Body & _).
destruct(Ya3 _ _ _ _ Body)as(z & Loop & _).
set(start:=set_var(strlit "j")(ValWord(n2w 0))s)in *.
assert(I:Ya start(strlit "j")(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Count:eval start YTT=Some(ValWord count))by(unfold YTT,start in *;cbn[eval set_var set_locals locals]in *;rewrite FLOOKUP_UPDATE;exact Nn).
pose proof(Yh7A Yalq(strlit "j")YaE7 start z(n2w 0)count eq_refl eq_refl eq_refl Yflv M I Count Loop)as Bound.
change(w2n(n2w 0:word 64))with 0 in Bound;unfold YcOd in Bound;unfold Yj2.
destruct(eval start(Yv Yalq(strlit "j")))as[[[w]| |]|];try lia;unfold Ywx in Bound;rewrite N.add_0_l in Bound;apply(N.le_trans _ _ _ Bound),N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
Theorem YgfK {F} (s t:state 64 F):
mapped s ->evaluate(YbI2,s)=(None,t) ->
exists count old next,eval s YTT=Some(ValWord count) /\w2n count<=Yj2 16 /\
FLOOKUP(globals s)heap_key=Some(ValWord old) /\FLOOKUP(globals t)heap_key=Some(ValWord next) /\
w2n next<=w2n Yy /\(w2n old<=w2n Yy ->w2n old+32*w2n count<=w2n next).
Proof.
intros M E;destruct(Yhj _ _ _ _ _ _ _ E)as(args & pc & ls & sh & val & mid & last & Args & L & Call & Body & ->).
cbn[Ygfm OPT_MMAP eval]in Args;fold(eval s YTT)in Args;destruct(eval s YTT)as[[[count]| |]|]eqn:Count;try discriminate Args;injection Args as <-.
pose proof(proj1 M)as C;unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(child:=st)in * end.
assert(Size:Ya child(strlit "n")(count*n2w 32)%w)by(unfold child,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdK child mid _ val C Size Call)as(old & At & Room & Limit & -> & Mem & G).
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st)in * end.
assert(Ms:mapped start)by exact(YP _ child _ _ Call M).
assert(Nn:eval start YTT=Some(ValWord count)).
{ unfold YTT,start in *;cbn[eval set_var set_locals locals]in Count |- *;rewrite FLOOKUP_UPDATE;exact Count. }
pose proof(Yh88 _ _ _ Ms Nn Body)as Cap.
pose proof(YbD heap_key _(@YcoJ F)key_tail keys_keep_heap start last _(proj1 Ms)Body)as Kept.
exists count,old,(Yaa old(count*n2w 32)%w);split;[reflexivity|split;[exact Cap|split;[exact At|split;[|split;[exact Limit|]]]]].
- change(FLOOKUP(globals last)heap_key=Some(ValWord(Yaa old(count*n2w 32)%w)));rewrite Kept;change(FLOOKUP(globals mid)heap_key=Some(ValWord(Yaa old(count*n2w 32)%w)));rewrite G,FLOOKUP_UPDATE;reflexivity.
- intro Ok;specialize(Room Ok);unfold word_mul in Room;rewrite w2n_n2w in Room;change(w2n(n2w 32:word 64))with 32 in Room.
rewrite N.mod_small in Room by(change(w2n count<=1944059872)in Cap;change(w2n count*32<2^64);lia);rewrite N.mul_comm;exact Room.
Qed.
Import Q0w QaF QaJ.
Lemma Ybyp {F} (a b:state 64 F):
FLOOKUP(locals a)Yalq=FLOOKUP(locals b)Yalq ->eval a YTT=eval b YTT.
Proof. intro G;cbn[YTT eval];rewrite G;reflexivity. Qed.
Lemma YlSH {F} (s t:state 64 F)p i count:
Ya s(strlit "recs")p ->Ya s(strlit "i")i ->eval s YTT=Some(ValWord count) ->
evaluate(YcQs,s)=(None,t) ->memory t(YkF p i)=panSem.Word count.
Proof.
intros P I Count E;destruct(YdH _ _ _ _ _ _ E)as(addr & last & A & Rest & ->).
change(eval s(indexed_address(strlit "recs")(strlit "i")24)=Some addr)in A;rewrite(Yud _ _ _ _ _ _ P I)in A;injection A as <-.
destruct(Ya3 _ _ _ _ Rest)as(u & W & T);destruct(Ya3 _ _ _ _ T)as(v & X & Remaining).
destruct(Ya3 _ _ _ _ Remaining)as(z & Y & End).
assert(Loc:forall key,FLOOKUP(locals v)key=FLOOKUP(locals(set_var(strlit "rec")(ValWord(Ygh p i 24))s))key)by
(intro key;rewrite(proj1(Ybi _ _ _ _ X)),(proj1(Ybi _ _ _ _ W));reflexivity).
assert(Ptr:Ya v(strlit "rec")(Ygh p i 24))by(unfold Ya;rewrite Loc;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Value:eval v YTT=Some(ValWord count))by(rewrite(Ybyp v s ltac:(rewrite Loc;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity));exact Count).
destruct(YbE _ _ _ _ _ _(Ybc _ _ _(n2w 16)Ptr)Value Y)as(_ & Write & _).
destruct(YcU _ _ _ _ End)as(new & _ & ->).
unfold Ygh in Write;rewrite <-WORD_ADD_ASSOC in Write;exact Write.
Qed.
Theorem YhBk {F} (s t:state 64 F)p i:
mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->evaluate(YbI2,s)=(None,t) ->
exists count old next,eval s YTT=Some(ValWord count) /\memory t(YkF p i)=panSem.Word count /\w2n count<=Yj2 16 /\
FLOOKUP(globals s)heap_key=Some(ValWord old) /\FLOOKUP(globals t)heap_key=Some(ValWord next) /\
w2n next<=w2n Yy /\(w2n old<=w2n Yy ->w2n old+32*w2n count<=w2n next).
Proof.
intros M P I E;destruct(YgfK _ _ M E)as(count & old & next & Count & Cap & At & Final & Limit & Debit).
exists count,old,next;split;[exact Count|split;[|auto]].
destruct(Yhj _ _ _ _ _ _ _ E)as(args & pc & ls & sh & val & mid & last & _ & _ & _ & Body & ->).
rewrite keys_shape in Body;destruct(YdH _ _ _ _ _ _ Body)as(j & u & _ & More & ->).
destruct(Ya3 _ _ _ _ More)as(z & Loop & End).
lazymatch type of Loop with evaluate(_,?st)=_=>set(start:=st)in * end.
assert(Same:forall k,k<>strlit "j" ->k<>strlit "keys" ->QaP.framed k copy_keys=true ->
FLOOKUP(locals z)k=FLOOKUP(locals s)k).
{ intros k J K Frame;rewrite(QaP.Ybl k copy_keys Frame _ _ _ Loop Logic.I).
unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;destruct(decide _);[congruence|];destruct(decide _);congruence. }
apply(YlSH z u p i count);try exact End.
- unfold Ya;rewrite(Same(strlit "recs")ltac:(discriminate)ltac:(discriminate)eq_refl);exact P.
- unfold Ya;rewrite(Same(strlit "i")ltac:(discriminate)ltac:(discriminate)eq_refl);exact I.
- rewrite(Ybyp z s(Same Yalq ltac:(discriminate)ltac:(discriminate)eq_refl));exact Count.
Qed.
Import Qaoy.
Example key_row_path:prefix_target(Yfy "keys")[strlit "recs";strlit "i"]YNG=Some YbI2.
Proof. reflexivity. Qed.
Theorem YimV {F} (s t:state 64 F)p i:
mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->evaluate(YNG,s)=(None,t) ->
exists at_keys count old next,caller_path(Yfy "keys")YbI2 at_keys YNG s /\
eval at_keys YTT=Some(ValWord count) /\memory t(YkF p i)=panSem.Word count /\
w2n count<=Yj2 16 /\FLOOKUP(globals at_keys)heap_key=Some(ValWord old) /\FLOOKUP(globals t)heap_key=Some(ValWord next) /\
w2n next<=w2n Yy /\(w2n old<=w2n Yy ->w2n old+32*w2n count<=w2n next).
Proof.
intros M P I E;destruct(YcZd _ _ _ _ key_row_path _ _ _ _(reached_root _ s)E)as(k & last & Path & R & Slots & Body).
assert(Mk:mapped k)by(split;[rewrite(YlG _ _ _ _ R);apply M|rewrite(YbN _ _ _ _ R);apply M]).
assert(Pk:Ya k(strlit "recs")p)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact P).
assert(Ik:Ya k(strlit "i")i)by(unfold Ya;rewrite(Slots _(or_intror(or_introl eq_refl)));exact I).
destruct(YhBk _ _ _ _ Mk Pk Ik Body)as(count & old & next & Count & Cell & Bound & At & End & Limit & Debit).
destruct(YrI _ _ _ _ _ Path _ _ Body)as(exit & Exit & MG);rewrite E in Exit;injection Exit as <-.
pose proof(f_equal fst MG)as Mem;change(memory t=memory last)in Mem.
pose proof(f_equal snd MG)as G;change(globals t=globals last)in G.
exists k,count,old,next;rewrite Mem,G;repeat split;try assumption.
Qed.
End Qabb.

Module Qb75.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import Q0w.
Definition YeAf n:=2*((n+31)/32).
Lemma Yja3 {F} (s:state 64 F)n v:
Ya s(strlit "data_n")n ->w2n n<=Yj2 1 ->eval s Ycpt=Some v ->
exists w,v=ValWord w /\w2n w=YeAf(w2n n).
Proof.
intros Nn Cap V;cbn[Ycpt eval OPT_MMAP option.OPTION_BIND]in V;rewrite(Ybc _ _ _ _ Nn)in V.
change(Some(ValWord(n2w 2*word_lsr(n+n2w 31)5)%w)=Some v)in V;injection V as <-.
eexists;split;[reflexivity|];unfold word_mul;rewrite w2n_n2w,w2n_lsr,Yq.
- change((2*((w2n n+31)/32))mod(2^64)=2*((w2n n+31)/32));apply N.mod_small;change(w2n n<=31104957929)in Cap;lia.
- change(w2n n<=31104957929)in Cap;change(w2n n+31<2^64);lia.
Qed.
Lemma Yja8 {F} (s t:state 64 F)n:
Ya s(strlit "data_n")n ->w2n n<=Yj2 1 ->Ya s init_code(n2w 0) ->
evaluate(recipient_choice,s)=(None,t) ->exists i,Ya t init_code i /\ w2n i<=YeAf(w2n n).
Proof.
intros Nn Cap Zero E.
change(evaluate(If recipient_test(Seq(Assign Local recipient(Const(n2w 12000)))(Assign Local init_code Ycpt))Yffa,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s _)as[[[w]| |]|];try discriminate E;destruct(negb _)in E.
- destruct(Ya3 _ _ _ _ E)as(m & A & B).
assert(Nm:Ya m(strlit "data_n")n)by(unfold Ya;rewrite(QaP.Ybl(strlit "data_n") (Assign Local recipient(Const(n2w 12000)))eq_refl _ _ _ A Logic.I);exact Nn).
destruct(YcU _ _ _ _ B)as(v & Val & ->).
destruct(Yja3 _ _ _ Nm Cap Val)as(i & -> & Cost).
exists i;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|lia].
- exists(n2w 0);split;[unfold Ya;rewrite(QaP.Ybl init_code Yffa eq_refl _ _ _ E Logic.I);exact Zero|apply N.le_0_l].
Qed.
Definition dkey:=strlit "data_cost".
Definition nkey:=strlit "data_n".
Definition Ykft:=[recipient;init_code;dkey;nkey].
Definition Yg3h {F} (s:state 64 F)n d r i:=
Ya s nkey n /\Ya s dkey d /\Ya s recipient r /\Ya s init_code i /\
w2n n<=Yj2 1 /\w2n d<=16*w2n n /\w2n r<=12000 /\w2n i<=YeAf(w2n n).


Example data_recipient_path:prefix_target(Ya3x "recipient_regular_gas")[nkey;dkey;tx_key]YcNp=Some recipient_site.
Proof. reflexivity. Qed.
Local Lemma YkuG {F} mark p q(s t u last:state 64 F)ret:
code s=Yi ->code u=Yi ->Ylk Yb1J p=true ->Ylk Yb1J q=true ->
caller_path mark q u p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
evaluate(q,u)=(Some(panSem.Return ret),last) ->Yx u=Yx s.
Proof.
intros C Cu P Q Path E Tail;destruct(YrI _ _ _ _ _ Path _ _ Tail)as(z & Z & Same);rewrite E in Z;injection Z as <-.
assert(Env:@read_env F Yb1J)by exact(YoB YaJG(@read_env F) (@Ya7O F)_ _(@YgZ F)).
rewrite <-(Yf6 _ Env q Q _ _ _ Cu Tail),<-Same;exact(Yf6 _ Env p P _ _ _ C E).
Qed.
Theorem YhT2 {F} (s t:state 64 F)ret:
mapped s ->evaluate(YaOR,s)=(Some(panSem.Return ret),t) ->
exists after last n d r i,reached YaOR s YaYQ after /\evaluate(YaYQ,after)=(Some(panSem.Return ret),last) /\FLOOKUP(locals after)tx_key=FLOOKUP(locals s)tx_key /\Yx after=Yx s /\Yg3h after n d r i.
Proof.
intros M Run;destruct(Ykf9 _ _ _ M Run)as(a & z & d & n & R & A & TxA & MemA & Nn & Cap & D & Cost).
destruct(YgP _ _ _ _ data_recipient_path _ _ _ _ _ R A)as(entry & fin & Path & At & Slots & Site).
destruct(returned_decl _ _ _ _ _ _ _ Site)as(v & mid & [= <-] & B & _).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v & last & [= <-] & Body & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st)in * end.
destruct(YaB recipient_choice YaYQ start last ret eq_refl Body)as(after & Charge & Tail).
assert(R0:Ya start recipient(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I0:Ya start init_code(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(N0:Ya start nkey n)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;rewrite(Slots nkey(or_introl eq_refl));exact Nn).
assert(D0:Ya start dkey d)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;rewrite(Slots dkey(or_intror(or_introl eq_refl)));exact D).
destruct(YkzC _ _ R0 I0 Charge)as(r & _i & Rec & _ & Small & _).
destruct(Yja8 _ _ _ N0 Cap I0 Charge)as(i & Init & Ceil).
exists after,last,n,d,r,i;split.
- eapply reached_child;[|apply seq_right_run,Charge].
eapply reached_child;[|apply(dec_run _ One(Const(n2w 0))_ _(ValWord(n2w 0)));reflexivity].
eapply reached_child;[exact At|apply(dec_run _ One(Const(n2w 0))_ _(ValWord(n2w 0)));reflexivity].
- split;[exact Tail|].
split;[unfold start in *;rewrite(QaP.Ybl tx_key recipient_choice eq_refl _ _ _ Charge Logic.I);cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,(Slots tx_key(or_intror(or_intror(or_introl eq_refl))));exact TxA|].
assert(Ca:code a=Yi)by(rewrite(YlG _ _ _ _ R);exact(proj1 M)).
assert(Ce:code entry=Yi)by(rewrite(YlG _ _ _ _ At);exact(proj1 M)).
pose proof(YkuG _ YcNp recipient_site a z entry fin ret Ca Ce ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Path A Site)as MemE.
assert(Env:@read_env F Yb1J)by exact(YoB YaJG(@read_env F) (@Ya7O F)_ _(@YgZ F)).
split;[rewrite(Yf6 _ Env recipient_choice ltac:(vm_compute;reflexivity)start after _ Ce Charge);exact(eq_trans MemE MemA)|].
unfold Yg3h,Ya;
rewrite(QaP.Ybl nkey recipient_choice eq_refl _ _ _ Charge Logic.I),(QaP.Ybl dkey recipient_choice eq_refl _ _ _ Charge Logic.I);repeat split;assumption.
Qed.
Definition YiVa:=tx_key::Ykft.
Example fees_after_recipient:prefix_target fee_mark YiVa YaYQ=Some YbT3.
Proof. reflexivity. Qed.
End Qb75.

Module Qaea.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Definition heap_at {F} (s:state 64 F)p:=FLOOKUP(globals s)heap_key=Some(ValWord p) /\w2n p<=w2n Yy.
Definition Yb0w {F} (s t:state 64 F):=forall p,heap_at s p ->exists q,heap_at t q /\w2n p<=w2n q.
Lemma heap_kept {F} (s t:state 64 F):FLOOKUP(globals t)heap_key=FLOOKUP(globals s)heap_key ->Yb0w s t.
Proof. intros G p(P & Limit);exists p;split;[split;[rewrite G;exact P|exact Limit]|lia]. Qed.
Lemma Yf6N {F} (s u t:state 64 F):Yb0w s u ->Yb0w u t ->Yb0w s t.
Proof. intros A B p P;destruct(A _ P)as(q & Q & L);destruct(B _ Q)as(r & R & H);exists r;split;[exact R|lia]. Qed.
Definition YldK:=match Yh guestFn_rlp_list_to_slices with DecCall _ _ _ _(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition YldF:=check_name heap_key Yb0y(strlit "rlp_item_total_unchecked").
Lemma YldJ {F} (s t:state 64 F)ret:code s=Yi ->
evaluate(Yh guestFn_rlp_list_to_slices,s)=(Some(panSem.Return ret),t) ->Yb0w s t.
Proof.
intros C E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & v & mid & last & Args & L & Call & Body & ->).
assert(Keep:enabled Yb0y(strlit "rlp_list_count")=true)by(vm_compute;reflexivity).
rewrite C in L;pose proof(YcoJ _ Keep _ _ _ _ L(set_locals ls(dec_clock s))mid _ C Call)as G.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in * end.
assert(Cb:code bound=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)C).
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(argv & pc' & ls' & sh' & result & done_ & finish & Args' & L' & Alloc & Tail & ->).
cbn[OPT_MMAP eval]in Args';unfold bound in Args';cbn[set_var set_locals locals]in Args';rewrite FLOOKUP_UPDATE in Args';destruct v as[[w]| |];try discriminate Args';injection Args' as <-.
unfold lookup_code in L';rewrite Cb,Yet in L';destruct(_ && _)%bool in L';[injection L' as <- <- <-|discriminate L'].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(child:=st)in * end.
assert(Size:Ya child(strlit "n")(w*n2w 16)%w)by(unfold child,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdK child done_ _ _ Cb Size Alloc)as(old & Read & Room & Lim & Val & Mem & Saved).
lazymatch type of Tail with evaluate(_,?st)=_=>set(post:=st)in * end.
assert(Env:@global_env heap_key F(enabled YldF))by(apply Ybcu,YcoJ).
pose proof(YbD heap_key _ Env YldK ltac:(vm_compute;reflexivity)post finish _(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cb)Tail)as Finish.
intros p(Hp & Ok);change(FLOOKUP(globals mid)heap_key=Some(ValWord old))in Read.
change(FLOOKUP(globals mid)heap_key=FLOOKUP(globals s)heap_key)in G;rewrite G,Hp in Read;injection Read as <-.
exists(Yaa p(w*n2w 16)%w);split;[split;[|exact Lim]|specialize(Room Ok);lia].
change(FLOOKUP(globals finish)heap_key=Some(ValWord(Yaa p(w*n2w 16)%w)));rewrite Finish.
change(FLOOKUP(globals done_)heap_key=Some(ValWord(Yaa p(w*n2w 16)%w)));rewrite Saved,FLOOKUP_UPDATE;reflexivity.
Qed.
Definition row_readers:=check_name heap_key Yb0y(strlit "tx_list_item").
Definition YaEh:=strlit "rlp_list_to_slices".
Fixpoint heap_prefix(mark:prog 64->bool) (p:prog 64):bool:=
if mark p then true else match p with
|Dec _ _ _ q=>heap_prefix mark q
|Seq a b=>call_global_check heap_key(enabled row_readers)a && heap_prefix mark b
|DecCall _ _ f _ q=>(bool_decide(f=YaEh) || enabled row_readers f) && heap_prefix mark q
|_=>false end.
Lemma Yi3r {F} mark q(v:state 64 F)p s:caller_path mark q v p s ->
heap_prefix mark p=true ->code s=Yi ->Yb0w s v.
Proof.
intro Path;induction Path;intros Hcheck C.
- apply heap_kept;reflexivity.
- cbn[heap_prefix]in Hcheck;rewrite H in Hcheck;exact(IHPath Hcheck C).
- cbn[heap_prefix]in Hcheck;rewrite H in Hcheck;apply Bool.andb_true_iff in Hcheck as[Safe Rest].
eapply Yf6N;[apply heap_kept;exact(YbD heap_key _(Ybcu _ _ _(@YcoJ F))a Safe s mid _ C H0)|].
exact(IHPath Rest(eq_trans(evaluate_code_invariant _ _ _ _ H0)C)).
- cbn[heap_prefix]in Hcheck;rewrite H in Hcheck;apply Bool.andb_true_iff in Hcheck as[Safe Rest].
destruct H0 as(vs & A & L & Clock).
assert(Grow:Yb0w s mid).
{ apply Bool.orb_true_iff in Safe as[Is|Keep].
- apply bool_decide_spec in Is;subst f.
assert(Fn:FLOOKUP Yi YaEh=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
exact(YldJ(set_locals ls(dec_clock s))mid _ C H1).
- rewrite C in L;apply heap_kept.
exact(Ybcu _ _ _(@YcoJ F)_ Keep _ _ _ _ L(set_locals ls(dec_clock s))mid _ C H1). }
eapply Yf6N;[exact Grow|exact(IHPath Rest(eq_trans(evaluate_code_invariant _ _ _ _ H1)C))].
Qed.
Example decoded_row_grows:heap_prefix(Yfy "keys")YNG=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YkVZ {F} (s t:state 64 F)p i hp:
mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->heap_at s hp ->
evaluate(YNG,s)=(None,t) ->exists count next,
memory t(Q0w.YkF p i)=panSem.Word count /\heap_at t next /\w2n hp+32*w2n count<=w2n next.
Proof.
intros M P I Heap E;destruct(YimV _ _ _ _ M P I E)as(k & count & old & next & Path & Read & Cell & Size & At & End & Limit & Debit).
destruct(Yi3r _ _ _ _ _ Path decoded_row_grows(proj1 M)hp Heap)as(q & (Q & Good) & Lower).
rewrite At in Q;injection Q as <-;specialize(Debit Good).
exists count,next;split;[exact Cell|split;[split;assumption|lia]].
Qed.
Import Q0w Qav.
Inductive decoded_rows {F} (p:word 64):state 64 F ->word 64->list N->state 64 F->Prop:=
|rows_done s i:decoded_rows p s i[]s
|row_written s i u w rest t:evaluate(YNG,dec_clock s)=(None,u) ->
memory u(YkF p i)=panSem.Word w ->
decoded_rows p u(i+n2w 1)%w rest t ->decoded_rows p s i(w2n w::rest)t.
Theorem YfMG {F} (s t:state 64 F)p i hp:
mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->heap_at s hp ->forall n,eval s YPr=Some(ValWord n) ->w2n i<=w2n n ->
evaluate(While Ya5T YNG,s)=(None,t) ->
exists ws next,decoded_rows p s i ws t /\heap_at t next /\w2n hp+32*slots ws<=w2n next /\ w2n i+list.LENGTH ws=w2n n.
Proof.
remember(clock s)as fuel;revert s t i hp Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i hp -> M P I Heap n Count Fits E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
assert(G:eval s Ya5T=Some(ValWord(if w2n i <? w2n n then n2w 1 else n2w 0)))by(unfold Ya5T;cbn[eval];rewrite I;fold(eval s YPr);rewrite Count;cbn[ValWord asm.word_cmp];rewrite word_lo_w2n;reflexivity).
rewrite G in E;destruct(N.ltb_spec(w2n i)(w2n n))as[Lt|Ge].
2:{ injection E as <-;exists[],hp;split;[constructor|split;[exact Heap|cbn[slots fold_right list.LENGTH];lia]]. }
destruct(clock s=?0)eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock;rewrite fix_clock_evaluate in E.
destruct(evaluate(YNG,dec_clock s))as[[r|]u]eqn:Step.
{ pose proof(Ywh YNG eq_refl _ _ _ Step)as Flow;destruct r;contradiction || discriminate E. }
destruct(YkVZ(dec_clock s)u p i hp M P I Heap Step)as(count & mid & W & Hm & Debit).
assert(Pu:Ya u(strlit "recs")p)by(unfold Ya;rewrite(QaP.Ybl(strlit "recs")YNG eq_refl _ _ _ Step Logic.I);exact P).
pose proof(YhS(strlit "i")YNG 1 eq_refl(dec_clock s)i I)as Next;rewrite Step in Next.
pose proof(evaluate_clock _ _ _ _ Step)as Cl;cbn[clock set_clock dec_clock]in Cl.
assert(Inc:w2n(i+n2w 1)%w=w2n i+1)by(apply Yq;pose proof(w2n_lt n);lia).
assert(Cu:eval u YPr=Some(ValWord n))by(unfold YPr in *;cbn[eval]in Count |- *;rewrite(QaP.Ybl(strlit "lst")YNG eq_refl _ _ _ Step Logic.I);exact Count).
destruct(IH(clock u)ltac:(lia)u t(i+n2w 1)%w mid eq_refl(YP _(dec_clock s)_ _ Step M)Pu Next Hm n Cu ltac:(lia)E)as(ws & fin & Rows & Hf & Total & Nr).
exists(w2n count::ws),fin;split;[eapply row_written;eassumption|split;[exact Hf|split;[change(w2n hp+32*(w2n count+slots ws)<=w2n fin);lia|cbn[list.LENGTH];lia]]].
Qed.
Definition YbS7:=Yh guestFn_decode_access_list.
Definition access_loop:=While Ya5T YNG.



Inductive row_prefix {F}:state 64 F->word 64->state 64 F->word 64->Prop:=
|prefix_empty s i:row_prefix s i s i
|prefix_write s i u j v:row_prefix s i u j ->evaluate(YNG,dec_clock u)=(None,v) ->
row_prefix s i v(j+n2w 1)%w.




Import Qb75.
End Qaea.

Module QaaJ.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QcJ Qdz.
Import Q7A QcN QaF QY QhF QaB QcE Qat Qg1 Qiz Qbl.
Import QQ Qh2 QaC QbN QaY Qbu Qci Qav.
Import Qag Qcv.
Section ReturningFrame.
Context {F:Type} (allow:mlstring->bool) (reject:exp 64->bool) (selected:panSem.v 64->Prop).
Hypothesis Env:@read_env F allow.
Hypothesis Reject:forall e,reject e=true ->forall(s:state 64 F)v,eval s e=Some v ->~selected v.
Fixpoint returning_frame(p:prog 64):bool:=
if Ylk allow p then true else if all_returns reject p then true else
match p with Seq a b=>Ylk allow a && returning_frame b
|Dec _ _ _ b=>returning_frame b|_=>false end.
Lemma YkP4 p:returning_frame p=true ->forall(s t:state 64 F)v,code s=Yi ->
evaluate(p,s)=(Some(panSem.Return v),t) ->selected v ->Yx t=Yx s.
Proof.
induction p;cbn[returning_frame];intros Check st fin val C Run Sel;
repeat match type of Check with context[if ?b then true else _]=>destruct b eqn:? in Check;
[solve[eapply Yf6;eassumption|exfalso;eapply(YK8 reject(fun v=>~selected v)Reject);eassumption]|]end;
try discriminate Check.
- destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & _ & Body & ->);exact(IHp Check(set_var m v st)u val C Body Sel).
- apply Bool.andb_true_iff in Check as[A B];rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st))as[[r|]u]eqn:L.
+ injection Run as -> ->;exact(Yf6 _ Env _ A _ _ _ C L).
+ rewrite(IHp2 B _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ L)C)Run Sel);exact(Yf6 _ Env _ A _ _ _ C L).
Qed.
End ReturningFrame.
Definition YdEe(e:exp 64):=match e with panLang.RStruct(Const w::_)=>bool_decide(w=n2w 1)|_=>false end.


Example scalar_item_check:returning_frame Yc6R YdEe(Yh guestFn_rlp_item)=true.
Proof. vm_compute;reflexivity. Qed.





Definition YcWk(v:panSem.v 64):=exists tail,v=panSem.RStruct(ValWord(n2w 1)::tail).
Local Lemma YjuE {F} e:YdEe e=true ->forall(s:state 64 F)v,eval s e=Some v ->YcWk v.
Proof.
destruct e;try discriminate;destruct l as[|h tl];try discriminate;destruct h;try discriminate.
cbn[YdEe];intro H;apply bool_decide_spec in H;subst;intros s v E.
cbn[eval OPT_MMAP option.OPTION_BIND]in E;destruct(OPT_MMAP(eval s)tl)as[vs|];[injection E as <-|discriminate E];exists vs;reflexivity.
Qed.
Lemma Ygss {F} (s t:state 64 F)v:
code s=Yi ->evaluate(Yh guestFn_rlp_item,s)=(Some(panSem.Return v),t) ->
~YcWk v ->Yx t=Yx s.
Proof. apply(YkP4 Yc6R YdEe(fun v=>~YcWk v)Yc6S);[intros e Q u w V No;apply No;exact(YjuE _ Q u _ V)|exact scalar_item_check]. Qed.
Definition scalar_tail:=match Yh guestFn_tx_scalar_item with DecCall _ _ _ _ q=>q|_=>Skip end.
Lemma Ye4v {F} (s t:state 64 F)out:
code s=Yi ->evaluate(Yh guestFn_tx_scalar_item,s)=(Some(panSem.Return out),t) ->Yx t=Yx s.
Proof.
intros C E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & z & u & Args & L & Call & Body & ->).
assert(Fn:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(YK6 _ _ _ _ _ _ _ Body)as(Guard & _).
assert(No:~YcWk val).
{ intros(tail & ->);cbn[eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;destruct(decide(strlit "it"=strlit "it"));[|congruence].
assert(Len:(0 <? list.LENGTH(ValWord(n2w 1:word 64)::tail))=true)by(apply N.ltb_lt;unfold list.LENGTH;cbn[List.length];lia).
rewrite Len in Guard;discriminate Guard. }
pose proof(Ygss(set_locals ls(dec_clock s))_ _ C Call No)as MG.
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st)in * end.
assert(Pure:Ylk no_reads scalar_tail=true)by reflexivity.
pose proof(Yf6 _(@YgZ F)_ Pure start u _(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Body)as Finish.
exact(eq_trans Finish MG).
Qed.
End QaaJ.

Module Q9L.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Lemma Yisb {F} (s t:state 64 F)arr i:
mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")i ->evaluate(Yaph,s)=(None,t) ->
sourceBase<=w2n(Ygh arr i 16)<heapEnd.
Proof.
intros M A I E;destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & v & mid & last & _ & _ & Call & Write & _).
lazymatch type of Write with evaluate(_,?st)=_=>set(start:=st)in * end.
destruct(Ya3 _ _ _ _ Write)as(u & First & _);destruct(Yuk _ _ _ _ First)as(value & V).
destruct(Yxb _ _ _ _ V)as(w & ->).
assert(Keep:forall k,k<>strlit "total" ->FLOOKUP(locals start)k=FLOOKUP(locals s)k)by
(intros k Ne;unfold start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(A':Ya start(strlit "arr")arr)by(unfold Ya;rewrite Keep by discriminate;exact A).
assert(I':Ya start(strlit "i")i)by(unfold Ya;rewrite Keep by discriminate;exact I).
destruct(YbE _ _ _ _ _ _(Yud _ _ _ _ _ 16 A' I')V First)as(Inside & _).
change(memaddrs mid(Ygh arr i 16))in Inside.
rewrite(proj1(evaluate_invariants _ _ _ _ Call))in Inside;change(memaddrs s(Ygh arr i 16))in Inside;rewrite(proj2 M)in Inside.
destruct(YBS _ Inside);lia.
Qed.
Lemma YldH {F} (s t:state 64 F)arr i count:
mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")i ->Ya s(strlit "count")count ->
evaluate(YaEg,s)=(None,t) ->w2n count<=w2n i+Ywx(Ygh arr i 16)16.
Proof.
remember(clock s)as fuel;revert s t i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i -> M A I C E;unfold YaEg in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite C,I in E;cbn[ValWord asm.word_cmp]in E;rewrite word_lo_w2n in E.
destruct(N.ltb_spec(w2n i)(w2n count))as[Lt|Ge];[|lia].
destruct(clock s=?0)eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock;rewrite fix_clock_evaluate in E.
destruct(evaluate(Yaph,dec_clock s))as[[r|]u]eqn:Step.
{ pose proof(Yaod Yaph eq_refl _ _ _ Step)as Flow;destruct r;contradiction || discriminate E. }
pose proof(Yisb(dec_clock s)u arr i M A I Step)as Valid.
destruct(YfOR(dec_clock s)u arr i(proj1 M)A I Step)as(_ & Next & _).
assert(Au:Ya u(strlit "arr")arr)by(unfold Ya;rewrite(QaP.Ybl(strlit "arr")Yaph eq_refl _ _ _ Step Logic.I);exact A).
assert(Cu:Ya u(strlit "count")count)by(unfold Ya;rewrite(QaP.Ybl(strlit "count")Yaph eq_refl _ _ _ Step Logic.I);exact C).
pose proof(evaluate_clock _ _ _ _ Step)as Cl;cbn[clock set_clock dec_clock]in Cl.
pose proof(IH(clock u)ltac:(lia)u t _ eq_refl(YP _(dec_clock s)_ _ Step M)Au Next Cu E)as Bound.
rewrite Yans,N.mul_1_l in Bound;rewrite Yq in Bound by(pose proof(w2n_lt count);lia).
pose proof(Y9M(Ygh arr i 16)16 ltac:(split;reflexivity || discriminate)Valid);lia.
Qed.
Definition YlSJ:=Seq YaEg(panLang.Return(panLang.RStruct[loc "arr";loc "count"])).
Definition Yjba:=Dec(strlit "i")One(Const(n2w 0))(Dec(strlit "off")One(Const(n2w 0))YlSJ).
Example writes_path:prefix_target(Ya3x "i") [] (Yh guestFn_rlp_list_to_slices)=Some Yjba.
Proof. reflexivity. Qed.
Lemma YkOO {F} (s t:state 64 F)arr count:
mapped s ->evaluate(Yh guestFn_rlp_list_to_slices,s)=(Some(panSem.Return(panSem.RStruct[ValWord arr;ValWord count])),t) ->
w2n count<=Yj2 16.
Proof.
intros M E;destruct(checked_prefix _ _ _ _ writes_path _ _ _ _ _(reached_root _ s)E)as(b & fin & R & _ & B).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v & u & [= <-] & U & _).
destruct(returned_decl _ _ _ _ _ _ _ U)as(v & z & [= <-] & Both & _).
lazymatch type of Both with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Ydl _ _ _ _ _(Yd42 _ Yaph eq_refl)Both)as(last & Loop & Ret).
apply Yuw in Ret;cbn[eval OPT_MMAP loc]in Ret.
destruct(FLOOKUP(locals last)(strlit "arr"))as[a|]eqn:A;[|discriminate Ret];destruct(FLOOKUP(locals last)(strlit "count"))as[n|]eqn:N;[|discriminate Ret];injection Ret as -> ->.
assert(Mb:mapped b)by(split;[rewrite(YlG _ _ _ _ R);apply M|rewrite(YbN _ _ _ _ R);apply M]).
assert(I:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite(QaP.Ybl(strlit "arr")YaEg eq_refl _ _ _ Loop Logic.I)in A.
rewrite(QaP.Ybl(strlit "count")YaEg eq_refl _ _ _ Loop Logic.I)in N.
pose proof(YldH entry last arr(n2w 0)count Mb A I N Loop)as Bound.
change(w2n(n2w 0:word 64))with 0 in Bound;rewrite N.add_0_l in Bound.
eapply N.le_trans;[exact Bound|];unfold Ywx,Yj2;apply N.le_trans with((heapEnd-sourceBase+(16-1))/16);[apply N.Div0.div_le_mono;lia|lia].
Qed.
Theorem YazW {F} (s t:state 64 F)hp fp sp out:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
evaluate(Yh guestFn_rlp_list_to_slices,s)=(Some(panSem.Return out),t) ->
exists count,out=panSem.RStruct[ValWord hp;ValWord count] /\w2n count<=Yj2 16 /\Yc9V s t hp fp sp(w2n count).
Proof.
intros M P O E;destruct(Yg7Z _ _ _ _ _ _ M P O E)as(count & -> & Frame).
pose proof(YkOO _ _ _ _ M E)as Size.
exists count;split;[reflexivity|split;[exact Size|apply Frame;change(w2n count<=1944059872)in Size;change(w2n count*16<2^64);lia]].
Qed.
End Q9L.

Module Q52.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Lemma YiyR p j i off:
w2n j<w2n i ->w2n i<=Yj2 16 ->off<=16 ->
YkF p j<>(Ygh p i 24+n2w off)%w.
Proof.
intros Lt Cap Off E;unfold YkF,Ygh in E.
replace j with(n2w(w2n j):word 64)in E by apply n2w_w2n.
replace i with(n2w(w2n i):word 64)in E by apply n2w_w2n.
rewrite <-WORD_ADD_ASSOC,!word_mul_n2w,!word_add_n2w in E.
change(Yj2 16)with 1944059872 in Cap.
apply(proj1(Ydg p(w2n j*24+16) (w2n i*24+off)ltac:(change(dimword 64)with(2^64);lia)ltac:(change(dimword 64)with(2^64);lia)))in E;lia.
Qed.
Lemma YiLs {F} (s t:state 64 F)p i cell addr keys count:
Ya s(strlit "recs")p ->Ya s(strlit "i")i ->Ya s(strlit "addr")addr ->
Ya s(strlit "keys")keys ->eval s YTT=Some(ValWord count) ->
(forall off,In off[0;8;16] ->cell<>(Ygh p i 24+n2w off)%w) ->evaluate(YcQs,s)=(None,t) ->
memory t cell=memory s cell.
Proof.
intros P I Address Keys Count Sep E;destruct(YdH _ _ _ _ _ _ E)as(base & last & A & Rest & ->).
change(eval s(indexed_address(strlit "recs")(strlit "i")24)=Some base)in A;rewrite(Yud _ _ _ _ _ _ P I)in A;injection A as <-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(start:=st)in * end.
destruct(Ya3 _ _ _ _ Rest)as(u & First & T);destruct(Ya3 _ _ _ _ T)as(v & Second & Remaining).
destruct(Ya3 _ _ _ _ Remaining)as(z & Third & End).
assert(R:Ya start(strlit "rec")(Ygh p i 24))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Addr:Ya start(strlit "addr")addr)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Address).
pose proof(proj1(Ybi _ _ _ _ First))as Lu;pose proof(proj1(Ybi _ _ _ _ Second))as Lv.
assert(Ru:Ya u(strlit "rec")(Ygh p i 24))by(unfold Ya;rewrite Lu;exact R).
assert(Rv:Ya v(strlit "rec")(Ygh p i 24))by(unfold Ya;rewrite Lv;exact Ru).
assert(K:Ya u(strlit "keys")keys)by(unfold Ya;rewrite Lu;unfold start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Keys).
assert(Ct:eval v YTT=Some(ValWord count))by(rewrite(Ybyp v s ltac:(rewrite Lv,Lu;unfold start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity));exact Count).
destruct(YbE _ _ _(loc "addr")_ addr(Ybc _ _ _(n2w 0)R)Addr First)as(_ & _ & F0).
destruct(YbE _ _ _(loc "keys")_ keys(Ybc _ _ _(n2w 8)Ru)K Second)as(_ & _ & F8).
destruct(YbE _ _ _ _ _ _(Ybc _ _ _(n2w 16)Rv)Ct Third)as(_ & _ & F16).
destruct(YcU _ _ _ _ End)as(new & _ & ->).
change(memory z cell=memory start cell).
rewrite F16,F8,F0;try reflexivity;apply Sep;cbn;auto.
Qed.


Theorem YdvJ {F} (s t:state 64 F)out:
code s=Yi ->evaluate(Yh guestFn_tx_fixed_bytes,s)=(Some(panSem.Return out),t) ->Yx t=Yx s.
Proof.
intros C E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & z & u & Args & L & Call & Body & ->).
assert(Fn:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(YK6 _ _ _ _ _ _ _ Body)as(Guard & _).
assert(No:~YcWk val).
{ intros(tail & ->);cbn[eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;destruct(decide(strlit "it"=strlit "it"));[|congruence].
assert(Len:(0 <? list.LENGTH(ValWord(n2w 1:word 64)::tail))=true)by(apply N.ltb_lt;unfold list.LENGTH;cbn[List.length];lia).
rewrite Len in Guard;discriminate Guard. }
pose proof(Ygss(set_locals ls(dec_clock s))z _ C Call No)as Pure.
lazymatch type of Body with evaluate(?p,?st)=_=>pose proof(Yf6 _(@YgZ F)p eq_refl st u _(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Body)as Tail end.
exact(eq_trans Tail Pure).
Qed.
Import QnG Qav Qbc.
Lemma Yh8W {F} (s t:state 64 F)keys j a:
code s=Yi ->Ya s(strlit "keys")keys ->Ya s(strlit "j")j ->
w2n keys+32*w2n j+32<=dimword 64 ->w2n a+8<=w2n keys ->
evaluate(YaE7,s)=(None,t) ->memory t a=memory s a.
Proof.
intros C Keys J Room Below E;destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & mid & last & _ & L & Call & Body & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C YbrM L)as ->.
pose proof(YdvJ(set_locals ls(dec_clock s))_ _ C Call)as Data.
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st)in * end.
destruct(Ya3 _ _ _ _ Body)as(u & Copy & Advance);destruct(YcU _ _ _ _ Advance)as(x & _ & ->).
assert(K:Ya start(strlit "keys")keys)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Keys).
assert(I:Ya start(strlit "j")j)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact J).
assert(S:FLOOKUP(locals start)(strlit "k")=Some val)by(unfold start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbI _ _ _ _ _ Copy Logic.I)as(args & fn & params & sh & rv & fin & Args & Look & Run & _ & ->).
change(OPT_MMAP(eval start)[indexed_address(strlit "keys")(strlit "j")32;loc "k";Const(n2w 32)]=Some args)in Args.
cbn[OPT_MMAP eval loc]in Args;rewrite(Yud _ _ _ _ _ 32 K I),S in Args;injection Args as <-.
assert(Cs:code start=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)C).
assert(D:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cs,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(child:=st)in * end.
assert(Dst:Ya child(strlit "dst")(Ygh keys j 32))by(unfold child,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(N:Ya child(strlit "n")(n2w 32))by(unfold child,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Addr:w2n(Ygh keys j 32)=w2n keys+32*w2n j).
{ unfold Ygh,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 32:word 64))with 32;rewrite(N.mod_small(w2n j*32))by lia;rewrite N.mod_small by lia;lia. }
pose proof(YVH child fin _ 32 rv Dst N ltac:(vm_compute;reflexivity)ltac:(rewrite Addr;lia)Run a ltac:(left;rewrite Addr;lia))as Clean.
exact(eq_trans Clean(f_equal(fun mg=>fst mg a)Data)).
Qed.
Theorem Yjm2 {F} (s t:state 64 F)keys j count a:
code s=Yi ->Ya s(strlit "keys")keys ->Ya s(strlit "j")j ->
eval s YTT=Some(ValWord count) ->w2n keys+32*w2n count<=dimword 64 ->
w2n a+8<=w2n keys ->evaluate(copy_keys,s)=(None,t) ->memory t a=memory s a.
Proof.
remember(clock s)as fuel;revert s t j Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t j -> C K J Count Room Below E;unfold copy_keys in E;rewrite evaluate_eqn in E;cbn[evaluate_body loc eval]in E;rewrite J in E;fold(eval s YTT)in E;rewrite Count in E.
cbn[ValWord asm.word_cmp]in E;rewrite word_lo_w2n in E;destruct(N.ltb_spec(w2n j)(w2n count))as[Lt|Ge];[|injection E as <-;reflexivity].
destruct(clock s=?0)eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock;rewrite fix_clock_evaluate in E.
destruct(evaluate(YaE7,dec_clock s))as[[res|]u]eqn:Step.
{ pose proof(Ywh YaE7 eq_refl _ _ _ Step)as Flow;destruct res;contradiction || discriminate E. }
pose proof(Yh8W(dec_clock s)u keys j a C K J ltac:(lia)Below Step)as Here.
pose proof(YhS(strlit "j")YaE7 1 eq_refl(dec_clock s)j J)as Next;rewrite Step in Next.
assert(Ku:Ya u(strlit "keys")keys)by(unfold Ya;rewrite(QaP.Ybl(strlit "keys")YaE7 eq_refl _ _ _ Step Logic.I);exact K).
assert(Cu:eval u YTT=Some(ValWord count))by(rewrite(Ybyp u(dec_clock s) (QaP.Ybl Yalq YaE7 eq_refl _ _ _ Step Logic.I));exact Count).
pose proof(evaluate_clock _ _ _ _ Step)as Used;cbn[clock set_clock dec_clock]in Used.
exact(eq_trans(IH(clock u)ltac:(lia)u t _ eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Ku Next Cu Room Below E)Here).
Qed.
Theorem YhA7 {F} (s t:state 64 F)p i cell addr hp:
mapped s ->heap_at s hp ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->Ya s(strlit "addr")addr ->
(forall off,In off[0;8;16] ->cell<>(Ygh p i 24+n2w off)%w) ->w2n cell+8<=w2n hp ->
evaluate(YbI2,s)=(None,t) ->memory t cell=memory s cell.
Proof.
intros M(Hp & Good)P I Address Sep Below E.
destruct(YgfK _ _ M E)as(count & old & next & Count & SizeCap & At & End & Limit & Debit).
rewrite Hp in At;injection At as <-;specialize(Debit Good).
assert(Room:w2n hp+32*w2n count<=dimword 64)by(pose proof(w2n_lt next);lia).
destruct(Yhj _ _ _ _ _ _ _ E)as(args & pc & ls & sh & val & mid & last & Args & Look & Call & Body & ->).
change(OPT_MMAP(eval s)[Panop Mul[YTT;Const(n2w 32)]]=Some args)in Args;cbn[OPT_MMAP eval]in Args;rewrite Count in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(child:=st)in * end.
assert(Size:Ya child(strlit "n")(count*n2w 32)%w)by(unfold child,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdK child mid _ _(proj1 M)Size Call)as(base & Read & _ & _ & -> & Mem & _).
change(FLOOKUP(globals s)heap_key=Some(ValWord base))in Read;rewrite Hp in Read;injection Read as <-.
rewrite keys_shape in Body;destruct(YdH _ _ _ _ _ _ Body)as(v & u & [= <-] & Both & ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(start:=st)in * end.
destruct(Ya3 _ _ _ _ Both)as(z & Loop & Finish).
assert(J0:Ya start(strlit "j")(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(K:Ya start(strlit "keys")hp)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Ns:eval start YTT=Some(ValWord count))by(rewrite(Ybyp start s ltac:(unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity));exact Count).
pose proof(Yjm2 start z hp _ count _(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))K J0 Ns Room Below Loop)as Clean.
assert(Kept:forall k,QaP.framed k copy_keys=true ->FLOOKUP(locals z)k=FLOOKUP(locals start)k)by(intros k Ok;exact(QaP.Ybl k copy_keys Ok _ _ _ Loop Logic.I)).
change(memory u cell=memory s cell);rewrite(YiLs z u p i cell addr hp count);try assumption.
- rewrite Clean;exact(f_equal(fun m=>m cell)Mem).
- unfold Ya;rewrite(Kept(strlit "recs")eq_refl);unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P.
- unfold Ya;rewrite(Kept(strlit "i")eq_refl);unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact I.
- unfold Ya;rewrite(Kept(strlit "addr")eq_refl);unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Address.
- unfold Ya;rewrite(Kept(strlit "keys")eq_refl);exact K.
- rewrite(Ybyp z start(Kept Yalq eq_refl));exact Ns.
Qed.
End Q52.

Module Qm6.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Definition Yaot {F} (s t:state 64 F)a:=forall hp fp sp,
YaL s hp fp sp ->YbK hp fp sp ->w2n a+8<=w2n hp ->
exists next,YaL t next fp sp /\YbK next fp sp /\w2n hp<=w2n next /\memory t a=memory s a.
Lemma YcEb {F} (s u t:state 64 F)a:Yaot s u a ->Yaot u t a ->Yaot s t a.
Proof.
intros A B hp fp sp Ptr Ok Low;destruct(A _ _ _ Ptr Ok Low)as(q & Q & O & Grow & Mem).
destruct(B _ _ _ Q O ltac:(lia))as(r & R & O' & Grow' & Mem');exists r;split;[exact R|split;[exact O'|split;[lia|congruence]]].
Qed.
Local Lemma Yg0q {F} (s t:state 64 F)a:Yx t=Yx s ->Yaot s t a.
Proof.
intros G hp fp sp P O Low;unfold Yx in G;injection G as Mem G.
exists hp;split;[unfold YaL;rewrite G;exact P|split;[exact O|split;[lia|rewrite Mem;reflexivity]]].
Qed.
Lemma YcWj {F}:@frame_call F(strlit "tx_list_item").
Proof.
apply(YajG _[(strlit "arr",One);(strlit "i",One)] (Yh guestFn_tx_list_item) (Comb[One;One])).
- vm_compute;reflexivity.
- unfold Yh;cbn[guestFn_tx_list_item body];rlp_frame_effect(@YXO F).
Qed.
Lemma YbZf {F}:@frame_call F(strlit "tx_fixed_bytes").
Proof.
apply(YajG _[(strlit "arr",One);(strlit "i",One);(strlit "width",One)] (Yh guestFn_tx_fixed_bytes)One).
- exact YbrM.
- unfold Yh;cbn[guestFn_tx_fixed_bytes body];rlp_frame_effect(@YXO F).
Qed.
Definition prefix_callee f:=bool_decide(f=strlit "rlp_item" \/f=strlit "tx_fixed_bytes" \/f=strlit "tx_list_item" \/f=YaEh).
Lemma Yc2M {F} f(vs:list(panSem.v 64))pc ls sh(s t:state 64 F)v a:
prefix_callee f=true ->lookup_code Yi f vs=Some(pc,(ls,sh)) ->mapped s ->
evaluate(pc,s)=(Some(panSem.Return v),t) ->Yaot s t a.
Proof.
intros Check L M E hp fp sp P O Low;unfold prefix_callee in Check;apply bool_decide_spec in Check.
destruct Check as[->|[->|[->| ->]]].
all:try solve[
assert(Pre:QsL.framed s s hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]);
first[pose proof(YXO _ _ _ _ L s s t hp fp sp v Pre E)as Fm|pose proof(YbZf _ _ _ _ L s s t hp fp sp v Pre E)as Fm|pose proof(YcWj _ _ _ _ L s s t hp fp sp v Pre E)as Fm];
destruct Fm as(_ & _ & Ptr & (_ & _ & Below) & _);exists hp;split;[exact Ptr|split;[exact O|split;[lia|apply Below;destruct O as(_ & H & H' & _);lia]]]].
assert(Fn:FLOOKUP Yi YaEh=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
destruct(YazW _ _ _ _ _ _ M P O E)as(n & _ & Cap & Room & Ptr & Ord & (_ & _ & Below) & _).
eexists;split;[exact Ptr|split;[exact Ord|split;[lia|apply Below;lia]]].
Qed.
Fixpoint prefix_protects(mark:prog 64->bool) (p:prog 64):bool:=
if mark p then true else match p with
|Dec _ _ _ q=>prefix_protects mark q
|Seq a b=>Ylk no_reads a && prefix_protects mark b
|DecCall _ _ f _ q=>prefix_callee f && prefix_protects mark q
|_=>false end.
Lemma Yehp {F} mark q(v:state 64 F)p s a:caller_path mark q v p s ->
prefix_protects mark p=true ->mapped s ->Yaot s v a.
Proof.
intro Path;induction Path;intros Check M.
- apply Yg0q;reflexivity.
- cbn[prefix_protects]in Check;rewrite H in Check;exact(IHPath Check M).
- cbn[prefix_protects]in Check;rewrite H in Check;apply Bool.andb_true_iff in Check as(Safe & Rest).
apply(YcEb _ mid _ _);[apply Yg0q;exact(Yf6 _(@YgZ F)_ Safe _ _ _(proj1 M)H0)|exact(IHPath Rest(YP _ _ _ _ H0 M))].
- cbn[prefix_protects]in Check;rewrite H in Check;apply Bool.andb_true_iff in Check as(Safe & Rest).
destruct H0 as(vs & Args & L & Cl);rewrite(proj1 M)in L.
apply(YcEb _ mid _ _);[exact(Yc2M _ _ _ _ _(set_locals ls(dec_clock s))mid _ _ Safe L M H1)|exact(IHPath Rest(YP _(set_locals ls(dec_clock s))_ _ H1 M))].
Qed.
Example key_prefix_frame:prefix_protects(Yfy "keys")YNG=true.
Proof. reflexivity. Qed.
Fixpoint ends_with_word(mark:prog 64->bool)key known(p:prog 64):bool:=
if mark p then known else match p with
|Dec x sh _ q |DecCall x sh _ _ q=>ends_with_word mark key(if decide(x=key)then bool_decide(sh=One)else known)q
|Seq a b=>ends_with_word mark key(known && QaP.framed key a)b
|_=>false end.
Lemma Yj6J {F} mark key q(v:state 64 F)p s:caller_path mark q v p s ->
forall known,ends_with_word mark key known p=true ->(known=true ->exists w,Ya s key w) ->
exists w,Ya v key w.
Proof.
intro Path;induction Path;intros known Check Prev;cbn[ends_with_word]in Check.
- destruct q;cbn[ends_with_word]in Check;rewrite H in Check;apply Prev,Check.
- rewrite H in Check;eapply IHPath;[exact Check|];destruct(decide(k=key))as[->|Ne].
+ intro Sh;apply bool_decide_spec in Sh;subst sh;destruct(Ye4 _ Sh)as(w & ->).
exists w;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+ intro Good;destruct(Prev Good)as(w & W);exists w;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact W.
- rewrite H in Check;eapply IHPath;[exact Check|];intro Both;apply Bool.andb_true_iff in Both as(Good & Frame).
destruct(Prev Good)as(w & W);exists w;unfold Ya;rewrite(QaP.Ybl key a Frame _ _ _ H0 Logic.I);exact W.
- rewrite H in Check;eapply IHPath;[exact Check|];destruct(decide(k=key))as[->|Ne].
+ intro Sh;apply bool_decide_spec in Sh;subst sh;destruct(Ye4 _ Sh)as(w & ->).
exists w;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+ intro Good;destruct(Prev Good)as(w & W);exists w;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact W.
Qed.
Example address_at_keys:ends_with_word(Yfy "keys")(strlit "addr")false YNG=true.
Proof. change(bool_decide(One=One)=true);apply bool_decide_spec;reflexivity. Qed.
Import Qaoy.
Theorem Ycey {F} (s t:state 64 F)hp fp sp p i cell:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->
(forall off,In off[0;8;16] ->cell<>(Ygh p i 24+n2w off)%w) ->w2n cell+8<=w2n hp ->
evaluate(YNG,s)=(None,t) ->memory t cell=memory s cell.
Proof.
intros M Ptr O P I Sep Low E;destruct(YcZd _ _ _ _ key_row_path _ _ _ _(reached_root _ s)E)as(k & last & Path & R & Slots & Body).
destruct(Yehp _ _ _ _ _ _ Path key_prefix_frame M _ _ _ Ptr O Low)as(h & Pk & Ok & Grow & Clean).
destruct(Yj6J _ _ _ _ _ _ Path false address_at_keys ltac:(discriminate))as(addr & Addr).
assert(Mk:mapped k)by(split;[rewrite(YlG _ _ _ _ R);apply M|rewrite(YbN _ _ _ _ R);apply M]).
assert(Heap:heap_at k h)by(split;[apply Pk|exact(proj1(proj2 Ok))]).
assert(Pk':Ya k(strlit "recs")p)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact P).
assert(Ik:Ya k(strlit "i")i)by(unfold Ya;rewrite(Slots _(or_intror(or_introl eq_refl)));exact I).
pose proof(YhA7 k last p i cell addr h Mk Heap Pk' Ik Addr Sep ltac:(lia)Body)as Kept.
destruct(YrI _ _ _ _ _ Path _ _ Body)as(end_ & Run & Mem);rewrite E in Run;injection Run as <-.
exact(eq_trans(f_equal(fun mg=>fst mg cell)Mem)(eq_trans Kept Clean)).
Qed.
Theorem YhtQ {F} (s t:state 64 F)hp fp sp p i j:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->
w2n j<w2n i ->w2n i<=Yj2 16 ->w2n(YkF p j)+8<=w2n hp ->
evaluate(YNG,s)=(None,t) ->memory t(YkF p j)=memory s(YkF p j).
Proof.
intros M Ptr O P I Lt Cap Low E;apply(Ycey _ _ _ _ _ _ _ _ M Ptr O P I);[|exact Low|exact E].
intros off[<-|[<-|[<-|[]]]];apply YiyR;assumption || discriminate || reflexivity.
Qed.
Import Qdl.
Lemma Yh8V {F} (s t:state 64 F):code s=Yi ->
evaluate(YaE7,s)=(None,t) ->globals t=globals s.
Proof.
intros C E;destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & mid & last & _ & L & Call & Body & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C YbrM L)as ->.
pose proof(YdvJ(set_locals ls(dec_clock s))_ _ C Call)as Data.
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st)in * end.
destruct(Ya3 _ _ _ _ Body)as(u & Copy & Advance);destruct(YcU _ _ _ _ Advance)as(x & _ & ->).
destruct(YbI _ _ _ _ _ Copy Logic.I)as(args & fn & params & sh & rv & fin & Args & Look & Run & _ & ->).
assert(Cs:code start=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)C).
assert(D:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cs D Look)as ->.
exact(eq_trans(YMn(set_locals params(dec_clock start))fin _ Cs Run)(f_equal snd Data)).
Qed.
Lemma Yh80 {F} (s t:state 64 F):code s=Yi ->evaluate(copy_keys,s)=(None,t) ->globals t=globals s.
Proof.
remember(clock s)as fuel;revert s t Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t -> C E;unfold copy_keys in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|];try discriminate E;destruct(negb _)in E;[|injection E as <-;reflexivity].
destruct(clock s=?0)eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock;rewrite fix_clock_evaluate in E.
destruct(evaluate(YaE7,dec_clock s))as[[res|]u]eqn:Step.
{ pose proof(Ywh YaE7 eq_refl _ _ _ Step)as Flow;destruct res;contradiction || discriminate E. }
pose proof(evaluate_clock _ _ _ _ Step)as Used;cbn[clock set_clock dec_clock]in Used.
exact(eq_trans(IH(clock u)ltac:(lia)u t eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)E)(Yh8V(dec_clock s)_ C Step)).
Qed.
Lemma Ykz0 {F} (s t:state 64 F):evaluate(YcQs,s)=(None,t) ->globals t=globals s.
Proof.
intro E;destruct(YdH _ _ _ _ _ _ E)as(b & last & _ & Body & ->).
destruct(Ya3 _ _ _ _ Body)as(u & A & T);destruct(Ya3 _ _ _ _ T)as(v & B & Rest).
destruct(Ya3 _ _ _ _ Rest)as(z & D & End);destruct(YcU _ _ _ _ End)as(w & _ & ->).
exact(eq_trans(proj2(Ybi _ _ _ _ D))(eq_trans(proj2(Ybi _ _ _ _ B))(proj2(Ybi _ _ _ _ A)))).
Qed.
Lemma Yjnm {F} (s t:state 64 F)hp fp sp:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->evaluate(YbI2,s)=(None,t) ->
exists next,YaL t next fp sp /\YbK next fp sp /\w2n hp<=w2n next.
Proof.
intros M P O E;destruct(Yhj _ _ _ _ _ _ _ E)as(args & pc & ls & sh & val & mid & last & Args & Look & Call & Body & ->).
change(OPT_MMAP(eval s)[Panop Mul[YTT;Const(n2w 32)]]=Some args)in Args;cbn[OPT_MMAP eval]in Args;destruct(eval s YTT)as[[[count]| |]|];try discriminate Args;injection Args as <-.
rewrite(proj1 M)in Look.
destruct(YAB _ _ _ _(dec_clock s)mid hp fp sp val(proj1 M)P O Look Call)as(-> & Room & Ptr & Ok & _).
rewrite keys_shape in Body;destruct(YdH _ _ _ _ _ _ Body)as(w & z & _ & Both & ->).
destruct(Ya3 _ _ _ _ Both)as(u & Loop & Finish).
lazymatch type of Loop with evaluate(_,?st)=_=>pose proof(Yh80 st u(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))Loop)as G end.
exists(Yaa hp(count*n2w 32)%w);split;[|split;[exact Ok|lia]].
change(YaL z(Yaa hp(count*n2w 32)%w)fp sp);unfold YaL;rewrite(Ykz0 _ _ Finish),G;exact Ptr.
Qed.
Lemma Yc0g {F} (s t:state 64 F)hp fp sp:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->evaluate(YNG,s)=(None,t) ->
exists next,YaL t next fp sp /\YbK next fp sp /\w2n hp<=w2n next.
Proof.
intros M Ptr O E;destruct(YcZd _ _ _ _ key_row_path _ _ _ _(reached_root _ s)E)as(k & last & Path & R & Slots & Body).
assert(Low:w2n(n2w 0:word 64)+8<=w2n hp)by(change(8<=w2n hp);pose proof(proj1 O)as H;unfold sourceBase in H;lia).
destruct(Yehp _ _ _ _ _(n2w 0)Path key_prefix_frame M _ _ _ Ptr O Low)as(h & Pk & Ok & Grow & _).
assert(Mk:mapped k)by(split;[rewrite(YlG _ _ _ _ R);apply M|rewrite(YbN _ _ _ _ R);apply M]).
destruct(Yjnm _ _ _ _ _ Mk Pk Ok Body)as(q & Q & Ord & Larger).
destruct(YrI _ _ _ _ _ Path _ _ Body)as(end_ & Run & Mem);rewrite E in Run;injection Run as <-.
exists q;split;[unfold YaL;rewrite(f_equal snd Mem : globals t=globals last);exact Q|split;[exact Ord|lia]].
Qed.

 
Fixpoint stored_widths(m:word 64->word_lab 64) (p:word 64) (idx:N) (ws:list N):Prop:=
match ws with
| []=>True
| x::xs=>(exists w,m(YkF p(n2w idx))=panSem.Word w /\w2n w=x) /\stored_widths m p(idx+1)xs
end.
Theorem YimX {F} p(s t:state 64 F)i ws:
decoded_rows p s i ws t ->forall hp fp sp limit,
mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->
YaL s hp fp sp ->YbK hp fp sp ->
w2n i+list.LENGTH ws<=limit ->limit<=Yj2 16 ->
(forall j,w2n j<limit ->w2n(YkF p j)+8<=w2n hp) ->
stored_widths(memory t)p(w2n i)ws /\
(forall j,w2n j<w2n i ->memory t(YkF p j)=memory s(YkF p j)).
Proof.
intro History;induction History;intros hp fp sp limit M P I Ptr O Size Cap Region.
- split;[exact Logic.I|reflexivity].
- cbn[list.LENGTH]in Size.
assert(Small:Yj2 16<dimword 64)by(vm_compute;reflexivity).
assert(Inc:w2n(i+n2w 1)%w=w2n i+1)by(apply Yq;lia).
destruct(Yc0g(dec_clock s)_ _ _ _ M Ptr O H)as(next & At & Ord & Grow).
assert(Pu:Ya u(strlit "recs")p)by(unfold Ya;rewrite(QaP.Ybl(strlit "recs")YNG eq_refl _ _ _ H Logic.I);exact P).
pose proof(YhS(strlit "i")YNG 1 eq_refl(dec_clock s)i I)as Next;rewrite H in Next.
destruct(IHHistory next fp sp limit(YP _(dec_clock s)_ _ H M)Pu Next At Ord ltac:(lia)Cap ltac:(intros j J;specialize(Region j J);lia))as(Tail & Earlier).
rewrite Inc in Tail,Earlier;split.
+ split;[exists w;rewrite n2w_w2n,(Earlier i ltac:(lia));auto|exact Tail].
+ intros j J;rewrite(Earlier j ltac:(lia));exact(YhtQ(dec_clock s)_ _ _ _ _ _ _ M Ptr O P I J ltac:(lia) (Region j ltac:(lia))H).
Qed.

Lemma YbNv p i off:
w2n p+w2n i*24+24<=dimword 64 ->off<24 ->
w2n(Ygh p i 24+n2w off)%w=w2n p+w2n i*24+off.
Proof.
intros Room Small;assert(Prod:w2n(i*n2w 24)%w=w2n i*24)by
(unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 24:word 64))with 24;apply N.mod_small;lia).
assert(Base:w2n(Ygh p i 24)=w2n p+w2n i*24).
{ unfold Ygh,word_add;rewrite w2n_n2w,Prod;apply N.mod_small;lia. }
rewrite Yq by(rewrite Base;lia);rewrite Base;reflexivity.
Qed.
Theorem YimZ {F} p(s t:state 64 F)i ws:
decoded_rows p s i ws t ->forall hp fp sp limit,
mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->
YaL s hp fp sp ->YbK hp fp sp ->
w2n i+list.LENGTH ws<=limit ->w2n p+limit*24<=w2n hp ->
forall a,w2n a+8<=w2n p ->memory t a=memory s a.
Proof.
intro History;induction History;intros hp fp sp limit M P I Ptr O Size Region a Low;[reflexivity|].
cbn[list.LENGTH]in Size;pose proof(w2n_lt hp)as Fit.
assert(Inc:w2n(i+n2w 1)%w=w2n i+1)by(apply Yq;lia).
destruct(Yc0g(dec_clock s)_ _ _ _ M Ptr O H)as(next & At & Ord & Grow).
assert(Pu:Ya u(strlit "recs")p)by(unfold Ya;rewrite(QaP.Ybl(strlit "recs")YNG eq_refl _ _ _ H Logic.I);exact P).
pose proof(YhS(strlit "i")YNG 1 eq_refl(dec_clock s)i I)as Next;rewrite H in Next.
rewrite(IHHistory next fp sp limit(YP _(dec_clock s)_ _ H M)Pu Next At Ord ltac:(lia)ltac:(lia)a Low).
apply(Ycey(dec_clock s)_ _ _ _ _ _ _ M Ptr O P I);[|lia|exact H].
intros off Off Eq;assert(Small:off<24)by(destruct Off as[<-|[<-|[<-|[]]]];lia).
pose proof(YbNv p i off ltac:(lia)Small)as Addr;rewrite <-Eq in Addr;lia.
Qed.
End Qm6.

Module QaeE.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QcJ Qdz.
Import Q7A QcN QaF QY QhF QaB QcE Qat Qg1 Qiz Qbl.
Import QQ Qh2 QaC QbN QaY Qbu Qci Qav.
Definition au_key:=strlit "au".
Definition Ycda off:=increment(strlit "tx")(n2w off).
Definition YgUW off idx:prog 64:=Store(Ycda off)(RField idx(Var Local au_key)).
Definition advance_arg:prog 64:=Assign Local(strlit "k")(increment(strlit "k")(n2w 1)).
Definition YhdA:=Seq(YgUW 272 0)(Seq(YgUW 280 1)advance_arg).
Definition YgMu:=DecCall au_key(Comb[One;One])(strlit "decode_authorizations")
[RField 0(Var Local(strlit "aul"));RField 1(Var Local(strlit "aul"))]YhdA.
Definition YdEa:=DecCall(strlit "aul")(Comb[One;One])(strlit "tx_list_item")
[Var Local(strlit "arr");Var Local(strlit "k")]YgMu.
Definition Yd1z:exp 64:=Cmp asm.Equal(Var Local(strlit "t"))(Const(n2w 4)).
Definition Y9p:=If Yd1z YdEa Skip.
Definition YjCA(p:prog 64):=match p with Seq(If _(DecCall key _ _ _ _)_)_=>bool_decide(key=strlit "aul")|_=>false end.
Definition YDz:=Yh guestFn_decode_transaction_rlp.
Definition Ya9D:=match prefix_target YjCA[]YDz with Some(Seq _ q)=>q|_=>Skip end.



Local Opaque evaluate Yi Ya9D.
End QaeE.

Module QaL.
Import Base Classical.
Import words.
Import panSem.
Open Scope N_scope.

 
Definition YxR := word 64 -> word_lab 64.
Definition footprint := word 64 -> Prop.
Definition Yh8(a b:footprint) := forall x,a x ->b x ->False.
Record heap_assertion := {
cells : footprint;
holds : YxR ->Prop;
holds_local : forall m m', (forall a,cells a ->m' a=m a) ->holds m ->holds m'
}.

Definition Yij(addr:word 64) (value:word_lab 64):heap_assertion.
Proof.
refine {|cells:=fun a=>a=addr;holds:=fun m=>m addr=value|}.
intros m m' Same H;rewrite(Same addr eq_refl);exact H.
Defined.

Definition Yayp(p q:heap_assertion):heap_assertion.
Proof.
refine {|cells:=fun a=>cells p a \/ cells q a;
holds:=fun m=> Yh8(cells p)(cells q) /\holds p m /\holds q m|}.
intros m m' Same(D & P & Q);split;[exact D|split].
- apply(holds_local p m m');[intros a H;apply Same;left;exact H|exact P].
- apply(holds_local q m m');[intros a H;apply Same;right;exact H|exact Q].
Defined.

Definition Yva(w:footprint) (m m':YxR):=forall a,~w a ->m' a=m a.
Lemma Y1c(p:heap_assertion)w m m':
Yva w m m' ->Yh8(cells p)w ->holds p m ->holds p m'.
Proof. intros W D;apply holds_local;intros a Read;apply W;exact(D a Read). Qed.



Definition Yd6K(base:word 64):footprint:=fun a=>w2n base<w2n a+8.
Definition owned_below(p:heap_assertion)(base:word 64):=forall a,cells p a ->w2n a+8<=w2n base.
Lemma YaHi(p:heap_assertion)base m m':
(forall a,w2n a+8<=w2n base ->m' a=m a) ->owned_below p base ->holds p m ->holds p m'.
Proof.
intros W Below;apply(Y1c p(Yd6K base)m m');[intros a H;apply W;unfold Yd6K in H;lia|].
intros a H;unfold Yd6K;specialize(Below a H);lia.
Qed.
End QaL.

Module QadN.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Definition access_layout {F} (t:state 64 F) (initial fp sp p count:word 64) :=
exists next,YaL t next fp sp /\YbK next fp sp /\w2n initial<=w2n p<=w2n next /\
forall j,w2n j<w2n count ->w2n p<=w2n(YkF p j) /\w2n(YkF p j)+8<=w2n next.

Lemma YimW {F} p(s t:state 64 F)i ws:
decoded_rows p s i ws t ->forall hp fp sp,mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
exists next,YaL t next fp sp /\YbK next fp sp /\w2n hp<=w2n next.
Proof.
induction 1;intros hp fp sp M Ptr O;[exists hp;split;[exact Ptr|split;[exact O|lia]]|].
destruct(Yc0g(dec_clock s)u hp fp sp M Ptr O H)as(q & Q & Ok & Grow).
destruct(IHdecoded_rows q fp sp(YP _(dec_clock s)_ _ H M)Q Ok)as(last & End & Good & G).
exists last;split;[assumption|split;[assumption|lia]].
Qed.
Import QaL.
Theorem YemJ {F} (s t:state 64 F)ret hp fp sp:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
evaluate(YbS7,s)=(Some(panSem.Return ret),t) ->
(forall frame,owned_below frame hp ->holds frame(memory s) ->holds frame(memory t)) /\
exists p count ws,ret=panSem.RStruct[ValWord p;ValWord count] /\
list.LENGTH ws=w2n count /\ slots ws<=92274688 /\ stored_widths(memory t)p 0 ws /\access_layout t hp fp sp p count.
Proof.
intros M P0 O0 E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & slices & mid & last & A & L & Call & Body & ->).
assert(Fn:FLOOKUP Yi YaEh=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(YazW(set_locals ls(dec_clock s))mid _ _ _ _ M P0 O0 Call)as(n & -> & Bnd & Start & At & Ord & (_ & _ & SlicesLow) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in * end.
assert(C:code bound=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(args & pc' & ls' & sh & array & allocated & last' & Args & Look & Alloc & Tail & ->).
change(OPT_MMAP(eval bound)[Panop Mul[YPr;Const(n2w 24)]]=Some args)in Args;cbn[OPT_MMAP eval]in Args;destruct(eval bound YPr)as[[[count]| |]|]eqn:Cnt;try discriminate Args;injection Args as <-.
assert(Eq:eval bound YPr=Some(ValWord n))by(unfold bound,YPr;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Cnt in Eq;injection Eq as <-.
rewrite C in Look;set(p:=Yaa hp(n2w(w2n count*16)))in *.
destruct(YAB _ _ _ _(dec_clock bound)allocated p fp sp array C At Ord Look Alloc)as(-> & Room & Ptr & Ok & AllocMem).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & end_ & [= <-] & B & ->).
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in * end.
change(evaluate(Seq access_loop Ya3C,entry)=(Some(panSem.Return ret),end_))in B.
assert(No:@Yabt F(fun _=>False)access_loop)by(intros st fin val Q;exact(Ywh access_loop eq_refl _ _ _ Q)).
destruct(Ydl access_loop Ya3C entry end_ ret No B)as(finish & Loop & Done).
assert(P:Ya entry(strlit "recs")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Hp:heap_at entry(Yaa p(count*n2w 24)%w))by(split;[apply Ptr|apply Ok]).
assert(MapB:mapped bound)by exact(YP _(set_locals ls(dec_clock s))_ _ Call M).
assert(Map:mapped entry)by exact(YP _(set_locals ls'(dec_clock bound))_ _ Alloc MapB).
assert(Ne:eval entry YPr=Some(ValWord count))by(unfold YPr in *;unfold entry;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt).
destruct(YfMG entry finish _ _ _ Map P I Hp count Ne(N.le_0_l _)Loop)as(ws & q & Rows & (_ & Cap) & Paid & Length).
assert(Pf:Ya finish(strlit "recs")p)by(unfold Ya;rewrite(QaP.Ybl(strlit "recs")access_loop eq_refl _ _ _ Loop Logic.I);exact P).
assert(Nf:eval finish YPr=Some(ValWord count)).
{ unfold YPr in *;cbn[eval]in Cnt |- *;rewrite(QaP.Ybl(strlit "lst")access_loop eq_refl _ _ _ Loop Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt. }
pose proof(Yuw _ _ _ _ Done)as V;cbn[Ya3C eval OPT_MMAP]in V;fold(eval finish YPr)in V;rewrite Pf,Nf in V;injection V as <-.
assert(Size:w2n(count*n2w 24)%w=w2n count*24).
{ unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n count*24<18446744073709551616);change(w2n count<=1944059872)in Bnd;lia. }
rewrite Size in Room.
assert(Exact:forall j,w2n j<w2n count ->w2n(YkF p j)=w2n p+w2n j*24+16).
{ intros j J;pose proof(w2n_lt(Yaa p(count*n2w 24)%w))as Max.
assert(Idx:w2n(j*n2w 24)%w=w2n j*24)by(unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n j*24<dimword 64);lia).
pose proof(Yq(j*n2w 24)%w 16 ltac:(rewrite Idx;lia))as Offset.
unfold YkF,word_add at 1;rewrite w2n_n2w;fold((j*n2w 24+n2w 16)%w:word 64).
rewrite N.mod_small by(rewrite Offset,Idx;lia);rewrite Offset,Idx;lia. }
assert(Region:forall j,w2n j<w2n count ->w2n(YkF p j)+8<=w2n(Yaa p(count*n2w 24)%w))by(intros j J;rewrite Exact by assumption;lia).
pose proof(proj1(YimX _ _ _ _ _ Rows _ _ _ _ Map P I Ptr Ok ltac:(rewrite Length;apply N.le_refl)Bnd Region))as Stored.
destruct(YimW _ _ _ _ _ Rows _ _ _ Map Ptr Ok)as(last & Final & Ordered & Grow).
assert(Mem:Yx end_=Yx finish).
{ rewrite evaluate_eqn in Done;cbn[Ya3C evaluate_body]in Done;destruct(eval finish _)in Done;[|discriminate Done];destruct(_ <=? _)in Done;[injection Done as _ <-;reflexivity|discriminate Done]. }
split.
{ intros frame Below;apply(YaHi frame hp);[|exact Below].
intros a Low;change(memory end_ a=memory s a);rewrite(f_equal fst Mem:memory end_=memory finish).
rewrite(YimZ _ _ _ _ _ Rows _ _ _(w2n count)Map P I Ptr Ok ltac:(rewrite Length;lia)Room a ltac:(lia)).
change(memory allocated a=memory s a);rewrite AllocMem;apply SlicesLow;lia. }
exists p,count,ws;split;[reflexivity|split;[exact Length|split;[change(w2n q<=2952790016)in Cap;lia|split;[change(stored_widths(memory end_)p 0 ws);rewrite(f_equal fst Mem : memory end_=memory finish);exact Stored|]]]].
exists last;split;[change(YaL end_ last fp sp);unfold YaL;rewrite(f_equal snd Mem : globals end_=globals finish);exact Final|].
split;[exact Ordered|split;[lia|intros j J;specialize(Region j J);rewrite(Exact _ J)in *;lia]].
Qed.
Theorem YfMD {F} (s t:state 64 F)ret hp fp sp:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
evaluate(YbS7,s)=(Some(panSem.Return ret),t) ->
exists p count ws,ret=panSem.RStruct[ValWord p;ValWord count] /\
list.LENGTH ws=w2n count /\ slots ws<=92274688 /\ stored_widths(memory t)p 0 ws /\access_layout t hp fp sp p count.
Proof. intros M P O E;exact(proj2(YemJ _ _ _ _ _ _ M P O E)). Qed.



Lemma YkuR m m' p limit idx observed:
counted_rows m' p limit idx observed ->forall ws,
stored_widths m p idx ws ->idx+list.LENGTH ws=limit ->
(forall j,idx<=j<limit ->m'(YkF p(n2w j))=m(YkF p(n2w j))) ->
ws=observed.
Proof.
induction 1;intros widths Stored Len Same;destruct widths as[|x xs];cbn[list.LENGTH]in Len.
- reflexivity.
- lia.
- lia.
- destruct Stored as((v & Cell & <-) & Tail).
rewrite(Same j ltac:(lia)),Cell in H1;injection H1 as <-.
f_equal;apply IHcounted_rows;[exact Tail|lia|intros;apply Same;lia].
Qed.




Import Qb75.
End QadN.

Module QaU0.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QcJ Qdz.
Import Q7A QcN QaF QY QhF QaB QcE Qat Qg1 Qiz Qbl.
Import QQ Qh2 QaC QbN QaY Qbu Qci Qav.
Import Qag Qcv.
Import QaaJ.
Local Lemma YhPz {F}: @read_env F(grant(strlit "bswap64")no_reads).
Proof.
apply YaBn;[apply YgZ|].
eapply(YaxJ no_reads _[(strlit "x",One)] (Yh guestFn_bswap64)One);
[vm_compute;reflexivity|apply YgZ|reflexivity].
Qed.
Lemma Yhli {F}: @Y8A F(strlit "u256_from_be").
Proof.
eapply(YaxJ(grant(strlit "bswap64")no_reads)_[(strlit "p",One);(strlit "n",One)]
(Yh guestFn_u256_from_be) (Comb[One;One;One;One]));
[vm_compute;reflexivity|apply YhPz|vm_compute;reflexivity].
Qed.
Lemma Ylwd {F} (s t:state 64 F)fn es ret:
@Y8A F fn -> code s=Yi ->
evaluate(panLang.Call None fn es,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s.
Proof.
intros Pure C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|];[|discriminate E].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[[r|]u]eqn:Call;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|];injection E as _ <-.
rewrite C in L;exact(Pure _ _ _ _ L(set_locals ls(dec_clock s))u _ C Call).
Qed.
Theorem Ye73 {F} (s t:state 64 F)out:
code s=Yi ->evaluate(Yh guestFn_tx_scalar_u256,s)=(Some(panSem.Return out),t) ->
Yx t=Yx s.
Proof.
intros C E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & z & u & Args & L & Call & Body & ->).
assert(Fn:FLOOKUP Yi(strlit "tx_scalar_item")=Some([(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)],(Yh guestFn_tx_scalar_item,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(YK6 _ _ _ _ _ _ _ Body)as(_ & Tail).
lazymatch type of Tail with evaluate(_,?st)=_=>set(start:=st)in * end.
pose proof(Ylwd start u _ _ _ Yhli(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Tail)as Finish.
exact(eq_trans Finish(Ye4v(set_locals ls(dec_clock s))z _ C Call)).
Qed.
End QaU0.

Module Qafq.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QcJ Qdz.
Import Q7A QcN QaF QY QhF QaB QcE Qat Qg1 Qiz Qbl.
Import QQ Qh2 QaC QbN QaY Qbu Qci Qav.
Import Qag Qcv.
Import QaaJ.
Import QaU0 QaeE QbU Qa7.
Definition YbP8 es:prog 64:=Call(Some(Some(Local,strlit "v"),None))(strlit "tx_scalar_u256")es.
Definition Ya9E off:prog 64:=Store(Ycda off)(Var Local(strlit "v")).
Lemma Ye74 {F} es(s t:state 64 F)tx:
code s=Yi ->Ya s(strlit "tx")tx ->evaluate(YbP8 es,s)=(None,t) ->
Ya t(strlit "tx")tx /\ Yx t=Yx s /\
exists v,eval t(Var Local(strlit "v"))=Some v /\ list.LENGTH(flatten v)=4.
Proof.
intros C Tx E;unfold YbP8 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|];[|discriminate E].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[[r|]u]eqn:Run;try destruct r;try discriminate E.
destruct(bool_decide(shape_of v=sh))eqn:Sh;cbn in E;[|discriminate E].
destruct(is_valid_value _ _ _ _)eqn:Valid;[|discriminate E];injection E as <-.
assert(D:FLOOKUP Yi(strlit "tx_scalar_u256")=Some([(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)],(Yh guestFn_tx_scalar_u256,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
apply bool_decide_spec in Sh.
split;[unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx|].
split;[exact(Ye73(set_locals ls(dec_clock s))u v C Run)|].
exists v;split;[cbn[eval set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
rewrite length_flatten_eq_size_of_shape,Sh;[reflexivity|rewrite Sh;reflexivity].
Qed.
Lemma YeN6 tx off ws cell:
(forall d,off<=d<off+8*list.LENGTH ws ->cell<>(tx+n2w d)%w) ->
misses_words cell(tx+n2w off)%w ws.
Proof.
revert off;induction ws as[|w ws IH];intros off Outside;cbn[misses_words];[exact Logic.I|].
cbn[list.LENGTH]in Outside;split.
- first[apply Outside;lia|intro Eq;apply(Outside off ltac:(lia));symmetry;exact Eq].
- change(misses_words cell((tx+n2w off)+n2w 8)%w ws).
rewrite <-WORD_ADD_ASSOC,word_add_n2w;apply IH;intros;apply Outside;lia.
Qed.
Lemma Ylca {F} es off tail(s t:state 64 F)tx ret cell:
(forall d,off<=d<off+32 ->cell<>(tx+n2w d)%w) ->code s=Yi ->Ya s(strlit "tx")tx ->
evaluate(Seq(YbP8 es)(Seq(Ya9E off)tail),s)=(Some(panSem.Return ret),t) ->
exists u,code u=Yi /\Ya u(strlit "tx")tx /\memory u cell=memory s cell /\evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros Outside C Tx E;destruct(YaB(YbP8 es)_ _ _ _ eq_refl E)as(a & Call & Rest).
destruct(YaB(Ya9E off)_ _ _ _ eq_refl Rest)as(u & Put & Tail).
destruct(Ye74 _ _ _ _ C Tx Call)as(Ta & MG & val & V & Len).
exists u;split;[rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Call);exact C|].
split;[unfold Ya;rewrite(QaP.Ybl(strlit "tx") (Ya9E off)eq_refl _ _ _ Put Logic.I);exact Ta|].
split;[|exact Tail].
unfold Ya9E,Ycda in Put;rewrite evaluate_eqn in Put;cbn[evaluate_body]in Put;rewrite(Ybc _ _ _ _ Ta),V in Put.
cbn[ValWord]in Put;destruct(mem_stores(tx+n2w off)%w(flatten val) (memaddrs a) (memory a))as[m|]eqn:Write;[injection Put as <-|discriminate Put].
unfold Yj;cbn[set_memory memory];rewrite(YBi _ _ _ _ _ _(YeN6 tx off(flatten val)cell ltac:(rewrite Len;exact Outside))Write).
exact(f_equal(fun mg=>fst mg cell)MG).
Qed.
Definition Ylb6 i :exp 64:=match i with
|0=>Var Local(strlit "k")|_=>increment(strlit "k")(n2w i)end.
Definition YbP9 i off tail:=Seq(YbP8[Var Local(strlit "arr");Ylb6 i;Const(n2w 32)])
(Seq(Ya9E off)tail).
Theorem Yby8 {F} (s t:state 64 F)tx ret cell:
(forall d,288<=d<384 ->cell<>(tx+n2w d)%w) ->
code s=Yi ->Ya s(strlit "tx")tx ->
evaluate(Ya9D,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tx /\ memory t cell=memory s cell.
Proof.
intros Outside C Tx E.
change(evaluate(YbP9 0 288(YbP9 1 320(YbP9 2 352
(panLang.Return(Var Local(strlit "tx"))))),s)=(Some(panSem.Return ret),t))in E.
unfold YbP9 in E.
repeat lazymatch goal with
| H:evaluate(Seq(YbP8 ?args)(Seq(Ya9E ?off)?p),?u)=_ |- _ =>
let z:=fresh "next" in let Cz:=fresh "Code" in let Tz:=fresh "Tx" in let G:=fresh "Cell" in let R:=fresh "Tail" in
destruct(Ylca args off p u t tx ret cell ltac:(intros;apply Outside;lia)
ltac:(assumption)ltac:(assumption)H)as(z & Cz & Tz & G & R);clear H
end.
lazymatch goal with H:evaluate(panLang.Return _,?u)=_,Tx':Ya ?u _ tx |- _=>
rewrite evaluate_eqn in H;cbn[evaluate_body eval]in H;rewrite Tx' in H;injection H as <- <- end.
split;[reflexivity|cbn[empty_locals set_locals memory];congruence].
Qed.
Theorem Ylb9 {F} (s t:state 64 F)tx ret:
code s=Yi ->Ya s(strlit "tx")tx ->
evaluate(Ya9D,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tx /\ Yj t tx 280=Yj s tx 280.
Proof.
intros C Tx E;apply(Yby8 _ _ _ _(tx+n2w 280)%w);try assumption.
intros d Range Eq;apply(proj1(Ydg tx 280 d ltac:(vm_compute;reflexivity)ltac:(change(d<18446744073709551616);lia)))in Eq;lia.
Qed.
Import Qe7.
End Qafq.

Module Q53.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Definition Yfli off idx:prog 64:=Store(Ycda off)(RField idx(Var Local(strlit "acc"))).
Definition Ygb8:=Seq(Yfli 208 0)(Seq(Yfli 216 1)advance_arg).
Definition YbS4:=DecCall(strlit "acc")(Comb[One;One])(strlit "decode_access_list")
[RField 0(Var Local(strlit "al"));RField 1(Var Local(strlit "al"))]Ygb8.
Definition Yceu:=DecCall(strlit "al")(Comb[One;One])(strlit "tx_list_item")
[Var Local(strlit "arr");Var Local(strlit "k")]YbS4.
Definition YIB:=If(Cmp asm.NotEqual(Var Local(strlit "t"))(Const(n2w 0)))Yceu Skip.
Definition YawL(pr:prog 64):=match pr with Seq(If _(DecCall k _ _ _ _)_)_=>bool_decide(k=strlit "al")|_=>false end.
Definition after_access:=match prefix_target YawL[]YDz with Some(Seq _ q)=>q|_=>Skip end.



Lemma YbAp m m' p idx ws:
stored_widths m p idx ws ->
(forall j,idx<=j<idx+list.LENGTH ws ->m'(YkF p(n2w j))=m(YkF p(n2w j))) ->
stored_widths m' p idx ws.
Proof.
revert idx;induction ws as[|x xs IH];intros idx S Cells;[exact Logic.I|].
destruct S as((w & W & Q) & Tail);cbn[list.LENGTH]in Cells;split.
- exists w;rewrite Cells by lia;auto.
- apply IH;[exact Tail|intros;apply Cells;lia].
Qed.

Lemma YdBi {F} (s t:state 64 F)tx p count:
Ya s(strlit "tx")tx ->
FLOOKUP(locals s)(strlit "acc")=Some(panSem.RStruct[ValWord p;ValWord count]) ->
evaluate(Ygb8,s)=(None,t) ->
Yj t tx 208=panSem.Word p /\Yj t tx 216=panSem.Word count /\
globals t=globals s /\forall a,a<>(tx+n2w 208)%w ->a<>(tx+n2w 216)%w ->memory t a=memory s a.
Proof.
intros Tx Pair E;destruct(Ya3 _ _ _ _ E)as(u & A & Tail);destruct(Ya3 _ _ _ _ Tail)as(v & B & End).
destruct(YcU _ _ _ _ End)as(x & _ & ->).
destruct(Ybi _ _ _ _ A)as(Lu & Gu);destruct(Ybi _ _ _ _ B)as(_ & Gv).
assert(V:eval s(RField 0(Var Local(strlit "acc")))=Some(ValWord p))by(cbn[eval];rewrite Pair;reflexivity).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite Lu;exact Tx).
assert(W:eval u(RField 1(Var Local(strlit "acc")))=Some(ValWord count))by(cbn[eval];rewrite Lu,Pair;reflexivity).
destruct(YbE _ _ _ _ _ _(Ybc _ _ _ _ Tx)V A)as(_ & Ap & Af).
destruct(YbE _ _ _ _ _ _(Ybc _ _ _ _ Tu)W B)as(_ & Bn & Bf).
assert(Ne:(tx+n2w 208)%w<>(tx+n2w 216)%w)by(intro Eq;apply(proj1(Ydg tx 208 216 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)))in Eq;discriminate).
split;[exact(eq_trans(Bf _ Ne)Ap)|split;[exact Bn|split;[exact(eq_trans Gv Gu)|intros a X Y;exact(eq_trans(Bf a Y)(Af a X))]]].
Qed.

Theorem Yd6S {F} (s t:state 64 F)hp fp sp tx:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->Ya s(strlit "tx")tx ->
w2n tx+400<=w2n hp ->evaluate(YbS4,s)=(None,t) ->
exists p count ws,Yj t tx 208=panSem.Word p /\Yj t tx 216=panSem.Word count /\
list.LENGTH ws=w2n count /\slots ws<=92274688 /\stored_widths(memory t)p 0 ws /\access_layout t hp fp sp p count.
Proof.
intros M P O Tx Before E;destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & ret & mid & last & _ & L & Call & Body & ->).
assert(Fn:FLOOKUP Yi(strlit "decode_access_list")=Some([(strlit "p",One);(strlit "len",One)],(YbS7,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(YfMD(set_locals ls(dec_clock s))mid _ hp fp sp M P O Call)as(p & n & ws & -> & Len & Size & Stored & next & Ptr & Ord & Start & Region).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in * end.
assert(Tb:Ya bound(strlit "tx")tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
assert(Pair:FLOOKUP(locals bound)(strlit "acc")=Some(panSem.RStruct[ValWord p;ValWord n]))by(unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YdBi _ _ _ _ _ Tb Pair Body)as(Base & Count & G & Clean).
exists p,n,ws;split;[exact Base|split;[exact Count|split;[exact Len|split;[exact Size|split]]]].
- change(stored_widths(memory last)p 0 ws);apply(YbAp(memory mid));[exact Stored|].
intros j J;assert(Jn:j<w2n n)by lia;assert(Id:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt n);lia).
pose proof(Region(n2w j)ltac:(rewrite Id;exact Jn))as[Low _].
apply Clean;intro Eq;rewrite Eq in Low;rewrite Yq in Low by(pose proof(w2n_lt hp);lia);lia.
- exists next;split;[change(YaL last next fp sp);unfold YaL;rewrite G;exact Ptr|auto].
Qed.

Definition YbID {F} (s:state 64 F) (tx hp fp sp:word 64):=
exists p count ws,Yj s tx 208=panSem.Word p /\Yj s tx 216=panSem.Word count /\
list.LENGTH ws=w2n count /\slots ws<=92274688 /\stored_widths(memory s)p 0 ws /\access_layout s hp fp sp p count.







Theorem Ylcc {F} (s t:state 64 F)tx hp fp sp ret:
code s=Yi ->Ya s(strlit "tx")tx ->w2n tx+400<=w2n hp ->
YbID s tx hp fp sp ->evaluate(Ya9D,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tx /\Yj t tx 280=Yj s tx 280 /\
exists p n ws,Yj t tx 208=panSem.Word p /\Yj t tx 216=panSem.Word n /\
list.LENGTH ws=w2n n /\slots ws<=92274688 /\stored_widths(memory t)p 0 ws.
Proof.
intros C Tx Before(p & n & ws & Base & Count & Len & Size & Stored & next & Ptr & Ord & Start & Region)End.
destruct(Ylb9 _ _ _ _ C Tx End)as(-> & Auth);split;[reflexivity|split;[exact Auth|]].
assert(Field:forall k,k<288 ->Yj t tx k=Yj s tx k).
{ intros k K;eapply(proj2(Yby8 _ _ _ _(tx+n2w k)%w _ C Tx End)).
Unshelve. intros d D Eq;apply(proj1(Ydg tx k d ltac:(change(k<18446744073709551616);lia)ltac:(change(d<18446744073709551616);lia)))in Eq;lia. }
exists p,n,ws;split;[rewrite Field by lia;exact Base|split;[rewrite Field by lia;exact Count|split;[exact Len|split;[exact Size|]]]].
apply(YbAp(memory s));[exact Stored|intros j J].
assert(Id:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt n);lia).
pose proof(Region(n2w j)ltac:(rewrite Id;lia))as(Low & High).
eapply(proj2(Yby8 _ _ _ _ _ _ C Tx End)).
Unshelve. intros d D Eq;rewrite Eq in Low;rewrite Yq in Low by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Q53.

Module Qaks.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import QaU0 Qc7 QboB Qfe.
Definition YfrK:=match prefix_target(Ya3x "a") [] (Yb2M guestFn_decode_authorizations)with
|Some(Dec _ _ _ q)=>q|_=>Skip end.
Definition Ybbx:=strlit "a".
Definition Ydu1(f:mlstring):=bool_decide(f=strlit "tx_scalar_u256" \/f=strlit "tx_scalar_word" \/f=strlit "tx_fixed_bytes").
Definition Yd6h(e:exp 64):option N:=match e with
|Op asm.Add[Var Local key;Const off]=>if decide(key=Ybbx)then Some(w2n off)else None
|_=>None end.
Fixpoint writes_record(p:prog 64):bool:=match p with
|Seq l r=>QaP.framed Ybbx l && writes_record l && writes_record r
|DecCall k _ f _ q=>bool_decide(k<>Ybbx) && Ydu1 f && writes_record q
|Call(Some(Some(Local,_),None))f _=>Ydu1 f
|Store dst _=>match Yd6h dst with Some k=>k <? 120|None=>false end
|Assign Local _ _=>true|_=>false end.
Example checked_auth_fields:writes_record YfrK=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yk0l {F} (s t:state 64 F)ret:
code s=Yi ->evaluate(Yh guestFn_tx_scalar_word,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s.
Proof.
intros C E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & v & z & u & _ & L & Call & Body & ->).
assert(Fn:FLOOKUP Yi(strlit "tx_scalar_item")=Some([(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)],(Yh guestFn_tx_scalar_item,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
lazymatch type of Body with evaluate(?q,?st)=_=>pose proof(Yf6 _(@YgZ F)q eq_refl st u _(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Body)as Tail end.
exact(eq_trans Tail(Ye4v(set_locals ls(dec_clock s))z _ C Call)).
Qed.
Lemma YfXH {F} f(vs:list(panSem.v 64))pc ls sh(s t:state 64 F)ret:
Ydu1 f=true ->lookup_code Yi f vs=Some(pc,(ls,sh)) ->code s=Yi ->
evaluate(pc,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s.
Proof.
intros Read L C E;unfold Ydu1 in Read;apply bool_decide_spec in Read;destruct Read as[->|[->| ->]].
all:rewrite <-C in L.
- assert(Fn:FLOOKUP Yi(strlit "tx_scalar_u256")=Some([(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)],(Yh guestFn_tx_scalar_u256,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->;exact(Ye73 s t ret C E).
- assert(Fn:FLOOKUP Yi(strlit "tx_scalar_word")=Some([(strlit "arr",One);(strlit "i",One);(strlit "maxb",One);(strlit "envcode",One)],(Yh guestFn_tx_scalar_word,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->;exact(Yk0l s t ret C E).
- pose proof(Yai _ _ _ _ _ _ _ _ _ C YbrM L)as ->;exact(YdvJ s t ret C E).
Qed.

Lemma YlSD {F} (s:state 64 F)e off base:
Yd6h e=Some off ->Ya s Ybbx base ->eval s e=Some(ValWord(base+n2w off)%w).
Proof.
intro E;unfold Yd6h in E.
repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;try discriminate E end.
injection E as <-;subst;rewrite n2w_w2n;apply Ybc.
Qed.

Definition YcIT {F} (s t:state 64 F) (base:word 64):=globals t=globals s /\
forall a,w2n a<w2n base ->memory t a=memory s a.
Lemma Yems {F} (s t:state 64 F) (base:word 64):
Yx t=Yx s ->YcIT s t base.
Proof. intros H;unfold Yx in H;injection H as G M;split;[congruence|intros;congruence]. Qed.
Lemma YfuO {F} (s u t:state 64 F) (base:word 64):
YcIT s u base ->YcIT u t base ->YcIT s t base.
Proof. intros(Gu & Mu) (Gt & Mt);split;[congruence|intros a A;rewrite Mt,Mu by assumption;reflexivity]. Qed.
Theorem Yh0H {F} pr:writes_record pr=true ->forall(s t:state 64 F)base,
mapped s ->Ya s Ybbx base ->w2n base+120<=dimword 64 ->
evaluate(pr,s)=(None,t) ->YcIT s t base.
Proof.
induction pr;cbn[writes_record];intros Check s0 t base M A Room Run;try discriminate Check.
- destruct v;try discriminate Check;destruct(YcU _ _ _ _ Run)as(x & _ & ->);apply Yems;reflexivity.
- destruct(Yd6h e)as[off|]eqn:Of;[|discriminate Check];apply N.ltb_lt in Check.
split;[exact(proj2(Ybi _ _ _ _ Run))|eapply Ysh;[exact M|eapply YlSD;eassumption|rewrite Yq by lia;lia|exact Run]].
- apply Bool.andb_true_iff in Check as(Both & R);apply Bool.andb_true_iff in Both as(Frame & L).
destruct(Ya3 _ _ _ _ Run)as(u & E & End);apply(YfuO _ u _ _).
+ exact(IHpr1 L _ _ _ M A Room E).
+ apply(IHpr2 R _ _ _(YP _ _ _ _ E M));[unfold Ya;rewrite(QaP.Ybl _ _ Frame _ _ _ E Logic.I);exact A|exact Room|exact End].
- destruct o as[[[[kind dst]|] [handler|]]|];try discriminate Check;destruct kind;try discriminate Check.
destruct(YqM _ _ _ _ _ Run)as(vs & pc & ls & sh & val & z & _ & L & Call & ->).
rewrite(proj1 M)in L;apply Yems;exact(YfXH _ _ _ _ _(set_locals ls(dec_clock s0))_ _ Check L(proj1 M)Call).
- apply Bool.andb_true_iff in Check as(Both & Rest);apply Bool.andb_true_iff in Both as(Ne & Read);apply bool_decide_spec in Ne.
destruct(Yhj _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & val & z & last & _ & L & Call & Body & ->);rewrite(proj1 M)in L.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in * end.
assert(Mb:mapped bound)by exact(YP _(set_locals ls(dec_clock s0))_ _ Call M).
assert(Ab:Ya bound Ybbx base)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact A).
apply(YfuO s0 bound last base);[apply Yems;exact(YfXH _ _ _ _ _(set_locals ls(dec_clock s0))_ _ Read L(proj1 M)Call)|exact(IHpr Rest _ _ _ Mb Ab Room Body)].
Qed.

Definition auth_row:=Yb2M guestFn_decode_authorizations.
Definition YhJT:=Dec Ybbx One(indexed_address(strlit "recs")(strlit "i")120)YfrK.
Example auth_row_path:prefix_target(Ya3x "a")[strlit "recs";strlit "i"]auth_row=Some YhJT.
Proof. reflexivity. Qed.
Example auth_row_prefix:prefix_protects(Ya3x "a")auth_row=true.
Proof. reflexivity. Qed.
Import Qaoy.
Theorem YhE6 {F} (s t:state 64 F)p i n cell:
mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->w2n i<n ->
w2n p+120*n<=dimword 64 ->w2n cell+8<=w2n p ->
evaluate(auth_row,s)=(None,t) ->Yaot s t cell.
Proof.
intros M P I Lt Fit Low Run hp fp sp Ptr O Below.
destruct(YcZd _ _ _ _ auth_row_path _ _ _ _(reached_root _ s)Run)as(k & last & Path & R & Slots & Body).
destruct(Yehp _ _ _ _ _ _ Path auth_row_prefix M _ _ _ Ptr O Below)as(q & Q & Ok & Grow & Mem).
assert(Mk:mapped k)by(split;[rewrite(YlG _ _ _ _ R);apply M|rewrite(YbN _ _ _ _ R);apply M]).
assert(Pk:Ya k(strlit "recs")p)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact P).
assert(Ik:Ya k(strlit "i")i)by(unfold Ya;rewrite(Slots _(or_intror(or_introl eq_refl)));exact I).
pose proof(Yud k _ _ p i 120 Pk Ik)as Value.
destruct(YdH _ _ _ _ _ _ Body)as(v & u & V & Fields & End);rewrite Value in V;injection V as <-.
set(base:=Ygh p i 120).
assert(Addr:w2n base=w2n p+w2n i*120).
{ assert(Mul:w2n(i*n2w 120)%w=w2n i*120)by(unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n i*120<dimword 64);lia).
unfold base,Ygh,word_add;rewrite w2n_n2w,Mul,N.mod_small by lia;reflexivity. }
assert(A:Ya(set_var Ybbx(ValWord base)k)Ybbx base)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yh0H _ checked_auth_fields(set_var Ybbx(ValWord base)k)u base Mk A ltac:(rewrite Addr;lia)Fields)as(G & Kept).
destruct(YrI _ _ _ _ _ Path _ _ Body)as(z & E & Exit);rewrite Run in E;injection E as <-;subst last.
assert(Gt:globals t=globals u)by exact(f_equal snd Exit).
exists q;split;[unfold YaL;rewrite Gt,G;exact Q|split;[exact Ok|split;[exact Grow|]]].
exact(eq_trans(f_equal(fun mg=>fst mg cell)Exit)(eq_trans(Kept cell ltac:(rewrite Addr;lia))Mem)).
Qed.

Lemma YhE1 {F} (s t:state 64 F)p i n cell:
mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->
eval s YPr=Some(ValWord n) ->w2n p+120*w2n n<=dimword 64 ->w2n cell+8<=w2n p ->
evaluate(While Ya5T auth_row,s)=(None,t) ->Yaot s t cell.
Proof.
remember(clock s)as fuel;revert s t i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i -> M P I Count Fit Low Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
assert(G:eval s Ya5T=Some(ValWord(if w2n i <? w2n n then n2w 1 else n2w 0)))by(unfold Ya5T;cbn[eval];rewrite I;fold(eval s YPr);rewrite Count;cbn[ValWord asm.word_cmp];rewrite word_lo_w2n;reflexivity).
rewrite G in Run;destruct(N.ltb_spec(w2n i)(w2n n))as[Lt|Ge].
2:{ injection Run as <-;intros hp fp sp Ptr O B;exists hp;split;[exact Ptr|split;[exact O|split;reflexivity]]. }
cbn[ValWord]in Run;destruct(clock s=?0)eqn:Zero;[discriminate Run|];apply N.eqb_neq in Zero;rewrite fix_clock_evaluate in Run.
destruct(evaluate(auth_row,dec_clock s))as[[res|]u]eqn:Row.
{ pose proof(Ywh auth_row eq_refl _ _ _ Row)as Flow;destruct res;contradiction || discriminate Run. }
pose proof(evaluate_clock _ _ _ _ Row)as Used;cbn[dec_clock set_clock clock]in Used.
assert(Pu:Ya u(strlit "recs")p)by(unfold Ya;rewrite(QaP.Ybl(strlit "recs")auth_row eq_refl _ _ _ Row Logic.I);exact P).
pose proof(YhS(strlit "i")auth_row 1 eq_refl(dec_clock s)i I)as Inc;rewrite Row in Inc.
assert(Cu:eval u YPr=Some(ValWord n))by(unfold YPr in *;cbn[eval]in Count |- *;rewrite(QaP.Ybl(strlit "lst")auth_row eq_refl _ _ _ Row Logic.I);exact Count).
eapply(YcEb s u t);[exact(YhE6(dec_clock s)_ _ _ _ _ M P I Lt Fit Low Row)|].
exact(IH(clock u)ltac:(lia)u t _ eq_refl(YP _(dec_clock s)_ _ Row M)Pu Inc Cu Fit Low Run).
Qed.

Theorem YimG {F} (s t:state 64 F)ret cell:
mapped s ->evaluate(Yh guestFn_decode_authorizations,s)=(Some(panSem.Return ret),t) ->
Yaot s t cell.
Proof.
intros M E hp fp sp P0 O0 Low;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & slices & mid & last & A & L & Call & Body & ->).
assert(Fn:FLOOKUP Yi YaEh=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(YazW(set_locals ls(dec_clock s))mid _ _ _ _ M P0 O0 Call)as(n & -> & Bnd & Start & At & Ord & (_ & _ & Prefix) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in * end.
assert(C:code bound=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(args & pc' & ls' & sh & array & allocated & last' & Args & Look & Alloc & Tail & ->).
change(OPT_MMAP(eval bound)[Panop Mul[YPr;Const(n2w 120)]]=Some args)in Args;cbn[OPT_MMAP eval]in Args;destruct(eval bound YPr)as[[[count]| |]|]eqn:Cnt;try discriminate Args;injection Args as <-.
assert(Eq:eval bound YPr=Some(ValWord n))by(unfold bound,YPr;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Cnt in Eq;injection Eq as <-.
rewrite C in Look;set(p:=Yaa hp(n2w(w2n count*16)))in *.
destruct(YAB _ _ _ _(dec_clock bound)allocated p fp sp array C At Ord Look Alloc)as(-> & Room & Ptr & Ok & AllocMem).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & end_ & [= <-] & B & ->).
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in * end.
change(evaluate(Seq(While Ya5T auth_row)Ya3C,entry)=(Some(panSem.Return ret),end_))in B.
assert(No:@Yabt F(fun _=>False) (While Ya5T auth_row))by(intros st fin val Q;exact(Ywh(While Ya5T auth_row)eq_refl _ _ _ Q)).
destruct(Ydl(While Ya5T auth_row)Ya3C entry end_ ret No B)as(finish & Loop & Done).
assert(P:Ya entry(strlit "recs")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(MapB:mapped bound)by exact(YP _(set_locals ls(dec_clock s))_ _ Call M).
assert(Map:mapped entry)by exact(YP _(set_locals ls'(dec_clock bound))_ _ Alloc MapB).
assert(Ne:eval entry YPr=Some(ValWord count))by(unfold YPr in *;unfold entry;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt).
assert(Size:w2n(count*n2w 120)%w=w2n count*120).
{ unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n count*120<18446744073709551616);change(w2n count<=1944059872)in Bnd;lia. }
rewrite Size in Room;pose proof(w2n_lt(Yaa p(count*n2w 120)%w))as Max.
destruct(YhE1 entry finish p(n2w 0)count cell Map P I Ne ltac:(lia)ltac:(lia)Loop _ _ _ Ptr Ok ltac:(lia))as(next & Final & Ordered & Grow & Safe).
assert(Mem:Yx end_=Yx finish).
{ rewrite evaluate_eqn in Done;cbn[Ya3C evaluate_body]in Done;destruct(eval finish _)in Done;[|discriminate Done];destruct(_ <=? _)in Done;[injection Done as _ <-;reflexivity|discriminate Done]. }
exists next;split;[change(YaL end_ next fp sp);unfold YaL;rewrite(f_equal snd Mem : globals end_=globals finish);exact Final|split;[exact Ordered|split;[lia|]]].
change(memory end_ cell=memory s cell);rewrite(f_equal fst Mem : memory end_=memory finish),Safe;change(memory allocated cell=memory s cell).
rewrite AllocMem;apply Prefix;lia.
Qed.
End Qaks.

Module Q38.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Lemma YjgD {F} (s t:state 64 F)tx p count:
Ya s(strlit "tx")tx ->
FLOOKUP(locals s)(au_key)=Some(panSem.RStruct[ValWord p;ValWord count]) ->
evaluate(YhdA,s)=(None,t) ->
Yj t tx 272=panSem.Word p /\Yj t tx 280=panSem.Word count /\
globals t=globals s /\forall a,a<>(tx+n2w 272)%w ->a<>(tx+n2w 280)%w ->memory t a=memory s a.
Proof.
intros Tx Pair E;destruct(Ya3 _ _ _ _ E)as(u & A & Tail);destruct(Ya3 _ _ _ _ Tail)as(v & B & End).
destruct(YcU _ _ _ _ End)as(x & _ & ->).
destruct(Ybi _ _ _ _ A)as(Lu & Gu);destruct(Ybi _ _ _ _ B)as(_ & Gv).
assert(V:eval s(RField 0(Var Local(au_key)))=Some(ValWord p))by(cbn[eval];rewrite Pair;reflexivity).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite Lu;exact Tx).
assert(W:eval u(RField 1(Var Local(au_key)))=Some(ValWord count))by(cbn[eval];rewrite Lu,Pair;reflexivity).
destruct(YbE _ _ _ _ _ _(Ybc _ _ _ _ Tx)V A)as(_ & Ap & Af).
destruct(YbE _ _ _ _ _ _(Ybc _ _ _ _ Tu)W B)as(_ & Bn & Bf).
assert(Ne:(tx+n2w 272)%w<>(tx+n2w 280)%w)by(intro Eq;apply(proj1(Ydg tx 272 280 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)))in Eq;discriminate).
split;[exact(eq_trans(Bf _ Ne)Ap)|split;[exact Bn|split;[exact(eq_trans Gv Gu)|intros a X Y;exact(eq_trans(Bf a Y)(Af a X))]]].
Qed.


Theorem YcH3 {F} (s t:state 64 F)cell tx:
mapped s ->Ya s(strlit "tx")tx ->Ya s(strlit "t")(n2w 4) ->
cell<>(tx+n2w 272)%w ->cell<>(tx+n2w 280)%w ->evaluate(Y9p,s)=(None,t) ->
Yaot s t cell.
Proof.
intros M Tx Tag N1 N2 E;unfold Y9p in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
assert(G:eval s Yd1z=Some(ValWord(n2w 1)))by(unfold Yd1z;cbn[eval];rewrite Tag;reflexivity).
rewrite G in E;change(evaluate(YdEa,s)=(None,t))in E.
destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & val & mid & last & _ & L & Call & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(au:=st)in * end.
assert(Ma:mapped au)by exact(YP _(set_locals ls(dec_clock s))_ _ Call M).
rewrite(proj1 M)in L;pose proof(Yc2M(strlit "tx_list_item")_ _ _ _(set_locals ls(dec_clock s))mid _ cell ltac:(unfold prefix_callee;apply bool_decide_spec;auto)L M Call)as Prefix.
destruct(Yhj _ _ _ _ _ _ _ Body)as(args & b & ls' & rt & pair & z & u & Args & Look & Decode & Writes & ->).
assert(Fn:FLOOKUP Yi(strlit "decode_authorizations")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_authorizations,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ma)Fn Look)as ->.
lazymatch type of Decode with evaluate(_,?child)=_=>pose proof(YimG child z pair cell Ma Decode)as Protect;
idtac end.
assert(Shape:shape_of pair=Comb[One;One]).
{ pose proof Body as Check;unfold YgMu in Check;rewrite evaluate_eqn in Check;cbn[evaluate_body]in Check;rewrite Args,Look in Check;destruct(clock au=?0);[discriminate|];rewrite fix_clock_evaluate,Decode in Check.
destruct(_ && _)%bool eqn:Sh in Check;[|discriminate];apply Bool.andb_true_iff in Sh as(Sh & _);apply bool_decide_spec in Sh;exact Sh. }
destruct(YKh _ Shape)as(p & n & ->).
lazymatch type of Writes with evaluate(_,?st)=_=>set(bound:=st)in * end.
assert(Tb:Ya bound(strlit "tx")tx)by(unfold bound,au,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tx).
assert(Pair:FLOOKUP(locals bound)au_key=Some(panSem.RStruct[ValWord p;ValWord n]))by(unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YjgD _ _ _ _ _ Tb Pair Writes)as(_ & _ & Gt & Keep).
intros hp fp sp Ptr O Low;destruct(Prefix _ _ _ Ptr O Low)as(q & Q & Ok & Grow & Clean).
destruct(Protect _ _ _ Q Ok ltac:(lia))as(r & Rp & Ord & Grow' & Clean').
exists r;split;[change(YaL u r fp sp);unfold YaL;rewrite Gt;exact Rp|split;[exact Ord|split;[lia|]]].
exact(eq_trans(Keep _ N1 N2)(eq_trans Clean' Clean)).
Qed.

Theorem YhFz {F} (s t:state 64 F)tx hp fp sp:
mapped s ->Ya s(strlit "tx")tx ->Ya s(strlit "t")(n2w 4) ->
w2n tx+400<=w2n hp ->YbID s tx hp fp sp ->evaluate(Y9p,s)=(None,t) ->
YbID t tx hp fp sp.
Proof.
intros M Tx Tag Before(p & n & ws & B & Nn & Len & Size & Stored & next & Ptr & Ord & Start & Region)E.
assert(Preserve:forall cell,w2n cell+8<=w2n next ->cell<>(tx+n2w 272)%w ->cell<>(tx+n2w 280)%w ->
exists q,YaL t q fp sp /\YbK q fp sp /\w2n next<=w2n q /\memory t cell=memory s cell).
{ intros;apply(YcH3 s t cell tx M Tx Tag);assumption. }
assert(Field:forall k,k<272 ->exists q,YaL t q fp sp /\YbK q fp sp /\w2n next<=w2n q /\Yj t tx k=Yj s tx k).
{ intros k K;apply Preserve.
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intro Eq;apply(proj1(Ydg tx k 272 ltac:(change(k<18446744073709551616);lia)ltac:(vm_compute;reflexivity)))in Eq;lia.
- intro Eq;apply(proj1(Ydg tx k 280 ltac:(change(k<18446744073709551616);lia)ltac:(vm_compute;reflexivity)))in Eq;lia. }
destruct(Field 208 ltac:(lia))as(q & Q & Ok & Grow & F1);destruct(Field 216 ltac:(lia))as(_ & _ & _ & _ & F2).
exists p,n,ws;split;[congruence|split;[congruence|split;[exact Len|split;[exact Size|split]]]].
- apply(YbAp(memory s));[exact Stored|intros j J].
assert(Id:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt n);lia).
pose proof(Region(n2w j)ltac:(rewrite Id;lia))as(Lo & Hi).
assert(Ne:forall k,k<=280 ->YkF p(n2w j)<>(tx+n2w k)%w)by(intros k K Eq;rewrite Eq in Lo;rewrite Yq in Lo by(pose proof(w2n_lt hp);lia);lia).
destruct(Preserve _ Hi(Ne 272 ltac:(lia))(Ne 280 ltac:(lia)))as(_ & _ & _ & _ & Clean);exact Clean.
- exists q;split;[exact Q|split;[exact Ok|split;[lia|intros j J;specialize(Region j J);lia]]].
Qed.



Definition YY5:=match after_access with Seq a _=>a|_=>Skip end.
Example following_access:after_access=Seq YY5(Seq Y9p Ya9D).
Proof. reflexivity. Qed.




Lemma Ye70 {F} (s t:state 64 F)tx ret:
code s=Yi ->Ya s(strlit "tx")tx ->
evaluate(Ya9D,s)=(Some(panSem.Return ret),t) ->globals t=globals s.
Proof.
intros C Tx E;change(evaluate(YbP9 0 288(YbP9 1 320(YbP9 2 352
(panLang.Return(Var Local(strlit "tx"))))),s)=(Some(panSem.Return ret),t))in E.
unfold YbP9 in E.
repeat lazymatch type of E with evaluate(Seq(YbP8 ?es)(Seq(Ya9E ?off)?tail),?st)=_ =>
let a:=fresh in let b:=fresh in let A:=fresh in let B:=fresh in let K:=fresh in let X:=fresh in
let M:=fresh in let N:=fresh in let Tb:=fresh in let Cb:=fresh in
destruct(YaB(YbP8 es)_ _ _ _ eq_refl E)as(a & A & K);
clear E;destruct(YaB(Ya9E off)_ _ _ _ eq_refl K)as(b & B & E);
destruct(Ye74 es st a tx ltac:(assumption)ltac:(assumption)A)as(X & M & _);
pose proof(eq_trans(proj2(Ybi _ _ _ _ B))(f_equal snd M):globals b=globals st)as N;
assert(Tb:Ya b(strlit "tx")tx)by(unfold Ya;rewrite(QaP.Ybl(strlit "tx")(Ya9E off)eq_refl _ _ _ B Logic.I);exact X);
assert(Cb:code b=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ B),(evaluate_code_invariant _ _ _ _ A);assumption)
end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval _ _)in E;[|discriminate E];destruct(_ <=? _)in E;[injection E as _ <-|discriminate E].
cbn[empty_locals set_locals globals];congruence.
Qed.
Definition Yhgi {F} (s:state 64 F) (tx p n:word 64):=
exists hp fp sp,YaL s hp fp sp /\YbK hp fp sp /\w2n tx+400<=w2n hp /\
forall j,w2n j<w2n n ->w2n(YkF p j)+8<=w2n hp.















Import Qb75.



Lemma Yd1m {F} (s:state 64 F)tx off w:
Ya s(strlit "tx")tx ->eval s(YGR off)=Some(ValWord w) ->Yj s tx off=panSem.Word w.
Proof. intros Tx E;exact(Ym5 _ _ _ _(Ybc _ _ _ _ Tx)E). Qed.
End Q38.

Module QBh.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaH QdG Qay Qdt QT QN QQ Qb3 Qoy.
Open Scope N_scope.

Import Qaw Qdx Qb6.
Import QGy.
Import Ast.
Import QAi QbP QpK Qdn.
Import QEW Qaix Qrp.
Local Opaque Yi.
Import Qa3J QDr.
Import Qa2G.
Import QG1.
Import QaM Qbu QJ.
Lemma Ybcd {F} allow mark target(u:state 64 F)p s :
@YMP F allow -> caller_path mark target u p s ->
arena_check allow(before_mark mark p)=true -> mapped s -> Y7 s -> Y7 u.
Proof.
intros Env Path;induction Path as[On|k sh e b s v Off V Sh P IH|a b s mid Off Run P IH|
k sh f args q s pc ls rt v mid Off Enter Run Sh Rt P IH];intros Check M A;[exact A| | |].
all:cbn[before_mark]in Check;rewrite Off in Check;cbn[arena_check]in Check.
- exact(IH Check M A).
- apply Bool.andb_true_iff in Check as[Left Right].
exact(IH Right(YP _ _ _ _ Run M) (YvL _ Env _ Left s mid None M A Run I)).
- apply Bool.andb_true_iff in Check as[Call Tail];destruct Enter as(vs & Args & Lookup & Clock).
rewrite(proj1 M)in Lookup.
apply(IH Tail);[exact(YP _ _ _ _ Run(M:mapped(set_locals ls(dec_clock s))))|].
exact(Env _ Call _ _ _ _ Lookup(dec_clock s)mid v M A Run).
Qed.
End QBh.

Module Qmb.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Q9K QBh Qbu Qbt.
Definition YbXo:=fold_left Yp4(map strlit
["tx_scalar_item";"tx_scalar_word";"tx_scalar_u256";"tx_fixed_bytes";"tx_to_item";"tx_bytes_item"])YdWR.
Lemma YbFm {F}:@YMP F YbXo.
Proof. exact(@YbeR F _ _(@YcaL F)). Qed.
Definition Ybqd:=fold_left(check_name heap_key)(map strlit
["rlp_decode_fully";"memzero";"bswap64";"u256_from_be";"tx_scalar_item";"tx_scalar_word";"tx_scalar_u256";"tx_to_item";"tx_bytes_item"])Yb0y.
Lemma decoder_heap_sound {F}:@global_env heap_key F(enabled Ybqd).
Proof. apply(YoB(check_name heap_key)(fun tab=>@global_env heap_key F(enabled tab)));[apply Ybcu|apply YcoJ]. Qed.

Definition YaMt(pr:prog 64):=match pr with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition Ybax:=match prefix_target(Yfy "tx")[]YDz with Some q=>q|_=>Skip end.
Definition YY1:=YaMt Ybax.
Definition YatN:=match prefix_target(Yfy "lst")[strlit "tx"]YY1 with Some q=>q|_=>Skip end.
Definition YSW:=YaMt YatN.
Example tx_alloc_path:prefix_target(Yfy "tx")[]YDz=Some(DecCall(strlit "tx")One(strlit "alloc")[Const(n2w 400)]YY1).
Proof. reflexivity. Qed.
Example slices_decoder_path:prefix_target(Yfy "lst")[strlit "tx"]YY1=
Some(DecCall(strlit "lst")(Comb[One;One])YaEh[RField 1(Var Local(strlit "top"));RField 2(Var Local(strlit "top"))]YSW).
Proof. reflexivity. Qed.
Example after_slices_path:prefix_target YawL[strlit "tx"]YSW=Some(Seq YIB after_access).
Proof. reflexivity. Qed.
Example decoder_prefix_checks:
arena_check YbXo(before_mark(Yfy "tx")YDz)=true /\
arena_check YbXo(before_mark(Yfy "lst")YY1)=true /\
arena_check YbXo(before_mark YawL YSW)=true /\
call_global_check heap_key(enabled Ybqd)(before_mark(Yfy "lst")YY1)=true /\
call_global_check heap_key(enabled Ybqd)(before_mark YawL YSW)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YbMj {F} mark q(u:state 64 F)p s:
caller_path mark q u p s ->code s=Yi ->
call_global_check heap_key(enabled Ybqd)(before_mark mark p)=true ->
FLOOKUP(globals u)heap_key=FLOOKUP(globals s)heap_key.
Proof.
intro Path;induction Path as[Hit|k sh e b s v Off V Sh Path IH|a b s mid Off Step Path IH|k sh f args b s pc ls rt v mid Off Enter Call Sh Rt Path IH];intros C Check.
- reflexivity.
- cbn[before_mark]in Check;rewrite Off in Check;exact(IH C Check).
- cbn[before_mark]in Check;rewrite Off in Check;apply Bool.andb_true_iff in Check as(L & R).
rewrite(IH(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)R);exact(YbD heap_key _(@decoder_heap_sound F)_ L _ _ _ C Step).
- cbn[before_mark]in Check;rewrite Off in Check;apply Bool.andb_true_iff in Check as(L & R).
destruct Enter as(vs & _ & Look & _);rewrite C in Look;rewrite(IH(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)R).
exact(decoder_heap_sound f L _ _ _ _ Look(set_locals ls(dec_clock s))_ _ C Call).
Qed.











Definition Ypd:=Yh guestFn_decode_transaction.
Theorem YhiS {F} (s t:state 64 F)rv:
mapped s ->evaluate(Ypd,s)=(Some(panSem.Return rv),t) ->
exists(entry finish:state 64 F),evaluate(YDz,entry)=(Some(panSem.Return rv),finish) /\
mapped entry /\Yx entry=Yx s /\Yx t=Yx finish.
Proof.
intros M Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(tx0 & u & _ & R & ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(rc & z & _ & T & ->).
lazymatch type of T with evaluate(_,?st)=_=>set(caller:=st)in * end.
rewrite evaluate_eqn in T;cbn[evaluate_body]in T;rewrite fix_clock_evaluate in T.
rewrite(evaluate_eqn(panLang.Call _ _ _))in T;cbn[evaluate_body]in T.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate T].
assert(C:code caller=Yi)by apply M.
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate T].
destruct(clock caller=?0);[discriminate T|];rewrite fix_clock_evaluate in T.
assert(Fn:FLOOKUP Yi(strlit "decode_transaction_rlp")=Some([(strlit "p",One);(strlit "len",One)],(YDz,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(evaluate(YDz,set_locals ls(dec_clock caller)))as[[res|]child]eqn:Call;[destruct res|];try discriminate T.
- destruct(negb _)in T;[discriminate T|];destruct(is_valid_value _ _ _ _)in T;[|discriminate T].
rewrite evaluate_eqn in T;cbn[evaluate_body eval set_kvar set_var set_locals locals]in T;rewrite FLOOKUP_UPDATE in T;destruct(decide(strlit "tx"=strlit "tx"));[|congruence].
destruct(_ <=? _)in T;[injection T as <- <-|discriminate T].
exists(set_locals ls(dec_clock caller)),child;split;[exact Call|split;[exact M|split;reflexivity]].
- destruct(bool_decide _)in T;[destruct(FLOOKUP _ _)in T|];try discriminate T;destruct(_ && _)%bool in T;[|discriminate T].
rewrite(evaluate_eqn(Raise _ _))in T;cbn[evaluate_body]in T;destruct(FLOOKUP _ _)in T;[|discriminate T];destruct(eval _ _)in T;[|discriminate T];destruct(_ && _)%bool in T;discriminate T.
Qed.
End Qmb.

Module Qfw.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import QaU0 Qc7 QboB Qfe.

 
Lemma YhBI {F} vs pc ls sh(s t:state 64 F)ret cell:
lookup_code Yi(strlit "alloc")vs=Some(pc,(ls,sh)) ->mapped s ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return ret),t) ->Yaot s t cell.
Proof.
intros L M E hp fp sp P O Low;pose proof L as K;unfold lookup_code in K;rewrite Yet in K.
destruct(_ && _)%bool eqn:B in K;[|discriminate K];apply Bool.andb_true_iff in B as[_ R];apply bool_decide_spec in R.
inversion R as[|? a ? rest A R1];subst;clear R;inversion R1;subst;clear R1.
destruct a as[[size]| |];try discriminate A.
destruct(YAB _ _ _ _ s t hp fp sp ret(proj1 M)P O L E)as(_ & Fit & Ptr & Ord & Mem).
eexists;split;[exact Ptr|split;[exact Ord|split;[lia|rewrite Mem;reflexivity]]].
Qed.

Definition header_frame {F} (p:prog 64):=forall(s t:state 64 F)tab cell ret,
mapped s ->Ya s(strlit "t")tab ->w2n cell+8<=w2n tab ->w2n tab+88<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->Yaot s t cell.

Lemma header_return {F} e:@header_frame F(panLang.Return e).
Proof.
intros s t tab cell ret M T Low Fit E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[|discriminate E];destruct(_ <=? _)in E;[injection E as _ <-|discriminate E].
intros hp fp sp P O L;exists hp;split;[exact P|split;[exact O|split;reflexivity]].
Qed.
Lemma Yi2f {F} k sh e q:k<>strlit "t" ->@header_frame F q ->@header_frame F(Dec k sh e q).
Proof.
intros Ne IH s t tab cell ret M T Low Fit E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v & z & _ & Body & ->).
assert(Tb:Ya(set_var k v s)(strlit "t")tab)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact T).
exact(IH(set_var k v s)z tab cell ret M Tb Low Fit Body).
Qed.
Lemma Yi1J {F} k sh f args q:f=strlit "alloc" ->k<>strlit "t" ->
@header_frame F q ->@header_frame F(DecCall k sh f args q).
Proof.
intros -> Ne IH s t tab cell ret M T Low Fit E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & v & mid & last & _ & L & Call & Body & ->).
rewrite(proj1 M)in L;lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in * end.
assert(Tb:Ya bound(strlit "t")tab)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact T).
assert(Mb:mapped bound)by exact(YP _(set_locals ls(dec_clock s))_ _ Call M).
exact(YcEb s bound last cell(YhBI _ _ _ _(dec_clock s)_ _ _ L M Call)(IH bound last tab cell ret Mb Tb Low Fit Body)).
Qed.
Import QgV.
Lemma header_store {F} e off q:off<88 ->@header_frame F q ->
@header_frame F(Seq(Store(increment(strlit "t")(n2w off))e)q).
Proof.
intros Off IH s t tab cell ret M T Low Fit E;destruct(YcM _ _ _ _ _ _ E)as(u & Write & End).
destruct(Ybi _ _ _ _ Write)as(Lu & Gu).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Clean:memory u cell=memory s cell)by(eapply(Ysh s u(increment(strlit "t")(n2w off))e(tab+n2w off)%w(w2n tab));[exact M|apply Ybc;exact T|rewrite Yq by lia;lia|exact Write|lia]).
intros hp fp sp P O B;assert(Pu:YaL u hp fp sp)by(unfold YaL;rewrite Gu;exact P).
destruct(IH _ _ _ _ _(YP _ _ _ _ Write M)Tu Low Fit End _ _ _ Pu O B)as(q' & Q & Ord & Grow & Mem).
exists q';split;[exact Q|split;[exact Ord|split;[exact Grow|congruence]]].
Qed.
Lemma Yi2w {F} a q:falls_through a=true ->Ylk no_reads a=true ->QaP.framed(strlit "t")a=true ->
@header_frame F q ->@header_frame F(Seq a q).
Proof.
intros Flow Read Frame IH s t tab cell ret M T Low Fit E;destruct(YaB _ _ _ _ _ Flow E)as(u & A & B).
pose proof(Yf6 _(@YgZ F)_ Read _ _ _(proj1 M)A)as MG.
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(QaP.Ybl _ _ Frame _ _ _ A Logic.I);exact T).
intros hp fp sp P O H;assert(Pu:YaL u hp fp sp)by(unfold YaL;rewrite(f_equal snd MG:globals u=globals s);exact P).
destruct(IH _ _ _ _ _(YP _ _ _ _ A M)Tu Low Fit B _ _ _ Pu O H)as(r & Q & Ord & Grow & Mem).
exists r;split;[exact Q|split;[exact Ord|split;[exact Grow|rewrite Mem,(f_equal fst MG:memory u=memory s);reflexivity]]].
Qed.
Definition constructor_tail:=match Yh guestFn_htab_new with DecCall _ _ _ _ q=>q|_=>Skip end.
Lemma YhZP {F}:@header_frame F constructor_tail.
Proof.
unfold constructor_tail,Yh;cbn[guestFn_htab_new body].
repeat first[apply header_return|apply Yi2f;[discriminate|]|eapply Yi1J;[reflexivity|discriminate|]|
lazymatch goal with |- header_frame(Seq(Store(Op asm.Add[_;Const(n2w ?off)])?e)?q)=>
apply(header_store e off q);[vm_compute;reflexivity|]end|apply Yi2w;[reflexivity|reflexivity|reflexivity|]].
Qed.
Theorem Yi7p {F} (s t:state 64 F)ret cell:mapped s ->
evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->Yaot s t cell.
Proof.
intros M E hp fp sp P O Low;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & v & mid & last & Args & L & Call & Body & ->).
cbn[OPT_MMAP eval]in Args;injection Args as <-;rewrite(proj1 M)in L.
destruct(YAB _ _ _ _(dec_clock s)mid hp fp sp v(proj1 M)P O L Call)as(-> & Room & Ptr & Ord & Mem).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in * end.
assert(T:Ya bound(strlit "t")hp)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(w2n(n2w 88:word 64))with 88 in Room.
destruct(YhZP bound last hp cell ret(YP _(set_locals ls(dec_clock s))_ _ Call M)T Low ltac:(pose proof(w2n_lt(Yaa hp(n2w 88)));lia)Body _ _ _ Ptr Ord ltac:(lia))as(r & Q & Ok & Grow & Kept).
exists r;split;[exact Q|split;[exact Ok|split;[lia|exact(eq_trans Kept(f_equal(fun m=>m cell)Mem))]]].
Qed.
End Qfw.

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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import QaU0 Qc7 QboB.

Import Qfw QgV Qfe.
Definition ts_key:=strlit "ts".
Definition YbrR {F} (p:prog 64):=forall(s t:state 64 F)base cell ret,
mapped s ->FLOOKUP(globals s)ts_key=Some(ValWord base) ->w2n cell+8<=w2n base ->w2n base+72<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->Yaot s t cell.
Definition Yd2W off:exp 64:=Op asm.Add[Var Global ts_key;Const(n2w off)].
Lemma YlDx {F} (s:state 64 F)base off:FLOOKUP(globals s)ts_key=Some(ValWord base) ->
eval s(Yd2W off)=Some(ValWord(base+n2w off)%w).
Proof.
intro V;cbn[Yd2W eval OPT_MMAP];rewrite V;change(Some(ValWord(base+(n2w off+n2w 0))%w)=Some(ValWord(base+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma YiSy {F} off e q:off<72 ->@YbrR F q ->
@YbrR F(Seq(Store(Yd2W off)e)q).
Proof.
intros Off IH s t base cell ret M T Low Fit E;destruct(YcM _ _ _ _ _ _ E)as(u & Write & End).
pose proof(proj2(Ybi _ _ _ _ Write))as G.
assert(Clean:memory u cell=memory s cell)by(eapply(Ysh s u(Yd2W off)e(base+n2w off)%w(w2n base));[exact M|apply YlDx;exact T|rewrite Yq by lia;lia|exact Write|lia]).
intros hp fp sp P O L;assert(Pu:YaL u hp fp sp)by(unfold YaL;rewrite G;exact P).
destruct(IH u t base cell ret(YP _ _ _ _ Write M)ltac:(rewrite G;exact T)Low Fit End _ _ _ Pu O L)as(q' & Q & Ok & Grow & Kept).
exists q';split;[exact Q|split;[exact Ok|split;[exact Grow|congruence]]].
Qed.
Definition Ycs3:=strlit "htab_new".
Lemma YbKx {F} (s z:state 64 F)vs pc ls rt v cell:
lookup_code(code s)Ycs3 vs=Some(pc,(ls,rt)) ->mapped s ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
Yaot s z cell /\ FLOOKUP(globals z)ts_key=FLOOKUP(globals s)ts_key.
Proof.
intros L M E;assert(Fn:FLOOKUP Yi Ycs3=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
split;[exact(Yi7p(set_locals ls(dec_clock s))z v cell M E)|].
rewrite(proj1 M)in L;apply(Yms ts_key Ycs3 ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))z _(proj1 M)E).
Qed.
Lemma YiRP {F} key es q:@YbrR F q ->@YbrR F(DecCall key One Ycs3 es q).
Proof.
intros IH s t base cell ret M Ts Low Fit E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & last & _ & L & Call & Body & ->).
destruct(YbKx _ _ _ _ _ _ _ cell L M Call)as(Pre & G).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in * end.
assert(Tb:FLOOKUP(globals bound)ts_key=Some(ValWord base))by exact(eq_trans G Ts).
exact(YcEb s bound last cell Pre(IH bound last base cell ret(YP _(set_locals ls(dec_clock s))_ _ Call M)Tb Low Fit Body)).
Qed.
Lemma YiRT {F} key es q:@YbrR F q ->
@YbrR F(Seq(Call(Some(Some(Local,key),None))Ycs3 es)q).
Proof.
intros IH s t base cell ret M Ts Low Fit E;destruct(YaB(Call(Some(Some(Local,key),None))Ycs3 es)q s t ret eq_refl E)as(u & Done & Tail).
destruct(YqM _ _ _ _ _ Done)as(vs & pc & ls & rt & v & z & _ & L & Call & ->).
destruct(YbKx _ _ _ _ _ _ _ cell L M Call)as(Pre & G).
lazymatch type of Tail with evaluate(_,?st)=_=>set(bound:=st)in * end.
assert(Tb:FLOOKUP(globals bound)ts_key=Some(ValWord base))by exact(eq_trans G Ts).
exact(YcEb s bound t cell Pre(IH bound t base cell ret(YP _(set_locals ls(dec_clock s))_ _ Call M)Tb Low Fit Tail)).
Qed.
Lemma Ycpf {F} (s:state 64 F)key v hp fp sp:
key<>strlit "heap_ptr" ->key<>strlit "frame_mem_ptr" ->key<>strlit "scratch_ptr" ->
YaL s hp fp sp ->YaL(set_global key v s)hp fp sp.
Proof.
intros H1 H2 H3(P & Fp & S);unfold YaL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
repeat split;repeat destruct(decide _);congruence.
Qed.
Lemma fresh_return {F}:@YbrR F(Seq(Assign Global(strlit "journal_n")(Const(n2w 0)))(panLang.Return(Const(n2w 0)))).
Proof.
intros s t base cell ret M Ts Low Fit E;destruct(YaB(Assign Global(strlit "journal_n")(Const(n2w 0)))_ s t ret eq_refl E)as(u & A & B).
rewrite evaluate_eqn in A;cbn[evaluate_body eval]in A;destruct(is_valid_value _ _ _ _)in A;[injection A as <-|discriminate A].
rewrite evaluate_eqn in B;cbn[evaluate_body eval]in B;injection B as _ <-.
intros hp fp sp P O L;exists hp;split;[apply Ycpf;discriminate || exact P|split;[exact O|split;reflexivity]].
Qed.
Definition YaN9:=match Yh guestFn_state_fresh_tx with Seq _ q=>q|_=>Skip end.
Lemma YhZN {F}:@YbrR F YaN9.
Proof.
unfold YaN9,Yh;cbn[guestFn_state_fresh_tx body].
repeat first[apply fresh_return|apply YiRP|apply YiRT|
lazymatch goal with |- YbrR(Seq(Store(Op asm.Add[_;Const(n2w ?off)])?e)?q)=>
apply(YiSy off e q);[vm_compute;reflexivity|]end].
Qed.

Theorem YbHh {F} (s t:state 64 F)ret cell:
mapped s ->evaluate(Yh guestFn_state_fresh_tx,s)=(Some(panSem.Return ret),t) ->Yaot s t cell.
Proof.
intros M E hp fp sp Ptr O Below;set(first:=Call(Some(Some(Global,ts_key),None))(strlit "alloc")[Const(n2w 72:word 64)]).
change(evaluate(Seq first YaN9,s)=(Some(panSem.Return ret),t))in E.
destruct(YaB first YaN9 s t ret eq_refl E)as(u & Allocate & Finish).
unfold first in Allocate;rewrite evaluate_eqn in Allocate;cbn[evaluate_body OPT_MMAP eval option.OPTION_BIND]in Allocate.
destruct(lookup_code(code s)(strlit "alloc")[ValWord(n2w 72:word 64)])as[[pc[ls sh]]|]eqn:L;[|discriminate Allocate];destruct(clock s=?0)in Allocate;[discriminate Allocate|];rewrite fix_clock_evaluate in Allocate.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]z]eqn:Call;[destruct r|];try discriminate Allocate.
destruct(negb _)in Allocate;[discriminate Allocate|];destruct(is_valid_value _ _ _ _)in Allocate;[injection Allocate as <-|discriminate Allocate].
rewrite(proj1 M)in L;destruct(YAB _ _ _ _(dec_clock s)z hp fp sp v(proj1 M)Ptr O L Call)as(-> & Room & Q & Ok & Mem).
lazymatch type of Finish with evaluate(_,?st)=_=>set(bound:=st)in * end.
assert(Mb:mapped bound)by exact(YP _(set_locals ls(dec_clock s))_ _ Call M).
assert(Ts:FLOOKUP(globals bound)ts_key=Some(ValWord hp))by(unfold bound;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Pb:YaL bound(Yaa hp(n2w 72))fp sp)by(apply(Ycpf(set_locals(locals s)z)ts_key(ValWord hp));[discriminate|discriminate|discriminate|exact Q]).
change(w2n(n2w 72:word 64))with 72 in Room.
destruct(YhZN bound t hp cell ret Mb Ts Below ltac:(pose proof(w2n_lt(Yaa hp(n2w 72)));lia)Finish _ _ _ Pb Ok ltac:(lia))as(next & Pt & Ot & Grow & Clean).
exists next;split;[exact Pt|split;[exact Ot|split;[lia|exact(eq_trans Clean(f_equal(fun m=>m cell)Mem))]]].
Qed.
End QkP.

Module Qakt.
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
Import QN QT QU Qwi Qzp QbN Qfb QaY QaF Qbc QA2 QcE QdQ QZ QaX Qav QaKt Qae.
Open Scope N_scope.
Local Opaque evaluate.
Definition YauF:=strlit "i".
Definition be_address:exp 64:=Op asm.Add[Var Local(strlit "dst");Var Local YauF].
Definition Ya2h:=match Yh guestFn_rlp_put_be with Dec _ _ _(Seq(While _ b)_)=>b|_=>Skip end.

Lemma Yftx {F} (s t:state 64 F)dst i size:
Ya s(strlit "dst")dst ->Ya s YauF i ->0<w2n i<=size ->
w2n dst+size<=dimword 64 ->evaluate(Ya2h,s)=(None,t) ->
Ya t(strlit "dst")dst /\Ya t YauF(i-n2w 1)%w /\
globals t=globals s /\YdA s t(w2n dst)size.
Proof.
intros D I Range Fit E.
destruct(Ya3 _ _ _ _ E)as(u & Down & Rest).
destruct(YcU _ _ _ _ Down)as(v & V & ->).
cbn[eval OPT_MMAP]in V;rewrite I in V;injection V as <-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(u:=st)in * end.
assert(Du:Ya u(strlit "dst")dst)by(unfold Ya,u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Iu:Ya u YauF(i-n2w 1)%w)by(unfold Ya,u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ya3 _ _ _ _ Rest)as(z & Store & SetV).
assert(A:eval u be_address=Some(ValWord(dst+(i-n2w 1))%w))by(cbn[be_address eval OPT_MMAP];rewrite Du,Iu;change(Some(ValWord(dst+((i-n2w 1)+n2w 0))%w)=Some(ValWord(dst+(i-n2w 1))%w));rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Pred:w2n(i-n2w 1)%w=w2n i-1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(1<=w2n i);lia]).
assert(Bound:w2n dst<=w2n(dst+(i-n2w 1))%w<w2n dst+size).
{ replace(i-n2w 1)%w with(n2w(w2n(i-n2w 1)%w):word 64)by apply n2w_w2n.
rewrite Yq by lia;lia. }
destruct(YDQ _ _ u z _ _ _ A Bound Store)as(L & G & Mem).
destruct(YcU _ _ _ _ SetV)as(w & W & ->).
split;[|split;[|split;[exact G|exact Mem]]];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;assumption.
Qed.

Lemma YhHz {F} size dst:
w2n dst+size<=dimword 64 ->forall i(s t:state 64 F),
Ya s(strlit "dst")dst ->Ya s YauF i ->w2n i<=size ->
evaluate(While(positive_guard YauF)Ya2h,s)=(None,t) ->
globals t=globals s /\YdA s t(w2n dst)size.
Proof.
intros Fit i;remember(w2n i)as k eqn:Rank;revert i Rank.
induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros i -> s t D I Range E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(positive_guard YauF))as[[[w]| |]|]eqn:Test;try discriminate E.
destruct(negb _)eqn:Taken;[|injection E as <-;split;[reflexivity|intros a _;reflexivity]].
apply Bool.negb_true_iff in Taken.
assert(Nonzero:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(Ybv8 _ _ _ Test Nonzero)as(j & J & Pos).
unfold Ya in J;rewrite I in J;injection J as <-.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(Ya2h,dec_clock s))as[[r|]u]eqn:Run.
{ pose proof(YY6 Ya2h eq_refl _ _ _ Run);destruct r;contradiction || discriminate E. }
destruct(Yftx(dec_clock s)u dst i size D I(conj Pos Range)Fit Run)as(Du & Iu & Gu & Mu).
assert(Pred:w2n(i-n2w 1)%w=w2n i-1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(1<=w2n i);lia]).
destruct(IH(w2n(i-n2w 1)%w)ltac:(rewrite Pred;lia)_ eq_refl u t Du Iu ltac:(lia)E)as(Gt & Mt).
split;[exact(eq_trans Gt Gu)|intros a A;exact(eq_trans(Mt a A)(Mu a A))].
Qed.

Theorem YkSN {F} (s t:state 64 F)dst len ret:
Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->
w2n dst+w2n len<=dimword 64 ->
evaluate(Yh guestFn_rlp_put_be,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\YdA s t(w2n dst) (w2n len).
Proof.
intros D Narg Fit E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v & last & Value & Run & ->).
change(FLOOKUP(locals s)(strlit "n")=Some v)in Value;rewrite Narg in Value;injection Value as <-.
destruct(Ydl _ _ _ _ _(fun a b w=>Ybb5 _ Ya2h a b w eq_refl)Run)as(u & Loop & Ret).
pose proof(YoG _ _ _ Ret)as ->.
eapply(YhHz(w2n len)dst Fit len(set_var YauF(ValWord len)s)u);[| |lia|exact Loop];
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D || reflexivity.
Qed.

Import QKa Qb1h.
Lemma YhHy {F} fuel:forall(s t:state 64 F)w n,
Ya s(strlit "v")w ->Ya s(strlit "n")(n2w n) ->w2n w<256^fuel ->
evaluate(YbCH,s)=(None,t) ->exists len,Ya t(strlit "n")(n2w len) /\len<=n+fuel.
Proof.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t w n W Count Bound E;unfold YbCH in E;rewrite evaluate_eqn in E;cbn[evaluate_body YaXl eval]in E;rewrite W in E;cbn[ValWord asm.word_cmp]in E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in E;injection E as <-;exists n;split;[exact Count|lia].
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
assert(Nz:0<w2n w)by(destruct(N.eq_dec(w2n w)0)as[Q|];[assert(w=n2w 0)as Eq by(apply word_eq_w2n;exact Q);apply(proj2(bool_decide_spec _))in Eq;congruence|lia]).
assert(Pos:fuel<>0)by(intros ->;cbn in Bound;lia).
assert(Small:w2n(word_lsr w 8)<256^(fuel-1)).
{ rewrite w2n_lsr;apply N.Div0.div_lt_upper_bound;change(w2n w<256*256^(fuel-1)).
rewrite <-N.pow_succ_r';replace(N.succ(fuel-1))with fuel by lia;exact Bound. }
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
set(b:=Seq(Ya9y(strlit "v"))(Ya2i guestFn_rlp_be_len))in *.
destruct(evaluate(b,dec_clock s))as[[r|]u]eqn:Body.
{ pose proof(YY6 b eq_refl _ _ _ Body);destruct r;contradiction || discriminate E. }
pose proof(Ye7C(strlit "v") (Ya2i guestFn_rlp_be_len) (dec_clock s)w W eq_refl)as V;fold b in V;rewrite Body in V.
pose proof(Yor(strlit "n")b 1 eq_refl(dec_clock s) (n2w n)Count)as Inc;rewrite Body in Inc;cbn[Yuo]in Inc;rewrite word_add_n2w in Inc.
destruct(IH(fuel-1)ltac:(lia)u t _(n+1)V Inc Small E)as(len & L & B).
exists len;split;[exact L|lia].
Qed.

Theorem Yc6P {F} (s t:state 64 F)w ret:
Ya s(strlit "v")w ->evaluate(Yh guestFn_rlp_be_len,s)=(Some(panSem.Return ret),t) ->
exists len,ret=ValWord(n2w len) /\len<=8.
Proof.
intros W E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v & last & [= <-] & Run & ->).
destruct(Ydl _ _ _ _ _(fun a b w=>Ybb5 _(Seq(Ya9y(strlit "v"))(Ya2i guestFn_rlp_be_len))a b w eq_refl)Run)as(u & Loop & Ret).
set(start:=set_var(strlit "n")(ValWord(n2w 0))s)in *.
assert(V:Ya start(strlit "v")w)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact W).
assert(Nn:Ya start(strlit "n")(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YhHy 8 start u w 0 V Nn(w2n_lt w)Loop)as(len & L & Bound).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;rewrite L in Ret;destruct(_ <=? _)in Ret;[injection Ret as <- _|discriminate Ret];exists len;auto.
Qed.
End Qakt.

Module QcST.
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
Import QN QT QU Qwi Qzp QbN Qfb QaY QaF Qbc QA2 QcE QdQ QZ QaX Qav QaKt Qae.
Open Scope N_scope.
Local Opaque evaluate.
Import Qakt QKa Qb1h Qb3 Qay QaH Qb6 Qdn QbMz Qrp Qdx Qoy QED QAi Qdz Qd3 QtJ Qa0L QQ QpK QmE.
Definition Yecc:prog 64:=panLang.Return(Const(n2w 0)).
Lemma Yizo {F} key rest b:counter_effect key rest=Some 0 ->
let body:=Seq(Ywp key)rest in @Ycm F YI body b ->
let loop:=While(QED.positive_guard key)body in forall(s:state 64 F)r t k,mapped s ->
evaluate(loop,s)=(r,t) ->r<>Some TimeOut ->source_work YI loop s=Some k ->
k<=YI loop+(YI loop+b)*Yuf w2n s key.
Proof.
intros Keep body Paid loop s r t k M E Ok W.
eapply(YnI YI _ _(fun st j=>mapped st /\ j=Yuf w2n st key)b);
[|exact(conj M eq_refl)|exact E|exact Ok|exact W].
intros st j v res u[Map ->]G Nz _ Run Good;split;[intros h H;exact(Paid(dec_clock st)_ _ _ Map Run Good H)|].
destruct(YeR7 _ _ _ G Nz)as(w & Local & Pos);rewrite(YvB _ _ _ _ Local).
pose proof(YdoS key rest(dec_clock st)w Local Keep)as Step;fold body in Step;rewrite Run in Step.
assert(Pred:w2n(w-n2w 1)%w=w2n w-1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(1<=w2n w);lia]).
destruct res as[[]|];try exact Pos;try contradiction.
exists(w2n w-1);split;[lia|split;[exact(YP _ _ _ _ Run Map)|rewrite(YvB _ _ _ _ Step);lia]].
Qed.

Definition Yecf n:=2+(1+((4+(4+15)*n)+2)).
Lemma YkSO {F} (s:state 64 F)len:
mapped s ->Ya s(strlit "n")len ->
YbV s(Yh guestFn_rlp_put_be) (Yecf(w2n len)).
Proof.
intros M Len r t k E ok W;unfold Yecf.
change(Yh guestFn_rlp_put_be)with(Dec YauF One(Var Local(strlit "n")) (Seq Ycge Yecc))in E,W.
refine(Yqr _ _ _ _ _ _ _ _ _ _ E ok W);intros v Init u o h;change(FLOOKUP(locals s)(strlit "n")=Some v)in Init;rewrite Len in Init;injection Init as <-.
set(entry:=set_var YauF(ValWord len)s).
apply(YGN Ycge Yecc _ 2 entry M).
- intros res last j Run nt J.
pose proof(Yizo YauF(Ya2i guestFn_rlp_put_be)15 eq_refl
(@Ye7 F YvA Yy7 Ya2h 15 eq_refl)entry res last j M Run nt J)as Cost.
assert(I:Ya entry YauF len)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite(YvB _ _ _ _ I)in Cost;exact Cost.
- exact(@Ye7 F YvA Yy7 Yecc 2 eq_refl).
Qed.
End QcST.

Module QCs.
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
Import QN QT QU Qwi Qzp QbN Qfb QaY QaF Qbc QA2 QcE QdQ QZ QaX Qav QaKt Qae.
Open Scope N_scope.
Local Opaque evaluate.
Import Qakt QKa Qb1h Qb3 Qay QaH Qb6 Qdn QbMz Qrp Qdx Qoy QED QAi Qdz Qd3 QtJ Qa0L QQ QpK QmE.
Import QcST Qu6 Qhw QdG.
Definition Y4M:=Yh guestFn_rlp_encode_word.
Definition Ydfh:=match Y4M with Seq a(Seq b _)=>(a,b)|_=>(Skip,Skip)end.
Definition Ydfi:=match Y4M with Seq _(Seq _ b)=>b|_=>Skip end.
Definition YcFZ:=match Ydfi with DecCall _ _ _ _ b=>b|_=>Skip end.
Definition Yfj5:=match YcFZ with Seq a _=>a|_=>Skip end.
Definition Yd52:=match YcFZ with Seq _(Seq a _)=>a|_=>Skip end.
Definition Ycd7:=match YcFZ with Seq _(Seq _ b)=>b|_=>Skip end.
Local Opaque Yi affine_prices.
Lemma Ykae {F} (s:state 64 F)f es price:
(forall vs p ls sh,OPT_MMAP(eval s)es=Some vs ->lookup_code(code s)f vs=Some(p,(ls,sh)) ->
YbV(set_locals ls(dec_clock s))p price) ->
YbV s(Call(Some(None,None))f es) (YI(Call(Some(None,None))f es)+price).
Proof.
intros Paid r t k E Ok W;rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection W as <-;lia].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L;[|injection W as <-;lia].
destruct(clock s=?0);[injection W as <-;lia|];rewrite fix_clock_evaluate in E.
set(entry:=set_locals ls(dec_clock s))in *.
destruct(evaluate(p,entry))as[res u]eqn:R.
assert(Good:res<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(YaQ YI p entry)as(j & J);rewrite J in W.
pose proof(Paid _ _ _ _ eq_refl L res u j R Good J);destruct res as[[]|];injection W as <-;lia.
Qed.

Lemma length_price {F}:@Ycm F YI(Yh guestFn_rlp_be_len)113.
Proof.
eapply(@YIh F(affine_prices 1) (strlit "rlp_be_len") (@Y7d F 1) (strlit "rlp_be_len") [(strlit "v",One)]_ One);
vm_compute;reflexivity.
Qed.

Lemma YlRe {F} (s:state 64 F)n:mapped s ->Ya s(strlit "ll")(n2w n) ->n<=8 ->
YbV s Yd52(6+161).
Proof.
intros M Len Bound;unfold Yd52,YcFZ,Ydfi,Y4M;cbn[Yh guestFn_rlp_encode_word body].
apply Ykae;intros vs pc ls sh Args Look.
cbn[OPT_MMAP]in Args;destruct(eval s(Op asm.Add _))as[dst|]in Args;[|discriminate Args].
destruct(eval s(Var Local(strlit "w")))as[w|]in Args;[|discriminate Args].
change(eval s(Var Local(strlit "ll"))=Some(ValWord(n2w n)))in Len;rewrite Len in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "rlp_put_be")=Some([(strlit "dst",One);(strlit "v",One);(strlit "n",One)],(Yh guestFn_rlp_put_be,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
intros r t k E Ok W;eapply N.le_trans;[refine(YkSO _(n2w n)_ _ _ _ _ E Ok W);[exact M|]|].
- unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- unfold Yecf;rewrite w2n_n2w,N.mod_small by(change(n<18446744073709551616);lia);lia.
Qed.
End QCs.

Module Qfk.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Q9K QBh Qbu Qbt.
Import Qmb Qb0.
Import QkP.
Import QCs Qakt Qbc QdB.
Definition Ybq1 {F} (s t:state 64 F) (dst:word 64) (ret:panSem.v 64):=
exists n,1<=n<=9 /\ret=ValWord(n2w n) /\globals t=globals s /\YdA s t(w2n dst)n.
Lemma Yly {F} (s t:state 64 F)e w ret:
eval s e=Some(ValWord w) ->evaluate(panLang.Return e,s)=(Some(panSem.Return ret),t) ->ret=ValWord w /\t=empty_locals s.
Proof. intros V E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite V in E;destruct(_ <=? _)in E;[injection E as <- <-;auto|discriminate E]. Qed.

Lemma YdXg {F} (s t:state 64 F)g value tail ret dst:
Ya s(strlit "dst")dst ->
evaluate(Seq(If g(Seq(StoreByte(loc "dst")value)(panLang.Return(Const(n2w 1))))Skip)tail,s)=(Some(panSem.Return ret),t) ->
Ybq1 s t dst ret \/ evaluate(tail,s)=(Some(panSem.Return ret),t).
Proof.
intros D E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try discriminate E;destruct(negb _).
2:{ rewrite(evaluate_eqn Skip)in E;right;exact E. }
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(StoreByte(loc "dst")value,s))as[[err|]u]eqn:Store.
{ rewrite evaluate_eqn in Store;cbn[evaluate_body]in Store;change(eval s(loc "dst")=Some(ValWord dst))in D;rewrite D in Store.
destruct(eval s value)as[[[v]| |]|]in Store;try discriminate E;try(injection Store as <- _;discriminate E).
cbn[ValWord]in Store;destruct(mem_store_byte _ _ _ _ _)in Store;[discriminate Store|injection Store as <- _;discriminate E]. }
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;injection E as <- <-.
destruct(YDQ(loc "dst")value s u dst(w2n dst)1 D ltac:(lia)Store)as(_ & G & Mem).
left;exists 1;split;[lia|split;[reflexivity|split;[exact G|exact Mem]]].
Qed.

Definition YbMO key:=Call(Some(None,None))(strlit "rlp_put_be")
[increment(strlit "dst")(n2w 1);Var Local key;loc "ll"].
Definition YdXJ prefix key:=Seq(StoreByte(loc "dst")prefix)(Seq(YbMO key)Ycd7).
Definition Ycsr prefix key:=DecCall(strlit "ll")One(strlit "rlp_be_len")[Var Local key](YdXJ prefix key).

Lemma Yj7v {F} key(s t:state 64 F)dst n:
code s=Yi ->Ya s(strlit "dst")dst ->Ya s(strlit "ll")(n2w n) ->
n<=8 ->w2n dst+9<=dimword 64 ->evaluate(YbMO key,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\YdA s t(w2n dst+1)n.
Proof.
intros C D Len Small Fit E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & v & z & Args & Look & Run & _ & ->).
change(OPT_MMAP(eval s)[increment(strlit "dst")(n2w 1);Var Local key;loc "ll"]=Some vs)in Args.
cbn[OPT_MMAP]in Args;rewrite(Ybc _ _ _ _ D)in Args.
destruct(eval s(Var Local key))as[w|]in Args;[|discriminate Args].
change(eval s(loc "ll")=Some(ValWord(n2w n)))in Len;rewrite Len in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "rlp_put_be")=Some([(strlit "dst",One);(strlit "v",One);(strlit "n",One)],(Yh guestFn_rlp_put_be,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(B:Ya entry(strlit "dst")(dst+n2w 1)%w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w n))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Start:w2n(dst+n2w 1)%w=w2n dst+1)by(rewrite Yq by lia;reflexivity).
assert(Length:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(n<18446744073709551616);lia]).
destruct(YkSN entry z _ _ _ B Nn ltac:(rewrite Start,Length;lia)Run)as(G & Outside).
rewrite Start,Length in Outside;split;[reflexivity|split;[exact G|exact Outside]].
Qed.

Lemma YiA9 {F} prefix key(s t:state 64 F)dst n ret:
code s=Yi ->Ya s(strlit "dst")dst ->Ya s(strlit "ll")(n2w n) ->
n<=8 ->w2n dst+9<=dimword 64 ->evaluate(YdXJ prefix key,s)=(Some(panSem.Return ret),t) ->
Ybq1 s t dst ret.
Proof.
intros C D Len Small Fit E;destruct(Y9I _ _ _ _ _ _ E)as(u & Store & Rest).
destruct(YaB(YbMO key)Ycd7 u t ret eq_refl Rest)as(z & Write & Ret).
destruct(YDQ(loc "dst")_ s u dst(w2n dst)1 D ltac:(lia)Store)as(Lu & Gu & First).
assert(Du:Ya u(strlit "dst")dst)by(unfold Ya;rewrite Lu;exact D).
assert(Nu:Ya u(strlit "ll")(n2w n))by(unfold Ya;rewrite Lu;exact Len).
destruct(Yj7v key u z dst n(eq_trans(evaluate_code_invariant _ _ _ _ Store)C)Du Nu Small Fit Write)as(Lz & Gz & RestBytes).
assert(Nz:Ya z(strlit "ll")(n2w n))by(unfold Ya;rewrite Lz;exact Nu).
assert(Rv:eval z(Op asm.Add[Const(n2w 1);loc "ll"])=Some(ValWord(n2w(1+n)))).
{ cbn[eval loc OPT_MMAP];rewrite Nz;change(Some(ValWord((n2w 1:word 64)+(n2w n+n2w 0))%w)=Some(ValWord(n2w(1+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
destruct(Yly _ _ _ _ _ Rv Ret)as(-> & ->);exists(1+n);split;[lia|split;[reflexivity|split;[exact(eq_trans Gz Gu)|]]].
intros a Outside;change(memory z a=memory s a);rewrite RestBytes by(destruct Outside;[left|right];lia);apply First;destruct Outside;[left|right];lia.
Qed.

Lemma Ygn3 {F} prefix key(s t:state 64 F)dst w ret:
code s=Yi ->Ya s(strlit "dst")dst ->Ya s key w ->
w2n dst+9<=dimword 64 ->evaluate(Ycsr prefix key,s)=(Some(panSem.Return ret),t) ->Ybq1 s t dst ret.
Proof.
intros C D W Fit Long.
destruct(Ya8 _ _ _ _ _ _ _ _ Long)as(vs & pc & ls & sh & len & mid & last & Args & Look & Measure & Write & ->).
change(OPT_MMAP(eval s)[Var Local key]=Some vs)in Args;cbn[OPT_MMAP loc eval]in Args;rewrite W in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "rlp_be_len")=Some([(strlit "v",One)],(Yh guestFn_rlp_be_len,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(V:Ya entry(strlit "v")w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yc6P entry mid w len V Measure)as(n & -> & Small).
pose proof(Yf6 no_reads(@YgZ F) (Yh guestFn_rlp_be_len)eq_refl entry mid _ C Measure)as Data.
lazymatch type of Write with evaluate(_,?st)=_=>set(bound:=st)in * end.
assert(Db:Ya bound(strlit "dst")dst)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Nb:Ya bound(strlit "ll")(n2w n))by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YiA9 prefix key bound last dst n ret(eq_trans(evaluate_code_invariant _ _ _ _ Measure)C)Db Nb Small Fit Write)as(k & K & R & G & Outside).
exists k;split;[exact K|split;[exact R|split;[exact(eq_trans G(f_equal snd Data))|]]].
intros a A;change(memory last a=memory s a);rewrite Outside by exact A;change(memory mid a=memory s a);rewrite(f_equal fst Data:memory mid=memory s);reflexivity.
Qed.

Theorem YaZw {F} (s t:state 64 F)dst w ret:
code s=Yi ->Ya s(strlit "dst")dst ->Ya s(strlit "w")w ->
w2n dst+9<=dimword 64 ->evaluate(Y4M,s)=(Some(panSem.Return ret),t) ->Ybq1 s t dst ret.
Proof.
intros C D W Fit E;destruct(YdXg _ _ _ _ _ _ _ D E)as[Done|Rest];[exact Done|].
destruct(YdXg _ _ _ _ _ _ _ D Rest)as[Done|Long];[exact Done|].
exact(Ygn3(Op asm.Add[Const(n2w 128);loc "ll"]) (strlit "w")s t dst w ret C D W Fit Long).
Qed.

Theorem Yc6Q {F} (s t:state 64 F)dst len ret:
code s=Yi ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->
w2n dst+9<=dimword 64 ->evaluate(Yh guestFn_rlp_write_header,s)=(Some(panSem.Return ret),t) ->Ybq1 s t dst ret.
Proof.
intros C D Len Fit E;destruct(YdXg _ _ _ _ _ _ _ D E)as[Done|Long];[exact Done|].
exact(Ygn3(Op asm.Add[loc "base";Const(n2w 55);loc "ll"]) (strlit "n")s t dst len ret C D Len Fit Long).
Qed.
End Qfk.

Module QlL.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Q9K QBh Qbu Qbt.
Import Qmb Qb0.
Import QkP.
Definition Yfaa : prog 64 := Call(Some(None,None)) (strlit "state_fresh_tx") [].
Definition YbkT : prog 64 := Assign Global(strlit "bal_index") (Op asm.Add[loc "index";Const(n2w 1)]).
Definition Yam0:=match Yar with Seq _(Seq _ q)=>q|_=>Skip end.
Lemma YdWW:Yar=Seq Yfaa(Seq YbkT Yam0).
Proof. reflexivity. Qed.

Import ProtectedGlobal Qa2.
Lemma YiRQ {F} (s t:state 64 F)ret :
code s=Yi ->evaluate(Yh guestFn_state_fresh_tx,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "bo")=FLOOKUP(globals s)(strlit "bo").
Proof.
intros C E;set(first:=Call(Some(Some(Global,ts_key),None))(strlit "alloc")[Const(n2w 72:word 64)]).
change(evaluate(Seq first YaN9,s)=(Some(panSem.Return ret),t))in E.
destruct(YaB first YaN9 s t ret eq_refl E)as(u & A & Tail).
pose proof(YbD(strlit "bo")_(@Ybw F(strlit "bo")8)YaN9 ltac:(vm_compute;reflexivity)
u t _(eq_trans(evaluate_code_invariant _ _ _ _ A)C)Tail)as End;rewrite End.
unfold first in A;rewrite evaluate_eqn in A;cbn[evaluate_body OPT_MMAP eval option.OPTION_BIND]in A.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate A];destruct(clock s=?0);[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r|];try discriminate A.
destruct(negb _)in A;[discriminate A|];destruct(is_valid_value _ _ _ _)in A;[injection A as <-|discriminate A].
cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;rewrite C in L.
exact(Ybw(strlit "bo")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))z _ C B).
Qed.
Theorem Yd2s {F} (s t:state 64 F)ret:
mapped s -> evaluate(Yar,s)=(Some(panSem.Return ret),t) ->
exists enc,reached Yar s Yam0 enc /\
evaluate(Yam0,enc)=(Some(panSem.Return ret),t) /\ locals enc=locals s /\
FLOOKUP(globals enc)(strlit "bo")=FLOOKUP(globals s)(strlit "bo") /\
(forall cell,Yaot s enc cell).
Proof.
intros M E;rewrite YdWW in E.
destruct(YaB Yfaa _ s t ret eq_refl E)as(u & Fresh & Tail).
destruct(YaB YbkT _ u t ret eq_refl Tail)as(enc & Wrote & Run).
assert(R:reached Yar s Yam0 enc).
{ rewrite YdWW;eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|apply seq_right_run;exact Wrote]. }
destruct(YbI _ _ _ _ _ Fresh Logic.I)as(vs & pc & ls & sh & v & z & Args & L & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(Yh guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
unfold YbkT in Wrote;rewrite evaluate_eqn in Wrote;cbn[evaluate_body]in Wrote.
destruct(eval _ _)as[idx|]in Wrote;[|discriminate Wrote];destruct(is_valid_value _ _ _ _)in Wrote;[injection Wrote as <-|discriminate Wrote].
eexists;split;[exact R|split;[exact Run|split;[reflexivity|split]]].
- cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact(YiRQ(set_locals ls(dec_clock s))z v(proj1 M)Body).
-

intro a;intros hp fp sp Ptr Ok Low.
destruct(YbHh(set_locals ls(dec_clock s))z v a M Body hp fp sp Ptr Ok Low)
as(next & P & O & Grow & Cell).
exists next;split;[|split;[exact O|split;assumption]].
exact(Ycpf(set_locals(locals s)z) (strlit "bal_index")idx _ _ _ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)P).
Qed.
End QlL.

Module Qlt.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Q9K QBh Qbu Qbt.
Import Qmb Qb0.
Import QkP.
Fixpoint length_reader allow(p:prog 64):bool:=match p with
| Seq a b=>length_reader allow a && length_reader allow b
| Call None f _=>allow f
| _=>Ylk allow p end.

Lemma Ycq6 {F} allow(Env:@read_env F allow)p:
length_reader allow p=true ->@Y1L F p.
Proof.
induction p;try solve[apply(Yf6 _ Env)].
- cbn[length_reader];intros Q s t r C E;apply andb_true_iff in Q as(A & B).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,s))as[o u]eqn:U;pose proof(IHp1 A _ _ _ C U)as Data.
destruct o;[injection E as <- <-;exact Data|].
exact(eq_trans(IHp2 B _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ U)C)E)Data).
- destruct o;[apply(Yf6 _ Env)|].
intros Q s t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|];[|injection E as <- <-;reflexivity].
rewrite C in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock s=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o u]eqn:U;pose proof(Env _ Q _ _ _ _ L(set_locals ls(dec_clock s))_ _ C U)as Data.
destruct o as[[]|];try solve[injection E as <- <-;exact Data].
destruct(negb _);injection E as <- <-;exact Data.
Qed.

Fixpoint reader_env(names:list mlstring):mlstring->bool:=
match names with[]=>no_reads|f::tail=>grant f(reader_env tail)end.
Fixpoint check_readers(names:list mlstring):bool:=
match names with[]=>true|f::tail=>check_readers tail &&
match FLOOKUP Yi f with Some(_,(body,_))=>length_reader(reader_env tail)body|None=>false end end.
Lemma YaAf {F} names:
check_readers names=true ->@read_env F(reader_env names).
Proof.
induction names as[|f names IH];[intros _;apply YgZ|].
cbn[check_readers reader_env];intros H;apply andb_true_iff in H as(Tail & Head).
apply YaBn;[auto|];intros vs pc ls sh Look.
unfold lookup_code in Look;destruct(FLOOKUP Yi f)as[[ps[b shape]]|]eqn:D;[|discriminate Head].
destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
apply(Ycq6 _(IH Tail)_ Head).
Qed.
Definition YaRP:=map strlit["auth_list_payload_len";"auth_payload_len";"rlp_word_encoded_len";
"tx_u256_encoded_len";"u256_byte_length";"u256_bit_length";"bit_length64";"access_list_payload_len";
"rlp_list_header_len";"rlp_header_len";"rlp_be_len"].
Lemma Ya9J:check_readers YaRP=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfTB {F}:@Y1L F(Yh guestFn_tx_encode_bound).
Proof.
apply(Ycq6 _(YaAf YaRP Ya9J));vm_compute;reflexivity.
Qed.

Definition YaNH:=Yh guestFn_tx_encode_generic.
Definition Ycl4:=match YaNH with DecCall _ _ _ _(DecCall _ _ _ _ body)=>body|_=>Skip end.
Definition YhAU:=DecCall(strlit "buf")One(strlit "alloc")[loc "bound"]Ycl4.
Lemma YfTy:
YaNH=DecCall(strlit "bound")One(strlit "tx_encode_bound")[loc "tx"]YhAU.
Proof. reflexivity. Qed.






Import QlL Q9g.
End Qlt.

Module QtR.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Q9K QBh Qbu Qbt.
Import Qmb Qb0.
Import QkP.
Import QCs Qakt Qbc QdB.
Import Qlt Qfk QlL.
Import QatT QaeZ.
Lemma Yd3j {F} (s t:state 64 F)ret:
code s=Yi ->evaluate(Yh guestFn_u256_byte_length,s)=(Some(panSem.Return ret),t) ->
exists n,ret=ValWord n /\w2n n<=32.
Proof.
intros C E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & bits & mid & last & Args & Look & Call & Run & ->).
assert(Fn:FLOOKUP Yi(strlit "u256_bit_length")=Some([(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_bit_length,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
destruct(Yhlh(set_locals ls(dec_clock s))mid bits C Call)as(w & -> & Small).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Nn:Ya entry(strlit "n")w)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(n:=word_lsr(w+n2w 7)%w 3).
assert(Result:eval entry(panLang.Shift ast.Lsr(increment(strlit "n")(n2w 7)) (Const(n2w 3)))=Some(ValWord n)).
{ cbn[eval];rewrite(Ybc _ _ _ _ Nn);reflexivity. }
destruct(Yly _ _ _ _ _ Result Run)as(-> & _);exists n;split;[reflexivity|].
unfold n;rewrite w2n_lsr,Yq by(change(dimword 64)with 18446744073709551616;lia);change((w2n w+7)/8<=32);lia.
Qed.

Import QA2 Qdz Qd3.
Definition YaRv:=Yh guestFn_u256_to_be_min.
Definition YbPj:=match YaRv with DecCall _ _ _ _(Dec _ _ _(Seq(While _ b)_))=>b|_=>Skip end.
Definition Ye4x:=While(Cmp asm.Lower(loc "i")(loc "len"))YbPj.
Lemma Yg09 {F} (s t:state 64 F)r:evaluate(YbPj,s)=(r,t) ->Yaw8 r.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[YbPj YaRv Yh guestFn_u256_to_be_min body evaluate_body]in E.
destruct(eval s _)as[v|];[destruct(bool_decide _)|];try solve[injection E as <- _;exact Logic.I].
lazymatch type of E with context[evaluate(?b,?st)]=>destruct(evaluate(b,st))as[o u]eqn:Bind end;injection E as <- <-.
rewrite evaluate_eqn in Bind;cbn[evaluate_body]in Bind.
destruct(OPT_MMAP _ _)in Bind;[destruct(lookup_code _ _ _)as[[p[ls sh]]|]in Bind|];try solve[injection Bind as <- _;exact Logic.I].
destruct(clock _=?0)in Bind;[injection Bind as <- _;exact Logic.I|];rewrite fix_clock_evaluate in Bind.
destruct(evaluate(p,_))as[[res|]z]eqn:Run in Bind;try destruct res;try solve[injection Bind as <- _;exact Logic.I].
destruct(_ && _)%bool in Bind;[|injection Bind as <- _;exact Logic.I].
lazymatch type of Bind with context[evaluate(?b,?st)]=>destruct(evaluate(b,st))as[a w]eqn:Tail;injection Bind as <- _;exact(YY6 b eq_refl _ _ _ Tail)end.
Qed.
Lemma YkZ7 {F} (s t:state 64 F)dst i len:
code s=Yi ->Ya s(strlit "out")dst ->Ya s(strlit "i")i ->
w2n i<len ->w2n dst+len<=dimword 64 ->evaluate(YbPj,s)=(None,t) ->
globals t=globals s /\YdA s t(w2n dst)len.
Proof.
intros C D I Inside Fit E;destruct(YdH _ _ _ _ _ _ E)as(pos & last & _ & Bind & ->).
destruct(Yhj _ _ _ _ _ _ _ Bind)as(vs & pc & ls & sh & limb & mid & z & Args & Look & Call & Body & ->).
assert(Fn:FLOOKUP Yi(strlit "u256_limb")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "i",One)],(Yh guestFn_u256_limb,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(C:code(set_var(strlit "pos")pos s)=Yi)Fn Look)as ->.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof(Yf6 no_reads(@YgZ F) (Yh guestFn_u256_limb)eq_refl entry mid _ C Call)as Data.
lazymatch type of Body with evaluate(_,?st)=_=>set(staged:=st)in * end.
assert(Dst:Ya staged(strlit "out")dst)by(unfold staged,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact D).
assert(Idx:Ya staged(strlit "i")i)by(unfold staged,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact I).
destruct(Ya3 _ _ _ _ Body)as(u & Store & End).
assert(A:eval staged(Op asm.Add[loc "out";loc "i"])=Some(ValWord(dst+i)%w))by
(cbn[eval loc OPT_MMAP];rewrite Dst,Idx;change(Some(ValWord(dst+(i+n2w 0))%w)=Some(ValWord(dst+i)%w));rewrite(proj1 WORD_ADD_0);reflexivity).
assert(R:w2n dst<=w2n(dst+i)%w<w2n dst+len)by(assert(H:w2n(dst+i)%w=w2n dst+w2n i)by(rewrite <-(n2w_w2n i)at 1;apply Yq;lia);lia).
destruct(YDQ _ _ staged u _ _ _ A R Store)as(_ & G & Mem).
destruct(YcU _ _ _ _ End)as(x & _ & ->).
split;[exact(eq_trans G(f_equal snd Data))|intros a Out;change(memory u a=memory s a);rewrite Mem by exact Out;change(memory mid a=memory s a);rewrite(f_equal fst Data:memory mid=memory s);reflexivity].
Qed.

Lemma YkZ9 {F} (s t:state 64 F)dst len:
code s=Yi ->Ya s(strlit "out")dst ->Ya s(strlit "len")len ->
w2n dst+w2n len<=dimword 64 ->evaluate(Ye4x,s)=(None,t) ->
Ya t(strlit "len")len /\globals t=globals s /\YdA s t(w2n dst)(w2n len).
Proof.
remember(clock s)as fuel;revert s t Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t -> C D Len Fit E;unfold Ye4x in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|]eqn:G;try discriminate E;destruct(negb _)eqn:Test.
2:{ injection E as <-;split;[exact Len|split;[reflexivity|intros a _;reflexivity]]. }
apply Bool.negb_true_iff in Test;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(lower_true _ _ _ _ G Nz)as(i & upper & I & U & Inside);change(FLOOKUP(locals s)(strlit "len")=Some(ValWord upper))in U;rewrite Len in U;injection U as <-.
destruct(clock s=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(YbPj,dec_clock s))as[[r|]u]eqn:Step.
{ pose proof(Yg09 _ _ _ Step);destruct r;contradiction || discriminate E. }
destruct(YkZ7(dec_clock s)u dst i(w2n len)C D I Inside Fit Step)as(G1 & Mem1).
pose proof(YhS(strlit "len")YbPj 0 eq_refl(dec_clock s)len Len)as Lu.
pose proof(YhS(strlit "out")YbPj 0 eq_refl(dec_clock s)dst D)as Du.
rewrite Step,(proj1 WORD_ADD_0)in Lu,Du.
pose proof(evaluate_clock _ _ _ _ Step)as T;change(clock u<=clock s-1)in T.
destruct(IH(clock u)ltac:(lia)u t eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Du Lu Fit E)as(L & G2 & Mem2).
split;[exact L|split;[exact(eq_trans G2 G1)|intros a A;exact(eq_trans(Mem2 a A)(Mem1 a A))]].
Qed.

Theorem YbPi {F} (s t:state 64 F)dst ret:
code s=Yi ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->
evaluate(YaRv,s)=(Some(panSem.Return ret),t) ->
exists len,ret=ValWord len /\ w2n len<=32 /\globals t=globals s /\YdA s t(w2n dst)(w2n len).
Proof.
intros C D Fit E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & v & mid & done_ & Args & Look & Call & Body & ->).
assert(Fn:FLOOKUP Yi(strlit "u256_byte_length")=Some([(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_byte_length,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(entry:=set_locals ls(dec_clock s))in *.
destruct(Yd3j entry mid v C Call)as(len & -> & Small).
pose proof(Ycq6 _(@YaAf F YaRP Ya9J) (Yh guestFn_u256_byte_length)eq_refl entry mid _ C Call)as Data.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & last & [= <-] & Both & ->).
destruct(Ydl Ye4x _ _ _ _(fun a b w H=>Ybvo _ _(@Yg09 F)a b _ H)Both)as(u & Loop & Ret).
lazymatch type of Loop with evaluate(_,?st)=_=>set(start:=st)in * end.
assert(L:Ya start(strlit "len")len)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(P:Ya start(strlit "out")dst)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact D).
destruct(YkZ9 start u dst len(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)P L ltac:(lia)Loop)as(Lu & Gu & Mem).
destruct(Yly u last(loc "len")len ret Lu Ret)as(-> & ->).
exists len;split;[reflexivity|split;[exact Small|split;[exact(eq_trans Gu(f_equal snd Data))|]]].
intros a A;change(memory u a=memory s a);rewrite Mem by exact A;change(memory mid a=memory s a);rewrite(f_equal fst Data:memory mid=memory s);reflexivity.
Qed.
End QtR.

Module QMr.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Q9K QBh Qbu Qbt.
Import Qmb Qb0.
Import QkP.
Import QCs Qakt Qbc QdB.
Import Qlt Qfk QlL.
Import QatT QaeZ.
Import QnG Qdl.
Definition Ye9b {F} (s t:state 64 F)dst ret:=
ret=ValWord(n2w 1:word 64) /\globals t=globals s /\YdA s t(w2n(dst:word 64))1.
Lemma Ye1m {F} value(s t:state 64 F)ret dst:
Ya s(strlit "dst")dst ->
evaluate(Seq(StoreByte(loc "dst")value)(panLang.Return(Const(n2w 1))),s)=(Some(panSem.Return ret),t) ->
Ye9b s t dst ret.
Proof.
intros D E;destruct(Y9I _ _ _ _ _ _ E)as(u & B & Ret).
destruct(Yly u t(Const(n2w 1)) (n2w 1)ret eq_refl Ret)as(-> & ->).
destruct(YDQ(loc "dst")value s u dst(w2n dst)1 D ltac:(lia)B)as(_ & G & Mem);split;[reflexivity|split;assumption].
Qed.

Lemma Yg6Q {F} (s t:state 64 F)dst len ret:
Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->w2n len<=55 ->
evaluate(Yh guestFn_rlp_write_header,s)=(Some(panSem.Return ret),t) ->
Ye9b s t dst ret.
Proof.
intros D Len Small E;rewrite evaluate_eqn in E;cbn[Yh guestFn_rlp_write_header body evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E;rewrite Len in E;cbn[ValWord asm.word_cmp]in E;rewrite word_lo_w2n in E;change(w2n(n2w 55:word 64))with 55 in E.
assert(No:(55 <? w2n len)=false)by(apply N.ltb_ge;lia);rewrite No in E;cbn[negb]in E.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
lazymatch type of E with context[evaluate(?p,s)]=>destruct(evaluate(p,s))as[[r|]u]eqn:B end.
{ injection E as -> ->;eapply Ye1m;[exact D|exact B]. }
destruct(Ya3 _ _ _ _ B)as(z & _ & Impossible);rewrite evaluate_eqn in Impossible;discriminate Impossible.
Qed.

Definition YLl:=Yh guestFn_rlp_encode_bytes.
Definition Ycb9:=match YLl with Seq _ q=>q|_=>Skip end.
Definition Ycb8:=match Ycb9 with DecCall _ _ _ _(Seq c _)=>c|_=>Skip end.
Lemma YlpI {F} (s t:state 64 F)dst len:
code s=Yi ->Ya s(strlit "dst")dst ->Ya s(strlit "h")(n2w 1) ->
Ya s(strlit "n")len ->w2n len<=55 ->w2n dst+56<=dimword 64 ->
evaluate(Ycb8,s)=(None,t) ->locals t=locals s /\globals t=globals s /\YdA s t(w2n dst+1)(w2n len).
Proof.
intros C D H Len Small Fit E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Call & _ & ->).
assert(A:eval s(Op asm.Add[loc "dst";loc "h"])=Some(ValWord(dst+n2w 1)%w))by
(cbn[eval loc OPT_MMAP];rewrite D,H;reflexivity).
change(OPT_MMAP(eval s)[Op asm.Add[loc "dst";loc "h"];loc "src";loc "n"]=Some vs)in Args.
cbn[OPT_MMAP]in Args;rewrite A in Args;destruct(eval s(loc "src"))as[src|]in Args;[|discriminate Args].
change(eval s(loc "n")=Some(ValWord len))in Len;rewrite Len in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Base:Ya entry(strlit "dst")(dst+n2w 1)%w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w(w2n len)))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST,n2w_w2n;reflexivity).
assert(Start:w2n(dst+n2w 1)%w=w2n dst+1)by(apply Yq;lia).
split;[reflexivity|split;[exact(YMn entry z _ C Call)|]].
rewrite <-Start;exact(YVH entry z _(w2n len)val Base Nn ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite Start;lia)Call).
Qed.

Lemma Yg61 {F} (s t:state 64 F)dst len ret:
code s=Yi ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->w2n len<=55 ->
w2n dst+56<=dimword 64 ->evaluate(Ycb9,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(1+w2n len)) /\globals t=globals s /\YdA s t(w2n dst)(1+w2n len).
Proof.
intros C D Len Small Fit E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & h & mid & last & Args & Look & Header & Tail & ->).
cbn[OPT_MMAP eval]in Args;rewrite D,Len in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(Yh guestFn_rlp_write_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Header with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Base:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")len)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yg6Q _ _ _ _ _ Base Nn Small Header)as(-> & G & Prefix).
lazymatch type of Tail with evaluate(_,?st)=_=>set(bound:=st)in * end.
destruct(YaB Ycb8 _ bound last ret eq_refl Tail)as(u & Copy & Ret).
assert(Db:Ya bound(strlit "dst")dst)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Nb:Ya bound(strlit "n")len)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(Hb:Ya bound(strlit "h")(n2w 1))by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YlpI bound u dst len(eq_trans(evaluate_code_invariant _ _ _ _ Header)C)Db Hb Nb Small Fit Copy)as(L & G' & Bytes).
assert(V:eval u(Op asm.Add[loc "h";loc "n"])=Some(ValWord(n2w(1+w2n len)))).
{ cbn[eval loc OPT_MMAP];rewrite L,Hb,Nb;change(Some(ValWord(n2w 1+(len+n2w 0))%w)=Some(ValWord(n2w(1+w2n len))));rewrite(proj1 WORD_ADD_0),<-word_add_n2w,n2w_w2n;reflexivity. }
destruct(Yly u last _ _ _ V Ret)as(-> & ->).
split;[reflexivity|split;[exact(eq_trans G' G)|]];intros a Outside;change(memory u a=memory s a);rewrite Bytes by(destruct Outside;[left|right];lia).
apply Prefix;destruct Outside;[left|right];lia.
Qed.

Lemma Yee6 {F} (s t:state 64 F)dst len ret(post:Prop):
Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->
(Ye9b s t dst ret ->post) ->
(forall u:state 64 F,code u=code s ->memaddrs u=memaddrs s ->Ya u(strlit "dst")dst ->Ya u(strlit "n")len ->
globals u=globals s ->memory u=memory s ->evaluate(Ycb9,u)=(Some(panSem.Return ret),t) ->post) ->
evaluate(YLl,s)=(Some(panSem.Return ret),t) ->post.
Proof.
intros D Len Early Fallback E.
rewrite evaluate_eqn in E;cbn[YLl Yh guestFn_rlp_encode_bytes body evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;destruct(eval s _)as[[[w]| |]|]eqn:Cond;try discriminate E;destruct(negb _).
2:{ rewrite(evaluate_eqn Skip)in E;exact(Fallback s eq_refl eq_refl D Len eq_refl eq_refl E). }
rewrite(evaluate_eqn(Dec _ _ _ _))in E;cbn[evaluate_body]in E;destruct(eval s(LoadByte(Var Local(strlit "src"))))as[v|]eqn:Byte in E;[|discriminate E];destruct(bool_decide _)in E;[|discriminate E].
set(bound:=set_locals(locals s |+ (strlit "b",v))s)in *.
assert(Db:Ya bound(strlit "dst")dst)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;destruct(eval bound _)as[[[test]| |]|]eqn:Cmp;try discriminate E;destruct(negb _).
- lazymatch type of E with context[evaluate(?p,bound)]=>destruct(evaluate(p,bound))as[[r|]u]eqn:Arm end.
+ injection E as -> <-;destruct(Ye1m _ _ _ _ _ Db Arm)as(V & G & Mem);apply Early;exact(conj V(conj G Mem)).
+ destruct(Ya3 _ _ _ _ Arm)as(z & _ & Impossible);rewrite evaluate_eqn in Impossible;discriminate Impossible.
- rewrite(evaluate_eqn Skip)in E;cbn[evaluate_body]in E;lazymatch type of E with evaluate(_,?st)=_=>set(resumed:=st)in * end.
apply(Fallback resumed eq_refl eq_refl);[| |reflexivity|reflexivity|exact E].
all:unfold resumed,bound,Ya;cbn[set_var set_locals locals res_var];destruct(FLOOKUP(locals s)(strlit "b"));rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM,?FLOOKUP_UPDATE;exact D || exact Len.
Qed.

Theorem Ya9A {F} (s t:state 64 F)dst len ret:
code s=Yi ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->w2n len<=55 ->
w2n dst+56<=dimword 64 ->evaluate(YLl,s)=(Some(panSem.Return ret),t) ->
exists k,1<=k<=1+w2n len /\ret=ValWord(n2w k) /\globals t=globals s /\YdA s t(w2n dst)k.
Proof.
intros C D Len Small Fit E;eapply(Yee6 s t dst len ret);[exact D|exact Len| | |exact E].
- intros(R & G & Mem);exists 1;split;[lia|auto].
- intros u Cu _ Du Nu G M Run;destruct(Yg61 _ _ _ _ _(eq_trans Cu C)Du Nu Small Fit Run)as(Ret & Gu & Mem).
exists(1+w2n len);split;[lia|split;[exact Ret|split;[congruence|intros a A;rewrite <-M;exact(Mem a A)]]].
Qed.
End QMr.

Module QSJ.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Q9K QBh Qbu Qbt.
Import Qmb Qb0.
Import QkP.
Import QCs Qakt Qbc QdB.
Import Qlt Qfk QlL.
Definition cursor_advance:prog 64:=Assign Local(strlit "p")(Op asm.Add[loc "p";loc "w"]).
Definition YXq e:=Seq(Call(Some(Some(Local,strlit "w"),None))(strlit "rlp_encode_word")[loc "p";e])cursor_advance.
Lemma YbmM {F} (s t:state 64 F)p e:
code s=Yi ->Ya s(strlit "p")p ->w2n p+9<=dimword 64 ->
evaluate(YXq e,s)=(None,t) ->
exists n,1<=n<=9 /\Ya t(strlit "p")(p+n2w n)%w /\globals t=globals s /\YdA s t(w2n p)n.
Proof.
intros C P Fit E;destruct(Ya3 _ _ _ _ E)as(u & Call & Advance).
rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;cbn[OPT_MMAP loc eval]in Call;rewrite P in Call.
destruct(eval s e)as[v|]eqn:V in Call;[|discriminate Call].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y4M,One)))by(vm_compute;reflexivity).
cbn[OPTION_BIND]in Call;unfold lookup_code in Call;rewrite C,Fn in Call;destruct(_ && _)%bool eqn:Accept in Call;[|discriminate Call].
apply Bool.andb_true_iff in Accept as[_ Types];apply bool_decide_spec in Types;inversion Types as[|? ? ? ? _ Tail];inversion Tail as[|? ? ? ? Shape _];subst;destruct v as[[w]| |];try discriminate Shape.
destruct(clock s=?0)in Call;[discriminate Call|];rewrite fix_clock_evaluate in Call.
lazymatch type of Call with context[evaluate(Y4M,?st)]=>set(entry:=st)in * end.
destruct(evaluate(Y4M,entry))as[[r|]z]eqn:Run in Call;try destruct r;try discriminate Call.
destruct(negb _)in Call;[discriminate Call|];destruct(is_valid_value _ _ _ _)in Call;[injection Call as <-|discriminate Call].
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:Ya entry(strlit "w")w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YaZw entry z p w _ C D W Fit Run)as(n & Bound & -> & Glob & Mem).
destruct(YcU _ _ _ _ Advance)as(v & Add & ->).
cbn[eval loc OPT_MMAP set_var set_locals locals]in Add;rewrite !FLOOKUP_UPDATE in Add;cbn in Add;rewrite P in Add;injection Add as <-.
exists n;split;[exact Bound|split;[|split;[exact Glob|exact Mem]]].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(proj1 WORD_ADD_0);reflexivity.
Qed.

Definition YhYs:=If(Cmp asm.NotEqual(loc "t")(Const(n2w 0))) (YXq(YGR 8))Skip.
Definition Yd9n:=match Ycl4 with Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _ rest))))=>rest|_=>Skip end.
End QSJ.
