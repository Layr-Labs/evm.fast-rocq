From Candidate Require Import ProofBatch0004 ProofBatch0007 ProofBatch0002 ProofBatch0003 ProofBatch0000 ProofBatch0036 ProofBatch0045 ProofBatch0023 ProofBatch0022 ProofBatch0006 ProofBatch0013 ProofBatch0001 ProofBatch0029 ProofBatch0010 ProofBatch0030 ProofBatch0021 ProofBatch0031 ProofBatch0025 ProofBatch0014 ProofBatch0011 ProofBatch0035 ProofBatch0024 ProofBatch0039 ProofBatch0027 ProofBatch0034 ProofBatch0043 ProofBatch0048 ProofBatch0040 ProofBatch0044 ProofBatch0037 ProofBatch0054 ProofBatch0038 ProofBatch0028 ProofBatch0053 ProofBatch0052 ProofBatch0012 ProofBatch0005 ProofBatch0050 ProofBatch0046 ProofBatch0051 ProofBatch0041 ProofBatch0049 ProofBatch0042 ProofBatch0008 ProofBatch0016 ProofBatch0026 ProofBatch0032 ProofBatch0009.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Guest Require Ast.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.

Module Qze00.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz81 Qze0 Qz40 Qz67 Qz54 Qz1.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz5 Qz3 Qz48e Qz48f.
Lemma error_after_clean_bind {F} root (start s t:state 64 F) key sh f args q ret:
code s=guest_table ->@callee_avoids F f ->reached root start (DecCall key sh f args q)s ->evaluate(DecCall key sh f args q,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
exists vs b ls rt v mid last,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
reached root start b (set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
reached root start q (set_var key v(set_locals(locals s)mid)) /\
evaluate(q,set_var key v(set_locals(locals s)mid))=(Some(Exception(strlit "EvmErr")ret),last) /\state_frame t=state_frame last.
Proof.
intros Cs Safe R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
2:{ injection E as Tag Val _;subst;rewrite Cs in L;exact(False_rect _ (Safe _ _ _ _ L (set_locals ls(dec_clock s)) z _ Cs Call)). }
destruct(_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Tail;injection E as -> <-.
assert(Entry:entry_call s f args b ls rt)by(exists vs;auto).
eexists vs,b,ls,rt,_,z,last;split;[reflexivity|split;[exact L|split;[eapply reached_child;[exact R|eapply bound_run;exact Entry]|split;[exact Call|split;[eapply reached_child;[exact R|eapply continuation_run;eassumption]|split;[exact Tail|reflexivity]]]]]].
Qed.
End Qze00.

Module Qze01.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz81 Qze0 Qz40 Qz67 Qz54 Qz1.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz5 Qz3 Qz48e Qz48f.
Import Qze00 Qz906 Qz4d Qze1.
Definition preparation_outcome (raised:bool)(v:panSem.v 64):option(result 64):=Some(if raised then Exception(strlit "EvmErr")v else panSem.Return v).
Lemma finished_bind_to_frame {F} raised root (start s t:state 64 F) key sh f args q ret:
code s=guest_table ->@callee_avoids F f ->reached root start (DecCall key sh f args q)s ->evaluate(DecCall key sh f args q,s)=(preparation_outcome raised ret,t) ->
exists vs b ls rt v mid last,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
reached root start b (set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
reached root start q (set_var key v(set_locals(locals s)mid)) /\
evaluate(q,set_var key v(set_locals(locals s)mid))=(preparation_outcome raised ret,last) /\state_frame t=state_frame last.
Proof. intros C Safe;destruct raised;[apply error_after_clean_bind;assumption|apply binding_returns_to_frame]. Qed.
Lemma finished_decl {F} raised name sh e p (s t:state 64 F) value :
evaluate(Dec name sh e p,s)=(preparation_outcome raised value,t) ->
exists v u,eval s e=Some v /\ evaluate(p,set_var name v s)=(preparation_outcome raised value,u) /\
t=set_locals (res_var (locals u) (name,FLOOKUP (locals s) name)) u.
Proof.
destruct raised;[|apply returned_decl]. cbn[preparation_outcome];rewrite evaluate_eqn;cbn [evaluate_body]. destruct (eval s e) as [v|];[|discriminate];
destruct (bool_decide _);[|discriminate]. destruct (evaluate(p,_)) as [r u] eqn:B;
intros [= -> <-];exists v,u;auto.
Qed.
Lemma returned_past_zero_finished {F} raised(s t:state 64 F)g arm q ret:
(forall w,eval s g=Some(ValWord w) ->w=n2w 0) ->
evaluate(Seq(If g arm Skip)q,s)=(preparation_outcome raised ret,t) ->evaluate(q,s)=(preparation_outcome raised ret,t).
Proof.
all:destruct raised;cbn[preparation_outcome];intros Zero Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
all:destruct(eval s g)as[[[w]| |]|]eqn:V;try discriminate Run;specialize(Zero w eq_refl);subst w.
all:change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Run;rewrite(evaluate_eqn Skip)in Run;exact Run.
Qed.
Lemma returning_zero_guard_reached_finished {F} raised root(start s t:state 64 F)g arm q ret:
reached root start (Seq(If g arm Skip)q)s ->(forall w,eval s g=Some(ValWord w) ->w=n2w 0) ->
evaluate(Seq(If g arm Skip)q,s)=(preparation_outcome raised ret,t) ->reached root start q s.
Proof.
all:destruct raised;cbn[preparation_outcome];intros At Zero Run;apply(reached_child _ _ _ _ _ _ At);apply seq_right_run.
all:rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
all:rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[[[w]| |]|]eqn:V;try discriminate Run.
all:specialize(Zero w eq_refl);subst;reflexivity.
Qed.
End Qze01.

Module Qze02.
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
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.
Import Qzaaa.
Import Qzaac.
Import Qzaae.
Import Qzaaf Qz8b5 Qz8b1.
Import Qz1c4 Qz362 Qz544.

Import Qze01 Qz906 Qzdc0 Qzaad.
Definition dispatch_discard:prog 64:=Call(Some(None,None))(strlit "prepare_dispatch")[].
Definition depth_exit:prog 64:=Seq Skip(panLang.Return(Const(n2w 0))).
Lemma skip_before_eval {F}(s:state 64 F)q:evaluate(Seq Skip q,s)=evaluate(q,s).
Proof. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn Skip);reflexivity. Qed.
Lemma depth_exit_eval {F}(s:state 64 F):evaluate(depth_exit,s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof. unfold depth_exit;rewrite skip_before_eval,evaluate_eqn;reflexivity. Qed.
Lemma finished_dispatch_discard {F} raised (s t:state 64 F)rv:
code s=guest_table ->evaluate(Seq dispatch_discard depth_exit,s)=(preparation_outcome raised rv,t) ->
exists en fin v,reached (Seq dispatch_discard depth_exit)s dispatch_body en /\state_frame en=state_frame s /\
evaluate(dispatch_body,en)=(preparation_outcome raised v,fin) /\state_frame t=state_frame fin.
Proof.
intros C Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
assert(Fn:FLOOKUP guest_table(strlit "prepare_dispatch")=Some([],(dispatch_body,One)))by(vm_compute;reflexivity).
unfold dispatch_discard in Run;rewrite(evaluate_eqn(Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
assert(L:lookup_code(code s)(strlit "prepare_dispatch")([]:list(panSem.v 64))=Some(dispatch_body,(FEMPTY,One))).
{ unfold lookup_code;rewrite C,Fn;cbn[list.LENGTH list.ZIP List.map fst snd].
assert(Distinct:list.LIST_REL(fun(arg:varname*shape)(v:panSem.v 64)=>snd arg=shape_of v)[][])by constructor.
now rewrite((proj2(bool_decide_spec _))Distinct). }
rewrite L in Run.
destruct(clock s=?0)eqn:Tick;[destruct raised;discriminate Run|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals FEMPTY(dec_clock s)).
assert(At:reached(Seq dispatch_discard depth_exit)s dispatch_body en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|];unfold dispatch_discard;apply called_run with(rt:=One);exists [];split;[reflexivity|split;[exact L|exact Tick]]. }
lazymatch type of Run with context[evaluate(dispatch_body,?st)]=>change st with en in Run end.
destruct(evaluate(dispatch_body,en))as[[r|]fin]eqn:R;[destruct r|];try (destruct raised;discriminate Run).
all:try match type of Run with context[negb ?test]=>destruct(negb test)eqn:Check;[destruct raised;discriminate Run|]end.
all:try rewrite depth_exit_eval in Run.
all:destruct raised;cbn[preparation_outcome]in Run;try discriminate Run;injection Run as Eq End;subst;do 3 eexists;split;[exact At|split;[reflexivity|split;[exact R|reflexivity]]].
Qed.
End Qze02.

Module Qze03.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz54 Qz81 Qze0 Qz3b5 Qz488 Qz5 Qz3 Qz36d Qz1da Qz18 Qz8b2 Qz8af Qz899 Qz55 Qz1e Qze1 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table.


Lemma prepare_catch_handler {F}(s t:state 64 F) ret:
code s=guest_table ->evaluate(catch_prepare,s)=(Some(panSem.Return ret),t) ->
exists en failed exn handler,state_frame en=state_frame s /\ reached catch_prepare s depth_prepare en /\
evaluate(depth_prepare,en)=(Some(Exception(strlit "EvmErr")exn),failed) /\
state_frame handler=state_frame failed /\ reached catch_prepare s prep_handler handler /\
evaluate(prep_handler,handler)=(Some(panSem.Return ret),t).
Proof.
intros C Run;unfold catch_prepare in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run].
assert(Fn:FLOOKUP guest_table(strlit "depth0_prepare")=Some([],(depth_prepare,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(clock s=?0)eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run.
assert(Enter:Qz81.entry_call s(strlit "depth0_prepare")[]depth_prepare ls rt)by(exists [];auto).
set(en:=set_locals ls(dec_clock s))in *;destruct(evaluate(depth_prepare,en))as[[res|] failed]eqn:E;[destruct res|];try discriminate Run.
all:try solve[destruct(negb _)in Run;discriminate Run].
destruct(bool_decide _)eqn:Tag in Run;[apply bool_decide_spec in Tag;subst|discriminate Run].
destruct(FLOOKUP _ _)as[sh|]eqn:Shape in Run;[|discriminate Run];destruct(_ && _)%bool eqn:Good in Run;[|discriminate Run].
apply andb_true_iff in Good as(S & V);apply bool_decide_spec in S.
lazymatch type of Run with evaluate(_,?h)=_=>exists en,failed,v,h end.
split;[reflexivity|split;[eapply reached_child;[apply reached_root|eapply called_run;exact Enter]|]].
split;[exact E|split;[reflexivity|split;[eapply reached_child;[apply reached_root|eapply handler_run;eassumption]|exact Run]]].
Qed.

Import Qz8b0 Qz378 Qz17a Qz17b Qz36e Qz2b5 Qzd4 Qze3.
End Qze03.

Module Qze04.
Import Qze3 Qz10 Qzc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz54 Qz81 Qze0 Qz3b5 Qz488 Qz5 Qz3 Qz36d Qz1da Qz18 Qz8b2 Qz8af Qz899 Qz55 Qz1e Qze1 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qze02 Qze01 Qz36d Qz3b4 Qze03.
Definition child_prepare_exit {F} (raised:bool) (s finish t:state 64 F)(ret:panSem.v 64):Prop:=
if raised then exists h last,reached process_child_tail s prep_handler h /\state_frame h=state_frame finish /\evaluate(prep_handler,h)=(Some(panSem.Return ret),last) /\memory t=memory last
else exists post,reached process_child_tail s prepared post /\memory_globals post=memory_globals finish /\evaluate(prepared,post)=(Some(panSem.Return ret),t).
End Qze04.

Module Qze05.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qz5 Qz318 Qz36d.
Open Scope N_scope.

Import panSem.
Import Qz8a9 Qz48e Qz48f Qz81.
Definition dispatch_nonfee_names := map strlit [
"_rlp_validate_items_body";"acct_empty";"acct_is_empty";"acct_new";"add_sat";
"alloc";"compute_jumpdests";"decode_account_from_leaf";"ext_code_of";"get_account";
"get_account_optional";"get_code";"get_delegated_code_address";"get_pre_state_account";"get_pre_state_account_optional";
"heap_mark";"heap_release";"htab_find_leaf";"htab_first_diff";"htab_get";
"htab_grow";"htab_has";"htab_new_internal";"htab_new_leaf";"htab_new_node";
"htab_set";"is_account_alive";"is_valid_delegation";"is_warm_address";"keccak256";
"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"memcpy";"memeq";
"memzero";"mpt_fail";"nodedb_lookup";"record_pre_state_read";"rlp_decode_fully";
"rlp_fail";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";
"rlp_list_count";"rlp_list_to_slices";"rlp_read_length";"rlp_validate_items";"scratch_alloc";
"scratch_mark";"scratch_release";"sk_make";"trap_with";"trie_lookup";
"trie_walk";"u256_is_zero";"warm_address";"ws_account_leaf";"ws_get_account_optional";
"ws_get_code"].
Definition dispatch_nonfee (f:funname):=existsb(fun n=>bool_decide(f=n))dispatch_nonfee_names.
Definition raises_evm (p:prog 64):=match p with Raise tag _=>bool_decide(tag=strlit "EvmErr")|_=>false end.
Example dispatch_nonfee_closed:forallb(excluded_entry raises_evm dispatch_nonfee)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table guestAst evaluate.
Lemma no_dispatch_nonfee_error {F} f:dispatch_nonfee f=true ->@callee_avoids F f.
Proof.
intros Name args p ls rt L s t err C E.
unfold lookup_code in L;destruct(FLOOKUP guest_table f)as[[ps[b sh]]|]eqn:Decl;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
pose proof(guest_excluded raises_evm dispatch_nonfee dispatch_nonfee_closed f ps b sh Decl Name)as Check.
destruct(exception_origin (strlit "EvmErr") err (b,s)t E)as(label & e & u & At & -> & _).
pose proof(excluded_reach raises_evm dispatch_nonfee dispatch_nonfee_closed b s (Raise(strlit "EvmErr")e)u C Check At)as Abs;discriminate Abs.
Qed.
End Qze05.

Module Qze06.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1e Qz3 Qz5 Qz81 Qz18 Qz5ff Qz382 Qze1 Qz1 Qz5d5 Qz330 Qz316 Qz323 Qz6ce Qzd4 Qz378 Qz62d Qz2e0 Qz6f8 Qz6f9 Qz631 Qz629 Qz6fd Qz628.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz6fe Qz873 Qz874 Qz64a Qz648 Qz4f Qz4a Qz159 Qz875 Qze3 Qz890.
Import SourceSemantics.
Import Qz895 Qz897 Qz898 Qz381 Qz1da Qz3b5 Qz3b1 Qz64e Qz54 Qz23 Qz450 Qzde.
Import Qzd74 Qzd75 Qzd77 Qz8b2 Qz4a2 Qz899 Qz3b4.
Local Opaque guestAst.
Import Qz2ac Qz899 Qzcf0.
Import Qzd78 Qzdbd Qzdbe Qzdbf Qzdc0 Qz3d2 Qz4e8 Qz618 Qz17a Qz31e Qz8b1 Qzdc1 Qz321 Qz55 Qzdc2 Qz8b5 Qz8b4 Qz1b3 Qz3dc Qz8af Qz36d Qz54 Qz3de Qzaa2 Qz621.
Import Qzac9 Qz8e5.
Import Qzace Qz6a5 Qz6a4 Qz184 Qz159 Qz63 Qz8c9 Qzdc3 Qz4a.
Import alignment.
Import Qzdc4.
Import Qzdc5 Qzdc6 Qz621 Qzd77 Qzc0 Qzc3.
Import lemmas.
Import asm.
Import panLang.
Import Qzdc7 Qz323 Qzef Qz173 Qz44a Qz318 Qz31e Qz149.
Import Qz4d Qz67 Qzdc8 Qz8c4 Qz8cc.
Local Opaque guestAst guest_table evaluate.
Import Qz906.
Import Qze0 Qzb6 Qz54.
Import Qzdc9 Qze00 Qze05.
Lemma error_declaration_frame {F} root(start s t:state 64 F) key sh e q err:
reached root start (Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(Exception(strlit "EvmErr")err),t) ->
exists v u,reached root start q(set_var key v s) /\ evaluate(q,set_var key v s)=(Some(Exception(strlit "EvmErr")err),u) /\state_frame t=state_frame u.
Proof.
intros At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate].
destruct(evaluate(q,_))as[r u]eqn:R;injection E as -> <-;exists v,u;split;[eapply reached_child;[exact At|apply dec_run;assumption]|split;[exact R|reflexivity]].
Qed.
Theorem exceptional_delegation_guard {F} root(start s t:state 64 F)msg ret:
code s=guest_table ->reached root start code_resume_tail s ->has_word s(strlit "msg")msg ->
evaluate(code_resume_tail,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
exists u z,reached root start delegation_guard_tail u /\has_word u(strlit "msg")msg /\state_frame u=state_frame s /\evaluate(delegation_guard_tail,u)=(Some(Exception(strlit "EvmErr")ret),z) /\state_frame t=state_frame z.
Proof.
intros C At Msg Run;rewrite code_resume_shape in At,Run.
destruct(error_declaration_frame _ _ _ _ _ _ _ _ _ At Run)as(v & l & A & Body & Exit).
destruct(error_declaration_frame _ _ _ _ _ _ _ _ _ A Body)as(n & l' & A' & Next & Exit').
destruct(error_after_clean_bind _ _ _ _ _ _ _ _ _ _ (C:code (set_var (strlit "code_n") n (set_var (strlit "code") v s))=guest_table) (no_dispatch_nonfee_error (strlit "get_delegated_code_address") eq_refl) A' Next)as(vs & pc & ls & rt & val & z & last & Args & Look & _ & Test & Post & Tail & Final).
assert(Fn:FLOOKUP guest_table(strlit "get_delegated_code_address")=Some([(strlit "code",One);(strlit "n",One)],(function_body guestFn_get_delegated_code_address,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "get_delegated_code_address")vs=Some(pc,(ls,rt)))in Look;pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Tail with evaluate(_,?post)=_=>exists post,last end;split;[exact Post|split].
- unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Msg.
- split;[lazymatch type of Test with evaluate(_,?callee)=_=>exact(delegation_test_frame callee _ _ C Test)end|split;[exact Tail|now rewrite Exit,Exit',Final]].
Qed.
End Qze06.

Module Qze07.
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
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaaf.
Import Qzcf7 Qzcf8 Qzcf9 Qzab0.
Import Qzab4 Qzab3 Qz378.
Import Qzcfa Qz874 Qz873 Qz8d6 Qzcfd Qzf7 Qz1c7 Qzbcf Qzcfc Qzd01 Qzd0e Qzcf5.
Definition semantic_with_setter f:=semantic_query f ||bool_decide(f=strlit "htab_set").
Definition spatial_without_setter f:=account_writer f &&negb(semantic_with_setter f).
Example setter_account_frames:forallb(call_frame_check semantic_with_setter spatial_without_setter 12 10)account_queries=true.
Proof. vm_compute;reflexivity. Qed.
Theorem query_frame_with_setter input ctxt s0 k en addr initial:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 -> let start:=set_clock k s0 in
reached Qz1e.entry_call start dispatch_body en ->scratchStart<=w2n addr ->
(forall p args,calls_here p(strlit "htab_set")args ->preserves_invocation dispatch_body en (tracked_word addr initial)p(strlit "htab_set")args) ->
(forall p args,calls_here p(strlit "decode_account_from_leaf")args ->
preserves_invocation dispatch_body en (tracked_word addr initial)p(strlit "decode_account_from_leaf")args) ->
forall p f args,List.In f account_queries ->calls_here p f args ->
preserves_invocation dispatch_body en (tracked_word addr initial) p f args.
Proof.
intros D start Root Floor Data Decode p f args Query Here.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
assert(Base:base_addr start=n2w sourceBase) by exact(declaration_base _ _ _ D).
refine(checked_call_frame semantic_with_setter spatial_without_setter 12 dispatch_body en addr C initial _ _ 10 p f args
((proj1(forallb_forall _ _))setter_account_frames f Query) Here).
- intros q g xs Hash Call u b ls rt r t Visit Val Enter E Flow;unfold semantic_with_setter in Hash;apply orb_true_iff in Hash as[Hash|Setter].
2:{ apply bool_decide_spec in Setter;subst g;exact(Data q xs Call u b ls rt r t Visit Val Enter E Flow). }
unfold semantic_query in Hash;apply orb_true_iff in Hash as[Hash|Dec].
2:{ apply bool_decide_spec in Dec;subst g;exact(Decode q xs Call u b ls rt r t Visit Val Enter E Flow). }
apply bool_decide_spec in Hash;subst g.
exact(dispatch_hash_invocation_frame start en u t q xs b ls rt r M Base Root Visit Call Enter E Flow
(word_points_to addr initial) ltac:(intros a Eq;change(a=addr)in Eq;subst;exact Floor) Val).
- intros q u g xs b ls rt Visit Call Class Enter;pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All.
unfold spatial_without_setter in Class;apply andb_true_iff in Class as[Class NoHash].
destruct(account_data_split _ Class)as[Eq|[Eq|Other]].
+ subst g;assert(G:global_word start(strlit "empty_trie_root")).
{ change(global_word s0(strlit "empty_trie_root"));eapply(install_word _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]. }
exact(account_constructor_writes start u q xs b ls rt addr M Base G All Call Enter Floor).
+ subst g;destruct(reached_storage_key_range start M Base (initialized_sk_range _ _ D) q u All)as(buf & Buf & End).
destruct Enter as(vs & A & L & Tick);pose proof(path_code _ _ C _ _ Visit)as Cu.
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
exact(storage_key_reached_writes (set_locals ls(dec_clock u))buf addr Cu Buf ltac:(lia)).
+ unfold account_remaining in Other;apply existsb_exists in Other as(z & In & Eq);apply bool_decide_spec in Eq;subst z.
destruct In as[<-|[<-|[<-|[<-|[]]]]].
* discriminate NoHash.
* discriminate NoHash.
* discriminate NoHash.
* exact(initialized_nibble_writes input ctxt s0 k _ _ _ _ _ _ _ addr D Root Visit Call Enter Floor).
Qed.
End Qze07.

Module Qze08.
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
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaaf.
Import Qzcf7 Qzcf8 Qzcf9 Qzab0.
Import Qzab4 Qzab3 Qz378.
Import Qzcfa.
Import Qzd05 Qz8b1 Qz8b5 Qzd0e Qze07 Qz3d2.
Theorem dispatch_message_store_away {F}(en s:state 64 F) ev msg addr a e dst value:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->
(forall i,List.In i [104;112;120;168] ->addr<>(msg+n2w i)%w) ->
reached dispatch_body en(Store a e)s ->dispatch_message_write(Store a e)=true ->
eval s a=Some(ValWord dst) ->eval s e=Some value ->misses_words addr dst(flatten value).
Proof.
intros C Ev D Cell Away At Mark Dest Value.
pose proof(dispatch_message_store_argument en s ev msg (Store a e) C Ev D Cell At Mark) as M.
destruct(scoped_stores_scalar dispatch_message_write dispatch_member dispatch_writer_exclusion dispatch_body
FEMPTY dispatch_message_shapes en s a e C ltac:(intros k sh Bad;discriminate Bad) At Mark value Value) as(w & ->).
destruct(dispatch_message_offset a e Mark) as(i & In & ->).
rewrite(increment_eval s _ msg _ M) in Dest;injection Dest as <-;split;[|exact Logic.I].
exact(Away i In).
Qed.
Lemma direct_dispatch_away {F}(en s t:state 64 F) ev msg addr a e r:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->(forall i,List.In i [104;112;120;168] ->addr<>(msg+n2w i)%w) ->(forall i,i<=192 ->addr<>(ev+n2w i)%w) ->
reached dispatch_body en(Store a e)s ->dispatch_direct a e=true ->evaluate(Store a e,s)=(r,t) ->
memory t addr=memory s addr.
Proof.
intros M Ev Cells V Away Below At Q E;pose proof(proj1 M) as C.
assert(Sep:forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)).
{ intros dst v Dest Val;unfold dispatch_direct in Q;apply Bool.orb_true_iff in Q as[Message|Frame].
+ apply(dispatch_message_store_away en s ev msg addr a e dst v C Ev);try assumption.
rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity.
+ destruct(scoped_stores_scalar dispatch_frame_write dispatch_member dispatch_frame_nested dispatch_body FEMPTY dispatch_frame_shapes
en s a e C ltac:(intros k sh Bad;discriminate Bad) At Frame v Val) as(w & ->).
destruct(dispatch_frame_offset a e Frame) as(i & Inside & ->).
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C dispatch_keeps_ev At))as G.
change(eval s(gas_addr(strlit "ev")i)=Some(ValWord dst))in Dest;
rewrite(gas_address_eval s _ ev i (eq_trans G Ev)) in Dest;injection Dest as <-;split;[|exact Logic.I].
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
apply Below;lia. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| | ]|]eqn:A in E;try solve[injection E as <- <-;reflexivity].
destruct(eval s e)as[v|]eqn:Val in E;[|injection E as <- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as <- <-;[|reflexivity].
exact(misses_words_sound _ _ _ _ _ _ (Sep dst v A Val) Put).
Qed.
End Qze08.

Module Qze09.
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
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaaf.
Import Qzcf7 Qzcf8 Qzcf9 Qzab0.
Import Qzab4 Qzab3 Qz378.
Import Qzcfa.
Import Qzd05 Qz8b1 Qz8b5 Qzd0e Qze07 Qz3d2.
Import Qze08.

Import asm.
Import Qzdc9 Qz64 Qz1c6.
Import panLang.
Definition delegation_arm:=match delegation_guard_tail with Seq(If _ p _) _=>p|_=>panLang.Skip end.
Definition after_delegation_test:=match delegation_guard_tail with Seq _ p=>p|_=>panLang.Skip end.
Definition delegation_test:exp 64:=Cmp asm.NotEqual(Var Local(strlit "da"))(Const(n2w 0)).
Example delegation_tail_shape:delegation_guard_tail=Seq(If delegation_test delegation_arm panLang.Skip)after_delegation_test.
Proof. reflexivity. Qed.
Definition dispatch_final_leaf(p:prog 64):=pure_statement p ||match p with Store a e=>dispatch_direct a e|_=>false end.
Example dispatch_final_check:invariant_check dispatch_final_leaf (fun f=>bool_decide(f=strlit "compute_jumpdests")) after_delegation_test=true.
Proof. vm_compute;reflexivity. Qed.
End Qze09.

Module Qze0a.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz54 Qz82 Qz55 Qz56 Qz81 Qz3 Qz5.
Open Scope N_scope.
Import Qze1.
Import Qz64e.
Import Ast.
Import Qz64f Qz318.
Import string.
Import Qz650 Qz652 Qz629.
Import Qz649 Qz31e Qz31f Qz651 Qz1.
Import Qz655 Qz3b8 Qz32b Qz1e.
Import asm.
Import Qz67a Qz656.
Import Qz67b Qz657 Qz54.
Import Qz67c Qz14a Qz55.
Import Qz67e Qz650 Qz64f Qz651 Qz14b Qz629 Qz627.
Import Qz151 Qz56f Qz67f Qz152 Qz591 Qz67 Qz184 Qz14e Qz189 Qz4a Qz62d Qz67d Qz47.
Import lemmas.
Import Qz158.
Import Qz149 Qzd3 Qz4f5.
Local Abbreviation has_body := (function_body guestFn_htab_has).
Local Abbreviation find_body := (function_body guestFn_htab_find_leaf).
Local Opaque evaluate guest_table.






Lemma warm_lookup_data_frame {F}:@preserves_data F (function_body guestFn_is_warm_address).
Proof. apply(arithmetic_read_only_sound _ (arithmetic_reader_sound 3));vm_compute;reflexivity. Qed.
End Qze0a.

Module Qze0b.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1e Qz3 Qz5 Qz81 Qz18 Qz5ff Qz382 Qze1 Qz1 Qz5d5 Qz330 Qz316 Qz323 Qz6ce Qzd4 Qz378 Qz62d Qz2e0 Qz6f8 Qz6f9 Qz631 Qz629 Qz6fd Qz628.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz6fe Qz873 Qz874 Qz64a Qz648 Qz4f Qz4a Qz159 Qz875 Qze3 Qz890.
Import SourceSemantics.
Import Qz895 Qz897 Qz898 Qz381 Qz1da Qz3b5 Qz3b1 Qz64e Qz54 Qz23 Qz450 Qzde.
Import Qzd74 Qzd75 Qzd77 Qz8b2 Qz4a2 Qz899 Qz3b4.
Local Opaque guestAst.
Import Qz2ac Qz899 Qzcf0.
Import Qzd78 Qzdbd Qzdbe Qzdbf Qzdc0 Qz3d2 Qz4e8 Qz618 Qz17a Qz31e Qz8b1 Qzdc1 Qz321 Qz55 Qzdc2 Qz8b5 Qz8b4 Qz1b3 Qz3dc Qz8af Qz36d Qz54 Qz3de Qzaa2 Qz621.
Import Qzac9 Qz8e5.
Import Qzace Qz6a5 Qz6a4 Qz184 Qz159 Qz63 Qz8c9 Qzdc3 Qz4a.
Import alignment.
Import Qzdc4.
Import Qzdc5 Qzdc6 Qz621 Qzd77 Qzc0 Qzc3.
Import lemmas.
Import asm.
Import panLang.
Import Qzdc7 Qz323 Qzef Qz173 Qz44a Qz318 Qz31e Qz149.
Import Qz4d Qz67 Qzdc8 Qz8c4 Qz8cc.
Local Opaque guestAst guest_table evaluate.
Import Qz906.
Import Qze0 Qzb6 Qz54.
Import Qze09 Qzaa3 Qz9a6 Qz679 Qz1c Qz4f Qz159 Qzfd Qz9d Qz16a.
Import Qze0a Qz184 Qz158 Qz18e Qz4f5 Qz8c Qz55.

Definition cold_access_tail:=local_tail dispatch_copy_rest.
Definition after_warming:=match cold_access_tail with Seq _ p=>p|_=>Skip end.
Definition fee_for (n:N):prog 64:=Call(Some(None,None))(strlit "charge_gas")[Const(n2w n)].
Definition delegated_warm:=Call(Some(None,None))(strlit "warm_address")[Var Local(strlit "daddr")]:prog 64.
Definition warm_test:exp 64:=Cmp asm.NotEqual(Var Local(strlit "warm"))(Const(n2w 0)).
Example cold_access_shape:dispatch_copy_rest=DecCall(strlit "warm")One(strlit "is_warm_address")[Var Local(strlit "daddr")]cold_access_tail /\
cold_access_tail=Seq(If warm_test (fee_for 100)(Seq(fee_for 3000)delegated_warm))after_warming.
Proof. split;reflexivity. Qed.
End Qze0b.

Module Qze0c.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1e Qz3 Qz5 Qz81 Qz18 Qz5ff Qz382 Qze1 Qz1 Qz5d5 Qz330 Qz316 Qz323 Qz6ce Qzd4 Qz378 Qz62d Qz2e0 Qz6f8 Qz6f9 Qz631 Qz629 Qz6fd Qz628.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz6fe Qz873 Qz874 Qz64a Qz648 Qz4f Qz4a Qz159 Qz875 Qze3 Qz890.
Import SourceSemantics.
Import Qz895 Qz897 Qz898 Qz381 Qz1da Qz3b5 Qz3b1 Qz64e Qz54 Qz23 Qz450 Qzde.
Import Qzd74 Qzd75 Qzd77 Qz8b2 Qz4a2 Qz899 Qz3b4.
Local Opaque guestAst.
Import Qz2ac Qz899 Qzcf0.
Import Qzd78 Qzdbd Qzdbe Qzdbf Qzdc0 Qz3d2 Qz4e8 Qz618 Qz17a Qz31e Qz8b1 Qzdc1 Qz321 Qz55 Qzdc2 Qz8b5 Qz8b4 Qz1b3 Qz3dc Qz8af Qz36d Qz54 Qz3de Qzaa2 Qz621.
Import Qzac9 Qz8e5.
Import Qzace Qz6a5 Qz6a4 Qz184 Qz159 Qz63 Qz8c9 Qzdc3 Qz4a.
Import alignment.
Import Qzdc4.
Import Qzdc5 Qzdc6 Qz621 Qzd77 Qzc0 Qzc3.
Import lemmas.
Import asm.
Import panLang.
Import Qzdc7 Qz323 Qzef Qz173 Qz44a Qz318 Qz31e Qz149.
Import Qz4d Qz67 Qzdc8 Qz8c4 Qz8cc.
Local Opaque guestAst guest_table evaluate.
Import Qz906.
Import Qze0 Qzb6 Qz54.
Import Qze09 Qzaa3 Qz9a6 Qz679 Qz1c Qz4f Qz159 Qzfd Qz9d Qz16a.
Import Qze0a Qz184 Qz158 Qz18e Qz4f5 Qz8c Qz55.

Import Qz515 Qze0b Qz6a5 Qz676 Qz5b2 Qz5b0 Qz1c6 Qzd3 Qz149.
Definition warm_mark_args:list(exp 64):=[frame_slot 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.


Import Qzd66 Qzdf2 Qzd65 Qz5ad Qzc06 Qz8c5 Qz662 Qz670.
Lemma warm_message_setter_view {F}(s t:state 64 F) child tab key:
mapped s ->has_word s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->evaluate(delegated_warm,s)=(None,t) ->
exists setter_entry fin rv,
state_frame setter_entry=state_frame s /\state_frame t=state_frame fin /\locals t=locals s /\
has_word setter_entry(strlit "t")tab /\has_word setter_entry(strlit "key")key /\
has_word setter_entry(strlit "value")(n2w 1) /\
evaluate(function_body guestFn_htab_set,setter_entry)=(Some(panSem.Return rv),fin).
Proof.
intros M K Ev (D & Slot) Run.
destruct(returning_local_call s t None _ _ Run)as(b & ls & sh & ret & z & (vs & Args & Look & _) & Call & Outer & Names).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
change(evaluate(Seq warm_mark (panLang.Return(Const(n2w 0))),entry)=(Some(panSem.Return ret),z))in Call;destruct(returning_sequence warm_mark _ entry z ret eq_refl Call)as(mid & Write & End).
assert(EndFrame:state_frame z=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call entry mid None _ _ Write)as(pc & l & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval entry)[frame_slot 168;Var Local(strlit "addr");Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read entry child 168 tab Ev D Slot)in Read.
change(eval entry(Var Local(strlit "addr")))with(Some(ValWord key))in Read;injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code entry)with(code s)in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(setter_entry:=st)in * end.
exists setter_entry,fin,rv.
split;[reflexivity|split;[now rewrite Outer,EndFrame,Inner|split;[exact Names|]]].
exact(conj eq_refl(conj eq_refl(conj eq_refl SetCall))).
Qed.

Theorem warm_message_table {F}(s t:state 64 F)child tab key bs tx msg fence first owns:
mapped s ->has_word s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->gas_cell s msg 152=Word tab ->message_tables_owning s bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(delegated_warm,s)=(None,t) ->locals t=locals s /\message_tables_owning t bs tx msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M K Ev Slot MsgSlot G Bs Tx Fam Fit Q Run.
destruct(warm_message_setter_view s t child tab key M K Ev Slot Run)
as(setter_entry & fin & rv & Input & Output & Names & Table & Key & Value & SetCall).
assert(Gs:message_tables_owning setter_entry bs tx msg fence first owns).
{ change(message_tables_owning(state_frame setter_entry)bs tx msg fence first owns);rewrite Input;exact G. }
assert(Ms:mapped setter_entry).
{ change(mapped(state_frame setter_entry));rewrite Input;exact M. }
assert(SlotS:gas_cell setter_entry msg 152=Word tab).
{ change(gas_cell(state_frame setter_entry)msg 152=Word tab);rewrite Input;exact MsgSlot. }
set(row:=Build_record_table 152 20 24 4).
destruct(owned_message_record_set setter_entry fin bs tx msg fence first owns warm_fields row tab key (n2w 1) rv
Bs Tx Fam Gs (or_introl eq_refl) SlotS Ms Table Key Value Fit Q SetCall)as(Group & Keep).
split;[exact Names|split].
- change(message_tables_owning(state_frame t)bs tx msg fence first owns);rewrite Output;exact Group.
- intros b len a O C;change(memory(state_frame t)a=memory(state_frame s)a).
rewrite Output,<-Input;exact(Keep b len a O C).
Qed.
End Qze0c.

Module Qze0d.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1e Qz3 Qz5 Qz81 Qz18 Qz5ff Qz382 Qze1 Qz1 Qz5d5 Qz330 Qz316 Qz323 Qz6ce Qzd4 Qz378 Qz62d Qz2e0 Qz6f8 Qz6f9 Qz631 Qz629 Qz6fd Qz628.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz6fe Qz873 Qz874 Qz64a Qz648 Qz4f Qz4a Qz159 Qz875 Qze3 Qz890.
Import SourceSemantics.
Import Qz895 Qz897 Qz898 Qz381 Qz1da Qz3b5 Qz3b1 Qz64e Qz54 Qz23 Qz450 Qzde.
Import Qzd74 Qzd75 Qzd77 Qz8b2 Qz4a2 Qz899 Qz3b4.
Local Opaque guestAst.
Import Qz2ac Qz899 Qzcf0.
Import Qzd78 Qzdbd Qzdbe Qzdbf Qzdc0 Qz3d2 Qz4e8 Qz618 Qz17a Qz31e Qz8b1 Qzdc1 Qz321 Qz55 Qzdc2 Qz8b5 Qz8b4 Qz1b3 Qz3dc Qz8af Qz36d Qz54 Qz3de Qzaa2 Qz621.
Import Qzac9 Qz8e5.
Import Qzace Qz6a5 Qz6a4 Qz184 Qz159 Qz63 Qz8c9 Qzdc3 Qz4a.
Import alignment.
Import Qzdc4.
Import Qzdc5 Qzdc6 Qz621 Qzd77 Qzc0 Qzc3.
Import lemmas.
Import asm.
Import panLang.
Import Qzdc7 Qz323 Qzef Qz173 Qz44a Qz318 Qz31e Qz149.
Import Qz4d Qz67 Qzdc8 Qz8c4 Qz8cc.
Local Opaque guestAst guest_table evaluate.
Import Qz906.
Import Qze0 Qzb6 Qz54.
Import Qze09 Qzaa3 Qz9a6 Qz679 Qz1c Qz4f Qz159 Qzfd Qz9d Qz16a.
Example delegation_alloc_shape:delegation_arm=dispatch_alloc. Proof. reflexivity. Qed.

Lemma delegation_copy_frame {F}(s t:state 64 F) dst:
mapped s ->has_word s(strlit "daddr")dst ->w2n dst+20<=dimword 64 ->evaluate(dispatch_copy,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\unchanged_around_bytes s t (w2n dst) 20.
Proof.
intros M Key Room Run;destruct(returning_local_call s t None _ _ Run)as(b & ls & rt & ret & z & (vs & Args & Look & _) & Body & Frame & Loc).
cbn [dispatch_copy_args extra.OPT_MMAP eval] in Args;rewrite Key in Args;destruct(FLOOKUP(locals s)(strlit "da"))as[v|]in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite(proj1 M),(proj2 scan_code_lookup)in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(copied_range en z dst 20 ret eq_refl eq_refl ltac:(reflexivity) Room Body)as Cells;pose proof(memcpy_globals en z _ (proj1 M) Body)as Globals end.
split;[exact Loc|split;[change(globals(state_frame t)=globals s);rewrite Frame;exact Globals|]].
intros a Away;change(memory(state_frame t)a=memory s a);rewrite Frame;exact(Cells a Away).
Qed.
End Qze0d.

Module Qze0e.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1e Qz3 Qz5 Qz81 Qz18 Qz5ff Qz382 Qze1 Qz1 Qz5d5 Qz330 Qz316 Qz323 Qz6ce Qzd4 Qz378 Qz62d Qz2e0 Qz6f8 Qz6f9 Qz631 Qz629 Qz6fd Qz628.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz6fe Qz873 Qz874 Qz64a Qz648 Qz4f Qz4a Qz159 Qz875 Qze3 Qz890.
Import SourceSemantics.
Import Qz895 Qz897 Qz898 Qz381 Qz1da Qz3b5 Qz3b1 Qz64e Qz54 Qz23 Qz450 Qzde.
Import Qzd74 Qzd75 Qzd77 Qz8b2 Qz4a2 Qz899 Qz3b4.
Local Opaque guestAst.
Import Qz2ac Qz899 Qzcf0.
Import Qzd78 Qzdbd Qzdbe Qzdbf Qzdc0 Qz3d2 Qz4e8 Qz618 Qz17a Qz31e Qz8b1 Qzdc1 Qz321 Qz55 Qzdc2 Qz8b5 Qz8b4 Qz1b3 Qz3dc Qz8af Qz36d Qz54 Qz3de Qzaa2 Qz621.
Import Qzac9 Qz8e5.
Import Qzace Qz6a5 Qz6a4 Qz184 Qz159 Qz63 Qz8c9 Qzdc3 Qz4a.
Import alignment.
Import Qzdc4.
Import Qzdc5 Qzdc6 Qz621 Qzd77 Qzc0 Qzc3.
Import lemmas.
Import asm.
Import panLang.
Import Qzdc7 Qz323 Qzef Qz173 Qz44a Qz318 Qz31e Qz149.
Import Qz4d Qz67 Qzdc8 Qz8c4 Qz8cc.
Local Opaque guestAst guest_table evaluate.
Import Qz906.
Import Qze0 Qzb6 Qz54.
Import Qze09 Qzaa3 Qz9a6 Qz679 Qz1c Qz4f Qz159 Qzfd Qz9d Qz16a.
Import Qze0a Qz184 Qz158 Qz18e Qz4f5 Qz8c Qz55.

Import Qze0b Qz47a Qz49b Qz714 Qz491 Qze05 Qz48e Qze00.
Lemma clean_dispatch_statement {F} p:evm_error_free dispatch_nonfee p=true ->@avoids_evm_error F p.
Proof. exact(evm_error_free_sound dispatch_nonfee (@no_dispatch_nonfee_error F) p). Qed.
Import Qz48b.
Lemma unary_exception {F}(s t:state 64 F)f name arg w body tag err:
FLOOKUP(code s)f=Some([(name,One)],(body,One)) ->eval s arg=Some(ValWord w) ->
evaluate(unary_statement f arg,s)=(Some(Exception tag err),t) ->
exists last,evaluate(body,unary_entry s name w)=(Some(Exception tag err),last) /\memory t=memory last.
Proof.
intros Fn A E;rewrite evaluate_eqn in E;cbn[unary_statement evaluate_body extra.OPT_MMAP]in E;rewrite A in E;cbn[option.OPTION_BIND Basics.compose]in E.
unfold lookup_code in E;rewrite Fn in E;destruct(_ && _)%bool in E;[|discriminate].
destruct(clock s=?0)in E;[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]last]eqn:B;[destruct r|];try discriminate E.
- destruct(negb _)in E;discriminate E.
- injection E as -> -> <-;exists last;split;reflexivity.
Qed.
End Qze0e.

Module Qze0f.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1e Qz3 Qz5 Qz81 Qz18 Qz5ff Qz382 Qze1 Qz1 Qz5d5 Qz330 Qz316 Qz323 Qz6ce Qzd4 Qz378 Qz62d Qz2e0 Qz6f8 Qz6f9 Qz631 Qz629 Qz6fd Qz628.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz6fe Qz873 Qz874 Qz64a Qz648 Qz4f Qz4a Qz159 Qz875 Qze3 Qz890.
Import SourceSemantics.
Import Qz895 Qz897 Qz898 Qz381 Qz1da Qz3b5 Qz3b1 Qz64e Qz54 Qz23 Qz450 Qzde.
Import Qzd74 Qzd75 Qzd77 Qz8b2 Qz4a2 Qz899 Qz3b4.
Local Opaque guestAst.
Import Qz2ac Qz899 Qzcf0.
Import Qzd78 Qzdbd Qzdbe Qzdbf Qzdc0 Qz3d2 Qz4e8 Qz618 Qz17a Qz31e Qz8b1 Qzdc1 Qz321 Qz55 Qzdc2 Qz8b5 Qz8b4 Qz1b3 Qz3dc Qz8af Qz36d Qz54 Qz3de Qzaa2 Qz621.
Import Qzac9 Qz8e5.
Import Qzace Qz6a5 Qz6a4 Qz184 Qz159 Qz63 Qz8c9 Qzdc3 Qz4a.
Import alignment.
Import Qzdc4.
Import Qzdc5 Qzdc6 Qz621 Qzd77 Qzc0 Qzc3.
Import lemmas.
Import asm.
Import panLang.
Import Qzdc7 Qz323 Qzef Qz173 Qz44a Qz318 Qz31e Qz149.
Import Qz4d Qz67 Qzdc8 Qz8c4 Qz8cc.
Local Opaque guestAst guest_table evaluate.
Import Qz906.
Import Qze0 Qzb6 Qz54.
Import Qze09 Qzaa3 Qz9a6 Qz679 Qz1c Qz4f Qz159 Qzfd Qz9d Qz16a.


Import Qzdc9 Qze0d Qze0e Qze00 Qze05 Qz48e Qz714.
Lemma raised_after_nonfee {F} p q(s t:state 64 F)err:
code s=guest_table ->@avoids_evm_error F p ->evaluate(Seq p q,s)=(Some(Exception(strlit "EvmErr")err),t) ->
exists mid,evaluate(p,s)=(None,mid) /\evaluate(q,mid)=(Some(Exception(strlit "EvmErr")err),t).
Proof.
intros C Safe E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]mid]eqn:Run;[injection E as -> <-;exfalso;exact(Safe _ _ _ C Run)|exists mid;auto].
Qed.


Lemma raised_delegation_choice {F} root (start s t:state 64 F)err:
reached root start delegation_guard_tail s ->code s=guest_table ->
evaluate(delegation_guard_tail,s)=(Some(Exception(strlit "EvmErr")err),t) ->
reached root start delegation_arm s /\ evaluate(delegation_arm,s)=(Some(Exception(strlit "EvmErr")err),t).
Proof.
intros Site C Run;rewrite delegation_tail_shape in Site,Run.
pose proof(raise_before_suffix _ _ s t err C (clean_dispatch_statement after_delegation_test eq_refl) Run)as Branch.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval s delegation_test)as[[[w]| |]|]eqn:G;try discriminate Branch.
pose proof(branch_run delegation_test delegation_arm panLang.Skip s w G)as B.
destruct(negb _)eqn:Which in Branch,B;[split;[eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|exact B]|exact Branch]|rewrite evaluate_eqn in Branch;discriminate].
Qed.
End Qze0f.

Module Qze10.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1e Qz3 Qz5 Qz81 Qz18 Qz5ff Qz382 Qze1 Qz1 Qz5d5 Qz330 Qz316 Qz323 Qz6ce Qzd4 Qz378 Qz62d Qz2e0 Qz6f8 Qz6f9 Qz631 Qz629 Qz6fd Qz628.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz6fe Qz873 Qz874 Qz64a Qz648 Qz4f Qz4a Qz159 Qz875 Qze3 Qz890.
Import SourceSemantics.
Import Qz895 Qz897 Qz898 Qz381 Qz1da Qz3b5 Qz3b1 Qz64e Qz54 Qz23 Qz450 Qzde.
Import Qzd74 Qzd75 Qzd77 Qz8b2 Qz4a2 Qz899 Qz3b4.
Local Opaque guestAst.
Import Qz2ac Qz899 Qzcf0.
Import Qzd78 Qzdbd Qzdbe Qzdbf Qzdc0 Qz3d2 Qz4e8 Qz618 Qz17a Qz31e Qz8b1 Qzdc1 Qz321 Qz55 Qzdc2 Qz8b5 Qz8b4 Qz1b3 Qz3dc Qz8af Qz36d Qz54 Qz3de Qzaa2 Qz621.
Import Qzac9 Qz8e5.
Import Qzace Qz6a5 Qz6a4 Qz184 Qz159 Qz63 Qz8c9 Qzdc3 Qz4a.
Import alignment.
Import Qzdc4.
Import Qzdc5 Qzdc6 Qz621 Qzd77 Qzc0 Qzc3.
Import lemmas.
Import asm.
Import panLang.
Import Qzdc7 Qz323 Qzef Qz173 Qz44a Qz318 Qz31e Qz149.
Import Qz4d Qz67 Qzdc8 Qz8c4 Qz8cc.
Local Opaque guestAst guest_table evaluate.
Import Qz906.
Import Qze0 Qzb6 Qz54.
Import Qze09 Qzaa3 Qz9a6 Qz679 Qz1c Qz4f Qz159 Qzfd Qz9d Qz16a.
Import Qze0d Qze0f Qze00 Qze05 Qz48f Qze0e Qzd62 Qzd66.
Definition delegation_outcome(err:option(v 64)):=match err with Some e=>Some(Exception(strlit "EvmErr")e)|None=>None end.
Lemma finished_delegation_bind {F} root(start s t:state 64 F) k sh f args q err:
code s=guest_table ->@callee_avoids F f ->reached root start (DecCall k sh f args q)s ->
evaluate(DecCall k sh f args q,s)=(delegation_outcome err,t) ->
exists vs b ls rt val z last,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\reached root start q(set_var k val(set_locals(locals s)z)) /\
evaluate(q,set_var k val(set_locals(locals s)z))=(delegation_outcome err,last) /\state_frame t=state_frame last.
Proof.
intros C Safe R E;destruct err as[e|].
- destruct(error_after_clean_bind _ _ _ _ _ _ _ _ _ _ C Safe R E)as(vs & b & ls & rt & v0 & z & last & Args & Look & _ & Run & Site & End & Exit).
exists vs,b,ls,rt,v0,z,last;auto 7.
- destruct(binding_exit_view _ _ _ _ _ _ _ _ _ R E)as(vs & b & ls & rt & v0 & z & last & Args & Look & _ & Run & _ & Site & End & ->).
exists vs,b,ls,rt,v0,z,last;repeat first[split;[assumption|]|assumption|reflexivity].
Qed.
Definition delegation_copy_observation {F}(gate copied:state 64 F)hp stop:=
heap_ptr_at gate hp /\globals copied=globals gate |+(strlit "heap_ptr",ValWord stop) /\unchanged_around_bytes gate copied (w2n hp)20.
Theorem delegated_buffer_tables {F} (gate after:state 64 F) err bs tx msg fence first owns:
mapped gate ->message_tables_owning gate bs tx msg fence first owns ->evaluate(delegation_arm,gate)=(delegation_outcome err,after) ->
exists hp stop copied last,reached delegation_arm gate dispatch_copy_rest copied /\evaluate(dispatch_copy_rest,copied)=(delegation_outcome err,last) /\
state_frame after=state_frame last /\has_word copied(strlit "daddr")hp /\(aligned 3 hp /\w2n hp+24<=w2n stop /\delegation_copy_observation gate copied hp stop) /\
message_tables_owning copied bs tx msg fence first(add_interval owns hp stop).
Proof.
intros Mg G Run;pose proof(reached_root delegation_arm gate)as Visit;rewrite delegation_alloc_shape in Visit,Run;unfold dispatch_alloc in Visit,Run.
pose proof G as(hp & old & fresh & warm & Ptr & Al & Bound & _).
destruct(finished_delegation_bind _ _ _ _ _ _ _ _ _ err (proj1 Mg)(no_dispatch_nonfee_error (strlit "alloc")eq_refl)Visit Run)
as(vs & b & ls & rt & val & z & last & Args & Look & Alloc & Site & Body & Exit).
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 Mg),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 24) val (proj1 Mg) eq_refl Alloc)as(p & H & Room & Limit & -> & Mem & Gl)end.
change(heap_ptr_at gate p)in H;unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
specialize(Room Bound);change(w2n hp+24<=w2n(heap_next hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Mb:mapped before)by(exact(mapped_preserved _ _ _ _ Alloc Mg)).
assert(CopyTail:exists copied,evaluate(dispatch_copy,before)=(None,copied) /\evaluate(dispatch_copy_rest,copied)=(delegation_outcome err,last)).
{ destruct err as[e|];[exact(raised_after_nonfee _ _ _ _ e (proj1 Mb)(clean_dispatch_statement dispatch_copy eq_refl)Body)|exact(seq_done _ _ _ _ Body)]. }
destruct CopyTail as(copied & Copy & Tail).
assert(Key:has_word before(strlit "daddr")hp)by(unfold before,has_word;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(delegation_copy_frame before copied hp Mb Key ltac:(pose proof(w2n_lt(heap_next hp(n2w 24)));lia) Copy)as(Names & Globals & Kept).
set(stop:=heap_next hp(n2w 24))in *.
assert(BG:globals copied=globals gate |+(strlit "heap_ptr",ValWord stop))by(exact(eq_trans Globals Gl)).
pose proof(evaluate_invariants _ _ _ _ Alloc)as(D1 & _ & B1 & _);pose proof(evaluate_invariants _ _ _ _ Copy)as(D2 & _ & B2 & _).
assert(Obs:delegation_copy_observation gate copied hp stop).
{ split;[exact Ptr|split;[exact BG|intros a Away;rewrite(Kept a Away);exact(f_equal(fun m=>m a)Mem)]]. }
exists hp,stop,copied,last;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Copy]|split;[exact Tail|split;[exact Exit|split;[unfold has_word;rewrite Names;exact Key|split;[exact(conj Al(conj Room Obs))|]]]]].
apply(reserve_message_buffer gate copied bs tx msg fence first hp stop owns G Ptr).
- unfold heap_ptr_at;rewrite BG,FLOOKUP_UPDATE;reflexivity.
- unfold stop,heap_next;apply aligned_align.
- exact(conj Room Limit).
- rewrite BG,FLOOKUP_UPDATE;reflexivity.
- rewrite BG,FLOOKUP_UPDATE;reflexivity.
- exact(eq_trans D2 D1).
- exact(eq_trans B2 B1).
- intros a Fit;rewrite(Kept a)by(left;exact Fit);exact(f_equal(fun m=>m a)Mem).
Qed.
End Qze10.

Module Qze11.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1e Qz3 Qz5 Qz81 Qz18 Qz5ff Qz382 Qze1 Qz1 Qz5d5 Qz330 Qz316 Qz323 Qz6ce Qzd4 Qz378 Qz62d Qz2e0 Qz6f8 Qz6f9 Qz631 Qz629 Qz6fd Qz628.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz6fe Qz873 Qz874 Qz64a Qz648 Qz4f Qz4a Qz159 Qz875 Qze3 Qz890.
Import SourceSemantics.
Import Qz895 Qz897 Qz898 Qz381 Qz1da Qz3b5 Qz3b1 Qz64e Qz54 Qz23 Qz450 Qzde.
Import Qzd74 Qzd75 Qzd77 Qz8b2 Qz4a2 Qz899 Qz3b4.
Local Opaque guestAst.
Import Qz2ac Qz899 Qzcf0.
Import Qzd78 Qzdbd Qzdbe Qzdbf Qzdc0 Qz3d2 Qz4e8 Qz618 Qz17a Qz31e Qz8b1 Qzdc1 Qz321 Qz55 Qzdc2 Qz8b5 Qz8b4 Qz1b3 Qz3dc Qz8af Qz36d Qz54 Qz3de Qzaa2 Qz621.
Import Qzac9 Qz8e5.
Import Qzace Qz6a5 Qz6a4 Qz184 Qz159 Qz63 Qz8c9 Qzdc3 Qz4a.
Import alignment.
Import Qzdc4.
Import Qzdc5 Qzdc6 Qz621 Qzd77 Qzc0 Qzc3.
Import lemmas.
Import asm.
Import panLang.
Import Qzdc7 Qz323 Qzef Qz173 Qz44a Qz318 Qz31e Qz149.
Import Qz4d Qz67 Qzdc8 Qz8c4 Qz8cc.
Local Opaque guestAst guest_table evaluate.
Import Qz906.
Import Qze0 Qzb6 Qz54.
Import Qze09 Qzaa3 Qz9a6 Qz679 Qz1c Qz4f Qz159 Qzfd Qz9d Qz16a.
Import Qze0a Qz184 Qz158 Qz18e Qz4f5 Qz8c Qz55.

Import Qz515 Qze0b Qz6a5 Qz676 Qz5b2 Qz5b0 Qz1c6 Qzd3 Qz149.
Definition warm_mark_args:list(exp 64):=[frame_slot 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.


Import Qzd66 Qzdf2 Qzd65 Qz5ad Qzc06 Qz8c5 Qz662 Qz670.
Import Qzddc Qze0c Qzde.
Import Qze10.
Definition message_warm_handle {F}(s:state 64 F)child msg:=exists tab,FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) /\
gas_cell s child 168=Word tab /\gas_cell s msg 152=Word tab.
Lemma copied_warm_handle {F}(s t:state 64 F)child bs tx msg fence first owns hp stop:
frame_record child ->message_tables_owning s bs tx msg fence first owns ->message_warm_handle s child msg ->
delegation_copy_observation s t hp stop ->message_warm_handle t child msg.
Proof.
intros Fr (h & old & fresh & warm & H & _ & Hi & _ & _ & _ & MsgLo & Top & _) (tab & Ev & Slot & Field) (Ptr & Gl & Copy).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
exists tab;split;[rewrite Gl,FLOOKUP_UPDATE;exact Ev|split];unfold gas_cell;rewrite Copy;try assumption.
- right;rewrite frame_slot_offset by(pose proof(proj1(proj2 Fr))as Cap;change(w2n child+280<=2965299200)in Cap;change(dimword 64)with 18446744073709551616;lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia.
- left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qze11.

Module Qze12.
Import Qzdfe.
Import Qzd65 Qzddd.
Import Qz150.
Import Qz1da Qz3b5.
Import Qz8f2.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qza9f Qzcda Qz8d7 Qz8cb.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzde0 Qzde8 Qzde9 Qzdeb Qzdec Qzdf1 Qzcca Qz3b7 Qz4a6.
Import Qzdbd Qzdbf Qzdf8 Qzdfb Qzdfc Qz5ff Qzd75 Qz3b1 Qz382 Qz5c0.
Import Qzdf7.
Import Qzddd.
Theorem returning_system_process_group_with_prefix input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->
w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->
exists en mid frame msg te before returned out tx log builder,
reached (function_body guestFn_process_unchecked_system_transaction)sys process_body en /\
evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) /\has_word en(strlit "msg")msg /\empty_message en msg te /\
(storage_key_order bs tx /\w2n sponge_frontier<=w2n bs) /\active_block_transaction_tables en bs pl rows n bo arr tx log builder /\(exists fence first,active_message_tables en bs pl rows n bo arr tx log builder msg fence first) /\system_recipient_inputs en msg bs /\
reached (function_body guestFn_process_unchecked_system_transaction)sys system_incorporate_then_mark before /\
has_word before(strlit "out")out /\state_frame before=state_frame returned /\
exists wrapper entry hp stop,reached (function_body guestFn_process_unchecked_system_transaction)sys system_route wrapper /\
state_frame entry=state_frame wrapper /\reached (function_body guestFn_process_unchecked_system_transaction)sys message_wrapper entry /\
reached message_wrapper entry process_body en /\evaluate(message_wrapper,entry)=(Some(panSem.Return(ValWord out)),returned) /\
active_block_transaction_tables entry bs pl rows n bo arr tx log builder /\table_heap_frame entry en hp stop.
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo.
destruct(returning_system_wrapper_group input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Floor Lo)
as(wrapper & last & msg & tx & log & builder & Site & Wrap & Exit & Time & Msg & Order & G & fence & first & Warm).
pose proof(path_clock_bound _ _ _ _ Site)as Upper;pose proof(evaluate_clock _ _ _ _ Wrap)as End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ At Site)as Root;pose proof(path_mapped _ _ _ _ M Root)as Mw.
destruct(system_message_target start wrapper msg lower M (declaration_base _ _ _ D) Root U P ltac:(lia) Msg)as(ptr & Low & Region & Cell).
destruct(system_message_authorization input ctxt s0 k wrapper msg lower D Root U P ltac:(lia) Msg)as(te & _ & Gap & Sized & Link & Zero).
assert(Empty:empty_message wrapper msg te)by(exact(conj Sized(conj Gap(conj Link Zero)))).
pose proof G as(h0 & o0 & f0 & _ & _ & _ & _ & _ & B0 & _).
pose proof(initialized_system_recipient_inputs input ctxt s0 k wrapper msg lower bs D Root U P ltac:(lia) Msg B0)as Inputs.
pose proof Site as WrapperSite.
rewrite <-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in Site,Wrap.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ Site Wrap)
as(vs & pc & ls & rt & val & returned & post & Args & Look & In & R & Post & Tail & EqF).
cbn[extra.OPT_MMAP eval]in Args;rewrite Msg in Args;injection Args as <-.
pose proof Look as L;unfold lookup_code in Look;rewrite(proj1 Mw),output_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct(shaped_one val(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap ltac:(cbn[extra.OPT_MMAP eval];rewrite Msg;reflexivity) L R))as(out & ->).
lazymatch type of R with evaluate(_,?e)=_=>set(entry:=e)in * end.
assert(G0:active_block_transaction_tables entry bs pl rows n bo arr tx log builder)by exact G.
destruct(active_wrapper_process entry returned msg ptr te bs pl rows n bo arr tx log builder out Mw eq_refl Region Cell Low Empty G0 R)as(en & mid & frame & E & Body & Name & InitMsg & Good & h & stop & Prefix).
assert(WarmE:active_message_tables en bs pl rows n bo arr tx log builder msg fence first)by(exact(frame_message_tables entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix)).
assert(ArgsEn:system_recipient_inputs en msg bs)by(exact(system_recipient_inputs_frame entry en msg bs h stop Inputs Prefix (message_before_frame entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix))).
rewrite system_tail_shape in Post,Tail.
destruct(returning_sequence panLang.Skip _ _ _ _ eq_refl Tail)as(before & Skip & Rest).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as I.
rewrite evaluate_eqn in Skip;injection Skip as <-.
exists en,mid,frame,msg,te,(set_var(strlit "out")(ValWord out)(set_locals(locals wrapper)returned)),returned,out,tx,log,builder.
split;[exact(reached_trans _ _ _ _ _ _ In E)|split;[exact Body|split;[exact Name|split;[exact InitMsg|split;[exact Order|]]]]].
split;[exact Good|split;[exists fence,first;exact WarmE|split;[exact ArgsEn|split;[exact I|split;[apply bind_same|split;[reflexivity|]]]]]].
exists wrapper,entry,h,stop;split;[exact WrapperSite|split;[reflexivity|]].
exact(conj In(conj E(conj R(conj G0 Prefix)))).
Qed.
End Qze12.

Module Qze13.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz3 Qz5 Qz1 Qz2b7 Qzd7a Qzd7b Qz14a Qz18 Qze0 Qz81 Qz54 Qzd7f Qzde Qz8c Qz3de Qz1e Qz2ac Qz378 Qz6f5 Qz23 Qz170.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Definition access_publication_mark(p:prog 64):=match p with
|Seq(Store a _) _ =>match fixed_offset(strlit "e")a with Some n=> n=?168 |None=>false end|_=>false end.
Example frame_new_publication_path:
prefix_target access_publication_mark [strlit "msg"](function_body guestFn_frame_new)=Some after_table_store.
Proof. vm_compute;reflexivity. Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz3 Qz5 Qz1 Qz2b7 Qzd7a Qzd7b Qz14a Qz18 Qze0 Qz81 Qz54 Qzd7f Qzde Qz8c Qz3de Qz1e Qz2ac Qz378 Qz6f5 Qz23 Qz170.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import alignment.
Import lemmas.
Import Parameters.
Import Qzd80 Qz2c4 Qz2c0 Qza1 Qz67 Qz4d Qz4e Qz2b6 Qz1bf Qz4a Qzde Qzdd Qz63 Qz51 Qzd1 Qz50 Qzef Qz68 Qz2c3 Qz40.
Import Qz61d Qz2c2 Qze1 Qz60f Qzd0 Qz5fa Qzd4 Qz76 Qz3de Qzf2.
Local Transparent guest_table.
Import Qzd7e Qzd7b Qzd80 Qzd81.
Theorem heap_message_snapshots input ctxt s0 k s t msg ret hp fp sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1e.entry_call start(function_body guestFn_frame_new)s ->
has_word s(strlit "msg")msg ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n msg+176<=scratchStart ->w2n msg+176<=dimword 64 ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
w2n(load_table(memory s)msg 120)+63<dimword 64 ->
(forall i,i=152 \/i=160 ->w2n(load_table(memory s)msg i)+32<=scratchStart) ->
exists child,ret=ValWord child /\copied_access_handles s msg t child /\saved_table t child 168 264 /\saved_table t child 176 272.
Proof.
intros D start At Msg Pointers Arenas Older Room Run FitCode Tables.
pose proof Pointers as(_ & Fp & Sp);pose proof Arenas as(_ & _ & Floor & Order & Upper & _).
destruct(installed_frame_new_snapshots input ctxt s0 k s t msg ret D At Msg Run)
as(u & e & Site & R & _ & _ & Suffix & Publish).
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Cs:code s=guest_table)by exact(path_code _ _ C _ _ At).
destruct(frame_new_record s t fp sp ret Cs Fp Sp Floor Order Upper Run)
as(child & R' & (Low & Fit & _) & Gap);rewrite R in R';injection R' as <-.
exists e;split;[exact R|].
assert(Map:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
pose proof(installed_frame_words input ctxt s0 k _ _ s (strlit "evm_empty") D At (or_introl eq_refl))as Empty.
assert(Old:w2n msg+176<=w2n fp)by lia.
pose proof(frame_new_preserves_heap s t msg fp sp _ _ _ ret (path_mapped _ _ _ _ Map At) (ex_intro _ hp(ex_intro _ fp(ex_intro _ sp(conj Pointers Arenas)))) Empty Msg Fp Sp Order (or_introl Old) Room
(load_cell_word s msg 120) FitCode (load_cell_word s msg 40)(load_cell_word s msg 48) Run)as Preserved.
assert(Size:scratchEnd<=dimword 64)by(vm_compute;discriminate || reflexivity).
assert(MsgAbove:forall i,i<=160 ->w2n(msg+n2w i)%w<w2n e)by(intros i I;rewrite frame_slot_offset by lia;lia).
assert(Stable:forall i,i<=160 ->load_table(memory u)msg i=load_table(memory s)msg i).
{ intros i I;unfold load_table;rewrite <-(Suffix _ (outside_child_record e (msg+n2w i)%w ltac:(lia) (or_introl (MsgAbove i I)))).
rewrite Preserved by(rewrite frame_slot_offset by lia;lia);reflexivity. }
assert(Sep:forall i,i=152 \/i=160 ->outside_snapshot e(msg+n2w i)%w /\outside_snapshot e(load_table(memory u)msg i+n2w 24)%w).
{ intros i I;assert(i<=160)by lia;split;apply outside_child_record;try lia.
- left;apply MsgAbove;lia.
- rewrite Stable by lia;pose proof(Tables i I)as T;left;rewrite frame_slot_offset by
(unfold scratchStart in T;change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Publish Sep)as(_ & Handles & Pair);split;[unfold copied_access_handles in *;destruct Handles as(A & B);rewrite Stable in A,B by lia;auto|exact Pair].
Qed.
Theorem heap_opened_snapshots input ctxt s0 k s t msg kind ret hp fp sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1e.entry_call start(function_body guestFn_frame_open)s ->
has_word s(strlit "kind")kind ->has_word s(strlit "msg")msg ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n msg+176<=scratchStart ->w2n msg+176<=dimword 64 ->w2n(load_table(memory s)msg 120)+63<dimword 64 ->
(forall i,i=152 \/i=160 ->w2n(load_table(memory s)msg i)+32<=scratchStart) ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
copied_access_handles s msg t child /\saved_table t child 168 264 /\saved_table t child 176 272.
Proof.
intros D start Site Kind Msg Pointers Ordered Older Room Len Tabs Run.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
destruct(installed_frame_words input ctxt s0 k _ _ _ (strlit "ev") D Site ltac:(cbn;auto))as(parent & Ev).
assert(Prev:continuation_word s)by exact(installed_frame_words input ctxt s0 k _ _ _ (strlit "cur_cont") D Site ltac:(cbn;auto)).
destruct(frame_open_link s t parent kind msg ret Ev Prev Kind Msg Run)as(active & record & prev & Ret & Global & _).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(pv & last & Read & Body & ->).
change(FLOOKUP(globals s)(strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as <-.
assert(Tick:=returning_binding_consumes_clock _ _ _ _ _ _ _ _ Body).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & pc & ls & sh & val & u & z & Args & Look & New & Tail & ->).
assert(Arg:vs=[ValWord msg])by(cbn [extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity).
subst vs.
assert(NewSite:reached Qz1e.entry_call start pc(set_locals ls(dec_clock(set_var(strlit "parent")(ValWord parent)s)))).
{ eapply reached_child;[eapply reached_child;[exact Site|eapply dec_run;[exact Ev|reflexivity]]|].
eapply bound_run;exists [ValWord msg];split;[exact Args|split;[exact Look|cbn [set_var set_locals clock]in *;lia]]. }
assert(Fn:FLOOKUP guest_table(strlit "frame_new")=Some([(strlit "msg",One)],(function_body guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;cbn [set_var set_locals code]in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of New with evaluate(_,?a)=_=>set(entry:=a)in New end.
destruct(heap_message_snapshots input ctxt s0 k entry u msg val hp fp sp D NewSite eq_refl Pointers Ordered Older Room New Len Tabs)
as(e & -> & Handles & A & B).
destruct(frame_new_cells_and_order entry u _ Ms New)as(e' & [= <-] & Arena & Cells).
lazymatch type of Tail with evaluate(_,?a)=_=>set(v:=a)in Tail end.
assert(Ch:has_word v(strlit "child")e)by(unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(RetE:=returns_binding_sound _ _ checked_open_return v z e ret Ch Tail).
rewrite RetE in Ret;injection Ret as <-.
assert(Cv:code v=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New)(proj1 Ms)).
assert(Av:guest_arenas v)by exact(frame_new_keeps_arenas entry u _ Ms (ex_intro _ hp(ex_intro _ fp(ex_intro _ sp(conj Pointers Ordered)))) New Logic.I).
assert(Pv:continuation_word v)by exact(continuation_word_preserved _ entry u _ Prev New).
assert(P:has_word v(strlit "parent")parent /\has_word v(strlit "kind")kind /\has_word v(strlit "msg")msg)
by(unfold v,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct P as(P & K & M).
destruct(continuation_record_writes v z e parent kind msg ret Cv Arena Pv P Ch K M Tail)as(rec & Cur & Gap & Keep).
destruct(frame_open_tail_record_floor v z e parent kind msg ret Cv Av Arena Pv P Ch K M Tail)as(rec' & Cur' & Floor);rewrite Cur in Cur';injection Cur' as <-.
destruct Handles as(Addr & Stor).
change(load_table(memory v)e 168=load_table(memory s)msg 152)in Addr.
change(load_table(memory v)e 176=load_table(memory s)msg 160)in Stor.
assert(Dom:memaddrs z=memaddrs v)by exact(proj1(evaluate_invariants _ _ _ _ Tail)).
destruct(record_frames_snapshot v z e rec _ 168 264 (proj1 Cells) Gap Floor ltac:(lia) ltac:(lia) (Tabs _ (or_introl eq_refl)) Addr A Dom Keep)as(Addr' & A').
destruct(record_frames_snapshot v z e rec _ 176 272 (proj1 Cells) Gap Floor ltac:(lia) ltac:(lia) (Tabs _ (or_intror eq_refl)) Stor B Dom Keep)as(Stor' & B').
exists e;exact(conj RetE(conj Global(conj(conj Addr' Stor')(conj A' B')))).
Qed.
End Qze13.

Module Qze14.
Import Base Classical.
Import words alignment.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz1e Qz3 Qz5 Qz81 Qze1 Qz2ac Qz18 Qz23 Qz450 Qz3de Qz2ea Qz771 Qz89b Qz8ae Qz5d5 Qz330 Qz63 Qz2e0 Qz897 Qz899 Qz3b4 Qz3da Qz49e Qz2c2 Qzd4 Qz32b Qz3b5 Qz896 Qz1 Qz4a Qz1da Qzef Qz3b6 Qz3dc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzde Qz2c4.
Import Qz8af Qz6f5.
Import Qze11 Qze13 Qzdbc Qzd7b Qzdbd.
Theorem opened_message_warm_handle input ctxt s0 k x ls rt t child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start root_open x ->
Qz81.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)] frame_open_body ls rt ->
evaluate(frame_open_body,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->forall msg tab,w2n msg+176<=scratchStart ->has_word x(strlit "msg")msg ->gas_cell x msg 152=Word tab ->
(forall i,i=152 \/i=160 ->w2n(load_table(memory x)msg i)+32<=scratchStart) ->
message_warm_handle t child msg.
Proof.
intros D start U P Site Enter Run Time msg tab Sized Mx Slot Tabs.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
set(en:=set_locals ls(dec_clock x)) in *.
assert(Visit:reached Qz1e.entry_call start frame_open_body en).
{ eapply reached_child;[exact Site|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
assert(Me:=path_mapped _ _ _ _ M Visit).
pose proof(opening_uses_clock en t _ Run)as Strict.
pose proof(opening_entry_arenas start en (lower+1) M B U P Visit ltac:(lia))as Arena.
assert(Binds:has_word en(strlit "kind")(n2w 0) /\exists msg,has_word x(strlit "msg")msg /\has_word en(strlit "msg")msg).
{ destruct Enter as(vs & Args & Lookup & Tick).
cbn [extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[v|]eqn:V in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Lookup;rewrite(path_code _ _ C _ _ Site),open_decl in Lookup.
destruct(_ && _)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_ & S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(shaped_one v (eq_sym Shape))as[other ->].
unfold en,has_word;cbn [set_locals locals];split;[vm_compute;reflexivity|exists other;split;[exact V|vm_compute;reflexivity]]. }
destruct Binds as(Kind & m & Arg & Msg);unfold has_word in Arg,Mx;rewrite Mx in Arg;injection Arg as <-.
destruct(Arena)as(hp & fp & sp & (Hp & Fp & Sp) & Lo & Hi & Floor & Order & Top & Ah & Af & As_).
pose proof(installed_frame_words input ctxt s0 k Qz1e.entry_call frame_open_body en (strlit "evm_empty") D Visit ltac:(cbn;auto))as Empty.
pose proof(installed_frame_words input ctxt s0 k Qz1e.entry_call frame_open_body en (strlit "cur_cont") D Visit ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k Qz1e.entry_call frame_open_body en (strlit "ev") D Visit ltac:(cbn;auto))as(parent & Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia.
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
set(len:=load_table(memory en)msg 120);pose proof(load_cell_word en msg 120)as L.
pose proof(returned_frame_open_length en t parent msg fp sp len _ Me Ev Msg Fp Sp Order (or_introl Gap) Room L Run)as Fit.
destruct(heap_opened_snapshots input ctxt s0 k en t msg (n2w 0) (ValWord child) hp fp sp D Visit Kind Msg (conj Hp(conj Fp Sp)) (conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_))))))) Sized Room Fit Tabs Run)as(ch & [= <-] & Global & (Addr & _) & _).
destruct(opening_heap_frame en t parent(n2w 0)msg hp fp sp _ Me Empty (conj Hp(conj Fp Sp))
(conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_))))))) (or_introl Gap) Room Fit Ev Cur Kind Msg Run)as(_ & Keep & _).
exists tab;split;[exact Global|split].
- pose proof(load_cell_word t child 168)as Word;rewrite Addr in Word;unfold load_table in Word;change(gas_cell en msg 152=panSem.Word tab)in Slot;unfold gas_cell in Slot;rewrite Slot in Word;exact Word.
- unfold gas_cell;rewrite Keep;[exact Slot|rewrite frame_slot_offset by lia;lia].
Qed.
End Qze14.

Module Qze15.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd70.
Import Qzd62.
Import Qzdf3 Qz5b2 Qzcd5 Qz66f Qz158 Qzc08 Qzc06 Qzd66 Qzdf2.
Import Qzd65.
Lemma message_access_handles {F}(s:state 64 F)bs tx msg fence first owns:
message_tables_owning s bs tx msg fence first owns ->forall i,i=152 \/i=160 ->
exists tab,gas_cell s msg i=Word tab /\w2n tab+88<=scratchStart.
Proof.
intros(hp & old & fresh & warm & H & Al & Hi & _ & _ & _ & _ & _ & _ & _ & _ & _ & Warm & Group & _) i I.
assert(Row:exists row,List.In row message_access_rows /\record_offset row=i)by(destruct I as[->| ->];[exists(Build_record_table 152 20 24 4);split;[now left|reflexivity]|exists(Build_record_table 160 52 56 4);split;[right;now left|reflexivity]]).
destruct Row as(row & R & <-);destruct(row_binding_member _ _ _ _ _ Warm R)as(pre & item & post & Eq & ((Dom & Field) & _)).
assert(Member:List.In item((old++fresh)++warm))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(instance_span s hp item (table_address item) 88 (proj1(proj1 Group item Member)) ltac:(left;auto))as(_ & Fit).
exists(table_address item);split;[exact Field|change(w2n hp<=scratchStart)in Hi;lia].
Qed.
End Qze15.

Module Qze16.
Import Qzddd.
Import Qz159.
Import Qzdbe.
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
Import Qzef Qzde.
Import Qz3b5 Qz896 Qz5fa Qz895 Qze1 Qz8af Qz899 Qze3 Qz23 Qz5d5 Qz330 Qz1da Qz2ea Qz2e0 Qz3b4 Qz54.
Import Parameters SourceSemantics.
Local Opaque guest_table guestAst evaluate.
Import Qzdbd Qz8b2 Qzd76 Qz3b6 Qz3b8 Qz4a6 Qzd4.
Import Qzd64 Qzddb Qzde9 Qz2b5 Qz2ac.
Definition opening_group_key(k:mlstring):=
tail_key_check k 4 [seq_second;seq_second;declaration_tail;declaration_tail] process_body &&
call_global_check k(preserves_key k 10)frame_open_body.
Example opening_group_keys:forallb opening_group_key(map strlit ["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz6f5 Qze14 Qze11 Qze15 Qzd65 Qzd7b.
Lemma active_process_open input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start process_body s ->has_word s(strlit "msg")msg ->empty_message s msg te ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
evaluate(process_body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,reached process_body s process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
(has_word after(strlit "child")frame /\has_word after(strlit "msg")msg) /\opened_child_layout after frame /\captured_frame_packet after frame /\
gas_cell after frame 112=panSem.Word msg /\empty_message after msg te /\active_block_transaction_tables after bs pl rows n bo arr tx log builder /\exists hp,table_heap_frame s after hp hp /\forall fence first,active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->message_warm_handle after frame msg.
Proof.
intros D start Prior Saved Site Msg Fields G Run Time;rename frame into child.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(checked_prefix_path _ _ _ _ process_open_site _ _ _ _ _ (reached_root process_body s) Run)as(b & z & Path & At & _ & E).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ E)as(post & Same & Data);rewrite Run in Same;injection Same as <-.
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & sh & v & mid & last & A & L & Reach & Body & TailSite & Exec).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root;pose proof(path_code _ _ C _ _ Root)as Cb;pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cb open_decl L)as ->.
destruct(shaped_one v (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv & ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Ptr:has_word after(strlit "child")rv)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(checked_return_sound 12(strlit "child") _ (proj2 child_return_checks) after last _ rv Ptr Exec)as Value;injection Value as <-.
assert(Tick:clock b<>0)by(pose proof(returning_binding_consumes_clock _ _ _ _ _ _ _ _ E);lia).
assert(Enter:Qz81.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)] frame_open_body ls sh)by(exists vs;auto).
pose proof(f_equal fst Data:memory t=memory z)as Exit;rewrite(bind_tail_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec)in Exit.
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(inner_exit_after_outer _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(opened_root_layout input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)))as(Packet & Layout).
destruct(process_message_open_prefix s b msg Path Msg)as(Bm & Mem).
assert(Fb:empty_message b msg te)by(unfold empty_message,gas_cell in *;now rewrite Mem).
destruct(opened_system_environment_heap input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)) msg te Bm Fb)as(Link & Env & Heap).
assert(M:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
pose proof(caller_follows_spine _ _ _ _ _ Path)as Steps;change(follows_route [seq_second;seq_second;declaration_tail;declaration_tail] process_body s root_open b)in Steps.
assert(Keys:forall key,List.In key(map strlit ["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals after)key=FLOOKUP(globals s)key).
{ intros key I;pose proof opening_group_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks key I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[Prefix Open].
change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key);rewrite(full_globals_sound key _ (preserves_key_sound key 10) frame_open_body Open (set_locals ls(dec_clock b)) mid _ Cb Body).
exact(tail_key_check_sound _ _ _ _ _ _ _ (path_code _ _ C _ _ Site) Prefix Steps). }
assert(Name:has_word after(strlit "msg")msg)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bm).
exists after,last;split;[exact TailSite|split;[exact Exec|split;[exact(conj Ptr Name)|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact Env|]]]]]]].
pose proof G as(hp & old & fresh & H & Al & Hi & _).
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ Ms TailSite)as Ma.
assert(Fr:table_heap_frame s after hp hp).
{ constructor;try assumption;try lia.
- unfold heap_ptr_at;rewrite Keys;[exact H|cbn;tauto].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- now rewrite(proj2 Ma),(proj2 Ms).
- clear -TailSite;induction TailSite;[reflexivity|];rewrite <-IHTailSite;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros a Roof;change(memory mid a=memory s a);rewrite Heap;[apply (f_equal (fun mem=>mem a)Mem)|change(w2n hp<=scratchStart)in Hi;lia]. }
split;[exact(frame_block_tables s after bs pl rows n bo arr tx log builder hp hp G Fr)|exists hp;split;[exact Fr|]].
intros fence first Warm;set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
pose proof(message_access_handles s bs tx msg fence first owns Warm)as Handles.
destruct(Handles 152(or_introl eq_refl))as(tab & Addr & FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(load_table(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q & Slot & Fit);unfold load_table;rewrite Mem;unfold gas_cell in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:gas_cell b msg 152=Word tab)by(unfold gas_cell;rewrite Mem;exact Addr).
exact(opened_message_warm_handle input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)) msg tab (proj1 Fb) Bm Slot Tabs).
Qed.
End Qze16.

Module Qze17.
Import Qz150.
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
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.
Import Qzaaa.
Import Qzaac.
Import Qzaae.
Import Qzaaf Qz8b5 Qz8b1.
Import Qz1c4 Qz362 Qz544.

Import Qz906 Qzdc0 Qzaad.
Import Qze02 Qze01 Qzdc6.
Lemma empty_depth_finished_dispatch {F} raised(en t:state 64 F)ev msg te rv:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->
gas_cell en msg 8=panSem.Word te ->gas_cell en te 152=panSem.Word(n2w 0) ->evaluate(depth_prepare,en)=(preparation_outcome raised rv,t) ->
exists st fin v,reached depth_prepare en dispatch_body st /\state_frame st=state_frame en /\
evaluate(dispatch_body,st)=(preparation_outcome raised v,fin) /\state_frame t=state_frame fin.
Proof.
intros C Ev Dom Msg Env Zero Run;rewrite depth_message_origin,skip_before_eval in Run.
assert(Site:reached depth_prepare en depth_message_decl en).
{ rewrite depth_message_origin;eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
unfold depth_message_decl in Run.
destruct(finished_decl _ _ _ _ _ _ _ _ Run)as(v & u & Read & Tail & ->).
rewrite(frame_slot_read en ev 112 msg Ev Dom Msg)in Read;injection Read as <-.
set(ms:=set_var(strlit "msg")(ValWord msg)en)in *.
assert(M:has_word ms(strlit "msg")msg)by(unfold ms;apply bind_same).
assert(Here:reached depth_prepare en after_message_read ms).
{ eapply reached_child;[exact Site|unfold depth_message_decl;apply dec_run;[apply(frame_slot_read en ev 112 msg Ev Dom Msg)|reflexivity]]. }
rewrite depth_environment_shape in Tail,Here.
destruct(finished_decl _ _ _ _ _ _ _ _ Tail)as(v & z & Rd & R & ->).
pose proof Rd as Raw;unfold header_load in Rd;cbn[eval]in Rd;rewrite(increment_eval ms _ _ (n2w 8) M)in Rd;cbn[ValWord mem_load mem_load_f is_wf_shape]in Rd;destruct(classical_dec _)in Rd;[|discriminate Rd].
change(memory ms(msg+n2w 8)%w)with(gas_cell en msg 8)in Rd;rewrite Env in Rd;injection Rd as <-.
set(ts:=set_var(strlit "te")(ValWord te)ms)in *.
assert(A:reached depth_prepare en (Seq depth_authorizations dispatch_after_authorizations)ts).
{ eapply reached_child;[exact Here|apply dec_run;[exact Raw|reflexivity]]. }
rewrite authorization_shape in A,R.
assert(Z:forall w,eval ts auth_guard=Some(ValWord w) ->w=n2w 0)by(intros w Test;apply(zero_authorization_test ts te w);[unfold ts;apply bind_same|exact Zero|exact Test]).
pose proof(returning_zero_guard_reached_finished raised _ _ _ _ _ _ _ _ A Z R)as S.
pose proof(returned_past_zero_finished raised _ _ _ _ _ _ Z R)as Y.
change(evaluate(Seq Skip(Seq dispatch_discard depth_exit),ts)=(preparation_outcome raised rv,z))in Y;rewrite skip_before_eval in Y.
assert(B:reached depth_prepare en (Seq dispatch_discard depth_exit)ts).
{ eapply reached_child;[exact S|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
destruct(finished_dispatch_discard raised ts z rv C Y)as(entry & fin & val & Visit & Frame & Exec & Exit).
exists entry,fin,val;split;[exact(reached_trans _ _ _ _ _ _ B Visit)|exact(conj Frame(conj Exec Exit))].
Qed.
End Qze17.

Module Qze18.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1e Qz3 Qz5 Qz81 Qz18 Qz5ff Qz382 Qze1 Qz1 Qz5d5 Qz330 Qz316 Qz323 Qz6ce Qzd4 Qz378 Qz62d Qz2e0 Qz6f8 Qz6f9 Qz631 Qz629 Qz6fd Qz628.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz6fe Qz873 Qz874 Qz64a Qz648 Qz4f Qz4a Qz159 Qz875 Qze3 Qz890.
Import SourceSemantics.
Import Qz895 Qz897 Qz898 Qz381 Qz1da Qz3b5 Qz3b1 Qz64e Qz54 Qz23 Qz450 Qzde.
Import Qzd74 Qzd75 Qzd77 Qz8b2 Qz4a2 Qz899 Qz3b4.
Local Opaque guestAst.
Import Qz2ac Qz899 Qzcf0.
Import Qzd78 Qzdbd Qzdbe Qzdbf Qzdc0 Qz3d2 Qz4e8 Qz618 Qz17a Qz31e Qz8b1 Qzdc1 Qz321 Qz55 Qzdc2 Qz8b5 Qz8b4 Qz1b3 Qz3dc Qz8af Qz36d Qz54 Qz3de Qzaa2 Qz621.
Import Qzac9 Qz8e5.
Import Qzace Qz6a5 Qz6a4 Qz184 Qz159 Qz63 Qz8c9 Qzdc3 Qz4a.
Import alignment.
Import Qzdc4.
Import Qzdc5 Qzdc6 Qz621 Qzd77 Qzc0 Qzc3.
Import lemmas.
Import asm.
Import panLang.
Import Qzdc7 Qz323 Qzef Qz173 Qz44a Qz318 Qz31e Qz149.
Import Qz4d Qz67 Qzdc8 Qz8c4 Qz8cc.
Local Opaque guestAst guest_table evaluate.
Import Qz906.
Import Qze05 Qze01 Qz48f.
Lemma unary_finished_with_continuation {F} raised root (start s t:state 64 F) bind sh fn key tail callee psh val ret:
code s=guest_table ->@callee_avoids F fn ->reached root start (DecCall bind sh fn [Var Local key]tail) s ->
FLOOKUP(code s)fn=Some([(strlit "addr",One)],(callee,psh)) ->has_word s key val ->
evaluate(DecCall bind sh fn [Var Local key]tail,s)=(preparation_outcome raised ret,t) ->
exists en fin v post last,reached root start callee en /\has_word en(strlit "addr")val /\state_frame en=state_frame s /\evaluate(callee,en)=(Some(panSem.Return v),fin) /\reached root start tail post /\evaluate(tail,post)=(preparation_outcome raised ret,last) /\state_frame post=state_frame fin /\state_frame t=state_frame last /\FLOOKUP(locals post)bind=Some v /\forall other,other<>bind ->FLOOKUP(locals post)other=FLOOKUP(locals s)other.
Proof.
intros Cs Safe At Decl K Run;destruct(finished_bind_to_frame raised _ _ _ _ _ _ _ _ _ _ Cs Safe At Run)as(vs & p & ls & rt & v & z & u & Args & Lookup & Enter & Body & Post & Tail & Final).
cbn [extra.OPT_MMAP eval] in Args;unfold has_word in K;rewrite K in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite Decl in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?st)=_=>lazymatch type of Tail with evaluate(_,?post)=_=>exists st,z,v,post,u end end;split;[exact Enter|split;[reflexivity|split;[reflexivity|split;[exact Body|split;[exact Post|split;[exact Tail|split;[reflexivity|split;[exact Final|split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|intros other Diff;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence]]]]]]]]].
Qed.
Theorem finished_system_recipient_site {F} raised root(start en t:state 64 F)child msg ret:
reached root start dispatch_body en ->
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->leaf_table_slot en child 112 msg ->
system_dispatch_inputs en msg ->evaluate(dispatch_body,en)=(preparation_outcome raised ret,t) ->
exists st last recipient,reached root start recipient_code_site st /\state_frame st=state_frame en /\has_word st(strlit "recipient")recipient /\
gas_cell en msg 24=panSem.Word recipient /\has_word st(strlit "msg")msg /\state_frame t=state_frame last /\evaluate(recipient_code_site,st)=(preparation_outcome raised ret,last).
Proof.
intros At C Ev (D & Cell) Inputs Run.
rewrite dispatch_reads_message in Run,At;destruct(finished_decl raised _ _ _ _ _ _ _ Run)as(val & last & Read & Tail & Exit1).
pose proof Read as Rmsg.
rewrite(frame_slot_read en child 112 msg Ev D Cell)in Read;injection Read as <-.
set(s:=set_var(strlit "msg")(ValWord msg)en)in *.
assert(M:has_word s(strlit "msg")msg)by(unfold s,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Hit:reached root start dispatch_tail s)by(eapply reached_child;[exact At|apply dec_run;[exact Rmsg|reflexivity]]).
rewrite recipient_prefix in Tail,Hit.
pose proof(returning_zero_guard_reached_finished raised root start s last _ _ _ ret Hit (fun w=>system_dispatch_creation_guard s msg w M Inputs) Tail)as Decl.
pose proof(returned_past_zero_finished raised s last route_guard create_arm _ ret (fun w=>system_dispatch_creation_guard s msg w M Inputs) Tail)as Past.
destruct(finished_decl raised _ _ _ _ _ _ _ Past)as(v & last2 & Read2 & Next & Exit2).
destruct(proj1 Inputs)as(ptr & _ & Target & Rec).
assert(Value:v=ValWord ptr).
{ unfold recipient_load in Read2;cbn[eval]in Read2;rewrite(increment_eval s _ _ _ M)in Read2.
cbn[ValWord mem_load mem_load_f is_wf_shape]in Read2;lazymatch type of Read2 with context[classical_dec ?X]=>destruct(classical_dec X)in Read2 end;[|discriminate Read2].
change(memory s(msg+n2w 32)%w=panSem.Word ptr)in Rec;rewrite Rec in Read2;now injection Read2. }
subst v.
set(u:=set_var(strlit "recipient")(ValWord ptr)s)in *.
assert(Mu:has_word u(strlit "msg")msg)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact M).
assert(Bind:reached root start (DecCall(strlit "vz")One(strlit "u256_is_zero")[dispatch_value_load](Seq(If live_guard live_arm Skip)recipient_code_site))u)by(eapply reached_child;[exact Decl|apply dec_run;[exact Read2|reflexivity]]).
destruct(finished_bind_to_frame raised _ _ _ _ _ _ _ _ _ _ (C:code u=guest_table) (no_dispatch_nonfee_error (strlit "u256_is_zero") eq_refl) Bind Next)as(vs & pc & ls & rt & vz & z & last3 & Args & Look & _ & Call & Post & End & Exit3).
assert(Cu:code u=guest_table)by exact C.
pose proof(system_dispatch_value_test u z msg pc ls rt vs vz Cu Mu Inputs Args ltac:(rewrite <-Cu;exact Look) Call)as ->.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu iszero_lookup Look)as ->.
pose proof(read_only_observation (fun x:state 64 F=>x)(fun _=>false)ltac:(intros f H;discriminate H)
(function_body guestFn_u256_is_zero)eq_refl (set_locals ls(dec_clock u)) z _ Cu Call)as Fr.
lazymatch type of End with evaluate(_,?post)=_=>exists post,last3,ptr end.
split;[eapply returning_zero_guard_reached_finished;[exact Post| |exact End];intros w V;unfold live_guard in V;cbn[eval set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V;now injection V|].
split;[exact Fr|split;[unfold u,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[exact Target|]]].
split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mu|split;[rewrite Exit1;change(state_frame last=state_frame last3);rewrite Exit2;exact Exit3|]].
eapply returned_past_zero_finished;[|exact End];intros w V;unfold live_guard in V;cbn[eval set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V;now injection V.
Qed.
End Qze18.

Module Qze19.
Import Qz8b7.
Import Qzd5d Qzdf6 Qzd65 Qz670.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzd66.
Theorem owned_message_witness_return input ctxt s0 k sys en last lower bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_block_read en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
message_tables_owning en bs tx msg fence first owns ->w2n sponge_frontier<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
message_tables_owning last bs tx msg fence first owns.
Proof.
intros D start Sys Site U P G Floor Run Time;pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof G as(hp & old & fresh & warm & Hp & Al & Hi & BsFit & TxFit & F0 & F1 & F2 & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
destruct(initialized_system_nibble_order input ctxt s0 k sys after_block_read en D Sys Site)as(owner & nib & B & Nib & Nlo);rewrite Bs in B;injection B as <-.
assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Range:heap_in_range en).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post Qz1e.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Gl:withdrawal_global_frame en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK & Check);exact(run_keeps_key _ _ OK (_,en) C Check _ _ Run). }
assert(BaseBs:88<=w2n bs)by(exact(proj1(Bounds bs 80 (Cover _ _ (or_introl(or_introl(or_introl(conj eq_refl eq_refl)))))))).
apply(owned_message_region_frame en last bs pl rows n bo arr tx log builder msg fence first owns Cover hp next (n2w 88) (w2n bs-88) (n2w 88) (w2n bs+80-88) G Hp H Align Span);try assumption.
- apply Gl;unfold withdrawal_globals;cbn[List.map List.In];tauto.
- apply Gl;unfold withdrawal_globals;cbn[List.map List.In];tauto.
- apply Cover;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto.
- apply N.le_refl.
- change(w2n(n2w 88:word 64))with 88;lia.
- left;change(w2n(n2w 88:word 64))with 88;lia.
- left;change(w2n(n2w 88:word 64))with 88;lia.
- left;change(w2n(n2w 88:word 64))with 88;lia.
- intros a Low End Away;change(w2n(n2w 88:word 64))with 88 in Away;apply Old;lia.
Qed.
End Qze19.

Module Qze1a.
Import Qzdf5 Qze19 Qzd65.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qzd66.
Theorem owned_message_block_lookup_return input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
message_tables_owning st bs tx msg fence first owns ->w2n sponge_frontier<=w2n bs ->
has_word st(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
message_tables_owning last bs tx msg fence first owns.
Proof.
intros D start Sys Site U P G Floor Addr Fit Query Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(block_lookup_frame_reached_read _ _ st last target rv Site (proj1 Ms) Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- change(message_tables_owning(state_frame last) bs tx msg fence first owns);rewrite Eq;exact G.
- assert(MarkG:message_tables_owning en bs tx msg fence first owns)by(change(message_tables_owning(state_frame en) bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
destruct(owned_mark_message_block_read en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin & Kept).
assert(Gw:message_tables_owning before bs tx msg fence first owns)by(change(message_tables_owning(state_frame before) bs tx msg fence first owns);rewrite Next;exact Fin).
pose proof(reached_return_time _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(owned_message_witness_return input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first owns Cover rv D Sys AtW U P Gw Floor Read ltac:(lia))as Gt.
change(message_tables_owning(state_frame last) bs tx msg fence first owns);rewrite Exit;exact Gt.
Qed.
End Qze1a.

Module Qze1b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670 Qz66f.
Import Qz150 Qz173 Qzcde Qzaa1 Qz4f5 Qz55 Qze1 Qz2ac Qz16a Qza9f Qz3b5 Qzef Qz906.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcdf Qzc01 Qz9d.
Import Qzceb Qzce5.
Import Qzded Qzad2.
Import Qzdee.
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzd65 Qzdf7.
Import Qzd66.
Import Qzdf5 Qz670.
Definition message_external_word(msg a:word 64):=contained_word msg 176 a \/w2n heap_limit<=w2n a.
Lemma message_external_region {F}(s:state 64 F)bs tx msg fence first owns a:
message_tables_owning s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->message_external_word msg a ->framed_table_word owns a /\w2n tx<=w2n a.
Proof.
intros(hp & old & fresh & warm & H & Al & Hi & Bf & Tf & Mf & Top & First & _) Reg [Cell|High].
- destruct Cell as(L & E);split;[left;exists fence,(w2n first-w2n fence);split;[exact Reg|split;lia]|lia].
- split;[now right|lia].
Qed.
Theorem owned_message_code_return_words {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) ret:
let buf:=block_key_address bs in mapped s ->message_tables_owning s bs tx msg fence first owns ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->message_tables_owning t bs tx msg fence first owns /\forall a,message_external_word msg a ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- split;[|intros;now rewrite(f_equal fst Data:memory t=memory s)].
exact(owned_message_same_data s t bs pl rows n bo arr tx log builder msg fence first owns Cover G Data Dom Byte).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(owned_message_same_data s en bs pl rows n bo arr tx log builder msg fence first owns Cover G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(storage_key_result entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt tx);lia) Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(storage_key_range entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt tx);lia) Make)as(Gz & Around);
pose proof(owned_message_storage_key_frame entry z bs pl rows n bo arr tx log builder msg fence first owns Cover Ge0 (conj Lo Floor) Gz (proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply bind_same).
destruct(owned_mark_message_code_key_words u mid bs pl rows n bo arr tx log builder msg fence first owns Cover Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia) Key Write)as(Gm & Wm).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
split.
2:{ intros a Cell;destruct(message_external_region s bs tx msg fence first owns a G (Cover _ _ (or_intror(conj eq_refl eq_refl))) Cell)as(Obs & Bound).
rewrite Mem,(Wm a Obs);change(memory z a=memory s a);rewrite(Around a)by(right;lia);exact(f_equal(fun p=>fst p a)Before). }
apply(owned_message_same_data mid t bs pl rows n bo arr tx log builder msg fence first owns Cover Gm All);[now rewrite(proj2 Mt),(proj2 Mm)|].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
Theorem owned_message_code_return {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) ret:
let buf:=block_key_address bs in mapped s ->message_tables_owning s bs tx msg fence first owns ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->message_tables_owning t bs tx msg fence first owns.
Proof. intros buf M G K L H R;exact(proj1(owned_message_code_return_words s t bs pl rows n bo arr tx log builder msg fence first owns Cover ret M G K L H R)). Qed.
End Qze1b.

Module Qze1c.
Import Qz173.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz906 Qz184 Qz8c2 Qz158 Qz81 Qze0 Qz680 Qz682 Qz8c3 Qz1c6 Qz8c4 Qz8c5 Qz54.
Local Abbreviation optional_tail:=(after_account_mark(function_body guestFn_get_account_optional)).
Local Abbreviation pre:=(function_body guestFn_get_pre_state_account_optional).
Lemma optional_mark_branches {F} root (start s t:state 64 F) target ret:
reached root start optional_tail s ->code s=guest_table ->has_word s(strlit "addr")target ->
evaluate(optional_tail,s)=(Some(panSem.Return ret),t) ->
state_frame t=state_frame s \/exists m z f v,has_word m(strlit "addr")target /\state_frame m=state_frame s /\evaluate(mark_read_call 8 "addr",m)=(None,z) /\reached root start (after_account_mark pre) z /\evaluate(after_account_mark pre,z)=(Some(panSem.Return v),f) /\state_frame t=state_frame f.
Proof.
intros At C K Run.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ At Run)as(vs & p & ls & rt & val & mid & last & A & L & _ & Get & Post & Tail & Final).
assert(D:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(get_return_frame st mid val C Get)as Frame end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Addr:has_word after(strlit "addr")target)by(unfold after,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
set(cont:=DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))):prog 64).
change(evaluate(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "w"))))Skip)cont,after)=(Some(panSem.Return ret),last))in Tail.
rewrite evaluate_eqn in Tail;cbn [evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn [evaluate_body]in Tail.
destruct(eval after (Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0))))as[[[w]| |]|]eqn:Test;try discriminate Tail.
destruct(negb _)eqn:Hit in Tail.
{ rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval after _)as[x|]in Tail;try discriminate Tail;destruct(_ <=? 32)in Tail;try discriminate Tail;injection Tail as _ <-;left;rewrite Final;exact Frame. }
right.
change(evaluate(cont,after)=(Some(panSem.Return ret),last))in Tail.
assert(Db:FLOOKUP guest_table(strlit "get_pre_state_account_optional")=Some([(strlit "addr",One)],(pre,One)))by(vm_compute;reflexivity).
assert(Ca:code after=guest_table)by(change(code mid=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
assert(Cont:reached root start cont after).
{ eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Test,Hit;rewrite evaluate_eqn;reflexivity]. }
destruct(unary_forward_return root start after last _ _ _ _ _ target _ ret Cont ltac:(rewrite Ca;exact Db) Addr Tail)as(m & f & v & Pre & Key & E & Body & Forward).
rewrite(proj2 installed_account_marks)in Body,Pre.
destruct(returning_sequence (mark_read_call 8 "addr") _ _ _ _ eq_refl Body)as(z & Mark & Rest).
exists m,z,f,v;split;[exact Key|split;[rewrite E;exact Frame|split;[exact Mark|split;[eapply reached_child;[exact Pre|apply seq_right_run;exact Mark]|split;[exact Rest|now rewrite Final,Forward]]]]].
Qed.
End Qze1c.

Module Qze1d.
Import Qzdf5 Qze19 Qzd65.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1a Qze1b Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qzd66.
Theorem owned_message_ext_code_return input ctxt s0 k sys ex ef target value lower bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys (function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
message_tables_owning ex bs tx msg fence first owns ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
has_word ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->
message_tables_owning ef bs tx msg fence first owns.
Proof.
intros D start Sys Site U P Time G Order Floor Key Fit Query Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(ext_return_code_memory _ _ ex ef target value (reached_root _ _) (proj1 Me) Key Run)
as(mark & after & result & rv & lookup & codefin & cv & Addr & Entry & Mark & After & Tail & Visit & Code & CodeAddr & Exit & _ & _ & Memory & _).
assert(Gm:message_tables_owning mark bs tx msg fence first owns)by(change(message_tables_owning(state_frame mark) bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
destruct(owned_mark_message_transaction mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm (or_introl eq_refl) Addr Fit Query Mark)as(Ga & _).
assert(Ka:has_word after(strlit "addr")target)by(destruct(returning_local_call mark after None _ _ Mark)as(pc & l & sh & v & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Gr:message_tables_owning result bs tx msg fence first owns).
{ destruct(optional_mark_branches _ _ after result target rv After (proj1 Ma) Ka Tail)as[Hit|(m & z & last & v & A & Fm & W & Where & Read & Final)].
- change(message_tables_owning(state_frame result) bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:message_tables_owning m bs tx msg fence first owns)by(change(message_tables_owning(state_frame m) bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(state_frame m));rewrite Fm;exact Ma).
destruct(owned_mark_message_transaction m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2 (or_introl eq_refl) A Fit Query W)as(G3 & _).
assert(K3:has_word z(strlit "addr")target)by(destruct(returning_local_call m z None _ _ W)as(pc & l & sh & w & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact A).
pose proof(owned_message_block_lookup_return input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys (reached_trans _ _ _ _ _ _ Site Where) U P G3 Floor K3 Fit Query Read Time)as End.
change(message_tables_owning(state_frame result) bs tx msg fence first owns);rewrite Final;exact End. }
pose proof Gr as(hp & old & fresh & warm & H & Al & Hi & _ & _ & _ & _ & _ & BG & _).
destruct(Memory hp Me H Hi)as(next & Hn & Span & Ts & Dom & Byte & Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(reached_code_heap_alignment start lookup next M (declaration_base _ _ _ D) Root Hn)as An.
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D Sys Lookup)as(owner & BsL & Buf).
pose proof G as(h & o & f & warm0 & _ & _ & _ & _ & _ & _ & _ & _ & B0 & _).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(reached_keeps_key _ _ (proj1 Qz8eb.block_pointer_after_init) (function_body guestFn_ext_code_of) ex _ lookup (proj1 Me) eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as <-.
assert(Gl:message_tables_owning lookup bs tx msg fence first owns).
{ apply(owned_message_tables_frame result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
pose proof(owned_message_code_return lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv (path_mapped _ _ _ _ M Root) Gl Buf (proj1 Order)(proj2 Order) Code)as End.
change(message_tables_owning(state_frame ef) bs tx msg fence first owns);rewrite Exit;exact End.
Qed.
End Qze1d.

Module Qze1e.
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
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaaf.
Import Qzcf7 Qzcf8 Qzcf9 Qzab0.
Import Qzab4 Qzab3 Qz378.
Import Qzcfa.
Import Qzd05 Qz8b1 Qz8b5 Qzd0e Qze07 Qz3d2.
Import Qze08.

Import asm.
Import Qzdc9 Qz64 Qz1c6.
Import panLang.
Import Qze0b Qz9a6 Qze09 Qz8cc.
Definition delegated_result_tail:=local_tail after_warming.
Example delegated_result_site:after_warming=DecCall(strlit "dcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "daddr")]delegated_result_tail.
Proof. reflexivity. Qed.
Example delegated_stores_checked:invariant_check dispatch_final_leaf (fun _=>false) delegated_result_tail=true.
Proof. vm_compute;reflexivity. Qed.
End Qze1e.

Module Qze1f.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1e Qz3 Qz5 Qz81 Qz18 Qz5ff Qz382 Qze1 Qz1 Qz5d5 Qz330 Qz316 Qz323 Qz6ce Qzd4 Qz378 Qz62d Qz2e0 Qz6f8 Qz6f9 Qz631 Qz629 Qz6fd Qz628.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz6fe Qz873 Qz874 Qz64a Qz648 Qz4f Qz4a Qz159 Qz875 Qze3 Qz890.
Import SourceSemantics.
Import Qz895 Qz897 Qz898 Qz381 Qz1da Qz3b5 Qz3b1 Qz64e Qz54 Qz23 Qz450 Qzde.
Import Qzd74 Qzd75 Qzd77 Qz8b2 Qz4a2 Qz899 Qz3b4.
Local Opaque guestAst.
Import Qz2ac Qz899 Qzcf0.
Import Qzd78 Qzdbd Qzdbe Qzdbf Qzdc0 Qz3d2 Qz4e8 Qz618 Qz17a Qz31e Qz8b1 Qzdc1 Qz321 Qz55 Qzdc2 Qz8b5 Qz8b4 Qz1b3 Qz3dc Qz8af Qz36d Qz54 Qz3de Qzaa2 Qz621.
Import Qzac9 Qz8e5.
Import Qzace Qz6a5 Qz6a4 Qz184 Qz159 Qz63 Qz8c9 Qzdc3 Qz4a.
Import alignment.
Import Qzdc4.
Import Qzdc5 Qzdc6 Qz621 Qzd77 Qzc0 Qzc3.
Import lemmas.
Import asm.
Import panLang.
Import Qzdc7 Qz323 Qzef Qz173 Qz44a Qz318 Qz31e Qz149.
Import Qz4d Qz67 Qzdc8 Qz8c4 Qz8cc.
Local Opaque guestAst guest_table evaluate.
Import Qz906.
Import Qze0 Qzb6 Qz54.
Import Qze09 Qzaa3 Qz9a6 Qz679 Qz1c Qz4f Qz159 Qzfd Qz9d Qz16a.
Import Qze0a Qz184 Qz158 Qz18e Qz4f5 Qz8c Qz55.

Import Qz515 Qze0b Qz6a5 Qz676 Qz5b2 Qz5b0 Qz1c6 Qzd3 Qz149.
Definition warm_mark_args:list(exp 64):=[frame_slot 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.


Import Qzd66 Qzdf2 Qzd65 Qz5ad Qzc06 Qz8c5 Qz662 Qz670.
Import Qzddc Qze0c Qzde.
Lemma returning_delegation_fee {F}(s t:state 64 F)child fee:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->evaluate(fee_for fee,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\forall a,a<>(child+n2w 64)%w ->a<>(child+n2w 184)%w ->memory t a=memory s a.
Proof.
intros M Ev Charge;destruct(returning_local_call s t None _ _ Charge)as(pc & l & sh & rv & done_ & (vals & _ & L & _) & Call & Fr & Names).
assert(Fee:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fee in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
destruct(charge_gas_frame (set_locals l(dec_clock s))done_ child rv Ev Call)as(G & Word).
split;[exact Names|split;[change(globals(state_frame t)=globals s);now rewrite Fr|intros a A B;change(memory(state_frame t)a=memory s a);rewrite Fr;exact(Word a A B)]].
Qed.
Lemma paid_message_tables {F}(s t:state 64 F)child fee bs tx msg fence first owns tab:
mapped s ->frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->gas_cell s msg 152=Word tab ->message_tables_owning s bs tx msg fence first owns ->
evaluate(fee_for fee,s)=(None,t) ->
message_tables_owning t bs tx msg fence first owns /\locals t=locals s /\globals t=globals s /\leaf_table_slot t child 168 tab /\gas_cell t msg 152=Word tab.
Proof.
intros M Fr Ev (D & Cell) Slot G E;destruct(returning_delegation_fee s t child fee M Ev E)as(Names & Gl & W).
pose proof G as(hp & old & fresh & warm & H & Al & Hi & L1 & L2 & L3 & L4 & L5 & _).
pose proof(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
assert(Off:forall i,i<=200 ->w2n(child+n2w i)%w=w2n child+i)by(intros i I;rewrite frame_slot_offset by(pose proof(proj1(proj2 Fr))as Cap;change(w2n child+280<=2965299200)in Cap;change(dimword 64)with 18446744073709551616;lia);reflexivity).
pose proof(proj1 Fr)as Floor;change(w2n hp<=scratchStart)in Hi.
assert(Prefix:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a Bound;apply W;intro Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia).
split.
- refine(owned_message_tables_frame s t bs tx msg fence first owns hp hp G H _ Al (conj (N.le_refl _) Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl) Dom Byte Prefix).
unfold heap_ptr_at;rewrite Gl;exact H.
- split;[exact Names|split;[exact Gl|split]].
+ split;[now rewrite Dom|unfold gas_cell;rewrite W;[exact Cell| |];intro Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia].
+ unfold gas_cell;rewrite Prefix;[exact Slot|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
Qed.
End Qze1f.

Module Qze20.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzc08 Qzc07 Qzc06 Qz1 Qz159 Qz4f Qz675 Qz670 Qz662 Qz5ae Qz189 Qz1e Qz18 Qz5 Qz3 Qz81 Qze1 Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma instance_setter_observes_segment {F}(s t:state 64 F) hp item key value ret base len:
instance_ready s hp item ->mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "t")(table_address item) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
88<=w2n base ->24<=len ->w2n base+len<=w2n hp ->
(forall b bytes,instance_segments item b bytes ->segment_apart base len b bytes) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall a,contained_word base len a ->memory t a=memory s a.
Proof.
intros (Floor & Width & Stride & Content) M H Limit T K V Lo Size Hi Apart Run.
pose proof(table_contents_segments _ _ _ _ _ _ Content Floor Stride
(table_address item) 88 (or_introl(conj eq_refl eq_refl)))as(_ & _ & Table).
destruct Content as(Min & _ & _ & _ & _ & Shape).
assert(Cap:2<=array_capacity(table_arrays_at item))by(unfold array_capacity;nia).
assert(Outside:table_outside_segment base len (table_address item)(array_keys(table_arrays_at item))
(array_nodes(table_arrays_at item))(array_order(table_arrays_at item))
(array_capacity(table_arrays_at item))(table_stride item)).
{ unfold table_outside_segment;repeat split;apply Apart;unfold instance_segments,array_segments,table_segment;auto 8. }
destruct Shape as[(Layout & Header & Empty)|(pos & next & Route & Range & Twice)].
- refine(setter_segment_frame s t (table_address item) _ _ _ (n2w 0)
(table_bytes item)(table_stride item) _ (n2w 1) hp key value ret base len
M H Table Limit Cap T K V _ Lo Size Hi Outside Run).
left;split;[exact Empty|split;[exact Header|split;[|split;[|exact Layout]]]];change (w2n (n2w 0:word 64)) with 0 || change (w2n (n2w 1:word 64)) with 1;lia.
- refine(setter_segment_frame s t (table_address item) _ _ _ pos
(table_bytes item)(table_stride item) _ next hp key value ret base len
M H Table Limit Cap T K V _ Lo Size Hi Outside Run).
right;split;[exact Width|split;[exact Route|lia]].
Qed.
End Qze20.

Module Qze21.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qze20 Qze0c Qzd66 Qzd65 Qzc08 Qz8c5 Qzd60 Qzc0c Qzd5f Qzc06 Qz675 Qz189 Qz5ae Qz5a4 Qz670 Qz159 Qz4f Qz184 Qze0b Qz54 Qz1 Qzd4 Qz5 Qz81 Qze1 Qz18 Qz1e.
Open Scope N_scope.
Local Opaque evaluate.

Theorem warm_message_observes_segment {F}(s t:state 64 F) child tab key bs tx msg fence first owns hp base len:
mapped s ->has_word s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->gas_cell s msg 152=Word tab ->
message_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->
88<=w2n base ->24<=len ->w2n base+len<=w2n tab ->
evaluate(delegated_warm,s)=(None,t) ->
forall a,contained_word base len a ->memory t a=memory s a.
Proof.
intros M K Ev Frame Slot G H Low Length Below Run.
destruct(warm_message_setter_view s t child tab key M K Ev Frame Run)
as(setter & last & rv & Input & Output & _ & T & Key & V & SetRun).
destruct G as(h & old & fresh & warm & Ptr & A & Limit & Bs & Tx & Msg & Top & End
& Bg & Tg & Block & Tr & Warm & Group & Unique & Bounds).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(row_binding_member _ _ _ _ _ Warm (or_introl eq_refl))as(pre & item & post & Found & Row).
pose proof Row as((_ & Field) & Width & Stride).
change(gas_cell s msg 152=Word(table_address item))in Field;rewrite Slot in Field;injection Field as Addr.
assert(InItem:List.In item ((old++fresh)++warm)).
{ apply in_or_app;right;rewrite Found;apply in_or_app;right;left;reflexivity. }
pose proof(proj1(proj1 Group item InItem))as Ready.
assert(R:instance_ready setter hp item).
{ change(instance_ready(state_frame setter)hp item);rewrite Input;exact Ready. }
assert(Ms:mapped setter).
{ change(mapped(state_frame setter));rewrite Input;exact M. }
assert(P:heap_ptr_at setter hp).
{ change(heap_ptr_at(state_frame setter)hp);rewrite Input;exact H. }
assert(LowTable:w2n tab+88<=w2n hp /\forall b len,instance_segments item b len ->w2n tab<=w2n b).
{ pose proof Ready as(B & W & S & Content).
pose proof(table_contents_segments _ _ _ _ _ _ Content B S (table_address item) 88
(or_introl(conj eq_refl eq_refl)))as(_ & _ & EndTab).
rewrite Addr;split;[exact EndTab|].
destruct Content as(_ & _ & _ & _ & _ & Shape).
assert(HasLayout:exists pos,insertion_table_layout s (table_address item)
(array_keys(table_arrays_at item))(array_nodes(table_arrays_at item))(array_order(table_arrays_at item))
pos(table_bytes item)(table_stride item)(array_capacity(table_arrays_at item))).
{ destruct Shape as[(Lay & _)|(pos & next & ((Lay & _) & _) & _)];eauto. }
destruct HasLayout as(pos & (B0 & N0 & O0) & K0 & K1 & _).
intros b width [(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia. }
assert(Away:forall b bytes,instance_segments item b bytes ->segment_apart base len b bytes).
{ intros b bytes Seg;left;pose proof(proj2 LowTable b bytes Seg);lia. }
intros a Cell;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Output,<-Input.
exact(instance_setter_observes_segment setter last hp item key (n2w 1) rv base len R Ms P Limit
ltac:(now rewrite <-Addr) Key V Low Length ltac:(pose proof(proj1 LowTable);lia) Away SetRun a Cell).
Qed.
End Qze21.

Module Qze22.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1e Qz3 Qz5 Qz81 Qz18 Qz5ff Qz382 Qze1 Qz1 Qz5d5 Qz330 Qz316 Qz323 Qz6ce Qzd4 Qz378 Qz62d Qz2e0 Qz6f8 Qz6f9 Qz631 Qz629 Qz6fd Qz628.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz6fe Qz873 Qz874 Qz64a Qz648 Qz4f Qz4a Qz159 Qz875 Qze3 Qz890.
Import SourceSemantics.
Import Qz895 Qz897 Qz898 Qz381 Qz1da Qz3b5 Qz3b1 Qz64e Qz54 Qz23 Qz450 Qzde.
Import Qzd74 Qzd75 Qzd77 Qz8b2 Qz4a2 Qz899 Qz3b4.
Local Opaque guestAst.
Import Qz2ac Qz899 Qzcf0.
Import Qzd78 Qzdbd Qzdbe Qzdbf Qzdc0 Qz3d2 Qz4e8 Qz618 Qz17a Qz31e Qz8b1 Qzdc1 Qz321 Qz55 Qzdc2 Qz8b5 Qz8b4 Qz1b3 Qz3dc Qz8af Qz36d Qz54 Qz3de Qzaa2 Qz621.
Import Qzac9 Qz8e5.
Import Qzace Qz6a5 Qz6a4 Qz184 Qz159 Qz63 Qz8c9 Qzdc3 Qz4a.
Import alignment.
Import Qzdc4.
Import Qzdc5 Qzdc6 Qz621 Qzd77 Qzc0 Qzc3.
Import lemmas.
Import asm.
Import panLang.
Import Qzdc7 Qz323 Qzef Qz173 Qz44a Qz318 Qz31e Qz149.
Import Qz4d Qz67 Qzdc8 Qz8c4 Qz8cc.
Local Opaque guestAst guest_table evaluate.
Import Qz906.
Import Qze0 Qzb6 Qz54.
Import Qze09 Qzaa3 Qz9a6 Qz679 Qz1c Qz4f Qz159 Qzfd Qz9d Qz16a.
Import Qze0a Qz184 Qz158 Qz18e Qz4f5 Qz8c Qz55.

Import Qz515 Qze0b Qz6a5 Qz676 Qz5b2 Qz5b0 Qz1c6 Qzd3 Qz149.
Definition warm_mark_args:list(exp 64):=[frame_slot 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.


Import Qzd66 Qzdf2 Qzd65 Qz5ad Qzc06 Qz8c5 Qz662 Qz670.
Import Qzddc Qze0c Qzde.
Import Qze1f Qze0a Qze0b.
Import Qze21 Qz4d.
Theorem finished_warming_tables_observer {F}(copied last:state 64 F)child tab key bs tx msg fence first owns (before after:state 64 F->Prop):
mapped copied ->frame_record child ->has_word copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot copied child 168 tab ->gas_cell copied msg 152=Word tab ->message_tables_owning copied bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
(forall s,memory s=memory copied ->globals s=globals copied ->memaddrs s=memaddrs copied ->be s=be copied ->before s) ->
(forall s t fee,mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
message_tables_owning s bs tx msg fence first owns ->evaluate(fee_for fee,s)=(None,t) ->before s ->before t) ->
(forall s t,mapped s ->has_word s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->gas_cell s msg 152=Word tab ->
message_tables_owning s bs tx msg fence first owns ->evaluate(delegated_warm,s)=(None,t) ->before s ->after t) ->
(forall s,before s ->after s) ->
evaluate(dispatch_copy_rest,copied)=(None,last) ->
exists warmed fin,reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\state_frame last=state_frame fin /\
has_word warmed(strlit "daddr")key /\message_tables_owning warmed bs tx msg fence first owns /\
after warmed.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query KeepRead KeepFee KeepWarm Done Run;pose proof(reached_root dispatch_copy_rest copied)as At.
rewrite(proj1 cold_access_shape)in At,Run.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & val & z & fin & Args & Look & _ & Test & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "is_warm_address")=Some([(strlit "addr",One)],(function_body guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(warm_lookup_data_frame c z _ (proj1 M) Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
pose proof(path_mapped _ _ _ _ M Site)as Mm.
pose proof(f_equal fst Data:memory mid=memory copied)as Mem;pose proof(f_equal snd Data:globals mid=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Test)as(Dom & _ & Byte & _).
assert(Km:has_word mid(strlit "daddr")key)by(unfold mid,restored_bindings,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Sm:leaf_table_slot mid child 168 tab)by(split;[rewrite(Dom:memaddrs mid=memaddrs copied);exact(proj1 Slot)|unfold gas_cell;rewrite Mem;exact(proj2 Slot)]).
assert(Vm:gas_cell mid msg 152=Word tab)by(unfold gas_cell;rewrite Mem;exact Msg).
assert(Em:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
pose proof G as(h & o & f & w & Ptr & Al & Hi & _).
assert(Gm:message_tables_owning mid bs tx msg fence first owns).
{ refine(owned_message_tables_frame copied mid bs tx msg fence first owns h h G Ptr _ Al (conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl) Dom Byte _).
- unfold heap_ptr_at;now rewrite Gl.
- intros;now rewrite Mem. }
assert(Before:before mid)by(exact(KeepRead mid Mem Gl Dom Byte)).
rewrite(proj2 cold_access_shape)in Site,Tail;destruct(seq_done _ _ _ _ Tail)as(warmed & Branch & End).
exists warmed,fin;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Branch]|split;[exact End|split;[reflexivity|]]].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[flag]| |]|]eqn:V;try discriminate Branch.
destruct(negb _)in Branch.
- destruct(paid_message_tables mid warmed child 100 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Branch)as(Gw & Nm & _).
split;[unfold has_word;rewrite Nm;exact Km|split;[exact Gw|]].
exact(Done warmed (KeepFee mid warmed 100 Mm Em Gm Branch Before)).
- destruct(seq_done _ _ _ _ Branch)as(paid & Fee & Warm).
destruct(paid_message_tables mid paid child 3000 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Fee)as(Gp & Np & GpGl & Sp & Vp).
assert(Kp:has_word paid(strlit "daddr")key)by(unfold has_word;rewrite Np;exact Km).
destruct(warm_message_table paid warmed child tab key bs tx msg fence first owns (mapped_preserved _ _ _ _ Fee Mm) Kp ltac:(now rewrite GpGl) Sp Vp Gp Bs Tx Reg Fit Query Warm)as(Nw & Gw & _).
split;[unfold has_word;rewrite Nw;exact Kp|split;[exact Gw|]].
assert(Mp:mapped paid)by(exact(mapped_preserved _ _ _ _ Fee Mm)).
assert(Ep:FLOOKUP(globals paid)(strlit "ev")=Some(ValWord child))by(now rewrite GpGl).
exact(KeepWarm paid warmed Mp Kp Ep Sp Vp Gp Warm (KeepFee mid paid 3000 Mm Em Gm Fee Before)).
Qed.

Theorem finished_warming_tables_with_frame {F}(copied last:state 64 F)child tab key bs tx msg fence first owns (observe:word 64->N->Prop):
mapped copied ->frame_record child ->has_word copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot copied child 168 tab ->gas_cell copied msg 152=Word tab ->message_tables_owning copied bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
(forall b len,observe b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n tab /\w2n b+len<=scratchStart) ->
evaluate(dispatch_copy_rest,copied)=(None,last) ->
exists warmed fin,reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\state_frame last=state_frame fin /\
has_word warmed(strlit "daddr")key /\message_tables_owning warmed bs tx msg fence first owns /\
forall b len a,observe b len ->contained_word b len a ->memory warmed a=memory copied a.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Ranges Run.
set(P:=fun s:state 64 F=>forall b len a,observe b len ->contained_word b len a ->memory s a=memory copied a).
assert(FeeKeep:forall (u v:state 64 F) fee, mapped u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->
evaluate(fee_for fee,u)=(None,v) ->forall a,w2n a+8<=scratchStart ->memory v a=memory u a).
{ intros u v fee Mu Eu Fee a Low.
destruct(returning_delegation_fee u v child fee Mu Eu Fee)as(_ & _ & Keep).
pose proof(proj1 Fr)as Below.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by
(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(finished_warming_tables_observer copied last child tab key bs tx msg fence first owns P P
M Fr K Ev Slot Msg G Bs Tx Reg Fit Query _ _ _ (fun _ H=>H) Run).
- intros s Mem _ _ _ b len a _ _;now rewrite Mem.
- intros u v n Mu Eu _ Charge Before b len a Seen Cell.
specialize(Ranges b len Seen)as(_ & _ & _ & Limit).
rewrite(FeeKeep u v n Mu Eu Charge a ltac:(destruct Cell;lia));exact(Before b len a Seen Cell).
- intros u v Mu Ku Eu Su Vu Gu Heat Before b len a Seen Cell.
specialize(Ranges b len Seen)as(L & Size & Below & Limit).
pose proof Gu as(hp & os & fs & ws & Ptr & _).
rewrite(warm_message_observes_segment u v child tab key bs tx msg fence first owns hp b len
Mu Ku Eu Su Vu Gu Ptr L Size Below Heat a Cell);exact(Before b len a Seen Cell).
Qed.

Theorem finished_warming_tables {F}(copied last:state 64 F)child tab key bs tx msg fence first owns:
mapped copied ->frame_record child ->has_word copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot copied child 168 tab ->gas_cell copied msg 152=Word tab ->message_tables_owning copied bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(dispatch_copy_rest,copied)=(None,last) ->
exists warmed fin,reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\state_frame last=state_frame fin /\
has_word warmed(strlit "daddr")key /\message_tables_owning warmed bs tx msg fence first owns.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Run.
destruct(finished_warming_tables_with_frame copied last child tab key bs tx msg fence first owns
(fun _ _=>False) M Fr K Ev Slot Msg G Bs Tx Reg Fit Query ltac:(intros;contradiction) Run)
as(warmed & fin & At & End & Frame & Name & Tables & _).
exists warmed,fin;exact(conj At(conj End(conj Frame(conj Name Tables)))).
Qed.
End Qze22.

Module Qze23.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1e Qz3 Qz5 Qz81 Qz18 Qz5ff Qz382 Qze1 Qz1 Qz5d5 Qz330 Qz316 Qz323 Qz6ce Qzd4 Qz378 Qz62d Qz2e0 Qz6f8 Qz6f9 Qz631 Qz629 Qz6fd Qz628.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz6fe Qz873 Qz874 Qz64a Qz648 Qz4f Qz4a Qz159 Qz875 Qze3 Qz890.
Import SourceSemantics.
Import Qz895 Qz897 Qz898 Qz381 Qz1da Qz3b5 Qz3b1 Qz64e Qz54 Qz23 Qz450 Qzde.
Import Qzd74 Qzd75 Qzd77 Qz8b2 Qz4a2 Qz899 Qz3b4.
Local Opaque guestAst.
Import Qz2ac Qz899 Qzcf0.
Import Qzd78 Qzdbd Qzdbe Qzdbf Qzdc0 Qz3d2 Qz4e8 Qz618 Qz17a Qz31e Qz8b1 Qzdc1 Qz321 Qz55 Qzdc2 Qz8b5 Qz8b4 Qz1b3 Qz3dc Qz8af Qz36d Qz54 Qz3de Qzaa2 Qz621.
Import Qzac9 Qz8e5.
Import Qzace Qz6a5 Qz6a4 Qz184 Qz159 Qz63 Qz8c9 Qzdc3 Qz4a.
Import alignment.
Import Qzdc4.
Import Qzdc5 Qzdc6 Qz621 Qzd77 Qzc0 Qzc3.
Import lemmas.
Import asm.
Import panLang.
Import Qzdc7 Qz323 Qzef Qz173 Qz44a Qz318 Qz31e Qz149.
Import Qz4d Qz67 Qzdc8 Qz8c4 Qz8cc.
Local Opaque guestAst guest_table evaluate.
Import Qz906.
Import Qze0 Qzb6 Qz54.
Import Qze09 Qzaa3 Qz9a6 Qz679 Qz1c Qz4f Qz159 Qzfd Qz9d Qz16a.
Import Qze0d Qze0f Qze00 Qze05 Qz48f Qze0e Qzd62 Qzd66.
Import Qze10 Qze01 Qzdc9 Qz1c6 Qz64.
Definition delegation_exit {F}(gate after end_arm:state 64 F)(raised:bool)(rv:v 64):Prop:=
if raised then end_arm=after else reached delegation_guard_tail gate after_delegation_test end_arm /\evaluate(after_delegation_test,end_arm)=(Some(panSem.Return rv),after).
Lemma finished_delegation_choice {F}(gate after:state 64 F) raised rv:
code gate=guest_table ->evaluate(delegation_guard_tail,gate)=(preparation_outcome raised rv,after) ->
(raised=false /\delegation_exit gate after gate false rv) \/
exists end_arm,reached delegation_guard_tail gate delegation_arm gate /\evaluate(delegation_arm,gate)=(delegation_outcome(if raised then Some rv else None),end_arm) /\delegation_exit gate after end_arm raised rv.
Proof.
intros C Run;pose proof(reached_root delegation_guard_tail gate)as At.
destruct raised.
- destruct(raised_delegation_choice _ _ _ _ rv At C Run)as(Site & E);right;exists after;exact(conj Site(conj E eq_refl)).
- rewrite delegation_tail_shape in Run,At.
destruct(returning_sequence (If delegation_test delegation_arm panLang.Skip) after_delegation_test gate after rv eq_refl Run)as(u & Test & End).
assert(Next:reached delegation_guard_tail gate after_delegation_test u)by(eapply reached_child;[exact At|apply seq_right_run;exact Test]).
destruct(if_or_skip _ _ _ _ Test)as[(w & Val & Nz & Body)| ->];[right|left;exact(conj eq_refl(conj Next End))].
exists u;split;[|exact(conj Body(conj Next End))];eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|].
pose proof(branch_run delegation_test delegation_arm Skip gate w Val)as Edge;destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|exact Edge].
Qed.
Theorem finished_delegated_buffer {F}(gate after:state 64 F) raised rv bs tx msg fence first owns:
mapped gate ->message_tables_owning gate bs tx msg fence first owns ->evaluate(delegation_guard_tail,gate)=(preparation_outcome raised rv,after) ->
(raised=false /\delegation_exit gate after gate false rv) \/
exists end_arm hp stop copied last,reached delegation_guard_tail gate dispatch_copy_rest copied /\
evaluate(dispatch_copy_rest,copied)=(delegation_outcome(if raised then Some rv else None),last) /\
state_frame end_arm=state_frame last /\has_word copied(strlit "daddr")hp /\(aligned 3 hp /\w2n hp+24<=w2n stop /\delegation_copy_observation gate copied hp stop) /\
message_tables_owning copied bs tx msg fence first(add_interval owns hp stop) /\delegation_exit gate after end_arm raised rv.
Proof.
intros M G Run;destruct(finished_delegation_choice gate after raised rv (proj1 M) Run)as[Skip|(end_arm & At & Arm & Exit)];[now left|right].
destruct(delegated_buffer_tables gate end_arm (if raised then Some rv else None) bs tx msg fence first owns M G Arm)
as(hp & stop & copied & last & Site & Tail & Frames & Key & Fit & Group).
exists end_arm,hp,stop,copied,last;exact(conj(reached_trans _ _ _ _ _ _ At Site)(conj Tail(conj Frames(conj Key(conj Fit(conj Group Exit)))))).
Qed.
End Qze23.

Module Qze24.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1e Qz3 Qz5 Qz81 Qz18 Qz5ff Qz382 Qze1 Qz1 Qz5d5 Qz330 Qz316 Qz323 Qz6ce Qzd4 Qz378 Qz62d Qz2e0 Qz6f8 Qz6f9 Qz631 Qz629 Qz6fd Qz628.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz6fe Qz873 Qz874 Qz64a Qz648 Qz4f Qz4a Qz159 Qz875 Qze3 Qz890.
Import SourceSemantics.
Import Qz895 Qz897 Qz898 Qz381 Qz1da Qz3b5 Qz3b1 Qz64e Qz54 Qz23 Qz450 Qzde.
Import Qzd74 Qzd75 Qzd77 Qz8b2 Qz4a2 Qz899 Qz3b4.
Local Opaque guestAst.
Import Qz2ac Qz899 Qzcf0.
Import Qzd78 Qzdbd Qzdbe Qzdbf Qzdc0 Qz3d2 Qz4e8 Qz618 Qz17a Qz31e Qz8b1 Qzdc1 Qz321 Qz55 Qzdc2 Qz8b5 Qz8b4 Qz1b3 Qz3dc Qz8af Qz36d Qz54 Qz3de Qzaa2 Qz621.
Import Qzac9 Qz8e5.
Import Qzace Qz6a5 Qz6a4 Qz184 Qz159 Qz63 Qz8c9 Qzdc3 Qz4a.
Import alignment.
Import Qzdc4.
Import Qzdc5 Qzdc6 Qz621 Qzd77 Qzc0 Qzc3.
Import lemmas.
Import asm.
Import panLang.
Import Qzdc7 Qz323 Qzef Qz173 Qz44a Qz318 Qz31e Qz149.
Import Qz4d Qz67 Qzdc8 Qz8c4 Qz8cc.
Local Opaque guestAst guest_table evaluate.
Import Qz906.
Import Qze0 Qzb6 Qz54.
Import Qze09 Qzaa3 Qz9a6 Qz679 Qz1c Qz4f Qz159 Qzfd Qz9d Qz16a.
Import Qze0a Qz184 Qz158 Qz18e Qz4f5 Qz8c Qz55.

Import Qze0b Qz47a Qz49b Qz714 Qz491 Qze05 Qz48e Qze00.
Import Qze0e.
Import Qz48b.
Lemma unary_exception_data {F}(s t:state 64 F)f name arg w body tag err:
FLOOKUP(code s)f=Some([(name,One)],(body,One)) ->eval s arg=Some(ValWord w) ->
evaluate(unary_statement f arg,s)=(Some(Exception tag err),t) ->
exists last,evaluate(body,unary_entry s name w)=(Some(Exception tag err),last) /\memory_globals t=memory_globals last.
Proof.
intros Fn A E;rewrite evaluate_eqn in E;cbn[unary_statement evaluate_body extra.OPT_MMAP]in E;rewrite A in E;cbn[option.OPTION_BIND Basics.compose]in E.
unfold lookup_code in E;rewrite Fn in E;destruct(_ && _)%bool in E;[|discriminate].
destruct(clock s=?0)in E;[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]last]eqn:B;[destruct r|];try discriminate E.
- destruct(negb _)in E;discriminate E.
- injection E as -> -> <-;exists last;split;reflexivity.
Qed.
Lemma failed_delegation_fee_data {F}(s t:state 64 F)n err:code s=guest_table ->
evaluate(fee_for n,s)=(Some(Exception(strlit "EvmErr")err),t) ->memory_globals t=memory_globals s.
Proof.
intros C E;assert(Fn:FLOOKUP(code s)(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(rewrite C;exact(gas_fee_lookup false)).
destruct(unary_exception_data s t (strlit "charge_gas")(strlit "amount")(Const(n2w n))(n2w n)(function_body guestFn_charge_gas) _ err Fn eq_refl E)as(z & Call & ->).
exact(charge_exception_unchanged (unary_entry s (strlit "amount")(n2w n)) z _ _ C Call).
Qed.
Lemma raised_delegated_access_data {F}(copied last:state 64 F)err:
code copied=guest_table ->evaluate(dispatch_copy_rest,copied)=(Some(Exception(strlit "EvmErr")err),last) ->
memory_globals last=memory_globals copied.
Proof.
intros C Run;rewrite(proj1 cold_access_shape)in Run.
destruct(error_after_clean_bind _ _ _ _ _ _ _ _ _ _ C (no_dispatch_nonfee_error (strlit "is_warm_address") eq_refl) (reached_root _ copied) Run)as(vs & b & ls & rt & v & z & fin & Args & Look & _ & Test & _ & Tail & Exit).
assert(Fn:FLOOKUP guest_table(strlit "is_warm_address")=Some([(strlit "addr",One)],(function_body guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(warm_lookup_data_frame c z _ C Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
assert(Cm:code mid=guest_table)by(change(code z=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Test);exact C).
rewrite(proj2 cold_access_shape)in Tail.
pose proof(raise_before_suffix _ _ mid fin err Cm (clean_dispatch_statement after_warming eq_refl) Tail)as Branch.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[w]| |]|]eqn:G;try discriminate Branch.
assert(Same:memory_globals fin=memory_globals mid).
{ destruct(negb _)in Branch;[apply(failed_delegation_fee_data mid fin 100 err Cm Branch)|].
apply(failed_delegation_fee_data mid fin 3000 err Cm);apply(raise_before_suffix _ _ mid fin err Cm (clean_dispatch_statement delegated_warm eq_refl) Branch). }
change(memory_globals(state_frame last)=memory_globals copied);rewrite Exit;change(memory_globals fin=memory_globals copied);rewrite Same;exact Data.
Qed.
End Qze24.

Module Qze25.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1e Qz3 Qz5 Qz81 Qz18 Qz5ff Qz382 Qze1 Qz1 Qz5d5 Qz330 Qz316 Qz323 Qz6ce Qzd4 Qz378 Qz62d Qz2e0 Qz6f8 Qz6f9 Qz631 Qz629 Qz6fd Qz628.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz6fe Qz873 Qz874 Qz64a Qz648 Qz4f Qz4a Qz159 Qz875 Qze3 Qz890.
Import SourceSemantics.
Import Qz895 Qz897 Qz898 Qz381 Qz1da Qz3b5 Qz3b1 Qz64e Qz54 Qz23 Qz450 Qzde.
Import Qzd74 Qzd75 Qzd77 Qz8b2 Qz4a2 Qz899 Qz3b4.
Local Opaque guestAst.
Import Qz2ac Qz899 Qzcf0.
Import Qzd78 Qzdbd Qzdbe Qzdbf Qzdc0 Qz3d2 Qz4e8 Qz618 Qz17a Qz31e Qz8b1 Qzdc1 Qz321 Qz55 Qzdc2 Qz8b5 Qz8b4 Qz1b3 Qz3dc Qz8af Qz36d Qz54 Qz3de Qzaa2 Qz621.
Import Qzac9 Qz8e5.
Import Qzace Qz6a5 Qz6a4 Qz184 Qz159 Qz63 Qz8c9 Qzdc3 Qz4a.
Import alignment.
Import Qzdc4.
Import Qzdc5 Qzdc6 Qz621 Qzd77 Qzc0 Qzc3.
Import lemmas.
Import asm.
Import panLang.
Import Qzdc7 Qz323 Qzef Qz173 Qz44a Qz318 Qz31e Qz149.
Import Qz4d Qz67 Qzdc8 Qz8c4 Qz8cc.
Local Opaque guestAst guest_table evaluate.
Import Qz906.
Import Qze0 Qzb6 Qz54.
Import Qze09 Qzaa3 Qz9a6 Qz679 Qz1c Qz4f Qz159 Qzfd Qz9d Qz16a.
Import Qze0d Qze0f Qze00 Qze05 Qz48f Qze0e Qzd62 Qzd66.
Import Qze10 Qze01 Qzdc9 Qz1c6 Qz64.
Import Qze23 Qzddc Qze24.
Lemma narrow_message_tables {F}(s:state 64 F) bs tx msg fence first (big small:word 64->N->Prop):
(forall b n,small b n ->big b n) ->message_tables_owning s bs tx msg fence first big ->message_tables_owning s bs tx msg fence first small.
Proof.
intros Sub (hp & old & fresh & warm & H & Al & Hi & L1 & L2 & L3 & L4 & L5 & Bs & Ts & B & T & W & (G & Pair) & Unique & Bounds).
exists hp,old,fresh,warm;repeat first[split;[assumption|]|assumption].
split.
- split;[|exact Pair];intros r I;destruct(G r I)as(Ready & Apart);split;[exact Ready|intros b n c k Sg Seg;exact(Apart _ _ _ _ (Sub _ _ Sg) Seg)].
- split;[exact Unique|intros b n O;exact(Bounds b n (Sub _ _ O))].
Qed.
Theorem raised_delegation_tables {F}(gate after:state 64 F)rv bs tx msg fence first owns:
mapped gate ->message_tables_owning gate bs tx msg fence first owns ->evaluate(delegation_guard_tail,gate)=(Some(Exception(strlit "EvmErr")rv),after) ->
message_tables_owning after bs tx msg fence first owns.
Proof.
intros M G Run.
destruct(finished_delegated_buffer gate after true rv bs tx msg fence first owns M G Run)
as[(Bad & _)|(end_arm & hp & stop & copied & last & Site & Tail & Exit & Key & Room & Group & Same)];[discriminate|].
change(end_arm=after)in Same;subst end_arm.
pose proof(raised_delegated_access_data copied last rv (proj1(path_mapped _ _ _ _ M Site)) Tail)as Data.
pose proof(f_equal snd Data:globals last=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Tail)as(Dom & _ & Byte & _).
pose proof Group as(h & old & fresh & warm & Ptr & Al & Hi & _).
assert(Fin:message_tables_owning last bs tx msg fence first(add_interval owns hp stop)).
{ refine(owned_message_tables_frame copied last bs tx msg fence first _ h h Group Ptr _ Al (conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl) Dom Byte _).
- unfold heap_ptr_at;rewrite Gl;exact Ptr.
- intros;now rewrite(f_equal fst Data:memory last=memory copied). }
change(message_tables_owning(state_frame after)bs tx msg fence first owns);rewrite Exit.
exact(narrow_message_tables last bs tx msg fence first _ owns (fun b n O=>or_introl O) Fin).
Qed.
End Qze25.

Module Qze26.
Import Qz6a8 Qz6aa.
Import alignment.
Import Qzd5d Qz6a4 Qz8f2.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Lemma tx_row_compatible r:List.In r tx_rows ->row_compatible r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold row_compatible,table_key_width;cbn[record_key_size record_stride];intuition (vm_compute;congruence). Qed.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzc0c Qzd64.
Import Qzd65.
Import Qzd66 Qz670.
Lemma message_fields_frame {F}(s t:state 64 F)bs tx msg fence first (owns:word 64->N->Prop) hp stop offsets:
(forall i,List.In i offsets ->i<=168 /\i<>152 /\i<>160) ->
owns fence (w2n first-w2n fence) ->message_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(forall off,List.In off offsets ->a<>(msg+n2w off)%w) ->memory t a=memory s a) ->
message_tables_owning t bs tx msg fence first owns.
Proof.
intros Fields Region (h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span BG TG Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
assert(Off:forall i,i<=168 ->w2n(msg+n2w i)%w=w2n msg+i)by(intros;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Range:forall i,List.In i offsets ->i<=168)by(intros i I;exact(proj1(Fields i I))).
assert(Before:forall a,w2n a+8<=w2n msg ->memory t a=memory s a).
{ intros a L;apply Keep;[lia|intros i J Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by exact(Range i J);lia]. }
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Before;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Before;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* assert(Move:forall row item,List.In row message_access_rows ->represents_block_row s msg row item ->represents_block_row t msg row item).
{ intros row item [<-|[<-|[]]] ((D & Word) & Len & Str);split;try exact(conj Len Str);split;try(now rewrite Dom);unfold gas_cell;rewrite Keep;try exact Word.
all: cbn[record_offset];try(rewrite Off by lia;lia);intros i J Eq;apply(f_equal w2n)in Eq;specialize(Fields i J);rewrite !Off in Eq by lia;lia. }
clear -Warm Move;induction Warm as[|row item more tail R Rs IH];[constructor|constructor;[apply Move;[now left|exact R]|apply IH;intros;apply Move;[now right|assumption]]].
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte);intros r b len a I Seg [Low End].
destruct(proj1 Gr r I)as(Ready & Apart);pose proof(instance_span s hp r b len Ready Seg)as(_ & Bound).
apply Keep;[lia|intros i J Eq;specialize(Apart fence (w2n first-w2n fence) b len Region Seg);unfold segment_apart in Apart;apply(f_equal w2n)in Eq;rewrite Off in Eq by exact(Range i J);pose proof(Range i J);lia].
Qed.
Lemma message_output_fields_frame {F}(s t:state 64 F)bs tx msg fence first (owns:word 64->N->Prop) hp stop:
owns fence (w2n first-w2n fence) ->message_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(forall off,List.In off [104;112;120;168] ->a<>(msg+n2w off)%w) ->memory t a=memory s a) ->
message_tables_owning t bs tx msg fence first owns.
Proof. apply(message_fields_frame s t bs tx msg fence first owns hp stop [104;112;120;168]);intros i [<-|[<-|[<-|[<-|[]]]]];lia. Qed.
End Qze26.

Module Qze27.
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
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaaf.
Import Qzcf7 Qzcf8 Qzcf9 Qzab0.
Import Qzab4 Qzab3 Qz378.
Import Qzcfa.
Import Qzd05 Qz8b1 Qz8b5 Qzd0e Qze07 Qz3d2.
Import Qze08.

Import asm.
Import Qzdc9 Qz64 Qz1c6.
Import panLang.
Import Qze0b Qz9a6 Qze09 Qz8cc.
Import Qze1e Qze26 Qz159 Qzd66 Qz4f Qz2b5 Qz2ac Qzde9 Qze16 Qzde.
Lemma delegated_result_away {F}(en:state 64 F)ev msg addr initial:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->(forall i,List.In i [104;112;120;168] ->addr<>(msg+n2w i)%w) ->(forall i,i<=192 ->addr<>(ev+n2w i)%w) ->
preserves_phrase dispatch_body en (tracked_word addr initial) delegated_result_tail.
Proof.
intros M Ev Cells V Away Below.
refine(invariant_check_sound _ _ _ (tracked_word_frame addr initial) dispatch_final_leaf _ _ _ _ delegated_stores_checked).
- intros p H s o z Visit Val E Good;unfold dispatch_final_leaf in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+ exact(tracked_word_frame _ _ _ _ (arithmetic_read_only_sound _ (@no_reads_sound _) p Pure s z o (path_code _ _ (proj1 M) _ _ Visit) E) Val).
+ destruct p;try discriminate Direct;unfold tracked_word in *;rewrite(direct_dispatch_away en s z ev msg addr _ _ o M Ev Cells V Away Below Visit Direct E);exact Val.
- intros p f args Bad;discriminate Bad.
Qed.
Example delegated_tail_keys:forallb(fun k=>call_global_check k(preserves_key k 0)delegated_result_tail)(map strlit ["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Theorem delegated_result_tables {F}(en s t:state 64 F)child bs tx msg fence first owns:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->
gas_cell en child 112=Word msg ->reached dispatch_body en delegated_result_tail s ->
owns fence(w2n first-w2n fence) ->message_tables_owning s bs tx msg fence first owns ->
evaluate(delegated_result_tail,s)=(None,t) ->message_tables_owning t bs tx msg fence first owns.
Proof.
intros M Ev Cells Fr Link At Reg G Run;pose proof G as(hp & old & fresh & warm & Ptr & Al & Hi & _).
assert(Keys:forall k,List.In k(map strlit ["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof delegated_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(full_globals_sound k _ (preserves_key_sound k 0) delegated_result_tail Checks s t _ (path_code _ _ (proj1 M) _ _ At) Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(message_output_fields_frame s t bs tx msg fence first owns hp hp Reg G Ptr _ Al (conj(N.le_refl _)Hi) (Keys _ ltac:(now left)) (Keys _ ltac:(right;now left)) Dom Byte _).
- unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr.
- intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia. }
exact(delegated_result_away en child msg a (memory s a) M Ev Cells Link Away Below s _ t At eq_refl Run Logic.I).
Qed.
End Qze27.

Module Qze28.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Local Opaque evaluate.
Import Qz365 Qz8f Qz175.
Import Ast.
Import Qzd0 Qzdf Qz393.
Import lemmas.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz51 Qz65 Qz2.
Import asm.
Import Qz394 Qz8c Qz50 Qzde Qz9d.
Import Qz395 Qz396.
Import Qz82 Qz1c Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.
Import Qz68 Qz4a.
Import Qzc3 Qz399 Qz79 Qz398.
Import Parameters.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Local Opaque guest_table.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Local Opaque guest_table.
Import Qz3a4 ProtectedGlobal Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz2f2 Qz319.
Import Qze3 Qz455 Qz456 Qz458 Qz459 Qz313 Qz2f4 Qz2dc Qz2e0 Qz2ef Qz2df Qz17c.
Import Qz45a Qz45b Qz45f Qz45c Qz31b Qz454.
Import Qze1 Qz1b3 Qz1b4.
Import Qz5d7 Qz5d5 Qz32d Qz330.
Import Qz5f7.
Definition bitmap_observer(p:prog 64):=match p with panLang.Call _ f _ |DecCall _ _ f _ _=>bool_decide(f=strlit "compute_jumpdests")|_=>false end.
Example bitmap_no_arena_writer:forallb(excluded_entry bitmap_observer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example bitmap_no_initializer:forallb(excluded_entry bitmap_observer init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem initialized_bitmap_arenas {F}(start s:state 64 F)p args lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->calls_here p(strlit "compute_jumpdests")args ->
reached Qz1e.entry_call start p s ->lower<=clock s ->guest_arenas s.
Proof.
intros M B U P Site At Time;apply(paired_source_arena bitmap_observer start s p lower bitmap_no_arena_writer bitmap_no_initializer);try assumption.
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros;reflexivity.
- destruct p;cbn[calls_here]in Site;try contradiction;destruct Site as[-> _];reflexivity.
Qed.
End Qze28.

Module Qze29.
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
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaaf.
Import Qzcf7 Qzcf8 Qzcf9 Qzab0.
Import Qzab4 Qzab3 Qz378.
Import Qzcfa.
Import Qzd05 Qz8b1 Qz8b5 Qzd0e Qze07 Qz3d2.
Import Qze08.

Import asm.
Import Qzdc9 Qz64 Qz1c6.
Import panLang.
Import Qze0b Qz9a6 Qze09 Qz8cc.
Import Qze1e Qze26 Qz159 Qzd66 Qz4f Qz2b5 Qz2ac Qzde9 Qze16 Qzde.
Import Qze28 Qzd06 Qz4cb Qz491 Qz5d5 Qz18 Qz67 Qz2bc Qzd0e Qz8b8.
Import Qze27.
Lemma bitmap_keeps_heap_word {F}(start s:state 64 F)lower addr:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start after_delegation_test s ->lower<=clock(snd(evaluate(after_delegation_test,s))) ->
w2n addr<scratchStart ->forall initial site args,calls_here site(strlit "compute_jumpdests")args ->
preserves_invocation after_delegation_test s (tracked_word addr initial) site(strlit "compute_jumpdests")args.
Proof.
intros M B U P Root Time Low initial site args Here u b ls rt r t At Prior Enter Run Flow.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site;pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(reached_return_time _ _ _ _ At)as Cut;destruct(evaluate(site,u))as[res final]eqn:E in Cut;cbn[snd]in Cut;pose proof(evaluate_clock _ _ _ _ E)as Clock.
destruct(initialized_bitmap_arenas start u site args lower M B U P Here Site ltac:(lia))as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & Floor & Order & _).
destruct r as[[| | | |v|tag x|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;destruct Enter as(vs & _ & Look & _);rewrite(proj1 Mu)in Look.
exfalso;exact(evm_safe_callee_sound 6 _ bitmap_no_error _ _ _ _ Look (set_locals ls(dec_clock u)) t x (proj1 Mu) Run). }
destruct(bitmap_call_length u t args b ls rt v Mu Enter Run)as(len & -> & Len & Fit).
destruct(compute_jumpdest_footprint (set_locals ls(dec_clock u)) t len fp sp v (proj1 Mu) Len Fit Fp Sp Order Run)
as(bm & _ & Lo & _ & _ & Keep);unfold tracked_word in *;rewrite Keep;[exact Prior|left;lia].
Qed.
Example dispatch_tail_keys:forallb(fun k=>call_global_check k(preserves_key k 6)after_delegation_test)(map strlit ["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Theorem finished_dispatch_tables {F}(start en s t:state 64 F)lower child bs tx msg fence first owns rv:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start dispatch_body en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->
gas_cell en child 112=Word msg ->reached dispatch_body en after_delegation_test s ->
owns fence(w2n first-w2n fence) ->message_tables_owning s bs tx msg fence first owns ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->message_tables_owning t bs tx msg fence first owns.
Proof.
intros M B U P Root Ev Cells Fr Link At Reg G Run Time.
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof G as(hp & old & fresh & warm & Ptr & Al & Hi & _).
assert(Keys:forall k,List.In k(map strlit ["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof dispatch_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(full_globals_sound k _ (preserves_key_sound k 6) after_delegation_test Checks s t _ (path_code _ _ (proj1 Me) _ _ At) Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(message_output_fields_frame s t bs tx msg fence first owns hp hp Reg G Ptr _ Al (conj(N.le_refl _)Hi) (Keys _ ltac:(now left)) (Keys _ ltac:(right;now left)) Dom Byte _).
- unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr.
- intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w)by(intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia).
assert(Kept:preserves_phrase after_delegation_test s (tracked_word a (memory s a)) after_delegation_test).
{ refine(invariant_check_sound _ _ _ (tracked_word_frame a (memory s a)) dispatch_final_leaf _ _ _ _ dispatch_final_check).
- intros p H u o z Visit Val E Good;unfold dispatch_final_leaf in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+ exact(tracked_word_frame _ _ _ _ (arithmetic_read_only_sound _ (@no_reads_sound _) p Pure u z o (path_code _ _ (proj1 Me) _ _ (reached_trans _ _ _ _ _ _ At Visit)) E) Val).
+ destruct p;try discriminate Direct;unfold tracked_word in *;rewrite(direct_dispatch_away en u z child msg a _ _ o Me Ev Cells Link Away Below (reached_trans _ _ _ _ _ _ At Visit) Direct E);exact Val.
- intros site f args Name Here;apply bool_decide_spec in Name;subst f;apply(bitmap_keeps_heap_word start s lower a M B U P (reached_trans _ _ _ _ _ _ Root At));[now rewrite Run|change(w2n hp<=scratchStart)in Hi;lia|exact Here]. }
exact(Kept s _ t (reached_root _ _) eq_refl Run Logic.I).
Qed.
End Qze29.

Module Qze2a.
Import Qzdf5 Qze19 Qzd65.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1a Qze1b Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qzd66 Qzd62 Qze1d Qze0b Qze1e Qz9a6 Qzdf2 Qze22 Qze10.
Lemma allocated_message_query(key stop:word 64)(owns:word 64->N->Prop):
aligned 3 key ->w2n key+24<=w2n stop ->
forall a,query_words key 20 a ->exists b len,add_interval owns key stop b len /\contained_word b len a.
Proof.
intros Al Fit a (j & J & ->);exists key,(w2n stop-w2n key);split;[right;auto|].
unfold contained_word;rewrite(query_cell_address key 20 j ltac:(pose proof(w2n_lt stop);lia) J).
apply aligned_w2n in Al;change(w2n key mod 8=0)in Al;pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.
Theorem delegated_message_code input ctxt s0 k sys warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_warming warmed ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
let base:=message_table_regions bs pl rows n bo arr tx log builder fence first in let owns:=add_interval base key stop in
message_tables_owning warmed bs tx msg fence first owns ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
has_word warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(after_warming,warmed)=(None,fin) ->
exists post last,reached after_warming warmed delegated_result_tail post /\evaluate(delegated_result_tail,post)=(None,last) /\state_frame fin=state_frame last /\message_tables_owning post bs tx msg fence first owns.
Proof.
intros D start Sys At U P Time base owns G Order Floor K Al Gap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys At))as Mw.
pose proof(reached_root after_warming warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ Self Run)as(vs & b & ls & sh & val & ef & last & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(owned_message_ext_code_return input ctxt s0 k sys ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns (fun b n O=>or_introl O) D Sys (reached_trans _ _ _ _ _ _ At Entry) U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) Call)as End end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|exact End]]].
Qed.
End Qze2a.

Module Qze2b.
Import Qzdf5 Qze19 Qzd65.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1a Qze1b Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qzd66 Qzd62 Qze1d Qze0b Qze1e Qz9a6 Qzdf2 Qze10.
Import Qz621 Qzdc6 Qz4a Qz3d2 Qze11 Qze23 Qze25 Qze27 Qze29 Qze22 Qze2a Qz4e8 Qzde Qze01 Qze09 Qzdc9.
Theorem delegation_guard_tables input ctxt s0 k sys en gate ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
reached dispatch_body en delegation_guard_tail gate ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->
active_message_tables gate bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
(raised=false ->message_warm_handle gate child msg) ->evaluate(delegation_guard_tail,gate)=(preparation_outcome raised rv,ended) ->
active_message_tables ended bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Handle Run.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
destruct raised;[exact(raised_delegation_tables gate ended rv bs tx msg fence first base Mg G Run)|].
assert(Tm:lower<=clock ended)by(pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached dispatch_body en after_delegation_test u ->evaluate(after_delegation_test,u)=(Some(panSem.Return rv),ended) ->message_tables_owning u bs tx msg fence first base ->message_tables_owning ended bs tx msg fence first base).
{ intros u Visit End Gu;exact(finished_dispatch_tables start en u ended lower child bs tx msg fence first base rv M (declaration_base _ _ _ D) U P Root Ev Cells Fr Link Visit Reg Gu End Tm). }
destruct(finished_delegated_buffer gate ended false rv bs tx msg fence first base Mg G Run)
as[(_ & Visit & End)|(end_arm & key & stop & copied & last & Where & Rest & Frame & K & (Al & Gap & Obs) & Gc & Exit)].
- apply(Finish gate (reached_trans _ _ _ _ _ _ At Visit) End G).
- change(reached delegation_guard_tail gate after_delegation_test end_arm /\evaluate(after_delegation_test,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next & End).
apply(Finish end_arm (reached_trans _ _ _ _ _ _ At Next) End).
set(owns:=add_interval base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(copied_warm_handle gate copied child bs tx msg fence first base key stop Fr G (Handle eq_refl) Obs)as(tab & Ec & Wc & Field).
assert(Slot:leaf_table_slot copied child 168 tab)by(split;[exact(scalar_frame_access copied child 168 Mc Fr ltac:(lia) eq_refl)|exact Wc]).
destruct(finished_warming_tables copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto) ltac:(left;left;right;auto) (or_introl Reg) ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) Rest)
as(warmed & fin & Warm & Tail & Eq & Kw & Gw).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(delegated_message_code input ctxt s0 k sys warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Entry Site) U P Time Gw Order Floor Kw Al Gap Tail)
as(post & z & Stores & Done & Back & Gz).
pose proof(delegated_result_tables en post z child bs tx msg fence first owns Me Ev Cells Fr Link (reached_trans _ _ _ _ _ _ Site Stores) (or_introl Reg) Gz Done)as Good.
change(message_tables_owning(state_frame end_arm)bs tx msg fence first base);rewrite Frame,Eq,Back.
exact(narrow_message_tables z bs tx msg fence first owns base (fun b l O=>or_introl O) Good).
Qed.
End Qze2b.

Module Qze2c.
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
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaaf.
Import Qzcf7 Qzcf8 Qzcf9 Qzab0.
Import Qzab4.
Import Qzcfa Qz874 Qz873 Qz8d6 Qzcfd Qzf7 Qz1c7 Qzbcf Qzcfc Qzd01 Qzd0e Qzcf5.
Import Qz8e9 Qzd14 Qzcee Qz8d7 Qzab3 Qz378.
Theorem dispatch_witness_mark_cell input ctxt s0 k en st last rv nib addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start dispatch_body en ->reached dispatch_body en after_block_read st ->
scratchStart<=w2n addr ->dispatch_order en addr ->FLOOKUP(globals st)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n addr ->
evaluate(after_block_read,st)=(Some(panSem.Return rv),last) ->memory last addr=memory st addr.
Proof.
intros D start Root Sub Floor Order Nib Below Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root Sub))as C.
apply(witness_word_kept st last addr rv C);[|exact Run];split.
- intros site f xs Sem Here;unfold witness_writer in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f;intros u b ls rt r t At Prior Enter E Flow;pose proof(reached_trans _ _ _ _ _ _ Sub At)as Visit.
+ refine(dispatch_hash_invocation_frame start en u t site xs b ls rt r M Base Root Visit Here Enter E Flow (word_points_to addr (memory st addr)) _ Prior);intros a Eq;change(a=addr)in Eq;subst;exact Floor.
+ pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All;assert(Lane:=initialized_lane_room start u site xs _ ls rt M Base All Here Enter).
destruct(Order _ _ Visit (observe_call _ _ _ Here (or_intror eq_refl)))as[(lo & hi & _ & Sp & Bound)(hp & fp & sp & Ptr & Ordered)].
assert(Arenas:decoder_entry_room(set_locals ls(dec_clock u))addr).
{ destruct(proj2 Ptr)as(_ & S);change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp))in S.
rewrite S in Sp;injection Sp as <-;exists hp,fp,sp;exact(conj Ptr(conj Ordered(proj2 Bound))). }
assert(Fields:decoder_record_sites(set_locals ls(dec_clock u))).
{ split;[|exact Lane];intros i e field_state val In Seen Read.
assert(Cs:code u=guest_table) by exact(path_code _ _ (proj1 M) _ _ All).
pose proof Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs decoder_code Look)as Eq;subst b.
exact(initialized_decoder_field_width start u field_state site xs _ ls rt i e val (proj1 M)
(installed_root_constants input ctxt s0 k D) All Here Enter Seen Read). }
unfold tracked_word in *;rewrite(decoder_entry_frame start u t site xs b ls rt r addr M Base All Here Enter Floor Arenas Fields E Flow);exact Prior.
- intros site u f xs b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(reached_keeps_key nibble_key ws_member (proj1 witness_nibble_key) _ _ _ _ C (proj2 witness_nibble_key) At))as G.
apply(witness_nibble_frame st u site xs b ls rt nib addr C At Here Enter);[rewrite G;exact Nib|exact Below].
Qed.
End Qze2c.

Module Qze2d.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz927 Qz953 Qz7c1 Qz41a Qz44f Qz8e8 Qz3ae Qz332 Qz31a Qz2f2 Qz31e Qz54 Qz17c Qz318 Qz44a Qz81 Qze1 Qz1e Qza Qz173 Qz453 Qz7 Qz44e Qz5 Qz3 Qz44d Qz44b Qz76 Qz63 Qz44c Qz159 Qz4f Qz18 Qz3ab Qz8e9 Qzab6 Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Example cache_init_workspace_checks:
forallb(excluded_entry state_init_mark before_database_calls)(functions guestAst)=true /\
forallb(excluded_entry state_init_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma before_cache_init {F} a b(s u:state 64 F)p:
code s=guest_table ->state_init_mark(Seq a b)=false ->
excludes_site state_init_mark before_database_calls a=true ->state_init_mark p=true ->
reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C Off A Mark Path.
destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Rest)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 cache_init_workspace_checks) _ _ _ _ C A Rest);congruence|eauto].
Qed.

Theorem state_init_cache_workspace_order_with_startup_nibble {F}(start u:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start (function_body guestFn_state_init)u ->
exists ws,heap_ptr_at u ws /\w2n sponge_frontier<=w2n ws /\
(forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->
w2n key+16<=w2n ws) /\
(exists nib,FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib) /\
FLOOKUP(globals u)nibble_key=Some(ValWord nib) /\w2n nib+64<=w2n ws /\
(forall digits,heap_ptr_at(startup_mpt_state start)digits ->w2n nib+64<=w2n digits)).
Proof.
intros M Base Visit;pose proof state_init_signature as Mark.
destruct(reach_first _ _ _ _ Visit)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))
entry (function_body guestFn_state_init) u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(before_cache_init first_initializer _ entry u _ (proj1 M0) eq_refl eq_refl Mark Tail)as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0)as Ma.
pose proof(first_initializer_arenas entry a M0 Base Mem)as Aa.
destruct(before_cache_init sha_start _ a u _ (proj1 Ma) eq_refl eq_refl Mark T1)as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma)as Mb.
destruct(before_cache_init sponge_start _ b u _ (proj1 Mb) eq_refl eq_refl Mark T2)as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb)as Mc.
assert(SpongeTail:reached after_sponge_startup c (function_body guestFn_state_init)u)by exact T3.
pose proof(post_sponge_cursor entry a b c M Base Mem Sha Sponge)as Floor.
destruct permanent_sponge_checks as(Closed & Early & Marks & Pure).
assert(NoInit:forall p s args,reached after_sponge_startup c p s ->calls_here p(strlit "mem_init")args ->False).
{ intros p s args Site Here;pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 Mc) Early Site)as No.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No. }
destruct(runtime_heap_floor after_sponge_startup c (w2n sponge_frontier)(proj1 Mc) NoInit
state_init_mark (proj2 cache_init_workspace_checks) Marks Pure Floor _ u SpongeTail Mark)as(ws & W & WLo & Wh).
destruct(before_cache_init mpt_ssz_start _ c u _ (proj1 Mc) eq_refl eq_refl Mark T3)as(d & Ssz & T4).
pose proof(mapped_preserved _ _ _ _ Ssz Mc)as Md.
destruct(before_cache_init mpt_start _ d u _ (proj1 Md) eq_refl eq_refl Mark T4)as(e & Mpt & T5).
assert(Arenas:forall p(x y:state 64 F),arena_check checkpoint_env p=true ->
mapped x ->guest_arenas x ->evaluate(p,x)=(None,y) ->guest_arenas y).
{ intros p x y Safe Map A Run;exact(arena_check_sound _ checkpoint_env_sound p Safe x y None Map A Run Logic.I). }
pose proof(Arenas sha_start a b ltac:(vm_compute;reflexivity) Ma Aa Sha)as Ab.
pose proof(Arenas sponge_start b c ltac:(vm_compute;reflexivity) Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity) Mc Ac Ssz)as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
destruct(runtime_mpt_index d e hp (proj1 Md) Ptr Hi Mpt)as(out & _ & Stable).
destruct(Stable state_init_mark (proj2 cache_init_workspace_checks) _ u T5 Mark)as(Val & q & Q & Bound & Max).
change(heap_ptr_at u q)in Q;unfold heap_ptr_at in Q,W;rewrite W in Q;injection Q as <-.
assert(Startup:startup_mpt_state start=e).
{ unfold startup_mpt_state;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];
rewrite Sponge;cbn[snd];rewrite Ssz;cbn[snd];rewrite Mpt;reflexivity. }
pose proof(mapped_preserved _ _ _ _ Mpt Md)as Me.
assert(Nibble:exists nib,FLOOKUP(globals e)nibble_key=Some(ValWord nib) /\allocated_through(w2n nib+64)(globals e)).
{ destruct(ordinary_call_exit _ _ _ _ _ Mpt Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Run & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "mpt_init")=Some([],(function_body guestFn_mpt_init,One)))
by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Md) Fn Look)as ->.
exact(initializer_nibble_range (set_locals ls(dec_clock d)) z hp val (proj1 Md) Ptr Hi Run). }
destruct mpt_scratch_checks as(_ & _ & Excluded & Clean & Checked & NoHeapWrites).
exists ws;split;[exact W|split;[exact WLo|split]].
- intros key Name;rewrite Startup in Name.
destruct mpt_index_checks as(Keep & Safe & _).
pose proof(proj2(reached_keeps_key _ _ Keep _ _ _ _ (proj1 Me) Safe T5))as Same.
rewrite Same,Name in Val;injection Val as <-;exact Bound.
- destruct Nibble as(nib & Binding & NibFloor).
destruct nibble_key_checked as(NibClosed & After & _).
exists nib;split;[now rewrite Startup|split].
{ rewrite(proj2(reached_keeps_key _ _ NibClosed _ _ _ _ (proj1 Me) After T5));exact Binding. }
split.
+ assert(NoMemInit:forall p s args,reached after_mpt_startup e p s ->calls_here p(strlit "mem_init")args ->False).
{ intros p s args At Call.
pose proof(excluded_reach _ _ Excluded _ _ _ _ (proj1 Me) Clean At)as No.
destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];discriminate No. }
destruct(runtime_heap_floor after_mpt_startup e(w2n nib+64)(proj1 Me) NoMemInit
state_init_mark (proj2 cache_init_workspace_checks) Checked NoHeapWrites NibFloor _ u T5 Mark)
as(last & Here & Lo & _).
change(heap_ptr_at u last)in Here;unfold heap_ptr_at in Here;rewrite W in Here;injection Here as <-;exact Lo.
+ intros digits H.
rewrite Startup in H;unfold heap_ptr_at in H.
destruct NibFloor as(front & NibHeap & NibSpace & _).
rewrite H in NibHeap;injection NibHeap as <-;exact NibSpace.
Qed.

Theorem state_init_cache_workspace_order_with_nibble {F}(start u:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start (function_body guestFn_state_init)u ->
exists ws,heap_ptr_at u ws /\w2n sponge_frontier<=w2n ws /\
(forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->
w2n key+16<=w2n ws) /\
(exists nib,FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib) /\
FLOOKUP(globals u)nibble_key=Some(ValWord nib) /\w2n nib+64<=w2n ws).
Proof.
intros M Base Visit;destruct(state_init_cache_workspace_order_with_startup_nibble start u M Base Visit)
as(ws & Heap & Sponge & Key & nib & Nib & Local & Space & Earlier).
exists ws;split;[exact Heap|split;[exact Sponge|split;[exact Key|]]].
exists nib;exact(conj Nib(conj Local Space)).
Qed.
End Qze2d.

Module Qze2e.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qze2d Qz8e9 Qzab6 Qz8e8 Qz927 Qz876 Qz6ad Qz8e6 Qz88f Qz330 Qz18 Qz1e Qze1 Qz81 Qz5 Qz3 Qz23 Qz450 Qz17c Qz8ea Qz890 Qz8f Qz173 Qz54 Qze3 Qz318 Qz32a Qz32b Qz7.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Example state_init_keeps_nibble_pointer:
keeps_key nibble_key after_mpt_calls(function_body guestFn_state_init)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem initialized_attempt_nibble_origin input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start initialized_attempt_tail st ->
FLOOKUP(globals st)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key.
Proof.
intros D start Site.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
destruct(recover_sole_parent _ _ _ _ _ initialized_tail_parent (proj1 M) Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:initialized_attempt_tail<>discard "state_init" state_setup_args)by(vm_compute;discriminate);exfalso;apply N;exact Bad. }
destruct(ordinary_call_exit _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=guest_table)by exact(path_code _ _ (proj1 M) _ _ P).
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some(
[(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One)))
by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(At:reached Qz1e.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|]].
exact(returned_discard_has_clock _ _ _ _ Returned). }
destruct(state_init_cache_workspace_order_with_nibble start _ M (declaration_base _ _ _ D) At)
as(_ & _ & _ & _ & (nib & Startup & Binding & _)).
change(FLOOKUP(globals last)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key).
pose proof(run_keeps_key _ _ (proj1 nibble_key_checked) (function_body guestFn_state_init,set_locals ls(dec_clock pre))
C state_init_keeps_nibble_pointer _ _ Run)as Keep.
exact(eq_trans Keep(eq_trans Binding(eq_sym Startup))).
Qed.

Theorem initialized_system_nibble_origin input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys p u ->
FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key.
Proof.
intros D start Root Later.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct system_entry_after_state_init as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ From Later)as Route.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _
(path_code _ _ C _ _ Visit) Stable Route)).
exact(initialized_attempt_nibble_origin input ctxt s0 k st D Visit).
Qed.
End Qze2e.

Module Qze2f.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qzc43 Qz927 Qz44f Qzc0d Qzc08 Qzc09 Qz159 Qz8e9.

Open Scope N_scope.

Definition registered_witness_layout {F}(start s:state 64 F) ws lo hi:Prop:=
w2n sponge_frontier<=hi /\
(forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->
w2n key+16<=hi) /\
(forall digits,heap_ptr_at(startup_mpt_state start)digits ->w2n digits+640<=hi) /\
(forall nib,FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib) ->w2n nib+64<=hi) /\
(forall hash,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord hash) ->w2n hash+40<=hi) /\
exists tab arr count,memory s ws=panSem.Word tab /\w2n arr+16*count<=w2n ws /\
protected_registered_database s ws tab arr hi count lo hi.

Theorem registered_witness_layout_frame {F}(start s t:state 64 F) ws lo hi:
registered_witness_layout start s ws lo hi ->
memaddrs t=memaddrs s ->be t=be s ->memory t ws=memory s ws ->
(forall a,hi<=w2n a ->w2n a+8<=w2n ws ->memory t a=memory s a) ->
registered_witness_layout start t ws lo hi.
Proof.
intros(Sp & Key & Digits & Nibbles & Hash & tab & arr & count & Pointer & Extent & Registry) Dom Byte Saved Words.
split;[exact Sp|split;[exact Key|split;[exact Digits|split;[exact Nibbles|split;[exact Hash|]]]]].
exists tab,arr,count;split;[now rewrite Saved|split;[exact Extent|]].
exact(protected_registered_database_frame s t ws tab arr hi count lo hi Registry Dom Byte Words).
Qed.

Lemma witness_cache_record_before_heap {F}(s:state 64 F) hp ws item:
witness_storage_cache s hp ws item ->w2n ws+8<=w2n hp.
Proof.
intros(_ & _ & _ & Earlier & Ready).
assert(Header:instance_segments item(table_address item)88)by(left;auto).
pose proof(proj2(instance_span s hp item _ _ Ready Header));lia.
Qed.
End Qze2f.

Module Qze30.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qze2e Qz927 Qz8e9 Qz8d7 Qzcee Qzd14 Qz3ab Qz5d5 Qz31b Qz1e Qze1 Qz81 Qz5 Qz3 Qz159 Qz4f Qz44f Qze3.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Definition older_witness_word {F}(start:state 64 F) (ceiling a:word 64):=
w2n sponge_frontier<=w2n a /\ w2n a+8<=w2n ceiling /\
exists nib,FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib) /\w2n nib+64<=w2n a.

Lemma older_witness_word_min {F}(start:state 64 F)ceiling a:
older_witness_word start ceiling a ->88<=w2n a.
Proof.
intros(Sponge & _);assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia.
Qed.

Theorem returning_witness_keeps_older_word input ctxt s0 k sys en last lower base ceiling a ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_block_read en ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
heap_ptr_at en base ->w2n base<=w2n heap_limit ->w2n ceiling<=w2n base ->
older_witness_word start ceiling a ->
evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->lower<=clock last ->
memory last a=memory en a.
Proof.
intros D start Sys Visit Prior Saved H Max Fit (Sponge & Low & (nib & Startup & Room)) Run Cut.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
pose proof(path_code _ _ C _ _ At)as Ce.
assert(Ptr:FLOOKUP(globals en)nibble_key=Some(ValWord nib)).
{ rewrite(initialized_system_nibble_origin input ctxt s0 k sys after_block_read en D Sys Visit);exact Startup. }
apply(witness_word_kept en last a ret Ce);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last base nib a lower ret
D At H Max ltac:(lia) Ptr Room Sponge Prior Saved Run Cut).
Qed.

Import Qz54 Qze2f.

Definition witness_older_frame {F}(start s t:state 64 F) ceiling:Prop:=
memaddrs t=memaddrs s /\be t=be s /\
forall a,older_witness_word start ceiling a ->memory t a=memory s a.

Lemma witness_older_frame_trans {F}(start s t u:state 64 F) ceiling:
witness_older_frame start s t ceiling ->witness_older_frame start t u ceiling ->
witness_older_frame start s u ceiling.
Proof.
intros(D1 & B1 & W1)(D2 & B2 & W2);split;[now rewrite D2|split;[now rewrite B2|]].
intros a Guard;now rewrite W2,W1 by exact Guard.
Qed.

Lemma witness_older_frame_state {F}(start s t:state 64 F) ceiling:
state_frame t=state_frame s ->witness_older_frame start s t ceiling.
Proof.
intros E;split;[exact(f_equal (@memaddrs _ _)E)|split;[exact(f_equal (@be _ _)E)|]].
intros a _;exact(f_equal(fun x=>memory x a)E).
Qed.

Lemma witness_older_frame_words {F}(start s t:state 64 F) ceiling:
memaddrs t=memaddrs s ->be t=be s ->
(forall a,88<=w2n a ->w2n a+8<=w2n ceiling ->memory t a=memory s a) ->
witness_older_frame start s t ceiling.
Proof.
intros Dom Byte Words;split;[exact Dom|split;[exact Byte|]].
intros a Guard;exact(Words a (older_witness_word_min start ceiling a Guard)(proj1(proj2 Guard))).
Qed.

Theorem witness_older_frame_preserves_layout {F}(start s t:state 64 F) ceiling ws lo hi:
witness_older_frame start s t ceiling ->registered_witness_layout start s ws lo hi ->
w2n ws+8<=w2n ceiling ->hi<=w2n ws ->
(exists nib,FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib)) ->
registered_witness_layout start t ws lo hi.
Proof.
intros(Dom & Byte & Words)Layout Space Upper(nib & Binding).
pose proof Layout as(Sponge & _ & _ & Nibble & _).
pose proof(Nibble nib Binding)as Room.
refine(registered_witness_layout_frame start s t ws lo hi Layout Dom Byte _ _).
- apply Words;split;[lia|split;[exact Space|exists nib;split;[exact Binding|lia]]].
- intros a Above Below;apply Words;split;[lia|split;[lia|exists nib;split;[exact Binding|lia]]].
Qed.
End Qze30.

Module Qze31.
Import Qz8b7.
Import Qzdf5 Qze19 Qzd65.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qzd66.
Import Qze1b Qzdf5 Qzcee Qzd14 Qze2c Qzd0e Qz621 Qz670.
Definition dispatch_recipient_word {F}(en:state 64 F)(msg a:word 64):=contained_word msg 176 a \/(scratchStart<=w2n a /\dispatch_order en a).
Lemma forget_recipient_order {F}(en:state 64 F)msg a:dispatch_recipient_word en msg a ->message_external_word msg a.
Proof. intros[O|(H & _)];[now left|now right]. Qed.
Lemma dispatch_witness_table_word input ctxt s0 k sys dispatch en last lower bs tx msg fence first owns rv a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch after_block_read en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
message_tables_owning en bs tx msg fence first owns ->w2n sponge_frontier<=w2n bs ->dispatch_recipient_word dispatch msg a ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->memory last a=memory en a.
Proof.
intros D start Sys Active Site U P (hp & old & fresh & warm & Hp & Al & Hi & BsFit & TxFit & F0 & F1 & F2 & Bs & _) Floor Obs Run Time.
pose proof(reached_trans _ _ _ _ _ _ Active Site)as W;pose proof(reached_trans _ _ _ _ _ _ Sys W)as Root.
destruct(initialized_system_nibble_order input ctxt s0 k sys after_block_read en D Sys W)as(owner & nib & B & Nib & Nlo);rewrite Bs in B;injection B as <-.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct Obs as[(L & End)|(High & Order)].
- apply(witness_word_kept en last a rv (path_code _ _ C _ _ Root));[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D Root Hp Hi ltac:(lia) Nib);try assumption;lia.
- apply(dispatch_witness_mark_cell input ctxt s0 k dispatch en last rv nib a D (reached_trans _ _ _ _ _ _ Sys Active) Site High Order Nib);[change(w2n hp<=scratchStart)in Hi;lia|exact Run].
Qed.
Import Qze30 Qzd5d.
Theorem dispatch_block_lookup_words_with_older input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch block_lookup_tail st ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
message_tables_owning st bs tx msg fence first owns ->w2n sponge_frontier<=w2n bs ->
has_word st(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
message_tables_owning last bs tx msg fence first owns /\
(forall a,dispatch_recipient_word dispatch msg a ->memory last a=memory st a) /\
(forall a,older_witness_word start bs a ->memory last a=memory st a).
Proof.
intros D start Sys EntryD LocalSite U P G Floor Addr Fit Query Run Time.
pose proof(reached_trans _ _ _ _ _ _ EntryD LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(block_lookup_frame_reached_read _ _ st last target rv LocalSite (proj1 Ms) Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- split;[|split;intros a _;change(memory(state_frame last)a=memory st a);now rewrite Eq].
change(message_tables_owning(state_frame last) bs tx msg fence first owns);rewrite Eq;exact G.
- assert(MarkG:message_tables_owning en bs tx msg fence first owns)by(change(message_tables_owning(state_frame en) bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
destruct(owned_mark_message_block_read_words en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin & Kept).
assert(Gw:message_tables_owning before bs tx msg fence first owns)by(change(message_tables_owning(state_frame before) bs tx msg fence first owns);rewrite Next;exact Fin).
pose proof(reached_trans _ _ _ _ _ _ EntryD AtW)as SysW;pose proof(reached_return_time _ _ _ _ SysW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(owned_message_witness_return input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first owns Cover rv D Sys SysW U P Gw Floor Read ltac:(lia))as Gt.
split;[change(message_tables_owning(state_frame last) bs tx msg fence first owns);rewrite Exit;exact Gt|].
assert(Chain:forall a,framed_table_word owns a ->memory done_ a=memory before a ->memory last a=memory st a).
{ intros a Owned W.
change(memory(state_frame last)a=memory st a);rewrite Exit;change(memory done_ a=memory st a);rewrite W.
change(memory(state_frame before)a=memory st a);rewrite Next;change(memory fin a=memory st a).
rewrite(Kept a Owned);change(memory(state_frame en)a=memory st a);now rewrite Entry. }
split.
+ intros a Obs;apply Chain.
* exact(proj1(message_external_region en bs tx msg fence first owns a MarkG
(Cover _ _ (or_intror(conj eq_refl eq_refl))) (forget_recipient_order _ _ _ Obs))).
* exact(dispatch_witness_table_word input ctxt s0 k sys dispatch before done_ lower bs tx msg fence first owns rv a
D Sys EntryD AtW U P Gw Floor Obs Read ltac:(lia)).
+ intros a Older;apply Chain.
* left;exists(n2w 88),(w2n bs+80-88);split.
-- apply Cover;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto.
-- unfold contained_word;change(w2n(n2w 88:word 64))with 88.
pose proof(older_witness_word_min _ _ _ Older);pose proof(proj1(proj2 Older));lia.
* pose proof Gw as(hp & old & fresh & warm & Hp & _ & Max & BsFit & TxFit & Fence & Message & Header & _).
exact(returning_witness_keeps_older_word input ctxt s0 k sys before done_ lower hp bs a rv
D Sys SysW U P Hp Max ltac:(lia) Older Read ltac:(lia)).
Qed.
Theorem dispatch_block_lookup_words input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch block_lookup_tail st ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
message_tables_owning st bs tx msg fence first owns ->w2n sponge_frontier<=w2n bs ->
has_word st(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
message_tables_owning last bs tx msg fence first owns /\forall a,dispatch_recipient_word dispatch msg a ->memory last a=memory st a.
Proof.
intros D start Sys At Visit U P Group Floor Addr Fit Query Run Time.
destruct(dispatch_block_lookup_words_with_older input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target rv
D Sys At Visit U P Group Floor Addr Fit Query Run Time)as(Post & Keep & _).
exact(conj Post Keep).
Qed.
End Qze31.

Module Qze32.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz1 Qz54 Qze0 Qz81 Qz67 Qz5 Qze1 Qz8c3 Qz1c6 Qz8c4 Qz8cc Qze3 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import asm.
Import Qzab7 Qz8dd Qz906 Qz4f Qz4f8 Qz3ab Qz159 Qz31e Qze1.
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation codebody:=(function_body guestFn_get_code).
Local Abbreviation opttail:=(after_account_mark opt).
Import Qzcba Qzcbd Qzbfd.
Local Opaque guestAst guest_table tx_heap_env.
Import Qzcbe.
Definition matched_account_return {F} root(start result lookup:state 64 F):=exists get final acc args ls value,
reached root start (function_body guestFn_get_account)get /\evaluate(function_body guestFn_get_account,get)=(Some(panSem.Return acc),final) /\
extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some args /\lookup_code guest_table(strlit "get_account_optional")args=Some(function_body guestFn_get_account_optional,(ls,One)) /\
evaluate(function_body guestFn_get_account_optional,set_locals ls(dec_clock get))=(Some(panSem.Return value),result) /\state_frame lookup=state_frame final.
Lemma ext_return_code_link {F} root (start ex ef:state 64 F) target ev:
reached root start ext ex ->code ex=guest_table ->has_word ex(strlit "addr")target ->
evaluate(ext,ex)=(Some(panSem.Return ev),ef) ->
exists mark after result val lookup codefin cv,has_word mark(strlit "addr")target /\state_frame mark=state_frame ex /\
evaluate(mark_read_call 8 "addr",mark)=(None,after) /\reached root start opttail after /\
evaluate(opttail,after)=(Some(panSem.Return val),result) /\
reached root start codebody lookup /\evaluate(codebody,lookup)=(Some(panSem.Return cv),codefin) /\
has_word lookup(strlit "addr")target /\state_frame ef=state_frame codefin /\matched_account_return root start result lookup /\
(forall low,mapped ex ->allocated_through low(globals ex) ->allocated_through low(globals lookup)) /\
(forall hp limit bs tab,mapped ex ->heap_ptr_at result hp ->w2n hp<=w2n heap_limit ->w2n limit<=w2n hp ->block_read_layout result limit bs tab ->
exists next,heap_ptr_at lookup next /\w2n hp<=w2n next<=w2n heap_limit /\block_read_layout lookup limit bs tab) /\
(forall hp,mapped ex ->heap_ptr_at result hp ->w2n hp<=w2n heap_limit ->exists next,heap_ptr_at lookup next /\w2n hp<=w2n next<=w2n heap_limit /\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result /\be lookup=be result /\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a)) /\
forall hp owner tab stop,mapped ex ->heap_ptr_at ex hp ->w2n hp<=w2n heap_limit ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->
code_row_at result owner tab stop ->code_row_at lookup owner tab stop.
Proof.
intros At C Addr Run.
change(evaluate(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](local_tail ext),ex)=(Some(panSem.Return ev),ef))in Run.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & acc & endget & endext & A & L & GetAt & Get & Post & Tail & ExtExit).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof L as FirstLookup;rewrite C in FirstLookup.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(get:=st)in * end.
assert(B:has_word get(strlit "addr")target)by reflexivity.
change(evaluate(DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")](local_tail(function_body guestFn_get_account)),get)=(Some(panSem.Return acc),endget))in Get.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ GetAt Get)as(args & pc & ls & rt & v & z & last & Args & Lk & OptAt & Body & _).
assert(Original:extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some args)by exact Args.
change(lookup_code(code ex)(strlit "get_account_optional")args=Some(pc,(ls,rt)))in Lk;rewrite C in Lk;pose proof Lk as Lookup.
cbn[extra.OPT_MMAP eval]in Args;rewrite B in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(opt,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite Decl in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
lazymatch type of Body with evaluate(_,?st)=_=>set(mark:=st)in * end.
change(evaluate(opt,mark)=(Some(panSem.Return v),z))in Body;change(reached root start opt mark)in OptAt.
pose proof Body as OptBody;rewrite(proj1 installed_account_marks)in Body,OptAt.
destruct(returning_sequence (mark_read_call 8 "addr") _ _ _ _ eq_refl Body)as(after & Mark & OptTail).
lazymatch type of Tail with evaluate(_,?st)=_=>set(caller:=st)in * end.
assert(Ac:has_word caller(strlit "addr")target)by(unfold caller,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ Post Tail)as(actual & f & locs & sh & cv & fin & lastc & Ar & Look & CodeAt & Code & TailAt & TailEnd & TailExit).
assert(Cc:code caller=guest_table)by(change(code endget=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
assert(Fc:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(codebody,Comb[One;One])))by(vm_compute;reflexivity).
lazymatch type of Ar with extra.OPT_MMAP _ ?es=_=>change(extra.OPT_MMAP(eval caller)es=Some actual)in Ar end.
cbn[extra.OPT_MMAP]in Ar;destruct(eval caller (panLang.Load One(panLang.Op asm.Add [Var Local(strlit "a");panLang.Const(n2w 48)])))as[h|]eqn:Hash in Ar;[|discriminate Ar].
change(eval caller(Var Local(strlit "addr")))with(FLOOKUP(locals caller)(strlit "addr"))in Ar;rewrite Ac in Ar;injection Ar as <-.
unfold lookup_code in Look;rewrite Cc,Fc in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Code with evaluate(_,?en)=_=>exists mark,after,z,v,en,fin,cv end.
split;[reflexivity|split;[reflexivity|split;[exact Mark|split;[eapply reached_child;[exact OptAt|apply seq_right_run;exact Mark]|split;[exact OptTail|split;[exact CodeAt|split;[exact Code|split;[reflexivity|]]]]]]]].
split.
{ rewrite ExtExit,TailExit,(direct_return_frame _ _ _ _ TailEnd);reflexivity. }
split.
{ exists get,endget,acc,[ValWord target];eexists;exists v;split;[exact GetAt|split;[exact Get|split;[exact Original|split;[exact Lookup|split;[exact OptBody|reflexivity]]]]]. }
split.
{ intros low M Floor;exact(tx_heap_env_sound low (strlit "get_account") account_heap_checked _ _ _ _ FirstLookup (dec_clock ex) endget acc M Floor Get). }
split.
{ intros hp limit bs tab M H Hi Bound Layout.
destruct(optional_return_block_slice get endget acc M Get)as(ys & lx & vx & zx & Ay & Ly & Gy & Carry).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in Ay;rewrite Original in Ay;injection Ay as <-;rewrite Lookup in Ly;injection Ly as <-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as <- <-.
exact(Carry hp limit bs tab H Hi Bound Layout). }
split.
{ intros hp M H Hi.
destruct(optional_return_memory_frame get endget acc M Get)as(ys & lx & vx & zx & Ay & Ly & Gy & Carry).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in Ay;rewrite Original in Ay;injection Ay as <-;rewrite Lookup in Ly;injection Ly as <-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as <- <-.
exact(Carry hp H Hi). }
intros hp owner tab stop M H Fit O T Row.
destruct(code_row_from_account_return get endget hp acc M H Fit Get)as(ys & lx & vx & zx & Ay & Ly & Gy & Carry).
rewrite Original in Ay;injection Ay as <-;rewrite Lookup in Ly;injection Ly as <-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as <- <-.
exact(Carry owner tab stop O T Row).
Qed.
End Qze32.

Module Qze33.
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
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaad.
Import Qzaaf Qz8b5 Qz8b1.
Import Qzab4 Qzcfa Qzdc0 Qzd05.
Definition guarded_delegation(p:prog 64):=match p with
|If _ (Seq (Call _ f _) _) Skip=>bool_decide(f=strlit "set_delegation")|_=>false end.
Example empty_depth_plan:invariant_check(fun p=>pure_statement p||guarded_delegation p)
(fun f=>bool_decide(f=strlit "prepare_dispatch"))depth_prepare=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delegation_arm_preserves {F}(en:state 64 F) (P:state 64 F->Prop)p:
(forall s site,reached depth_prepare en site s ->delegation_site site=false) ->
guarded_delegation p=true ->preserves_phrase depth_prepare en P p.
Proof.
intros Never Checked;unfold guarded_delegation in Checked;solve_mark_match Checked;apply bool_decide_spec in Checked;subst.
intros s r t At Prior Run Flow;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
match type of Run with context[eval s ?guard]=>destruct(eval s guard)as[[[w]| |]|]eqn:G end;try solve[injection Run as _ <-;exact Prior].
destruct(negb(bool_decide(w=n2w 0)))eqn:Choice in Run.
- exfalso;lazymatch type of At with reached _ _ (If ?g ?yes ?no) _=>pose proof(branch_run g yes no s w G)as Step end;rewrite Choice in Step;cbn in Step.
pose proof(reached_child _ _ _ _ _ _ At Step)as Arm.
lazymatch type of Arm with reached _ _ (Seq ?a ?b) ?u=>pose proof(reached_child _ _ _ _ _ _ Arm (seq_left_run a b u))as Call end.
pose proof(Never _ _ Call)as Bad;discriminate Bad.
- rewrite evaluate_eqn in Run;injection Run as _ <-;exact Prior.
Qed.
Theorem empty_depth_preserves {F}(en:state 64 F) ev msg te (P:state 64 F->Prop) r t:
(forall s t,memory_globals t=memory_globals s ->P s ->P t) ->
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->gas_cell en msg 8=panSem.Word te ->
gas_cell en te 152=panSem.Word(n2w 0) ->
(forall entry,reached depth_prepare en dispatch_body entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord ev) ->
gas_cell entry ev 112=panSem.Word msg ->P entry ->forall out fin,evaluate(dispatch_body,entry)=(out,fin) ->
finish_or_error out ->P fin) ->
evaluate(depth_prepare,en)=(r,t) ->finish_or_error r ->P en ->P t.
Proof.
intros Same M Ev Fr Cells V Ext Link Zero Data Run Flow Init.
assert(De:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(fun s site=>empty_depth_no_delegation en s ev msg te site (proj1 M) Ev De V Link Zero)as Never.
assert(Auth:dispatch_prefix_frame en(ev+n2w 112)%w depth_authorizations).
{ apply(authorization_message_cell en ev msg M Ev Cells V Ext (proj1 Fr)).
intros p s args b ls rt At Here;pose proof(Never _ _ At)as N.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate N. }
assert(Keep:preserves_phrase depth_prepare en P depth_prepare).
{ refine(invariant_check_sound _ _ P Same _ _ _ _ _ empty_depth_plan).
- intros p Q;apply orb_true_iff in Q as[Pure|Arm];[|exact(delegation_arm_preserves en P p Never Arm)].
intros s out z At Prior E _;exact(Same _ _ (arithmetic_read_only_sound _ (@no_reads_sound _) p Pure s z out (path_code _ _ (proj1 M) _ _ At) E) Prior).
- intros site f args Q Here;apply bool_decide_spec in Q;subst f.
intros s b ls rt o z At Prior Enter E Good;pose proof Enter as(vs & Args & L & _).
assert(Fn:FLOOKUP guest_table(strlit "prepare_dispatch")=Some([],(dispatch_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(path_code _ _ (proj1 M) _ _ At)Fn L)as ->.
assert(Root:reached depth_prepare en dispatch_body(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[apply(called_run _ _ _ _ _ _ _ Enter)|apply(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ (proj1 M) depth_keeps_active At))as G.
exact(Data _ Root (eq_trans G Ev) (original_dispatch_message en s ev msg site args (proj1 M) V Auth At Here)(Same s (set_locals ls(dec_clock s)) eq_refl Prior)o z E Good). }
apply(Keep _ r _ (reached_root _ _) Init Run);destruct r as[[| | | |v|tag ex|event]|];exact Flow || contradiction.
Qed.
End Qze33.

Module Qze34.
Import Base Classical.
Import words alignment.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz1e Qz3 Qz5 Qz81 Qze1 Qz2ac Qz18 Qz23 Qz450 Qz3de Qz2ea Qz771 Qz89b Qz8ae Qz5d5 Qz330 Qz63 Qz2e0 Qz897 Qz899 Qz3b4 Qz3da Qz49e Qz2c2 Qzd4 Qz32b Qz3b5 Qz896 Qz1 Qz4a Qz1da Qzef Qz3b6 Qz3dc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzde Qz2c4.
Import Qzd0f Qz8b1 Qz54 Qz8aa Qz173 Qze7 Qz329.
Lemma preparation_open_field_path {F}(start s:state 64 F):code start=guest_table ->
reached Qz1e.entry_call start preparation s ->
exists en z msg ret,reached Qz1e.entry_call start frame_open_body en /\
has_word en(strlit "msg")msg /\has_word en(strlit "kind")(n2w 0) /\has_word s(strlit "msg")msg /\
evaluate(frame_open_body,en)=(Some(panSem.Return ret),z) /\state_frame s=state_frame z /\clock s=clock z.
Proof.
intros C R.
destruct preparation_origins as(_ & B & D).
destruct checked_child_restore_parents as(_ & _ & _ & _ & _ & _ & _ & _ & A).
destruct(recover_sole_parent _ _ _ _ _ A C R eq_refl)as(u & Ready & Step).
unfold Qz32b.after_open_site in Step;inversion Step;subst.
destruct(recover_sole_parent _ _ _ _ _ B C Ready eq_refl) as(v & Skip & Next);unfold root_open_cont in Next;inversion Next;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
destruct(recover_sole_parent _ _ _ _ _ D C Skip eq_refl) as(x & Open & Call).
pose proof(path_code _ _ C _ _ Open) as Cx;unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
assert(Fn:FLOOKUP guest_table(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(function_body guestFn_frame_open,One))) by(vm_compute;reflexivity);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx Fn L) as Bad;discriminate Bad end.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof E as(vs & Args & L & _) end.
cbn [extra.OPT_MMAP eval loc] in Args;destruct(FLOOKUP(locals x)(strlit "msg")) as[msg|] eqn:Vmsg in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(function_body guestFn_frame_open,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cx,Fn in L;destruct(_ && _)%bool eqn:Shape in L;[injection L as EQ1 EQ2 EQ3;try subst|discriminate L].
apply andb_true_iff in Shape as(_ & Rel);apply bool_decide_spec in Rel;inversion Rel as[|a v aa vv Sh Rest];subst;destruct(shaped_one msg (eq_sym Sh)) as[m ->].
match goal with Run:evaluate(_,?en)=(Some(panSem.Return ?rv),?z) |- _=>exists en,z,m,rv end.
split;[eapply reached_child;[exact Open|eapply bound_run;eassumption]|].
split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Vmsg|auto]]].
Qed.
Import Qzdbc Qzd7b Qz6f5.
Theorem initialized_preparation_heap input ctxt s0 k s child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start preparation s ->lower<=clock s ->active_child s child ->
exists en msg,reached Qz1e.entry_call start frame_open_body en /\has_word en(strlit "msg")msg /\
gas_cell s child 112=panSem.Word msg /\w2n msg+176<=scratchStart /\
(forall a,w2n a<scratchStart ->memory s a=memory en a).
Proof.
intros D start U P At Time Active.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
destruct(preparation_open_field_path start s C At)as(en & z & msg & ret & Open & Msg & Kind & Arg & Run & End & Clock).
destruct(preparation_message_region start s lower M B U P At Time)as(m & Arg' & Ext);unfold has_word in Arg,Arg';rewrite Arg in Arg';injection Arg' as <-.
pose proof(path_mapped _ _ _ _ M Open)as Me;pose proof(opening_uses_clock en z _ Run)as Tick.
destruct(opening_entry_arenas start en (lower+1) M B U P Open ltac:(lia))as(hp & fp & sp & (Hp & Fp & Sp) & Lo & Hi & Floor & Order & Top & Ah & Af & As_).
pose proof(installed_frame_words input ctxt s0 k Qz1e.entry_call frame_open_body en (strlit "cur_cont") D Open ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k Qz1e.entry_call frame_open_body en (strlit "ev") D Open ltac:(cbn;auto))as(parent & Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia;assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
set(len:=load_table(memory en)msg 120);pose proof(load_cell_word en msg 120)as L;destruct(gas_cell en msg 40)as[g]eqn:G;destruct(gas_cell en msg 48)as[bank]eqn:Bank.
pose proof(returned_frame_open_length en z parent msg fp sp len _ Me Ev Msg Fp Sp Order (or_introl Gap) Room L Run)as Len.
destruct(frame_open_disjoint_memory en z parent(n2w 0)msg fp sp len g bank _ Me Ev Cur Kind Msg Fp Sp Order
(or_introl Gap) Room L Len G Bank Run)as(f & _ & _ & Ef & _ & Field & _).
pose proof(installed_frame_words input ctxt s0 k Qz1e.entry_call frame_open_body en (strlit "evm_empty") D Open ltac:(cbn;auto))as Empty.
destruct(opening_heap_frame en z parent(n2w 0)msg hp fp sp ret Me Empty (conj Hp(conj Fp Sp))
(conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_))))))) (or_introl Gap) Room Len Ev Cur Kind Msg Run)as(_ & Keep & _).
unfold active_child in Active;rewrite(f_equal (@globals _ _) End:globals s=globals z),Ef in Active;injection Active as <-.
exists en,msg;split;[exact Open|split;[exact Msg|]].
rewrite(f_equal (@memory _ _) End:memory s=memory z);split;[unfold gas_cell;now rewrite(f_equal (@memory _ _) End:memory s=memory z)|auto].
Qed.
Theorem initialized_preparation_field input ctxt s0 k s child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start preparation s ->lower<=clock s ->active_child s child ->
exists msg,gas_cell s child 112=panSem.Word msg /\w2n msg+176<=scratchStart.
Proof.
intros D start U P At Time Active.
destruct(initialized_preparation_heap input ctxt s0 k s child lower D U P At Time Active)as(en & msg & _ & _ & V & Ext & _).
exists msg;auto.
Qed.
End Qze34.

Module Qze35.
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
Import Qz4e8 Qz2c4 Qz60f Qz2c2.
Import Qz6ae Qz76 Qz67 Qz40.
Import Qzd79 Qz61d.
Theorem heap_message_record_layout {F} (s t:state 64 F) parent kind msg ret :
mapped s ->guest_arenas s ->w2n msg+176<=scratchStart -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) -> continuation_word s ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child /\ handler_frame_cells child /\gas_cell t child 112=panSem.Word msg /\scratchStart<=w2n rec /\(rec+n2w 16)%w<>(msg+n2w 48)%w.
Proof.
intros Map Arenas Range Ev Cont K Msg E.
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
destruct (frame_new_publishes_message entry u msg val Map eq_refl New) as (child & -> & Arena & Cells & Field).
lazymatch type of Tail with evaluate(_,?st)=_=>set (v:=st) in Tail end.
assert (Ch:has_word v (strlit "child") child) by (unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof (returns_binding_sound _ _ checked_open_return v z child ret Ch Tail) as Result.
rewrite Result in Ret;injection Ret as <-.
assert (Cv:code v=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Av:guest_arenas v) by exact(frame_new_keeps_arenas entry u _ Map Arenas New Logic.I).
destruct(frame_open_tail_record_floor v z child parent kind msg ret Cv Av Arena (continuation_word_preserved _ _ _ _ (Cont:continuation_word entry) New))
as(ptr & Cur & Floor);try exact Ch;try exact Tail;try solve[unfold v,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity].
destruct(frame_open_publishes_message s _ parent kind msg ret Map Ev Cont K Msg E) as(actual & record & Eq & Act & Active & Gap & Geom & Stored).
rewrite Result in Eq;injection Eq as <-;change(FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord record)) in Active;
rewrite Cur in Active;injection Active as <-.
exists child,ptr;split;[exact Result|split;[exact Act|split;[exact Cur|split;[exact Gap|split;[exact Geom|split;[exact Stored|]]]]]].
split;[exact Floor|].
intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by(unfold scratchStart in Range,Floor;pose proof(proj1 Geom);change(dimword 64) with 18446744073709551616 in *;lia);lia.
Qed.
End Qze35.

Module Qze36.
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
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.




Import Qzab3.

Import Qz8b1 Qz8b5 Qzd0e Qze07.
Import Qze08 Qzac9 Qz4a2.


Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Import Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2.
Import Qz3df Qz3e1.
Import Qz23 Qz173.
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import Qz621 Qz86f Qz620.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3.
Import Qzaa4 Qzaa5.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaaf.
Import Qzcf7 Qzcf8 Qzcf9 Qzab0.
Import Qzd04 Qzd05 Qzd06 Qzd07 Qzcfa.
Import Qzab4 Qzd08 Qz6b4 Qzd0b Qzd0d Qz63.
Import Qz4cb Qz491 Qz48f Qz48e.
Import Qz5d5 Qz330 Qz8af Qz2bc Qz60f Qz197 Qz56.
Import Qze33 Qz4e8 Qz378 Qzdc0 Qzdbe.
Import Qz31b Qz321 Qz1c6 Qz320 Qze0 Qz896 Qz301 Qz897 Qze34 Qzd0f Qze35 Qz36e Qz2e9 Qz328 Qze3.
Theorem reached_preparation_record_floor input ctxt s0 k lower s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start preparation s ->lower<=clock s ->
exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(preparation_open_field_path start s (proj1 M) Site)as(op & z & msg & ret & Open & Arg & K & Msg & Run & End & Clock).
destruct(preparation_message_region start s lower M B U P Site Time)as(m & W & Ext);unfold has_word in W,Msg;rewrite Msg in W;injection W as <-.
pose proof(opening_uses_clock op z ret Run)as Tick;pose proof(opening_entry_arenas start op (lower+1) M B U P Open ltac:(lia))as Arena.
pose proof(installed_frame_words input ctxt s0 k Qz1e.entry_call frame_open_body op (strlit "cur_cont") D Open ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k Qz1e.entry_call frame_open_body op (strlit "ev") D Open ltac:(cbn;auto))as(parent & Ev).
destruct(heap_message_record_layout op z parent(n2w 0)msg ret (path_mapped _ _ _ _ M Open) Arena Ext Ev Cur K Arg Run)as(ch & rec & _ & _ & R & _ & _ & _ & Low & _).
exists rec;rewrite(f_equal (@globals _ _) End:globals s=globals z);auto.
Qed.
End Qze36.

Module Qze37.
Import Base.
Import panLang.
Import panSem panProps.
Import Qz44a Qz5f3 Qz81 Qz479 Qz55.

Open Scope N_scope.

Theorem reached_ordinary_while_entries {F}(root:prog 64)(start:state 64 F)
(P:state 64 F->Prop) g b:
(forall s t,memory_globals t=memory_globals s ->P s ->P t) ->
ordinary_with_bytes b=true ->preserves_phrase root start P b ->
forall s q t,reached root start (While g b)s ->P s ->reached(While g b)s q t ->
exists head,reached root start (While g b)head /\P head /\
((q=While g b /\t=head) \/
(reached root start b(dec_clock head) /\P(dec_clock head) /\reached b(dec_clock head)q t)).
Proof.
intros Same Ordinary Body s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> q t Head Live At.
destruct(reach_first _ _ _ _ At)as[(<- & <-)|(body & u & Edge & Within)].
- exists s;repeat first[assumption|reflexivity|left|split].
- inversion Edge;subst.
+ exists s;split;[exact Head|split;[exact Live|right]].
exact(conj(reached_child _ _ _ _ _ _ Head Edge)
(conj(Same s (dec_clock s) eq_refl Live) Within)).
+ assert(StepBody:reached root start b(dec_clock s)).
{ eapply reached_child;[exact Head|eapply while_body_run;eassumption]. }
assert(Initial:P(dec_clock s))by exact(Same s (dec_clock s)eq_refl Live).
assert(Iteration:evaluate(b,dec_clock s)=(None,u)).
{ match goal with Run:evaluate(b,dec_clock s)=(?result,u),
Next:?result=None \/?result=Some Continue|-_ =>
pose proof(byte_flow_sound b Ordinary _ _ _ Run)as Outcome;
destruct Next as[-> | ->];[exact Run|contradiction]
end. }
assert(Decrease:clock u<clock s).
{ pose proof(evaluate_clock _ _ _ _ Iteration)as Le;change(clock u<=clock s-1)in Le;lia. }
exact(IH (clock u) Decrease u eq_refl q t (reached_child _ _ _ _ _ _ Head Edge)
(Body _ _ _ StepBody Initial Iteration Logic.I)Within).
Qed.
End Qze37.

Module Qze38.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz81 Qze1 Qz42 Qz318 Qz44a Qz4f9.
Import Qz5f3 Qz479 Qze37 Qz60c Qz55 Qz31e Qzf7.
Section Prefix.
Variables (mark:prog 64->bool)(allow:funname->bool)(leaf:prog 64->bool)(callee:funname->bool).
Fixpoint reached_prefix_check(p:prog 64):bool:=
if excludes_site mark allow p then true else match p with
|Dec _ _ _ b=>reached_prefix_check b
|Seq a b=>reached_prefix_check a &&reached_prefix_check b &&(excludes_site mark allow b ||invariant_check leaf callee a)
|If _ a b=>reached_prefix_check a &&reached_prefix_check b
|While _ b=>reached_prefix_check b &&ordinary_with_bytes b &&invariant_check leaf callee b
|DecCall _ _ f _ b=>allow f &&(excludes_site mark allow b ||callee f) &&reached_prefix_check b
|Call(Some(_,None))f _=>allow f
|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,memory_globals t=memory_globals s ->P s ->P t.
Hypothesis leaves:forall p,leaf p=true ->preserves_phrase root start P p.
Hypothesis calls:forall p f args,callee f=true ->calls_here p f args ->preserves_invocation root start P p f args.
Hypothesis closed:forallb(excluded_entry mark allow)(functions guestAst)=true.
Theorem reached_prefix_sound p:reached_prefix_check p=true ->forall s q t,code s=guest_table ->
reached root start p s ->P s ->reached p s q t ->mark q=true ->P t.
Proof.
induction p;intros Check st site fin C Root Init At Mark;cbn[reached_prefix_check]in Check;
match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;
try solve[pose proof(excluded_reach mark allow closed _ _ _ _ C Safe At);congruence];try discriminate Check;
destruct(reach_first _ _ _ _ At)as[(_ & ->)|(x & u & Edge & Tail)];try exact Init;
pose proof(child_code _ _ _ _ C Edge)as Cu;pose proof(reached_child _ _ _ _ _ _ Root Edge)as Next;
repeat rewrite andb_true_iff in Check.
- inversion Edge;subst;eapply IHp;[exact Check|exact Cu|exact Next|exact(same st (set_var m val st) eq_refl Init)|exact Tail|exact Mark].
- destruct Check as((L & R) & Prefix);inversion Edge;subst.
+ eapply IHp1;eassumption.
+ eapply IHp2;[exact R|exact Cu|exact Next| |exact Tail|exact Mark].
apply orb_true_iff in Prefix as[Bad|Good];[pose proof(excluded_reach mark allow closed _ _ _ _ Cu Bad Tail);congruence|].
eapply(invariant_check_sound root start P same leaf callee leaves calls _ Good);[eapply reached_child;[exact Root|apply seq_left_run]|exact Init|eassumption|exact Logic.I].
- destruct Check as(L & R);inversion Edge;subst;match type of Tail with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct Check as((Prefix & Ordinary) & Body).
destruct(reached_ordinary_while_entries root start P e p same Ordinary
(invariant_check_sound root start P same leaf callee leaves calls _ Body) st site fin Root Init At)
as(head & AtHead & Live & [(_ & ->)|(BodyAt & BodyLive & InBody)]).
+ exact Live.
+ assert(StartCode:code start=guest_table)by(rewrite <-(reached_code _ _ _ _ Root);exact C).
exact(IHp Prefix _ _ _ (path_code _ _ StartCode _ _ BodyAt)BodyAt BodyLive InBody Mark).
- destruct o as[[dst [handler|]]|];try discriminate Check;inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allow closed _ _ _ _ _ _ C E Check)as Off end.
pose proof(excluded_reach mark allow closed _ _ _ _ Cu Off Tail);congruence.
- destruct Check as((Allowed & Effect) & Rest);inversion Edge;subst.
+ match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allow closed _ _ _ _ _ _ C E Allowed)as Off end.
pose proof(excluded_reach mark allow closed _ _ _ _ Cu Off Tail);congruence.
+ apply orb_true_iff in Effect as[Excluded|Paid].
{ pose proof(excluded_reach mark allow closed _ _ _ _ Cu Excluded Tail);congruence. }
eapply IHp;[exact Rest|exact Cu|exact Next| |exact Tail|exact Mark].
lazymatch goal with E:Qz81.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>
lazymatch goal with |-P ?endp=>apply(same z endp eq_refl)end;eapply(calls (DecCall m (shape_of val) m0 l x) m0 l Paid (conj eq_refl eq_refl));[exact Root|exact Init|exact E|exact B|exact Logic.I]end.
Qed.
End Prefix.
End Qze38.

Module Qze39.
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
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaaf.
Import Qzcf7 Qzcf8 Qzcf9 Qzab0.
Import Qzab4 Qzab3 Qz378.
Import Qzcfa.
Import Qze38 Qzd05 Qz382 Qz4f Qz159.




Definition warm_prefix_queries:=List.map strlit ["get_pre_state_account";"is_account_alive";"ext_code_of"].
End Qze39.

Module Qze3a.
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
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.




Import Qzab3.

Import Qz8b1 Qz8b5 Qzd0e Qze07.
Import Qze08 Qzac9.


Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Import Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2.
Import Qz3df Qz3e1.
Import Qz23 Qz173.
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qzd3 Qz61a Qz61b Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import Qz621 Qz86f Qz620.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3.
Import Qzaa4 Qzaa5.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaaf.
Import Qzcf7 Qzcf8 Qzab0.
Import Qzd04 Qzd05 Qzd06 Qzd07 Qzcfa.
Import Qzab4 Qzd08 Qz6b4 Qzd0b Qzd0d Qz63.
Import Qz4cb Qz491 Qz48f Qz48e.
Import Qz5d5 Qz330 Qz8af Qz2bc Qz60f Qz197 Qz56.
Import Qze33 Qz4e8 Qz378 Qzdc0 Qzdbe.
Import Qz31b Qz321 Qz1c6 Qz320 Qze0 Qz896 Qz301 Qz897 Qze34 Qzd0f Qze35 Qz36e Qz2e9 Qz328 Qze3.
Import Qze36 Qzced Qz874 Qz873 Qz8d6 Qz3b7 Qz4a2 Qz44f.
Import Qz382 Qz4f Qz159 Qzaa7 Qzcf9 Qz8e9 Qz5bd.
Import Qze39 Qz61c.
Definition warm_set_site(p:prog 64):=match p with
|Call _ f xs|DecCall _ _ f xs _=>bool_decide(f=strlit "htab_set")&&matches_table warm_addresses xs
|_=>false end.
Definition prior_query_members:=Eval vm_compute in grow_preparation 16 warm_prefix_queries.
Definition prior_query_name(f:funname):=existsb(fun g=>bool_decide(f=g)) prior_query_members.
Definition prior_query_check f:=prior_query_name f &&match FLOOKUP guest_table f with
|Some(_,(p,_))=>invariant_check pure_statement (call_frame_check heap_query fixed_buffer 16 15)p
|None=>false end.
Example prior_query_writers:forallb prior_query_check warm_prefix_queries=true /\
forallb(excluded_entry warm_set_site prior_query_name)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qze3a.

Module Qze3b.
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
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.




Import Qzab3.

Import Qz8b1 Qz8b5 Qzd0e Qze07.
Import Qze08 Qzac9.


Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Import Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2.
Import Qz3df Qz3e1.
Import Qz23 Qz173.
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qzd3 Qz61a Qz61b Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import Qz621 Qz86f Qz620.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3.
Import Qzaa4 Qzaa5.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaaf.
Import Qzcf7 Qzcf8 Qzab0.
Import Qzd04 Qzd05 Qzd06 Qzd07 Qzcfa.
Import Qzab4 Qzd08 Qz6b4 Qzd0b Qzd0d Qz63.
Import Qz4cb Qz491 Qz48f Qz48e.
Import Qz5d5 Qz330 Qz8af Qz2bc Qz60f Qz197 Qz56.
Import Qze33 Qz4e8 Qz378 Qzdc0 Qzdbe.
Import Qz31b Qz321 Qz1c6 Qz320 Qze0 Qz896 Qz301 Qz897 Qze34 Qzd0f Qze35 Qz36e Qz2e9 Qz328 Qze3.
Import Qze36 Qzced Qz874 Qz873 Qz8d6 Qz3b7 Qz4a2 Qz44f.
Import Qz382 Qz4f Qz159 Qzaa7 Qzcf9 Qz8e9 Qz5bd.
Import Qze39 Qz61c.
Import Qze3a.
Section Prewarm.
Context {F:Type}(en:state 64 F)(a:word 64)(initial:word_lab 64).
Hypothesis C:code en=guest_table.
Hypothesis Spatial:forall site st leaf ys b l sh,reached dispatch_body en site st ->
calls_here site leaf ys ->fixed_buffer leaf=true ->Qz81.entry_call st leaf ys b l sh ->
table_writes_separate b(set_locals l(dec_clock st))a.
Hypothesis Semantic:forall site name ys,heap_query name=true ->calls_here site name ys ->warm_set_site site=false ->
preserves_invocation dispatch_body en (tracked_word a initial)site name ys.


End Prewarm.
End Qze3b.

Module Qze3c.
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
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaaf.
Import Qzcf7 Qzcf8 Qzcf9 Qzab0.
Import Qzab4 Qzab3 Qz378.
Import Qzcfa.
Import Qze38 Qzd05 Qz382 Qz4f Qz159.
Import Qze39 Qz4a.
Lemma fee_outside_offsets {F}(s:state 64 F) f args b ls rt ev addr:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
handler_frame_cells ev ->(forall i,List.In i [64;72;184;192] ->addr<>(ev+n2w i)%w) ->fee_entry f=true ->
Qz81.entry_call s f args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros C Ev Cells Below Fee Enter;assert(Member:fee_member f=true) by(unfold fee_member;rewrite Fee;reflexivity).
pose proof(excluded_body foreign_fee_store fee_member fee_store_table s f args b ls rt C Enter Member) as Region.
assert(NoChange:keeps_key(strlit "ev")leaves_active b=true).
{ apply(allowed_callee _ _ (proj1 active_writer_table) _ _ _ _ _ _ C Enter).
unfold fee_entry in Fee;apply Bool.orb_true_iff in Fee as[F1|F2];[apply bool_decide_spec in F1;subst f|apply bool_decide_spec in F2;subst f];vm_compute;reflexivity. }
set(en:=set_locals ls(dec_clock s)) in *;split.
- intros a e q dst v At D V;pose proof(excluded_reach _ _ fee_store_table _ en _ q C Region At) as Check.
change(negb(fee_store_ok a e)=false) in Check;apply Bool.negb_false_iff in Check.
destruct(actual_fee_store a e Check) as(i & I & -> & Sc);destruct(scalar_rhs_value _ _ _ Sc V) as(w & ->).
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C NoChange At)) as G.
rewrite(gas_address_eval q _ ev i (eq_trans G Ev)) in D;injection D as <-;split;[|exact Logic.I].
exact(Below i I).
- intros a e q dst At;pose proof(excluded_reach _ _ fee_store_table _ en _ q C Region At) as Bad;discriminate Bad.
Qed.
End Qze3c.

Module Qze3d.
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
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaaf.
Import Qzcf7 Qzcf8 Qzcf9 Qzab0.
Import Qzab4 Qzab3 Qz378.
Import Qzcfa Qz874 Qz873 Qz8d6 Qzcfd Qzf7 Qz1c7 Qzbcf Qzcfc Qzd01 Qzd0e Qzcf5.
Import Qzced Qze3b Qze3a Qze39 Qze3c.
Import Qz175 Qzab5 Qz679 Qz906 Qz4d.
Theorem reached_empty_sender_high input ctxt s0 k s t addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start empty_sender_call s ->scratchStart<=w2n addr ->evaluate(empty_sender_call,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros D start Root Floor Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
destruct(returning_local_call s t (Some(strlit "a")) _ _ Run)as(p & l & sh & v & z & Enter & Body & Exit & _).
pose proof Enter as(args & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "acct_empty")=Some([],(function_body guestFn_acct_empty,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(en:=set_locals l(dec_clock s))in *.
assert(At:reached Qz1e.entry_call start(function_body guestFn_acct_empty)en)by(eapply reached_child;[exact Root|eapply called_run;exact Enter]).
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ At Body)as(vs & b & ls & rt & val & mid & last & A & L & Re & Make & _ & Tail & Close).
lazymatch type of A with extra.OPT_MMAP _ ?xs = _=>assert(Site:calls_here (function_body guestFn_acct_empty)(strlit "acct_new")xs)by(split;reflexivity) end.
lazymatch type of Site with calls_here _ _ ?xs=>assert(Entry:Qz81.entry_call en(strlit "acct_new")xs b ls rt)end.
{ exists vs;split;[exact A|split;[exact L|eapply returned_bind_has_clock;exact Body]]. }
assert(G:global_word start(strlit "empty_trie_root"))by(change(global_word s0(strlit "empty_trie_root"));eapply(install_word _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
pose proof(account_constructor_writes start en _ _ b ls rt addr M (declaration_base _ _ _ D) G At Site Entry Floor)as Foot.
assert(Ce:code en=guest_table)by exact C.
pose proof(run_memory_cell _ (set_locals ls(dec_clock en))addr Ce Foot (_,_) (reached_root _ _) (Qz17b.checked_callee _ _ _ _ _ _ Ce Entry) _ _ Make)as Keep.
change(memory(state_frame t)addr=memory s addr);rewrite Exit,Close,(direct_return_frame _ _ _ _ Tail);exact Keep.
Qed.
End Qze3d.

Module Qze3e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz67 Qz4f Qz159 Qz18 Qz1 Qz150 Qz708 Qz5bb Qz389 Qz173.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qz709 Qz4f8 Qze7 Qz64 Qz1c6 Qz3ab.
Import Qz17c Qzab5 Qzbfd Qzcbb Qzcbc Qzc49 Qz334.
Import Qzad2.
Import SourceSemantics Parameters.
Import Qze1 Qz1e Qz450 Qz81 Qz18 Qz54 Qze3d Qz906 Qz479.
Theorem reached_optional_return_high input ctxt s0 k s t ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_get_account)s ->evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args /\lookup_code guest_table(strlit "get_account_optional")args=Some(function_body guestFn_get_account_optional,(ls,One)) /\
evaluate(function_body guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\
forall a,scratchStart<=w2n a ->memory t a=memory z a.
Proof.
intros D start Site Run.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ C _ _ Site)as Cs;rewrite get_account_shape in Site,Run.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ Site Run)as(args & pc & ls & rt & val & z & last & A & L & _ & Get & Post & Tail & Final).
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite Cs in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- _ <-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]];intros a High.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(returning_sequence(If empty_sender_test empty_sender_call panLang.Skip)_ _ _ _ eq_refl Tail)as(u & Test & End).
change(memory(state_frame t)a=memory z a);rewrite Final,(direct_return_frame _ _ _ _ End).
destruct(if_or_skip _ _ _ _ Test)as[(flag & V & Nonzero & Call)| ->];[|reflexivity].
assert(Guard:reached Qz1e.entry_call start(If empty_sender_test empty_sender_call panLang.Skip)b)by(eapply reached_child;[exact Post|apply seq_left_run]).
assert(Active:reached Qz1e.entry_call start empty_sender_call b).
{ eapply reached_child;[exact Guard|];pose proof(branch_run empty_sender_test empty_sender_call panLang.Skip b flag V)as Choice.
destruct(bool_decide(flag=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|exact Choice]. }
exact(reached_empty_sender_high input ctxt s0 k b u a D Active High Call).
Qed.
End Qze3e.

Module Qze3f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Local Opaque evaluate.
Import Qz365 Qz8f Qz175.
Import Ast.
Import Qzd0 Qzdf Qz393.
Import lemmas.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz51 Qz65 Qz2.
Import asm.
Import Qz394 Qz8c Qz50 Qzde Qz9d.
Import Qz395 Qz396.
Import Qz82 Qz1c Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.
Import Qz68 Qz4a.
Import Qzc3 Qz399 Qz79 Qz398.
Import Parameters.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Local Opaque guest_table.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Local Opaque guest_table.
Import Qz3a4 Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz31b Qz2f2 Qz319.
Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz17c Qz2f2.
Import Parameters.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qze3 Qz159 Qz4f Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import alignment.
Import Qz608 Qz44f Qz44e Qz453 Qz41a.
Import Qz609 Qz621 Qz623 Qz32b Qz32a Qz67.
Import panLang.
Import Qz625 Qz626 Qz456 Qz6aa Qz329 Qzef.
Import Qz6ab.
Import Qzaab Qz870.
Import SourceSemantics.
Import Qz173 Qzd4 Qz3ad Qz6ac Qz1da Qzced Qzac9 Qz8e6 Qz6ad Qz8e9 Qzab6 Qzaac Qz2ac Qzaa6 Qzaa7 Qz3b7.
Import Qz5d5.

Import Qz8d7 Qzcee Qz8dd Qzd11 Qzd12 Qzd10 Qz8d8 Qz17c.

Local Opaque guestAst guest_table.
Import Qzd13 Qzbfd Qzcbb Qzcbc Qzd14 Qzc54 Qz6ad Qz8eb.
Import Qzad2.
Import Qzd4d Qzce5 Qz66f Qzc04 Qzaa1 Qzded.
Import Qz54 Qz8b8.
Import Qze32 Qze3e Qzd0e.
Lemma matched_account_return_mark input ctxt s0 k root rootst result lookup addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start root rootst ->matched_account_return root rootst result lookup ->scratchStart<=w2n addr ->memory lookup addr=memory result addr.
Proof.
intros D start Root (get & final & acc & args & ls & value & Visit & Get & Args & Lookup & Body & Frame) Floor.
destruct(reached_optional_return_high input ctxt s0 k get final acc D (reached_trans _ _ _ _ _ _ Root Visit) Get)as(ys & ls' & v & z & A & L & E & High).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in A;rewrite Args in A;injection A as <-.
rewrite Lookup in L;injection L as <-;rewrite Body in E;injection E as <- <-.
change(memory(state_frame lookup)addr=memory result addr);rewrite Frame;exact(High addr Floor).
Qed.
End Qze3f.

Module Qze40.
Import Qz8b7.
Import Qz6a8 Qz6aa.
Import alignment.
Import Qz6a4 Qz8f2.
Import Qzd5d.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Lemma tx_row_compatible r:List.In r tx_rows ->row_compatible r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold row_compatible,table_key_width;cbn[record_key_size record_stride];intuition (vm_compute;congruence). Qed.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzc0c Qzd64.
Definition message_access_rows:=[Build_record_table 152 20 24 4;Build_record_table 160 52 56 4].
Import Qzd65 Qzd66.
Lemma message_group_block_rows {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->active_block_transaction_tables s bs pl rows n bo arr tx log builder.
Proof.
intros Cover(hp & old & fresh & warm & Hp & Al & Hi & BG & TG & MG & Top & End & Bs & Ts & Block & Tx & Warm & Group & Names & Bounds).
exists hp,old,fresh;split;[exact Hp|split;[exact Al|split;[exact Hi|split;[exact BG|split;[lia|split;[exact Bs|split;[exact Ts|split;[exact Block|split;[exact Tx|]]]]]]]]].
assert(RowIncluded:forall b len,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len ->owns b len)by(intros b l O;apply Cover;now left).
split.
- rewrite map_app in Names;revert Names;generalize(map table_address warm);generalize(map table_address(old++fresh));intros xs ys;induction xs as[|a xs IH];intros Clean;[constructor|inversion Clean as[|? ? No Tail];subst;constructor;[intro I;apply No;apply in_or_app;now left|exact(IH Tail)]].
- split;[|intros b len O;exact(Bounds _ _ (RowIncluded _ _ O))].
destruct(same_table_members s hp owns ((old++fresh)++warm) (old++fresh) ltac:(intros;apply in_or_app;now left) Group)as(Has & Separated).
split;[|exact Separated];intros r R;destruct(Has r R)as(Ready & Apart);split;[exact Ready|];intros b len c k O Seg;exact(Apart _ _ _ _ (RowIncluded _ _ O) Seg).
Qed.
End Qze40.

Module Qze41.
Import Qz8b7.
Import Qzdf5 Qze19 Qzd65.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1a Qze1b Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qzd66.
Import Qze31 Qzdf5 Qze32 Qze3f Qz621.
Import Qze30 Qzd5d Qzdf1 Qze40.
Theorem dispatch_ext_code_words_with_older input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch (function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
message_tables_owning ex bs tx msg fence first owns ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
has_word ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->
message_tables_owning ef bs tx msg fence first owns /\
(forall a,dispatch_recipient_word dispatch msg a ->memory ef a=memory ex a) /\
(forall a,older_witness_word start bs a ->memory ef a=memory ex a).
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query Run.
pose proof(reached_trans _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(ext_return_code_link _ _ ex ef target value (reached_root _ _) (proj1 Me) Key Run)
as(mark & after & result & rv & lookup & codefin & cv & Addr & Entry & Mark & After & Tail & Visit & Code & CodeAddr & Exit & Matched & _ & _ & Memory & _).
assert(Gm:message_tables_owning mark bs tx msg fence first owns)by(change(message_tables_owning(state_frame mark) bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
destruct(owned_mark_message_transaction_words mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm (or_introl eq_refl) Addr Fit Query Mark)as(Ga & Wa).
assert(Ka:has_word after(strlit "addr")target)by(destruct(returning_local_call mark after None _ _ Mark)as(pc & l & sh & v & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
set(protected:=fun a=>dispatch_recipient_word dispatch msg a \/older_witness_word start bs a).
assert(Obs:forall a,protected a ->framed_table_word owns a).
{ intros a [Dispatch|Older].
- exact(proj1(message_external_region ex bs tx msg fence first owns a G
(Cover _ _ (or_intror(conj eq_refl eq_refl))) (forget_recipient_order _ _ _ Dispatch))).
- left;exists(n2w 88),(w2n bs+80-88);split.
+ apply Cover;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto.
+ unfold contained_word;change(w2n(n2w 88:word 64))with 88.
pose proof(older_witness_word_min _ _ _ Older);pose proof(proj1(proj2 Older));lia. }
assert(Rpair:message_tables_owning result bs tx msg fence first owns /\forall a,protected a ->memory result a=memory after a).
{ destruct(optional_mark_branches _ _ after result target rv After (proj1 Ma) Ka Tail)as[Hit|(m & z & last & v & A & Fm & W & Where & Read & Final)].
- split;[|intros a _;change(memory(state_frame result)a=memory after a);now rewrite Hit].
change(message_tables_owning(state_frame result) bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:message_tables_owning m bs tx msg fence first owns)by(change(message_tables_owning(state_frame m) bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(state_frame m));rewrite Fm;exact Ma).
destruct(owned_mark_message_transaction_words m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2 (or_introl eq_refl) A Fit Query W)as(G3 & Wz).
assert(K3:has_word z(strlit "addr")target)by(destruct(returning_local_call m z None _ _ W)as(pc & l & sh & w & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact A).
destruct(dispatch_block_lookup_words_with_older input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active (reached_trans _ _ _ _ _ _ LocalSite Where) U P G3 Floor K3 Fit Query Read Time)as(End & Wb & Earlier).
split;[change(message_tables_owning(state_frame result) bs tx msg fence first owns);rewrite Final;exact End|].
intros a O;change(memory(state_frame result)a=memory after a);rewrite Final;change(memory last a=memory after a).
assert(Preserved:memory last a=memory z a)by(destruct O as[Legacy|Old];[exact(Wb a Legacy)|exact(Earlier a Old)]).
rewrite Preserved,(Wz a(Obs a O)).
change(memory(state_frame m)a=memory after a);now rewrite Fm. }
destruct Rpair as(Gr & Wr).
pose proof Gr as(hp & old & fresh & warm & H & Al & Hi & BsFit & TxFit & MsgBase & MsgTop & FirstBound & BG & _).
destruct(Memory hp Me H Hi)as(next & Hn & Span & Ts & Dom & Byte & Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(reached_code_heap_alignment start lookup next M (declaration_base _ _ _ D) Root Hn)as An.
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D Sys Lookup)as(owner & BsL & Buf).
pose proof G as(h & o & f & warm0 & _ & _ & _ & _ & _ & _ & _ & _ & B0 & _).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(reached_keeps_key _ _ (proj1 Qz8eb.block_pointer_after_init) (function_body guestFn_ext_code_of) ex _ lookup (proj1 Me) eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as <-.
assert(Gl:message_tables_owning lookup bs tx msg fence first owns).
{ apply(owned_message_tables_frame result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
destruct(owned_message_code_return_words lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv (path_mapped _ _ _ _ M Root) Gl Buf (proj1 Order)(proj2 Order) Code)as(End & Wc).
pose proof(proj2(active_code_return_with_older_words lookup codefin bs pl rows n bo arr tx log builder cv
(path_mapped _ _ _ _ M Root) (message_group_block_rows lookup bs pl rows n bo arr tx log builder msg fence first owns Cover Gl)
Buf (proj1 Order)(proj2 Order) Code))as CodeOlder.
split;[change(message_tables_owning(state_frame ef) bs tx msg fence first owns);rewrite Exit;exact End|].
assert(Chain:forall a,protected a ->memory codefin a=memory lookup a ->
memory lookup a=memory result a ->memory ef a=memory ex a).
{ intros a KeptWord CodeKeep Keep;change(memory(state_frame ef)a=memory ex a);rewrite Exit;change(memory codefin a=memory ex a).
rewrite CodeKeep,Keep,(Wr a KeptWord),(Wa a(Obs a KeptWord));change(memory(state_frame mark)a=memory ex a);now rewrite Entry. }
split.
- intros a O;apply Chain;[now left|exact(Wc a(forget_recipient_order _ _ _ O))|].
destruct O as[(_ & Limit)|(High & _)];[apply Old;lia|].
exact(matched_account_return_mark input ctxt s0 k (function_body guestFn_ext_code_of) ex result lookup a
D (reached_trans _ _ _ _ _ _ Sys Site) Matched High).
- intros a Earlier;apply Chain;[now right| |].
+ exact(CodeOlder a (older_witness_word_min _ _ _ Earlier) (proj1(proj2 Earlier))).
+ apply Old;pose proof(proj1(proj2 Earlier));lia.
Qed.
Theorem dispatch_ext_code_words input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch (function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
message_tables_owning ex bs tx msg fence first owns ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
has_word ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->
message_tables_owning ef bs tx msg fence first owns /\forall a,dispatch_recipient_word dispatch msg a ->memory ef a=memory ex a.
Proof.
intros D start Sys At Site U P Time Group Order Floor Key Fit Query Run.
destruct(dispatch_ext_code_words_with_older input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first owns Cover
D Sys At Site U P Time Group Order Floor Key Fit Query Run)as(Final & Keep & _).
exact(conj Final Keep).
Qed.
End Qze41.

Module Qze42.
Import Qzdf5 Qze19 Qzd65.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1a Qze1b Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qzd66 Qzd62 Qze1d Qze0b Qze1e Qz9a6 Qzdf2 Qze10.
Import Qz621 Qzdc6 Qz4a Qz3d2 Qze11 Qze23 Qze25 Qze27 Qze29 Qze22 Qze2a Qz4e8 Qzde Qze01 Qze09.
Import Qze2b Qze41 Qze31 Qze18 Qzdc8 Qzdfe Qzdc9 Qze06 Qz3e4 Qz870 Qze08 Qze05 Qzd0e.
Theorem system_dispatch_message_tables input ctxt s0 k sys en ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
handler_frame_cells child ->frame_record child ->leaf_table_slot en child 112 msg ->message_warm_handle en child msg ->
system_recipient_inputs en msg bs ->active_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->dispatch_order en(child+n2w 168)%w ->
evaluate(dispatch_body,en)=(preparation_outcome raised rv,ended) ->active_message_tables ended bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Entry U P Time Cells Fr Link (tab & Ev & ChildSlot & MsgSlot) Inputs G Order Floor Ord Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(finished_system_recipient_site raised _ _ en ended child msg rv (reached_root _ _) (proj1 Me) Ev Link (system_recipient_dispatch_inputs en msg bs Inputs) Run)
as(site & last & target & Visit & Eq & Key & Target & Name & Final & Eval).
pose proof Inputs as(ptr & Low & High & Field & _);rewrite Field in Target;injection Target as <-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail recipient_code_site),site)=(preparation_outcome raised rv,last))in Eval.
destruct(unary_finished_with_continuation raised dispatch_body en site last _ _ _ _ _ _ _ ptr rv (proj1 Ms) (no_dispatch_nonfee_error (strlit "ext_code_of") eq_refl) Visit Fn Key Eval)
as(ex & ef & val & post & end_post & AtEx & Arg & Frame & Call & Post & Tail & FramePost & Exit & Slot & Names).
assert(Gx:active_message_tables ex bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp & old & fresh & warm & _ & _ & _ & Bf & Tf & Mf & Top & Hfirst & _).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,query_words ptr 20 a ->exists b len,base b len /\contained_word b len a).
{ intros a Owned;destruct(preblock_query_covered bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia) ltac:(lia) Fit a Owned)as(b & len & Cover & Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(dispatch_ext_code_words input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base (fun _ _ O=>O) D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia) Q Call)as(Ge & Word).
assert(Mp:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached dispatch_body en delegation_guard_tail gate /\state_frame gate=state_frame post /\evaluate(delegation_guard_tail,gate)=(preparation_outcome raised rv,z) /\state_frame end_post=state_frame z).
{ assert(Both:exists gate z,reached dispatch_body en delegation_guard_tail gate /\has_word gate(strlit "msg")msg /\state_frame gate=state_frame post /\evaluate(delegation_guard_tail,gate)=(preparation_outcome raised rv,z) /\state_frame end_post=state_frame z).
{ destruct raised;[exact(exceptional_delegation_guard _ _ _ _ msg rv (path_code _ _ (proj1 Me) _ _ Post) Post Mp Tail)|exact(returning_delegation_guard _ _ _ _ msg rv (path_code _ _ (proj1 Me) _ _ Post) Post Mp Tail)]. }
destruct Both as(gate & z & A & _ & B & R & Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate & z & Site & Gp & R & Z).
assert(Gg:active_message_tables gate bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,dispatch_recipient_word en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(state_frame gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(state_frame ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:message_warm_handle gate child msg).
{ exists tab;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ (proj1 Me) dispatch_keeps_ev Site));exact Ev|split];unfold gas_cell;rewrite Obs;try assumption.
- right;split;[rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
pose proof(delegation_guard_tables input ctxt s0 k sys en gate z raised rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr (proj2 Link) Gg Order Floor (fun _=>Handle) R)as End.
change(active_message_tables(state_frame ended)bs pl rows n bo arr tx log builder msg fence first);now rewrite Final,Exit,Z.
Qed.
End Qze42.

Module Qze43.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz3 Qz5 Qz61d Qz76.
Open Scope N_scope.
Example open_preserves_arenas_check:arena_check(add_arena_routine opening_routines(strlit "frame_new"))(function_body guestFn_frame_open)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem open_preserves_arenas {F}:@arena_effect F (function_body guestFn_frame_open).
Proof. apply(arena_check_sound _ (extend_arena_env _ _ opening_routines_arenas) _ open_preserves_arenas_check). Qed.
End Qze43.

Module Qze44.
Import Base Classical.
Import words alignment.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz1e Qz3 Qz5 Qz81 Qze1 Qz2ac Qz18 Qz23 Qz450 Qz3de Qz2ea Qz771 Qz89b Qz8ae Qz5d5 Qz330 Qz63 Qz2e0 Qz897 Qz899 Qz3b4 Qz3da Qz49e Qz2c2 Qzd4 Qz32b Qz3b5 Qz896 Qz1 Qz4a Qz1da Qzef Qz3b6 Qz3dc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzde Qz2c4.
Import Qzd0f Qz8b1 Qz54 Qz8aa Qz173 Qze7 Qz329.
Import Qze34 Qze3 Qze43 Qzd0d Qzd0b Qz60f Qzd08 Qz6b4 Qzd0e Qz621 Qz8b5 Qz8af Qz55 Qz36d.
Theorem opened_slot_order_at_dispatch {F}(start x en entry:state 64 F) lower child a:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start preparation x ->lower<=clock x ->opened_child_layout x child ->
reached preparation x depth_prepare en ->memory_globals en=memory_globals x ->
reached depth_prepare en dispatch_body entry ->w2n child<=w2n a ->dispatch_order entry a.
Proof.
intros M B U P Rx T (Fr & Ev & rec & Cur & Gap) Re Eq Visit Above;pose proof(proj1 M)as C.
destruct(preparation_open_field_path start x C Rx)as(op & z & msg & ret & Open & _ & _ & _ & Run & End & Clock).
pose proof(opening_uses_clock op z ret Run)as Tick.
pose proof(opening_entry_arenas start op (lower+1) M B U P Open ltac:(lia))as Arena.
destruct(open_preserves_arenas op z _ (path_mapped _ _ _ _ M Open) Arena Run Logic.I)as(hp & fp & sp & Ptr & Ordered).
assert(G:globals en=globals x)by exact(f_equal snd Eq).
assert(A:guest_arenas en).
{ exists hp,fp,sp;split;[unfold arena_pointers;rewrite G,(f_equal (@globals _ _) End:globals x=globals z);exact Ptr|exact Ordered]. }
pose proof(reached_trans _ _ _ _ _ _ Rx Re)as Depth;pose proof(path_code _ _ C _ _ Depth)as Ce.
destruct(reached_depth_record_order start en C Depth)as(_ & other & R & Init);rewrite G,Cur in R;injection R as <-.
intros q u Seen Observer;pose proof(reached_trans _ _ _ _ _ _ Visit Seen)as Path.
split;[|exact(depth_observed_arenas start en u q M B Depth A Path Observer)].
destruct(depth_reached_order en u (w2n rec)q Ce Init Path Observer)as(lo & hi & Lo & Hi & Bound).
exists lo,hi;split;[exact Lo|split;[exact Hi|lia]].
Qed.
End Qze44.

Module Qze45.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz54 Qz81 Qze0 Qz3b5 Qz488 Qz5 Qz3 Qz36d Qz1da Qz18 Qz8b2 Qz8af Qz899 Qz55 Qz1e Qze1 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition snapshot_matches {F}(s:state 64 F):=FLOOKUP(locals s)(strlit "prep_snapshot")=FLOOKUP(globals s)(strlit "journal_n").
Lemma preparation_snapshot_catch {F}(s t:state 64 F) ret:
code s=guest_table ->evaluate(preparation,s)=(Some(panSem.Return ret),t) ->
exists caller last,reached preparation s catch_prepare caller /\state_frame caller=state_frame s /\snapshot_matches caller /\
evaluate(catch_prepare,caller)=(Some(panSem.Return ret),last) /\ memory t=memory last.
Proof.
intros C Run;rewrite(proj1 prep_shape),evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s prep_guard)as[[[w]| |]|]eqn:G;try discriminate Run.
pose proof(branch_run prep_guard snapshot_arm panLang.Skip s w G)as Branch.
destruct(negb _)eqn:Sel;[|rewrite(evaluate_eqn panLang.Skip)in Run;discriminate Run].
assert(At:reached preparation s snapshot_arm s)by(eapply reached_child;[apply reached_root|rewrite(proj1 prep_shape);exact Branch]).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & val & mid & last & A & L & _ & Snap & R & E).
assert(M:memory t=memory last)by(eapply bind_tail_memory;[exact Run|exact A|exact L|exact Snap|exact E]).
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(snapshot_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
change(evaluate(panLang.Return(Var Global(strlit "journal_n")),set_locals ls(dec_clock s))=(Some(panSem.Return val),mid))in Snap.
rewrite evaluate_eqn in Snap;cbn[evaluate_body]in Snap;destruct(eval _ _)eqn:J in Snap;[|discriminate Snap];destruct(_<=?_)in Snap;[injection Snap as <- <-|discriminate Snap].
destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ R E)as(loaded & u & _ & R1 & B & Mu).
destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ R1 B)as(v1 & z & _ & R2 & H & Mz).
eexists;exists z;split;[exact R2|split;[reflexivity|split;[|split;[exact H|congruence]]]].
unfold snapshot_matches;cbn[set_var set_locals locals globals];rewrite !FLOOKUP_UPDATE;exact(eq_sym J).
Qed.
Lemma prepare_snapshot_handler {F}(s t:state 64 F) ret:
code s=guest_table ->evaluate(catch_prepare,s)=(Some(panSem.Return ret),t) ->
exists en failed exn handler,state_frame en=state_frame s /\ reached catch_prepare s depth_prepare en /\
evaluate(depth_prepare,en)=(Some(Exception(strlit "EvmErr")exn),failed) /\
state_frame handler=state_frame failed /\FLOOKUP(locals handler)(strlit "prep_snapshot")=FLOOKUP(locals s)(strlit "prep_snapshot") /\ reached catch_prepare s prep_handler handler /\
evaluate(prep_handler,handler)=(Some(panSem.Return ret),t).
Proof.
intros C Run;unfold catch_prepare in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run].
assert(Fn:FLOOKUP guest_table(strlit "depth0_prepare")=Some([],(depth_prepare,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(clock s=?0)eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run.
assert(Enter:Qz81.entry_call s(strlit "depth0_prepare")[]depth_prepare ls rt)by(exists [];auto).
set(en:=set_locals ls(dec_clock s))in *;destruct(evaluate(depth_prepare,en))as[[res|] failed]eqn:E;[destruct res|];try discriminate Run.
all:try solve[destruct(negb _)in Run;discriminate Run].
destruct(bool_decide _)eqn:Tag in Run;[apply bool_decide_spec in Tag;subst|discriminate Run].
destruct(FLOOKUP _ _)as[sh|]eqn:Shape in Run;[|discriminate Run];destruct(_ && _)%bool eqn:Good in Run;[|discriminate Run].
apply andb_true_iff in Good as(S & V);apply bool_decide_spec in S.
lazymatch type of Run with evaluate(_,?h)=_=>exists en,failed,v,h end.
split;[reflexivity|split;[eapply reached_child;[apply reached_root|eapply called_run;exact Enter]|]].
split;[exact E|split;[reflexivity|split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[eapply reached_child;[apply reached_root|eapply handler_run;eassumption]|exact Run]]]].
Qed.
End Qze45.

Module Qze46.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz54 Qz81 Qze0 Qz3b5 Qz488 Qz5 Qz3 Qz36d Qz1da Qz18 Qz8b2 Qz8af Qz899 Qz55 Qz1e Qze1 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qze45 Qz906 Qzdc9.
Lemma preparation_snapshot_frame {F}(s t:state 64 F) ret:
code s=guest_table ->evaluate(preparation,s)=(Some(panSem.Return ret),t) ->
exists caller last,reached preparation s catch_prepare caller /\state_frame caller=state_frame s /\snapshot_matches caller /\FLOOKUP(locals caller)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\
evaluate(catch_prepare,caller)=(Some(panSem.Return ret),last) /\ state_frame t=state_frame last.
Proof.
intros C Run;rewrite(proj1 prep_shape),evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s prep_guard)as[[[w]| |]|]eqn:G;try discriminate Run.
pose proof(branch_run prep_guard snapshot_arm panLang.Skip s w G)as Branch.
destruct(negb _)eqn:Sel;[|rewrite(evaluate_eqn panLang.Skip)in Run;discriminate Run].
assert(At:reached preparation s snapshot_arm s)by(eapply reached_child;[apply reached_root|rewrite(proj1 prep_shape);exact Branch]).
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & val & mid & last & A & L & _ & Snap & R & E & M).
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(snapshot_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
change(evaluate(panLang.Return(Var Global(strlit "journal_n")),set_locals ls(dec_clock s))=(Some(panSem.Return val),mid))in Snap.
rewrite evaluate_eqn in Snap;cbn[evaluate_body]in Snap;destruct(eval _ _)eqn:J in Snap;[|discriminate Snap];destruct(_<=?_)in Snap;[injection Snap as <- <-|discriminate Snap].
destruct(returning_declaration_frame _ _ _ _ _ _ _ _ _ R E)as(loaded & u & R1 & B & Mu).
destruct(returning_declaration_frame _ _ _ _ _ _ _ _ _ R1 B)as(v1 & z & R2 & H & Mz).
eexists;exists z;split;[exact R2|split;[reflexivity|split;[|split;[cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[exact H|congruence]]]]].
unfold snapshot_matches;cbn[set_var set_locals locals globals];rewrite !FLOOKUP_UPDATE;exact(eq_sym J).
Qed.
Lemma prepare_snapshot_message_handler {F}(s t:state 64 F) ret:
code s=guest_table ->evaluate(catch_prepare,s)=(Some(panSem.Return ret),t) ->
exists en failed exn handler,state_frame en=state_frame s /\ reached catch_prepare s depth_prepare en /\
evaluate(depth_prepare,en)=(Some(Exception(strlit "EvmErr")exn),failed) /\
state_frame handler=state_frame failed /\FLOOKUP(locals handler)(strlit "prep_snapshot")=FLOOKUP(locals s)(strlit "prep_snapshot") /\FLOOKUP(locals handler)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\ reached catch_prepare s prep_handler handler /\
evaluate(prep_handler,handler)=(Some(panSem.Return ret),t).
Proof.
intros C Run;unfold catch_prepare in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run].
assert(Fn:FLOOKUP guest_table(strlit "depth0_prepare")=Some([],(depth_prepare,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(clock s=?0)eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run.
assert(Enter:Qz81.entry_call s(strlit "depth0_prepare")[]depth_prepare ls rt)by(exists [];auto).
set(en:=set_locals ls(dec_clock s))in *;destruct(evaluate(depth_prepare,en))as[[res|] failed]eqn:E;[destruct res|];try discriminate Run.
all:try solve[destruct(negb _)in Run;discriminate Run].
destruct(bool_decide _)eqn:Tag in Run;[apply bool_decide_spec in Tag;subst|discriminate Run].
destruct(FLOOKUP _ _)as[sh|]eqn:Shape in Run;[|discriminate Run];destruct(_ && _)%bool eqn:Good in Run;[|discriminate Run].
apply andb_true_iff in Good as(S & V);apply bool_decide_spec in S.
lazymatch type of Run with evaluate(_,?h)=_=>exists en,failed,v,h end.
split;[reflexivity|split;[eapply reached_child;[apply reached_root|eapply called_run;exact Enter]|]].
split;[exact E|split;[reflexivity|split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[eapply reached_child;[apply reached_root|eapply handler_run;eassumption]|exact Run]]]]].
Qed.
End Qze46.

Module Qze47.
Import Qze3 Qz10 Qzc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz54 Qz81 Qze0 Qz3b5 Qz488 Qz5 Qz3 Qz36d Qz1da Qz18 Qz8b2 Qz8af Qz899 Qz55 Qz1e Qze1 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qze02 Qze01 Qz36d Qz3b4 Qze03.
Import Qze46 Qze45 Qze04.
Definition journal_child_exit {F}(raised:bool)(s finish t:state 64 F)(ret:v 64):Prop:=
if raised then exists h last,reached process_child_tail s prep_handler h /\state_frame h=state_frame finish /\evaluate(prep_handler,h)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last /\
FLOOKUP(locals h)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\(FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n") ->snapshot_matches h)
else child_prepare_exit false s finish t ret.
Lemma journal_child_preparation_path_with_outcome {F}(s t:state 64 F)ret:
code s=guest_table ->evaluate(process_child_tail,s)=(Some(panSem.Return ret),t) ->
journal_child_exit false s s t ret \/exists raised depth finish val,reached process_child_tail s preparation s /\reached preparation s depth_prepare depth /\memory_globals depth=memory_globals s /\
evaluate(depth_prepare,depth)=(preparation_outcome raised val,finish) /\journal_child_exit raised s finish t ret /\
(raised=true ->evaluate(preparation,s)=(Some(panSem.Return ret),t)).
Proof.
intros C Run.
assert(Site:reached process_child_tail s (Seq preparation prepared)s).
{ eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as Prep.
change(evaluate(Seq Skip(Seq preparation prepared),s)=(Some(panSem.Return ret),t))in Run.
rewrite skip_before_eval,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(preparation,s))as[[r|]mid]eqn:E;[destruct r;try discriminate Run|].
- injection Run as -> ->;destruct(preparation_snapshot_frame s t ret C E)as(caller & last & At & Frame & Snap & Msg & Catch & Mem).
destruct(prepare_snapshot_message_handler caller last ret (path_code _ _ C _ _ At)Catch)as(d & fail & exn & h & Entry & In & Throw & H & J & MsgH & Handler & Back).
right;exists true,d,fail,exn;split;[exact Prep|split;[exact(reached_trans _ _ _ _ _ _ At In)|]].
assert(Fr:state_frame d=state_frame s)by congruence;split;[change(memory_globals(state_frame d)=memory_globals s);rewrite Fr;reflexivity|].
split;[exact Throw|split;[|intros _;reflexivity]].
exists h,last;split;[exact(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ At Handler))|split;[exact H|split;[exact Back|split;[exact Mem|split;[congruence|]]]]].
intros Kept;unfold snapshot_matches in *;rewrite J,Snap,(f_equal (@globals _ _) H:globals h=globals fail),Kept,(f_equal (@globals _ _) Frame:globals caller=globals s);reflexivity.
- pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ E))as Post.
destruct(source_work_total statement_steps preparation s)as(work & W).
destruct(normal_preparation_mapped_trace s mid work C E W)as[(Data & _)|(d & finish & v & j & _ & Entry & Call & _ & Data & _ & _ & At)].
+ left;exists mid;auto.
+ right;exists false,d,finish,v;split;[exact Prep|split;[exact At|split;[exact Entry|split;[exact Call|]]]].
split;[exists mid;exact(conj Post(conj Data Run))|intros Impossible;discriminate Impossible].
Qed.

Lemma journal_child_preparation_path {F}(s t:state 64 F)ret:
code s=guest_table ->evaluate(process_child_tail,s)=(Some(panSem.Return ret),t) ->
journal_child_exit false s s t ret \/exists raised depth finish val,reached process_child_tail s preparation s /\reached preparation s depth_prepare depth /\memory_globals depth=memory_globals s /\
evaluate(depth_prepare,depth)=(preparation_outcome raised val,finish) /\journal_child_exit raised s finish t ret.
Proof.
intros C Run;destruct(journal_child_preparation_path_with_outcome s t ret C Run)
as[Skip|(raised & depth & finish & val & Prep & Path & Frame & Call & Exit & Outcome)].
- now left.
- right;exists raised,depth,finish,val;exact(conj Prep(conj Path(conj Frame(conj Call Exit)))).
Qed.
End Qze47.

Module Qze48.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qze33 Qz36d Qz55 Qzd4 Qz621 Qz4e8 Qz3d2 Qzde Qz18 Qz2b5 Qz36e Qz5 Qz81 Qze1 Qz1e Qz473.
Open Scope N_scope.
Definition journal_key:=strlit "journal_n".
Example dispatch_journal_check:call_global_check journal_key(enabled(checked_keys journal_key))dispatch_body=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table.
Theorem empty_depth_keeps_journal {F}(en t:state 64 F)ev msg te r:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->gas_cell en msg 8=panSem.Word te ->
gas_cell en te 152=panSem.Word(n2w 0) ->evaluate(depth_prepare,en)=(r,t) ->finish_or_error r ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals en)journal_key.
Proof.
intros M Ev Fr Cells V Ext L Zero Run Flow.
set(P:=fun s:state 64 F=>FLOOKUP(globals s)journal_key=FLOOKUP(globals en)journal_key).
apply(empty_depth_preserves en ev msg te P r t);[|exact M|exact Ev|exact Fr|exact Cells|exact V|exact Ext|exact L|exact Zero| |exact Run|exact Flow|reflexivity].
- intros x y Eq Px;unfold P in *;now rewrite(f_equal snd Eq:globals y=globals x).
- intros entry Visit Active Value Prior o z E Good;unfold P in *.
rewrite(full_globals_sound _ _ (@checked_keys_sound F _) _ dispatch_journal_check entry z _ (path_code _ _ (proj1 M) _ _ Visit) E);exact Prior.
Qed.
End Qze48.

Module Qze49.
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
Import Qz1cf Qz16d.
Lemma message_stores_within_record {F}(s t:state 64 F) m parent gas bank ret:
has_word s (strlit "m") m -> has_word s (strlit "pm") parent -> message_arguments s gas bank ->
evaluate(message_program,s)=(Some(panSem.Return ret),t) ->
forall addr,(forall off,off<176 ->addr<>(m+n2w off)%w) ->memory t addr=memory s addr.
Proof.
intros M P (Sc & G & B & (a & b & c & d & Quad) & tr & st & dis & Tr & St & Dis).
rewrite checked_message_program;intro E.
destruct (written_fields_return first_fields _ _ _ _ _ M Sc first_types E) as (v & Lv & Fv & T).
assert (Mv:has_word v (strlit "m") m) by (unfold has_word;rewrite Lv;exact M).
assert (Gv:has_word v (strlit "gas") gas) by (unfold has_word;rewrite Lv;exact G).
destruct (return_after_store _ _ _ _ _ _ T) as (w & Put & T1).
destruct (local_store_frame _ _ _ _ _ 40 Mv Gv Put) as (Lw & Gas & Fw).
assert (Mw:has_word w (strlit "m") m) by (unfold has_word;rewrite Lw;exact Mv).
assert (Bw:has_word w (strlit "reservoir") bank) by (unfold has_word;rewrite Lw,Lv;exact B).
destruct (return_after_store _ _ _ _ _ _ T1) as (x & Put1 & T2).
destruct (local_store_frame _ _ _ _ _ 48 Mw Bw Put1) as (Lx & Bank & Fx).
assert (Mx:has_word x (strlit "m") m) by (unfold has_word;rewrite Lx;exact Mw).
assert (Qx:FLOOKUP (locals x)(strlit "value")=Some(quad a b c d)) by (rewrite Lx,Lw,Lv;exact Quad).
destruct (return_after_store _ _ _ _ _ _ T2) as (y & Put2 & T3).
pose proof (message_quad_frame x y m a b c d Mx Qx Put2) as Fy.
destruct (store_keeps_bindings _ _ _ _ Put2) as (Ly & _).
assert (My:has_word y (strlit "m") m) by (unfold has_word;rewrite Ly;exact Mx).
assert (LS:locals y=locals s) by congruence.
assert (Sy:scalar_inputs y) by (unfold scalar_inputs,has_word;rewrite LS;exact Sc).
destruct (written_fields_return payload_fields _ _ _ _ _ My Sy payload_types T3) as (z & Lz & Fz & T4).
assert (L:locals z=locals s) by congruence.
destruct (depth_program_return z t m parent tr st dis ret) as (actual & Read & -> & Depth & Ft);
try solve [unfold has_word;rewrite L;assumption];try exact T4.
intros addr Safe;rewrite Ft,Fz,Fy,Fx,Fw,Fv;try reflexivity;try(apply Safe;lia).
all:intros off In;apply Safe;cbn [first_fields payload_fields List.map fst List.In] in In;intuition lia.
Qed.
Theorem constructed_child_message_footprint {F}(s t:state 64 F) fp sp gas bank ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
message_arguments s gas bank ->
evaluate(function_body guestFn_child_message,s)=(Some(panSem.Return ret),t) ->
exists m,w2n fp<=w2n m /\w2n m+176<=w2n sp /\
forall a,outside_allocation m 176 a ->memory t a=memory s a.
Proof.
intros C Sp Fp Ordered Args E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(pv & last & Read & Body & ->).
change(eval s(gas_load(strlit "ev")112)=Some pv) in Read.
destruct(read_one_scalar _ _ _ Read) as([parent] & ->).
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (args & pc & ls & sh & val & u & z & V & L & New & Fields & ->).
injection V as <-;assert (Fn:FLOOKUP guest_table (strlit "msg_new_scratch")=Some([],(function_body guestFn_msg_new_scratch,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;cbn [code set_var set_locals] in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set (alloc:=st) in New end.
destruct (new_message_block alloc u fp sp val C Sp Fp Ordered New) as (m & -> & Low & Room & Clean).
lazymatch type of Fields with evaluate(_,?st)=_=>set (entry:=st) in Fields end.
assert (Ptrs:has_word entry (strlit "m") m /\ has_word entry (strlit "pm") parent)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity).
destruct Ptrs as (M & P).
exists m;split;[exact Low|split;[exact Room|intros addr Out]].
assert(Apart:forall off,off<176 ->addr<>(m+n2w off)%w).
{ intros off Hi Eq;unfold outside_allocation in Out;subst addr;rewrite frame_slot_offset in Out by(pose proof(w2n_lt sp);lia);lia. }
change(memory z addr=memory s addr);rewrite(message_stores_within_record entry z m parent gas bank ret M P
(constructor_arguments s u parent m gas bank Args) Fields addr Apart).
exact(Clean addr Out).
Qed.
Import Qz2c0 Qz3d2.
End Qze49.

Module Qze4a.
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
Import Qz1cf Qz16d.
Import Qz120 Qze49 Qz3d2 Qz2c0.
Definition child_formals:list(varname*shape):=[(strlit "caller",One);(strlit "target",One);(strlit "current_target",One);(strlit "gas",One);(strlit "reservoir",One);(strlit "value",Comb[One;One;One;One]);(strlit "data",One);(strlit "data_n",One);(strlit "code_address",One);(strlit "code",One);(strlit "code_n",One);(strlit "transfer",One);(strlit "is_static",One);(strlit "disable_pre",One)].
Example child_message_lookup:FLOOKUP guest_table(strlit "child_message")=Some(child_formals,(function_body guestFn_child_message,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma child_entry_arguments {F}(s:state 64 F) vs p ls rt:
lookup_code guest_table(strlit "child_message") vs=Some(p,(ls,rt)) ->
p=function_body guestFn_child_message /\exists gas bank,message_arguments (set_locals ls s) gas bank.
Proof.
unfold lookup_code;rewrite child_message_lookup;destruct(_ && _)%bool eqn:T;[|discriminate].
apply Bool.andb_true_iff in T as(_ & Types);apply bool_decide_spec in Types;unfold child_formals in Types.
inversion Types as[|? scaller ? ? ty0 tail0];subst;clear Types.
inversion tail0 as[|? starget ? ? ty1 tail1];subst;clear tail0.
inversion tail1 as[|? scurrent ? ? ty2 tail2];subst;clear tail1.
inversion tail2 as[|? sgas ? ? ty3 tail3];subst;clear tail2.
inversion tail3 as[|? sbank ? ? ty4 tail4];subst;clear tail3.
inversion tail4 as[|? svalue ? ? ty5 tail5];subst;clear tail4.
inversion tail5 as[|? sdata ? ? ty6 tail6];subst;clear tail5.
inversion tail6 as[|? slen ? ? ty7 tail7];subst;clear tail6.
inversion tail7 as[|? saddress ? ? ty8 tail8];subst;clear tail7.
inversion tail8 as[|? scode ? ? ty9 tail9];subst;clear tail8.
inversion tail9 as[|? scodelen ? ? ty10 tail10];subst;clear tail9.
inversion tail10 as[|? stransfer ? ? ty11 tail11];subst;clear tail10.
inversion tail11 as[|? sstatic ? ? ty12 tail12];subst;clear tail11.
inversion tail12 as[|? sdisable ? ? ty13 tail13];subst;clear tail12.
inversion tail13;subst.
intros [= <- <- <-];split;[reflexivity|].
destruct scaller as[[w0]| |];try discriminate ty0.
destruct starget as[[w1]| |];try discriminate ty1.
destruct scurrent as[[w2]| |];try discriminate ty2.
destruct sgas as[[w3]| |];try discriminate ty3.
destruct sbank as[[w4]| |];try discriminate ty4.
destruct(shape_is_quad svalue (eq_sym ty5)) as(a & b & c & d & ->).
destruct sdata as[[w6]| |];try discriminate ty6.
destruct slen as[[w7]| |];try discriminate ty7.
destruct saddress as[[w8]| |];try discriminate ty8.
destruct scode as[[w9]| |];try discriminate ty9.
destruct scodelen as[[w10]| |];try discriminate ty10.
destruct stransfer as[[w11]| |];try discriminate ty11.
destruct sstatic as[[w12]| |];try discriminate ty12.
destruct sdisable as[[w13]| |];try discriminate ty13.
exists w3,w4;split.
- intros k In;cbn [scalar_args List.map List.In] in In;repeat destruct In as[<-|In];try contradiction;eexists;reflexivity.
- split;[reflexivity|split;[reflexivity|split;[exists a,b,c,d|exists w11,w12,w13;repeat split];reflexivity]].
Qed.
End Qze4a.

Module Qze4b.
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
Import Qz1cf Qz86 Qz3b4.
Lemma allocated_message_globals {F}(s t:state 64 F) fp sp ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
evaluate(function_body guestFn_msg_new_scratch,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\
globals t=globals s |+ (strlit "scratch_ptr",ValWord m).
Proof.
intros C Sp Fp Ordered E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & sh & value & u & v & A & L & Alloc & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,scratch_lookup_sized in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cu.
apply (scratch_sized_return (n2w 176) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as (p & low & S & F0 & Above & Room & -> & Mem & Globals).
change (FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord p)) in S;rewrite Sp in S;injection S as <-.
change (FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord low)) in F0;rewrite Fp in F0;injection F0 as <-.
set (m:=scratch_base (n2w 176) sp) in *;specialize (Room Ordered);change (w2n m+176<=w2n sp) in Room.
assert (Al:aligned 3 m=true) by (unfold m,scratch_base;change (n2w 0-n2w 8:word 64)%w with ((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align).
lazymatch type of Body with evaluate(_,?st)=_=>set (entry:=st) in Body end.
assert (M:has_word entry (strlit "m") m) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct (call_then_return _ _ _ _ _ _ Body) as (vs & p & lc & rt & rv & z & Args & Look & Clear & End).
cbn [extra.OPT_MMAP eval] in Args;rewrite M in Args;injection Args as <-.
destruct (clear_branch_call entry z m _ _ _ _ (eq_trans Cu C) Look Al ltac:(pose proof (w2n_lt sp);lia) Clear) as (Restored & Clean).
pose proof (returned_expression _ _ _ _ End) as V;change (FLOOKUP (locals entry) (strlit "m")=Some ret) in V;rewrite M in V;injection V as <-.
apply return_local_state in End;subst v;exists m;split;[reflexivity|split;[exact Above|split;[exact Room|]]].
change(globals z=globals s |+ (strlit "scratch_ptr",ValWord m));rewrite Restored;exact Globals.
Qed.
Example child_field_effects:
globals_check(fun _=>false)message_program=true /\checked_return 48 (strlit "m") message_program=true.
Proof. vm_compute;auto. Qed.
Theorem child_message_globals {F}(s t:state 64 F) fp sp ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
evaluate(function_body guestFn_child_message,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\
globals t=globals s |+ (strlit "scratch_ptr",ValWord m).
Proof.
intros C Sp Fp Ordered E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(pv & last & Read & Body & ->).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as(args & pc & ls & sh & val & u & z & V & L & New & Fields & ->).
injection V as <-;assert(Fn:FLOOKUP guest_table(strlit "msg_new_scratch")=Some([],(function_body guestFn_msg_new_scratch,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;cbn [code set_var set_locals] in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(alloc:=st) in New end.
destruct(allocated_message_globals alloc u fp sp val C Sp Fp Ordered New) as(m & -> & Low & Room & G).
lazymatch type of Fields with evaluate(_,?st)=_=>set(entry:=st) in Fields end.
assert(M:has_word entry(strlit "m")m) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(checked_return_sound 48 _ _ (proj2 child_field_effects) entry z _ m M Fields) as Ret.
assert(Code:code entry=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ New) C)).
pose proof(globals_check_sound (fun _=>false) ltac:(intros f H;discriminate H) message_program (proj1 child_field_effects) entry z _ Code Fields) as Stable.
exists m;split;[exact Ret|split;[exact Low|split;[exact Room|]]].
change(globals z=globals s |+ (strlit "scratch_ptr",ValWord m));rewrite Stable;exact G.
Qed.
End Qze4b.

Module Qze4c.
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
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Open Scope N_scope.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz81 Qz5c Qz1cb.
Import Qz86c Qze4a Qz1d1 Qze0 Qzfc Qz2e9 Qz55 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Definition child_msg_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Definition child_msg_site:=Qz1d1.child_binding begin_generic.
Example child_binding_cut:prefix_target child_msg_mark [] (snd depth_parts)=Some child_msg_site.
Proof. reflexivity. Qed.
Definition mark_readers:=grant(strlit "scratch_mark")(grant(strlit "frame_mem_mark")no_reads).
Lemma mark_readers_sound {F}:@read_env F mark_readers.
Proof.
apply grant_sound;[apply grant_sound;[apply no_reads_sound|]|].
- apply(read_only_entry no_reads _ [] (function_body guestFn_frame_mem_mark) One);[vm_compute;reflexivity|apply no_reads_sound|reflexivity].
- apply(read_only_entry no_reads _ [] (function_body guestFn_scratch_mark) One);[vm_compute;reflexivity|apply no_reads_sound|reflexivity].
Qed.
Example child_prefix_is_read_only:read_only mark_readers (before_mark child_msg_mark(snd depth_parts))=true.
Proof. vm_compute;reflexivity. Qed.
End Qze4c.

Module Qze4d.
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
Import Qz1cf Qz16d.

Import Qze49 Qze0 Qz81 Qzd7f Qze1 Qz874 Qz6f5 Qz170 Qz2b5 Qz2df Qz54 ProtectedGlobal.
Definition handle_copy_tail:=match static_fields with Seq _ tail=>tail|_=>Skip end.
Definition handle_copy_mark(p:prog 64):=match p with Seq(Store a _) _=>
match fixed_offset(strlit "m")a with Some n=>n=?152|None=>false end|_=>false end.
Example handle_copy_path:prefix_target handle_copy_mark [strlit "m";strlit "disable_pre"] message_program=Some handle_copy_tail.
Proof. vm_compute;reflexivity. Qed.
Example child_ev_check:call_global_check (strlit "ev")(preserves_key(strlit "ev") 8)(function_body guestFn_child_message)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma copy_parent_handle {F}(s t:state 64 F)m ev dst src:
has_word s(strlit "m")m ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
evaluate(Store(message_slot dst)(gas_load(strlit "ev")src),s)=(None,t) ->
gas_cell t m dst=gas_cell s ev src /\(forall a,a<>(m+n2w dst)%w ->memory t a=memory s a).
Proof.
intros M Ev Run;destruct(stored_value _ _ _ _ Run)as(v & R).
destruct(table_field_loaded s _ _ _ R)as(h & tab & G & _ & C & ->);rewrite Ev in G;injection G as <-.
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ M) R Run)as(_ & Value & Other);rewrite C;auto.
Qed.
Lemma copied_parent_handles {F}(s t:state 64 F)m ev disable ret:
has_word s(strlit "m")m ->has_word s(strlit "disable_pre")disable ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
(forall off,off=168 \/off=176 ->protected_field m (ev+n2w off)%w [152;160;168]) ->
evaluate(handle_copy_tail,s)=(Some(panSem.Return ret),t) ->
ret=ValWord m /\gas_cell t m 152=gas_cell t ev 168 /\gas_cell t m 160=gas_cell t ev 176.
Proof.
intros M D Ev Sep Run.
destruct(return_after_store _ _ _ _ _ _ Run)as(u & P & Tail).
destruct(return_after_store _ _ _ _ _ _ Tail)as(v & Q & Next).
destruct(return_after_store _ _ _ _ _ _ Next)as(z & W & End).
destruct(store_keeps_bindings _ _ _ _ P)as(L & G);destruct(store_keeps_bindings _ _ _ _ Q)as(L' & G').
destruct(copy_parent_handle s u m ev 152 168 M Ev P)as(A & K1).
destruct(copy_parent_handle u v m ev 160 176 ltac:(unfold has_word;rewrite L;exact M) ltac:(rewrite G;exact Ev) Q)as(B & K2).
destruct(local_store_frame v z m _ disable 168 ltac:(unfold has_word;rewrite L',L;exact M) ltac:(unfold has_word;rewrite L',L;exact D) W)as(Lz & _ & K3).
pose proof(returned_expression _ _ _ _ End)as R;change(FLOOKUP(locals z)(strlit "m")=Some ret)in R;rewrite Lz,L',L,M in R;injection R as <-.
apply return_local_state in End;subst t;split;[reflexivity|].
change(gas_cell z m 152=gas_cell z ev 168 /\ gas_cell z m 160=gas_cell z ev 176).
unfold gas_cell in *;split.
- rewrite K3,K2 by frame_offsets;rewrite A;rewrite K3,K2,K1 by(apply Sep;cbn;auto).
reflexivity.
- rewrite K3 by frame_offsets;rewrite B;rewrite K3,K2 by(apply Sep;cbn;auto);reflexivity.
Qed.

Theorem child_message_inherits_access {F}(s t:state 64 F) ev fp sp gas bank ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->w2n ev+280<=dimword 64 ->message_arguments s gas bank ->
evaluate(function_body guestFn_child_message,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m /\memaddrs s m /\ w2n fp<=w2n m /\w2n m+176<=w2n sp /\
gas_cell t m 152=gas_cell s ev 168 /\gas_cell t m 160=gas_cell s ev 176.
Proof.
intros C Ev Sp Fp Ordered ParentHi ParentRoom Args E;pose proof E as Whole.
pose proof(full_globals_sound (strlit "ev") _ (preserves_key_sound (strlit "ev") 8) _ child_ev_check s t _ C Whole)as EndEv.
destruct(constructed_child_message_footprint s t fp sp gas bank ret C Sp Fp Ordered Args Whole)as(other & _ & Bound & Outside).
assert(Parent:forall off,off<280 ->gas_cell t ev off=gas_cell s ev off).
{ intros off I;unfold gas_cell;apply Outside;right;rewrite frame_slot_offset by lia;lia. }
destruct(returned_decl _ _ _ _ _ _ _ E) as(pv & last & Read & Body & ->).
change(eval s(gas_load(strlit "ev")112)=Some pv) in Read.
destruct(read_one_scalar _ _ _ Read) as([parent] & ->).
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (args & pc & ls & sh & val & u & z & V & L & New & Fields & ->).
injection V as <-;assert (Fn:FLOOKUP guest_table (strlit "msg_new_scratch")=Some([],(function_body guestFn_msg_new_scratch,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;cbn [code set_var set_locals] in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set (alloc:=st) in New end.
destruct (new_message_block alloc u fp sp val C Sp Fp Ordered New) as (m & -> & Low & Room & Clean).
lazymatch type of Fields with evaluate(_,?st)=_=>set (entry:=st) in Fields end.
assert (Ptrs:has_word entry (strlit "m") m /\ has_word entry (strlit "pm") parent)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity).
destruct Ptrs as (M & P).

change(evaluate(message_program,entry)=(Some(panSem.Return ret),z))in Fields.
destruct(checked_prefix_path _ _ _ _ handle_copy_path _ _ _ _ _ (reached_root message_program entry) Fields)
as(copy & lastCopy & Path & At & Slots & BodyCopy).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ BodyCopy)as(end_ & End & Data);rewrite Fields in End;injection End as <-.
assert(Mc:has_word copy(strlit "m")m)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact M).
destruct(constructor_arguments s u parent m gas bank Args)as(_ & _ & _ & _ & tr & st & dis & _ & _ & Dis).
assert(Dc:has_word copy(strlit "disable_pre")dis)by(unfold has_word;rewrite(Slots _ (or_intror(or_introl eq_refl)));exact Dis).
assert(CopyG:globals z=globals lastCopy)by exact(f_equal (@globals 64 _) Data).
assert(CopyM:memory z=memory lastCopy)by exact(f_equal (@memory 64 _) Data).
assert(Ce:code entry=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) C).
assert(Gc:FLOOKUP(globals copy)(strlit "ev")=Some(ValWord ev)).
{ rewrite <-Ev,<-EndEv;change(FLOOKUP(globals copy)(strlit "ev")=FLOOKUP(globals z)(strlit "ev"));rewrite CopyG.
symmetry;exact(full_key_kept (strlit "ev") handle_copy_tail eq_refl copy lastCopy _ (path_code _ _ Ce _ _ At) BodyCopy). }
destruct(copied_parent_handles copy lastCopy m ev dis ret Mc Dc Gc ltac:(
intros off O j J Eq;apply(f_equal w2n)in Eq;assert(j<=168)by(cbn in J;intuition lia);
rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt sp);lia);lia) BodyCopy)as(Ret & First & Second).
assert(Dom:memaddrs s m).
{ destruct(return_after_store _ _ _ _ _ _ Fields)as(a & Put & _).
destruct(stored_value _ _ _ _ Put)as(x & X).
destruct(read_one_scalar _ _ _ X)as([n] & ->).
destruct(stored_word _ _ _ _ _ _ (increment_eval entry _ _ (n2w 0) M) X Put)as(Valid & _).
rewrite(proj1 WORD_ADD_0)in Valid;change(memaddrs u m)in Valid;rewrite(proj1(evaluate_invariants _ _ _ _ New))in Valid;exact Valid. }
exists m;split;[exact Ret|split;[exact Dom|split;[exact Low|split;[exact Room|]]]].
split.
- rewrite <-(Parent 168 ltac:(lia));change(gas_cell z m 152=gas_cell z ev 168);unfold gas_cell;rewrite CopyM;exact First.
- rewrite <-(Parent 176 ltac:(lia));change(gas_cell z m 160=gas_cell z ev 176);unfold gas_cell;rewrite CopyM;exact Second.
Qed.
End Qze4d.

Module Qze4e.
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
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Open Scope N_scope.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz81 Qz5c Qz1cb.
Import Qz86c Qze4a Qz1d1 Qze0 Qzfc Qz2e9 Qz55 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Definition child_msg_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Definition child_msg_site:=Qz1d1.child_binding begin_generic.
Example child_binding_cut:prefix_target child_msg_mark [] (snd depth_parts)=Some child_msg_site.
Proof. reflexivity. Qed.
Import Qze4c.
Import alignment.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
Import SourceSemantics Parameters.



Import Qz4e7.
End Qze4e.

Module Qze4f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz3 Qz5 Qz1 Qz2b7 Qzd7a Qzd7b Qz14a Qz18 Qze0 Qz81 Qz54 Qzd7f Qzde Qz8c Qz3de Qz1e Qz2ac Qz378 Qz6f5 Qz23 Qz170.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Definition access_publication_mark(p:prog 64):=match p with
|Seq(Store a _) _ =>match fixed_offset(strlit "e")a with Some n=> n=?168 |None=>false end|_=>false end.
Example frame_new_publication_path:
prefix_target access_publication_mark [strlit "msg"](function_body guestFn_frame_new)=Some after_table_store.
Proof. vm_compute;reflexivity. Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz3 Qz5 Qz1 Qz2b7 Qzd7a Qzd7b Qz14a Qz18 Qze0 Qz81 Qz54 Qzd7f Qzde Qz8c Qz3de Qz1e Qz2ac Qz378 Qz6f5 Qz23 Qz170.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import alignment.
Import lemmas.
Import Parameters.
Import Qzd80 Qz2c4 Qz2c0 Qza1 Qz67 Qz4d Qz4e Qz2b6 Qz1bf Qz4a Qzde Qzdd Qz63 Qz51 Qzd1 Qz50 Qzef Qz68 Qz2c3 Qz40.
Import Qz61d Qz2c2 Qze1 Qz60f Qzd0 Qz5fa Qzd4 Qz76 Qz3de Qzf2.
Local Transparent guest_table.
Import Qzd7e Qzd7b Qzd80 Qzd81.
Import Qz159 Qzdbc Qze13 Qzdb3 Qzdbb Qzda6 Qzdb0 Qzd87 Qz5ba Qz49e Qz4e8.
End Qze4f.

Module Qze50.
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
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Open Scope N_scope.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz81 Qz5c Qz1cb.
Import Qz86c Qze4a Qz1d1 Qze0 Qzfc Qz2e9 Qz55 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import alignment.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
Import SourceSemantics Parameters.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz159 Qz4e8.
Lemma reached_byte_order {F} root (s:state 64 F)p t:reached root s p t ->be t=be s.
Proof.
intro R;induction R;[reflexivity|];rewrite <-IHR;destruct H;try reflexivity;
match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))) end.
Qed.
End Qze50.

Module Qze51.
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
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaaf.
Import Qzcf7 Qzcf8 Qzcf9 Qzab0.
Import Qzab4 Qzab3 Qz378.
Import Qzcfa.
Import Qzd05 Qz8b1 Qz8b5 Qzd0e Qze07 Qz3d2.
Import Qze08.

Import asm.
Import Qzdc9 Qz64 Qz1c6.
Import panLang.
Import Qze0b Qz9a6 Qze09 Qz8cc.
Import Qze1e Qze26 Qz159 Qzd66 Qz4f Qz2b5 Qz2ac Qzde9 Qze16 Qzde.
Import Qze28 Qzd06 Qz4cb Qz491 Qz5d5 Qz18 Qz67 Qz2bc Qzd0e Qz8b8.
Import Qze27.
Import Qze29 Qz621 Qz620 Qz870 Qz50 Qze08.
Theorem particular_message_store_away {F}(en s:state 64 F) ev msg addr a e dst value:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->
(forall i,List.In i [104;112;120;168] ->a=increment(strlit "msg")(n2w i) ->addr<>(msg+n2w i)%w) ->
reached dispatch_body en(Store a e)s ->dispatch_message_write(Store a e)=true ->
eval s a=Some(ValWord dst) ->eval s e=Some value ->misses_words addr dst(flatten value).
Proof.
intros C Ev D Cell Away At Mark Dest Value.
pose proof(dispatch_message_store_argument en s ev msg (Store a e) C Ev D Cell At Mark) as M.
destruct(scoped_stores_scalar dispatch_message_write dispatch_member dispatch_writer_exclusion dispatch_body
FEMPTY dispatch_message_shapes en s a e C ltac:(intros k sh Bad;discriminate Bad) At Mark value Value) as(w & ->).
destruct(dispatch_message_offset a e Mark) as(i & In & ->).
rewrite(increment_eval s _ msg _ M) in Dest;injection Dest as <-;split;[|exact Logic.I].
exact(Away i In eq_refl).
Qed.
Lemma particular_dispatch_store_away {F}(en s t:state 64 F) ev msg addr a e r:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->(forall i,List.In i [104;112;120;168] ->a=increment(strlit "msg")(n2w i) ->addr<>(msg+n2w i)%w) ->(forall i,i<=192 ->addr<>(ev+n2w i)%w) ->
reached dispatch_body en(Store a e)s ->dispatch_direct a e=true ->evaluate(Store a e,s)=(r,t) ->
memory t addr=memory s addr.
Proof.
intros M Ev Cells V Away Below At Q E;pose proof(proj1 M) as C.
assert(Sep:forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)).
{ intros dst v Dest Val;unfold dispatch_direct in Q;apply Bool.orb_true_iff in Q as[Message|Frame].
+ apply(particular_message_store_away en s ev msg addr a e dst v C Ev);try assumption.
rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity.
+ destruct(scoped_stores_scalar dispatch_frame_write dispatch_member dispatch_frame_nested dispatch_body FEMPTY dispatch_frame_shapes
en s a e C ltac:(intros k sh Bad;discriminate Bad) At Frame v Val) as(w & ->).
destruct(dispatch_frame_offset a e Frame) as(i & Inside & ->).
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C dispatch_keeps_ev At))as G.
change(eval s(gas_addr(strlit "ev")i)=Some(ValWord dst))in Dest;
rewrite(gas_address_eval s _ ev i (eq_trans G Ev)) in Dest;injection Dest as <-;split;[|exact Logic.I].
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
apply Below;lia. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| | ]|]eqn:A in E;try solve[injection E as <- <-;reflexivity].
destruct(eval s e)as[v|]eqn:Val in E;[|injection E as <- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as <- <-;[|reflexivity].
exact(misses_words_sound _ _ _ _ _ _ (Sep dst v A Val) Put).
Qed.
Definition final_msg(a:exp 64):=match a with Op Add [Var Local m;Const i]=>bool_decide(m=strlit "msg") &&(bool_decide(i=n2w 112)||bool_decide(i=n2w 120))|_=>false end.
Definition final_store(p:prog 64):=pure_statement p ||match p with Store a e=>
dispatch_direct a e &&(dispatch_frame_write p ||final_msg a)|_=>false end.
Example final_store_check:invariant_check final_store (fun f=>bool_decide(f=strlit "compute_jumpdests")) after_delegation_test=true.
Proof. vm_compute;reflexivity. Qed.
Theorem final_dispatch_heap_word {F}(start en s t:state 64 F)lower child msg rv a:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start dispatch_body en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->
gas_cell en child 112=Word msg ->reached dispatch_body en after_delegation_test s ->
w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t a=memory s a.
Proof.
intros M B U P Root Ev Cells Fr Link At Low First Second Run Time.
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w)by(intros i I Eq;subst a;rewrite frame_slot_offset in Low by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia).
assert(Kept:preserves_phrase after_delegation_test s (tracked_word a (memory s a)) after_delegation_test).
{ refine(invariant_check_sound _ _ _ (tracked_word_frame a (memory s a)) final_store _ _ _ _ final_store_check).
- intros p H u o z Visit Val E Good;unfold final_store in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+ exact(tracked_word_frame _ _ _ _ (arithmetic_read_only_sound _ (@no_reads_sound _) p Pure u z o (path_code _ _ (proj1 Me) _ _ (reached_trans _ _ _ _ _ _ At Visit)) E) Val).
+ destruct p;try discriminate Direct;apply Bool.andb_true_iff in Direct as[Q Offset].
match type of Q with dispatch_direct ?dst ?val=true=>assert(Away:forall i,List.In i [104;112;120;168] ->dst=increment(strlit "msg")(n2w i) ->a<>(msg+n2w i)%w) end.
{ intros i Member ->;destruct Member as[<-|[<-|[<-|[<-|[]]]]];first[assumption|discriminate Offset]. }
unfold tracked_word in *;rewrite(particular_dispatch_store_away en u z child msg a _ _ o Me Ev Cells Link Away Below (reached_trans _ _ _ _ _ _ At Visit) Q E);exact Val.
- intros site f args Name Here;apply bool_decide_spec in Name;subst f;apply(bitmap_keeps_heap_word start s lower a M B U P (reached_trans _ _ _ _ _ _ Root At));[now rewrite Run|exact Low|exact Here]. }
exact(Kept s _ t (reached_root _ _) eq_refl Run Logic.I).
Qed.
End Qze51.

Module Qze52.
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
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaaf.
Import Qzcf7 Qzcf8 Qzcf9 Qzab0.
Import Qzab4 Qzab3 Qz378.
Import Qzcfa.
Import Qzd05 Qz8b1 Qz8b5 Qzd0e Qze07 Qz3d2.
Import Qze08.

Import asm.
Import Qzdc9 Qz64 Qz1c6.
Import panLang.
Import Qze0b Qz9a6 Qze09 Qz8cc.
Import Qze1e Qze26 Qz159 Qzd66 Qz4f Qz2b5 Qz2ac Qzde9 Qze16 Qzde.
Import Qze28 Qzd06 Qz4cb Qz491 Qz5d5 Qz18 Qz67 Qz2bc Qzd0e Qz8b8.
Import Qze27.
Import Qze29 Qz620 Qz870 Qze08.
Import Qz493 Qz621 Qz50 Qze51.
Definition delegated_flag_store:prog 64:=Store(increment(strlit "msg")(n2w 168))(Const(n2w 1)).
Definition delegated_target_store:prog 64:=Store(increment(strlit "msg")(n2w 104))(Var Local(strlit "daddr")).
Example delegated_result_store_shape:delegated_result_tail=
Seq(Assign Local(strlit "code")(RField 0(Var Local(strlit "dcode"))))
(Seq(Assign Local(strlit "code_n")(RField 1(Var Local(strlit "dcode"))))(Seq delegated_flag_store delegated_target_store)).
Proof. reflexivity. Qed.

Theorem delegated_result_disabled {F}(en s t:state 64 F)child msg:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->
gas_cell en child 112=Word msg ->reached dispatch_body en delegated_result_tail s ->
evaluate(delegated_result_tail,s)=(None,t) ->gas_cell t msg 168=Word(n2w 1).
Proof.
intros M Ev Cells Link At Run;rewrite delegated_result_store_shape in At,Run.
destruct(sequence_normal_parts _ _ _ _ Run)as(u & A & B);destruct(sequence_normal_parts _ _ _ _ B)as(v & X & Y);destruct(sequence_normal_parts _ _ _ _ Y)as(z & Flag & Target).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ A))as Next.
pose proof(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ _ _ X))as Both.
pose proof(reached_child _ _ _ _ _ _ Both(seq_left_run _ _ _))as One.
pose proof(reached_child _ _ _ _ _ _ Both(seq_right_run _ _ _ _ Flag))as Two.
assert(Dom:memaddrs en(child+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity).
pose proof(dispatch_message_store_argument en v child msg delegated_flag_store (proj1 M) Ev Dom Link One eq_refl)as Mv.
pose proof(dispatch_message_store_argument en z child msg delegated_target_store (proj1 M) Ev Dom Link Two eq_refl)as Mz.
destruct(stored_word v z (increment(strlit "msg")(n2w 168))(Const(n2w 1)) _ (n2w 1) (increment_eval v _ msg _ Mv) eq_refl Flag)as(_ & Written & _).
set(e:=(Var Local(strlit "daddr"):exp 64)).
assert(Value:exists w,eval z e=Some(ValWord w)).
{ destruct(eval z e)as[val|]eqn:V.
- destruct(scoped_stores_scalar dispatch_message_write dispatch_member dispatch_writer_exclusion dispatch_body FEMPTY dispatch_message_shapes en z _ _ (proj1 M) ltac:(intros k sh Bad;discriminate Bad) Two eq_refl val V)as(w & ->);eauto.
- exfalso;unfold delegated_target_store in Target;rewrite evaluate_eqn in Target;cbn[evaluate_body]in Target;rewrite(increment_eval z _ msg _ Mz)in Target;change(eval z e=None)in V;unfold e in V;rewrite V in Target;discriminate. }
destruct Value as(w & V).
destruct(stored_word z t (increment(strlit "msg")(n2w 104)) e _ w (increment_eval z _ msg _ Mz) V Target)as(_ & _ & Keep).
unfold gas_cell;rewrite Keep;[exact Written|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq].
Qed.
End Qze52.

Module Qze53.
Import Qzdf5 Qze19 Qzd65.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1a Qze1b Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qzd66 Qzd62 Qze1d Qze0b Qze1e Qz9a6 Qzdf2 Qze10.
Import Qz621 Qzdc6 Qz4a Qz3d2 Qze11 Qze23 Qze25 Qze27 Qze29 Qze22 Qze2a Qz4e8 Qzde Qze01 Qze09 Qzdc9.
Import Qze52 Qze51.
Theorem delegation_guard_startup input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
reached dispatch_body en delegation_guard_tail gate ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->
active_message_tables gate bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
message_warm_handle gate child msg ->evaluate(delegation_guard_tail,gate)=(Some(panSem.Return rv),ended) ->
(gas_cell ended msg 168=Word(n2w 1) \/forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory gate a).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Handle Run.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached dispatch_body en after_delegation_test u ->evaluate(after_delegation_test,u)=(Some(panSem.Return rv),ended) ->
forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(final_dispatch_heap_word start en u ended lower child msg rv a M (declaration_base _ _ _ D) U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
destruct(finished_delegated_buffer gate ended false rv bs tx msg fence first base Mg G Run)
as[(_ & Visit & End)|(end_arm & key & stop & copied & last & Where & Rest & Frame & K & (Al & Gap & Obs) & Gc & Exit)].
- right;apply(Finish gate (reached_trans _ _ _ _ _ _ At Visit) End).
- change(reached delegation_guard_tail gate after_delegation_test end_arm /\evaluate(after_delegation_test,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next & End).
left.
set(owns:=add_interval base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(copied_warm_handle gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab & Ec & Wc & Field).
assert(Slot:leaf_table_slot copied child 168 tab)by(split;[exact(scalar_frame_access copied child 168 Mc Fr ltac:(lia) eq_refl)|exact Wc]).
destruct(finished_warming_tables copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto) ltac:(left;left;right;auto) (or_introl Reg) ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) Rest)
as(warmed & fin & Warm & Tail & Eq & Kw & Gw).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(delegated_message_code input ctxt s0 k sys warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Entry Site) U P Time Gw Order Floor Kw Al Gap Tail)
as(post & z & Stores & Done & Back & Gz).
pose proof(delegated_result_disabled en post z child msg Me Ev Cells Link (reached_trans _ _ _ _ _ _ Site Stores) Done)as Disabled.
assert(ArmFlag:gas_cell end_arm msg 168=Word(n2w 1))by(change(gas_cell(state_frame end_arm)msg 168=Word(n2w 1));rewrite Frame,Eq,Back;exact Disabled).
pose proof G as(hp & old & fresh & warm & Ptr & Alh & Hi & _ & _ & _ & MF & FT & _).
unfold gas_cell;rewrite(Finish end_arm(reached_trans _ _ _ _ _ _ At Next)End);[exact ArmFlag| | |].
+ rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);change(w2n heap_limit)with scratchStart in Hi;lia.
+ intro X;apply WORD_EQ_ADD_LCANCEL in X;discriminate X.
+ intro X;apply WORD_EQ_ADD_LCANCEL in X;discriminate X.
Qed.
End Qze53.

Module Qze54.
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
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaaf.
Import Qzcf7 Qzcf8 Qzcf9 Qzab0.
Import Qzab4 Qzab3 Qz378.
Import Qzcfa.
Import Qzd05 Qz8b1 Qz8b5 Qzd0e Qze07 Qz3d2.
Import Qze08.

Import asm.
Import Qzdc9 Qz64 Qz1c6.
Import panLang.
Import Qze0b Qz9a6 Qze09 Qz8cc.
Import Qze1e Qze26 Qz159 Qzd66 Qz4f Qz2b5 Qz2ac Qzde9 Qze16 Qzde.
Import Qze28 Qzd06 Qz4cb Qz491 Qz5d5 Qz18 Qz67 Qz2bc Qzd0e Qz8b8.

Import Qze29 Qz621 Qz620 Qz870 Qz50 Qze08.
Import Qze51 Qze27 Qze2b.
Lemma dispatch_exact_frame_store {F}(en s t:state 64 F) ev msg addr a e r:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->(forall i,List.In i [104;112;120;168] ->a=increment(strlit "msg")(n2w i) ->addr<>(msg+n2w i)%w) ->(forall i,List.In i [48;56;80] ->addr<>(ev+n2w i)%w) ->
reached dispatch_body en(Store a e)s ->dispatch_direct a e=true ->evaluate(Store a e,s)=(r,t) ->
memory t addr=memory s addr.
Proof.
intros M Ev Cells V Away Below At Q E;pose proof(proj1 M) as C.
assert(Sep:forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)).
{ intros dst v Dest Val;unfold dispatch_direct in Q;apply Bool.orb_true_iff in Q as[Message|Frame].
+ apply(particular_message_store_away en s ev msg addr a e dst v C Ev);try assumption.
rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity.
+ destruct(scoped_stores_scalar dispatch_frame_write dispatch_member dispatch_frame_nested dispatch_body FEMPTY dispatch_frame_shapes
en s a e C ltac:(intros k sh Bad;discriminate Bad) At Frame v Val) as(w & ->).
destruct(dispatch_frame_offset a e Frame) as(i & Inside & ->).
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C dispatch_keeps_ev At))as G.
change(eval s(gas_addr(strlit "ev")i)=Some(ValWord dst))in Dest;
rewrite(gas_address_eval s _ ev i (eq_trans G Ev)) in Dest;injection Dest as <-;split;[|exact Logic.I].
apply Below;exact Inside. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| | ]|]eqn:A in E;try solve[injection E as <- <-;reflexivity].
destruct(eval s e)as[v|]eqn:Val in E;[|injection E as <- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as <- <-;[|reflexivity].
exact(misses_words_sound _ _ _ _ _ _ (Sep dst v A Val) Put).
Qed.
Lemma dispatch_link_separated child msg:handler_frame_cells child ->frame_record child ->w2n msg+176<=scratchStart ->
(forall i,List.In i [104;112;120;168] ->(child+n2w 112)%w<>(msg+n2w i)%w) /\
(forall i,List.In i [48;56;80] ->(child+n2w 112)%w<>(child+n2w i)%w).
Proof.
intros Cells Fr Size;split;intros i In Eq;[destruct In as[<-|[<-|[<-|[<-|[]]]]]|destruct In as[<-|[<-|[<-|[]]]]];
apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(proj1 Cells);change scratchStart with 2952790016 in Size;change(dimword 64)with 18446744073709551616 in *;lia);pose proof(proj1 Fr);lia.
Qed.
Lemma dispatch_store_link_leaf {F}(en:state 64 F)child msg:
mapped en ->active_child en child ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->w2n msg+176<=scratchStart ->
forall initial p,dispatch_final_leaf p=true ->forall s r t,reached dispatch_body en p s ->tracked_word (child+n2w 112)%w initial s ->
evaluate(p,s)=(r,t) ->tracked_word (child+n2w 112)%w initial t.
Proof.
intros M Ev Cells Fr Link Size initial p Mark s r t At Before Run.
apply Bool.orb_true_iff in Mark as[Pure|Direct].
- exact(tracked_word_frame _ _ _ _ (arithmetic_read_only_sound _ (@no_reads_sound _) p Pure s t r (path_code _ _ (proj1 M) _ _ At) Run) Before).
- destruct p;try discriminate Direct;destruct(dispatch_link_separated child msg Cells Fr Size)as(Msg & Frame).
unfold tracked_word in *;rewrite(dispatch_exact_frame_store en s t child msg (child+n2w 112)%w _ _ r M Ev Cells Link (fun i I _=>Msg i I) Frame At Direct Run);exact Before.
Qed.
Lemma final_dispatch_link {F}(en s t:state 64 F)child msg rv:
mapped en ->active_child en child ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->w2n msg+176<=scratchStart ->
dispatch_order en(child+n2w 112)%w ->reached dispatch_body en after_delegation_test s ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),t) ->gas_cell t child 112=gas_cell s child 112.
Proof.
intros M Ev Cells Fr Link Size Order At Run.
assert(Kept:preserves_phrase dispatch_body en (tracked_word(child+n2w 112)%w(gas_cell s child 112)) after_delegation_test).
{ refine(invariant_check_sound _ _ _ (tracked_word_frame _ _) dispatch_final_leaf _ _ _ _ dispatch_final_check).
- intros p H u r z R Own E Good;exact(dispatch_store_link_leaf en child msg M Ev Cells Fr Link Size _ p H u r z R Own E).
- intros p f args Name Here;apply bool_decide_spec in Name;subst f;exact(bitmap_order_frames_cell en _ _ M Order p args Here). }
exact(Kept s _ t At eq_refl Run Logic.I).
Qed.
Lemma delegated_result_link {F}(en s t:state 64 F)child msg:
mapped en ->active_child en child ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->w2n msg+176<=scratchStart ->
reached dispatch_body en delegated_result_tail s ->evaluate(delegated_result_tail,s)=(None,t) ->gas_cell t child 112=gas_cell s child 112.
Proof.
intros M Ev Cells Fr Link Size At Run.
assert(Kept:preserves_phrase dispatch_body en (tracked_word(child+n2w 112)%w(gas_cell s child 112)) delegated_result_tail).
{ refine(invariant_check_sound _ _ _ (tracked_word_frame _ _) dispatch_final_leaf _ _ _ _ delegated_stores_checked).
- intros p H u r z R Own E Good;exact(dispatch_store_link_leaf en child msg M Ev Cells Fr Link Size _ p H u r z R Own E).
- intros p f args Bad;discriminate Bad. }
exact(Kept s None t At eq_refl Run Logic.I).
Qed.
End Qze54.

Module Qze55.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1e Qz3 Qz5 Qz81 Qz18 Qz5ff Qz382 Qze1 Qz1 Qz5d5 Qz330 Qz316 Qz323 Qz6ce Qzd4 Qz378 Qz62d Qz2e0 Qz6f8 Qz6f9 Qz631 Qz629 Qz6fd Qz628.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz6fe Qz873 Qz874 Qz64a Qz648 Qz4f Qz4a Qz159 Qz875 Qze3 Qz890.
Import SourceSemantics.
Import Qz895 Qz897 Qz898 Qz381 Qz1da Qz3b5 Qz3b1 Qz64e Qz54 Qz23 Qz450 Qzde.
Import Qzd74 Qzd75 Qzd77 Qz8b2 Qz4a2 Qz899 Qz3b4.
Local Opaque guestAst.
Import Qz2ac Qz899 Qzcf0.
Import Qzd78 Qzdbd Qzdbe Qzdbf Qzdc0 Qz3d2 Qz4e8 Qz618 Qz17a Qz31e Qz8b1 Qzdc1 Qz321 Qz55 Qzdc2 Qz8b5 Qz8b4 Qz1b3 Qz3dc Qz8af Qz36d Qz54 Qz3de Qzaa2 Qz621.
Import Qzac9 Qz8e5.
Import Qzace Qz6a5 Qz6a4 Qz184 Qz159 Qz63 Qz8c9 Qzdc3 Qz4a.
Import alignment.
Import Qzdc4.
Import Qzdc5 Qzdc6 Qz621 Qzd77 Qzc0 Qzc3.
Import lemmas.
Import asm.
Import panLang.
Import Qzdc7 Qz323 Qzef Qz173 Qz44a Qz318 Qz31e Qz149.
Import Qz4d Qz67 Qzdc8 Qz8c4 Qz8cc.
Local Opaque guestAst guest_table evaluate.
Import Qz906.
Import Qze0 Qzb6 Qz54.
Import Qze09 Qzaa3 Qz9a6 Qz679 Qz1c Qz4f Qz159 Qzfd Qz9d Qz16a.
Import Qze0a Qz184 Qz158 Qz18e Qz4f5 Qz8c Qz55.

Import Qz515 Qze0b Qz6a5 Qz676 Qz5b2 Qz5b0 Qz1c6 Qzd3 Qz149.
Definition warm_mark_args:list(exp 64):=[frame_slot 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.


Import Qzd66 Qzdf2 Qzd65 Qz5ad Qzc06 Qz8c5 Qz662 Qz670.
Import Qzdf4 Qzdf5 Qze0c.
Theorem warm_message_words {F}(s t:state 64 F)child tab key bs tx msg fence first owns:
mapped s ->has_word s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->gas_cell s msg 152=Word tab ->message_tables_owning s bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(delegated_warm,s)=(None,t) ->locals t=locals s /\message_tables_owning t bs tx msg fence first owns /\
forall a,framed_table_word owns a ->memory t a=memory s a.
Proof.
intros M K Ev (D & Slot) MsgSlot G Bs Tx Fam Fit Q Run.
destruct(returning_local_call s t None _ _ Run)as(b & ls & sh & ret & z & (vs & Args & Look & _) & Call & Outer & Names).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
change(evaluate(Seq warm_mark (panLang.Return(Const(n2w 0))),entry)=(Some(panSem.Return ret),z))in Call;destruct(returning_sequence warm_mark _ entry z ret eq_refl Call)as(mid & Write & End).
assert(EndFrame:state_frame z=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call entry mid None _ _ Write)as(pc & l & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval entry)[frame_slot 168;Var Local(strlit "addr");Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read entry child 168 tab Ev D Slot)in Read.
change(eval entry(Var Local(strlit "addr")))with(Some(ValWord key))in Read;injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code entry)with(code s)in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(setter_entry:=st)in * end.
set(row:=Build_record_table 152 20 24 4).
destruct(owned_message_record_set setter_entry fin bs tx msg fence first owns warm_fields row tab key (n2w 1) rv Bs Tx Fam G (or_introl eq_refl) MsgSlot M eq_refl eq_refl eq_refl Fit Q SetCall)as(Group & Keep).
split;[exact Names|split].
- change(message_tables_owning(state_frame t)bs tx msg fence first owns);rewrite Outer,EndFrame,Inner;exact Group.
- intros a [(b & len & O & Cell)|High];change(memory(state_frame t)a=memory s a);rewrite Outer,EndFrame,Inner.
+ exact(Keep b len a O Cell).
+ exact(bounded_setter_word setter_entry fin tab key (n2w 1) rv M eq_refl eq_refl eq_refl (owned_message_row_bound setter_entry bs tx msg fence first owns warm_fields row tab G (or_introl eq_refl) MsgSlot) SetCall a High).
Qed.
End Qze55.

Module Qze56.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1e Qz3 Qz5 Qz81 Qz18 Qz5ff Qz382 Qze1 Qz1 Qz5d5 Qz330 Qz316 Qz323 Qz6ce Qzd4 Qz378 Qz62d Qz2e0 Qz6f8 Qz6f9 Qz631 Qz629 Qz6fd Qz628.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz6fe Qz873 Qz874 Qz64a Qz648 Qz4f Qz4a Qz159 Qz875 Qze3 Qz890.
Import SourceSemantics.
Import Qz895 Qz897 Qz898 Qz381 Qz1da Qz3b5 Qz3b1 Qz64e Qz54 Qz23 Qz450 Qzde.
Import Qzd74 Qzd75 Qzd77 Qz8b2 Qz4a2 Qz899 Qz3b4.
Local Opaque guestAst.
Import Qz2ac Qz899 Qzcf0.
Import Qzd78 Qzdbd Qzdbe Qzdbf Qzdc0 Qz3d2 Qz4e8 Qz618 Qz17a Qz31e Qz8b1 Qzdc1 Qz321 Qz55 Qzdc2 Qz8b5 Qz8b4 Qz1b3 Qz3dc Qz8af Qz36d Qz54 Qz3de Qzaa2 Qz621.
Import Qzac9 Qz8e5.
Import Qzace Qz6a5 Qz6a4 Qz184 Qz159 Qz63 Qz8c9 Qzdc3 Qz4a.
Import alignment.
Import Qzdc4.
Import Qzdc5 Qzdc6 Qz621 Qzd77 Qzc0 Qzc3.
Import lemmas.
Import asm.
Import panLang.
Import Qzdc7 Qz323 Qzef Qz173 Qz44a Qz318 Qz31e Qz149.
Import Qz4d Qz67 Qzdc8 Qz8c4 Qz8cc.
Local Opaque guestAst guest_table evaluate.
Import Qz906.
Import Qze0 Qzb6 Qz54.
Import Qze09 Qzaa3 Qz9a6 Qz679 Qz1c Qz4f Qz159 Qzfd Qz9d Qz16a.
Import Qze0a Qz184 Qz158 Qz18e Qz4f5 Qz8c Qz55.

Import Qz515 Qz6a5 Qz676 Qz5b2 Qz5b0 Qz1c6 Qzd3 Qz149.
Import Qze22 Qze55 Qzdf5.
Import Qzd66 Qzdf2 Qzd65 Qz5ad Qzc06 Qz8c5 Qz662 Qz670.
Import Qzddc Qze0c Qzde.
Import Qze1f Qze0a Qze0b.
Theorem finished_warming_words {F}(copied last:state 64 F)child tab key bs tx msg fence first owns:
mapped copied ->frame_record child ->has_word copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot copied child 168 tab ->gas_cell copied msg 152=Word tab ->message_tables_owning copied bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(dispatch_copy_rest,copied)=(None,last) ->
exists warmed fin,reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\state_frame last=state_frame fin /\
has_word warmed(strlit "daddr")key /\message_tables_owning warmed bs tx msg fence first owns /\forall a,framed_table_word owns a ->a<>(child+n2w 64)%w ->a<>(child+n2w 184)%w ->memory warmed a=memory copied a.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Run;pose proof(reached_root dispatch_copy_rest copied)as At.
rewrite(proj1 cold_access_shape)in At,Run.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & val & z & fin & Args & Look & _ & Test & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "is_warm_address")=Some([(strlit "addr",One)],(function_body guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(warm_lookup_data_frame c z _ (proj1 M) Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
pose proof(path_mapped _ _ _ _ M Site)as Mm.
pose proof(f_equal fst Data:memory mid=memory copied)as Mem;pose proof(f_equal snd Data:globals mid=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Test)as(Dom & _ & Byte & _).
assert(Km:has_word mid(strlit "daddr")key)by(unfold mid,restored_bindings,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Sm:leaf_table_slot mid child 168 tab)by(split;[rewrite(Dom:memaddrs mid=memaddrs copied);exact(proj1 Slot)|unfold gas_cell;rewrite Mem;exact(proj2 Slot)]).
assert(Vm:gas_cell mid msg 152=Word tab)by(unfold gas_cell;rewrite Mem;exact Msg).
assert(Em:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
pose proof G as(h & o & f & w & Ptr & Al & Hi & _).
assert(Gm:message_tables_owning mid bs tx msg fence first owns).
{ refine(owned_message_tables_frame copied mid bs tx msg fence first owns h h G Ptr _ Al (conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl) Dom Byte _).
- unfold heap_ptr_at;now rewrite Gl.
- intros;now rewrite Mem. }
rewrite(proj2 cold_access_shape)in Site,Tail;destruct(seq_done _ _ _ _ Tail)as(warmed & Branch & End).
exists warmed,fin;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Branch]|split;[exact End|split;[reflexivity|]]].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[flag]| |]|]eqn:V;try discriminate Branch.
destruct(negb _)in Branch.
- destruct(paid_message_tables mid warmed child 100 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Branch)as(Gw & Nm & _).
split;[unfold has_word;rewrite Nm;exact Km|split;[exact Gw|]].
intros a Obs X Y;destruct(returning_delegation_fee mid warmed child 100 Mm Em Branch)as(_ & _ & Paid);now rewrite(Paid a X Y),Mem.
- destruct(seq_done _ _ _ _ Branch)as(paid & Fee & Warm).
destruct(paid_message_tables mid paid child 3000 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Fee)as(Gp & Np & GpGl & Sp & Vp).
assert(Kp:has_word paid(strlit "daddr")key)by(unfold has_word;rewrite Np;exact Km).
destruct(warm_message_words paid warmed child tab key bs tx msg fence first owns (mapped_preserved _ _ _ _ Fee Mm) Kp ltac:(now rewrite GpGl) Sp Vp Gp Bs Tx Reg Fit Query Warm)as(Nw & Gw & Keep).
split;[unfold has_word;rewrite Nw;exact Kp|split;[exact Gw|]].
intros a Obs X Y;destruct(returning_delegation_fee mid paid child 3000 Mm Em Fee)as(_ & _ & Paid);now rewrite(Keep a Obs),(Paid a X Y),Mem.
Qed.
End Qze56.

Module Qze57.
Import Qzdf5 Qze19 Qzd65.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1a Qze1b Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qzd66 Qzd62 Qze1d Qze0b Qze1e Qz9a6 Qzdf2 Qze22 Qze10.
Import Qze2a Qze41 Qze31 Qz621.
Import Qze30.
Theorem delegated_message_code_words_with_older input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch after_warming warmed ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
let base:=message_table_regions bs pl rows n bo arr tx log builder fence first in let owns:=add_interval base key stop in
message_tables_owning warmed bs tx msg fence first owns ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
has_word warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(after_warming,warmed)=(None,fin) ->
exists post last,reached after_warming warmed delegated_result_tail post /\evaluate(delegated_result_tail,post)=(None,last) /\state_frame fin=state_frame last /\message_tables_owning post bs tx msg fence first owns /\
(forall a,dispatch_recipient_word dispatch msg a ->memory post a=memory warmed a) /\
(forall a,older_witness_word start bs a ->memory post a=memory warmed a).
Proof.
intros D start Sys Active At U P Time base owns G Order Floor K Al Gap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Mw.
pose proof(reached_root after_warming warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ Self Run)as(vs & b & ls & sh & val & ef & last & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(dispatch_ext_code_words_with_older input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns (fun b n O=>or_introl O) D Sys Active (reached_trans _ _ _ _ _ _ At Entry) U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) Call)as(End & Keep & Older)end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|exact(conj End(conj Keep Older))]]].
Qed.

Theorem delegated_message_code_words input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch after_warming warmed ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
let base:=message_table_regions bs pl rows n bo arr tx log builder fence first in let owns:=add_interval base key stop in
message_tables_owning warmed bs tx msg fence first owns ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
has_word warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(after_warming,warmed)=(None,fin) ->
exists post last,reached after_warming warmed delegated_result_tail post /\evaluate(delegated_result_tail,post)=(None,last) /\state_frame fin=state_frame last /\message_tables_owning post bs tx msg fence first owns /\forall a,dispatch_recipient_word dispatch msg a ->memory post a=memory warmed a.
Proof.
intros D start Sys At Warm U P Time base owns G Order Floor Key Align Room Run.
destruct(delegated_message_code_words_with_older input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first
D Sys At Warm U P Time G Order Floor Key Align Room Run)as(post & last & Visit & Return & Frame & Ready & Keep & _).
exists post,last;exact(conj Visit(conj Return(conj Frame(conj Ready Keep)))).
Qed.
End Qze57.

Module Qze58.
Import Qzdf5 Qze19 Qzd65.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1a Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qzd66 Qzd62 Qze1d Qze0b Qze1e Qz9a6 Qzdf2 Qze10.
Import Qz621 Qzdc6 Qz4a Qz3d2 Qze11 Qze23 Qze25 Qze27 Qze29 Qze22 Qze2a Qz4e8 Qzde Qze01 Qze09 Qzdc9.
Import Qze52 Qze51.
Import Qzd0e Qzdf5 Qz8b1 Qze54 Qze56 Qze57 Qze1b Qze31 Qz9d.
Theorem delegation_guard_fields input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
reached dispatch_body en delegation_guard_tail gate ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->
active_message_tables gate bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
dispatch_order en(child+n2w 112)%w ->message_warm_handle gate child msg ->evaluate(delegation_guard_tail,gate)=(Some(panSem.Return rv),ended) ->
(gas_cell ended msg 136=gas_cell gate msg 136 /\gas_cell ended child 112=gas_cell gate child 112).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Ord Handle Run.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached dispatch_body en after_delegation_test u ->evaluate(after_delegation_test,u)=(Some(panSem.Return rv),ended) ->
forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(final_dispatch_heap_word start en u ended lower child msg rv a M (declaration_base _ _ _ D) U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp & old & fresh & warm & Hptr & Alb & Hi & _ & _ & F0 & F1 & F2 & _).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n heap_limit)with scratchStart in Hi;lia).
set(x:=(msg+n2w 136)%w);set(y:=(child+n2w 112)%w).
assert(X:w2n x=w2n msg+136)by(unfold x;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+112)by(unfold y;rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:dispatch_recipient_word en msg x /\dispatch_recipient_word en msg y).
{ split;[left;unfold contained_word;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w /\a<>(child+n2w 184)%w).
{ intros a [->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite frame_slot_offset in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached dispatch_body en after_delegation_test u ->evaluate(after_delegation_test,u)=(Some(panSem.Return rv),ended) ->
memory ended x=memory u x /\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(final_dispatch_link en u ended child msg rv Me Ev Cells Fr Link Size Ord AtF End). }
destruct(finished_delegated_buffer gate ended false rv bs tx msg fence first base Mg G Run)
as[(_ & Visit & End)|(end_arm & key & stop & copied & last & Where & Rest & Frame & K & (Al & Gap & Obs) & Gc & Exit)].
- exact(Fin gate(reached_trans _ _ _ _ _ _ At Visit)End).
- change(reached delegation_guard_tail gate after_delegation_test end_arm /\evaluate(after_delegation_test,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next & End).
destruct(Fin end_arm(reached_trans _ _ _ _ _ _ At Next)End)as(Fx & Fy).
set(owns:=add_interval base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(copied_warm_handle gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab & Ec & Wc & Field).
assert(Slot:leaf_table_slot copied child 168 tab)by(split;[exact(scalar_frame_access copied child 168 Mc Fr ltac:(lia) eq_refl)|exact Wc]).
destruct(finished_warming_words copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto) ltac:(left;left;right;auto) (or_introl Reg) ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) Rest)
as(warmed & fin & Warm & Tail & Eq & Kw & Gw & Wwarm).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(delegated_message_code_words input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)
as(post & z & Stores & Done & Back & Gz & Wcode).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i [104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite frame_slot_offset in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x (memory post x) Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(delegated_result_link en post z child msg Me Ev Cells Fr Link Size AtStores Done)as Dy.
destruct Obs as(Ptr & _ & Wcopy);unfold heap_ptr_at in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a [->| ->];apply Wcopy;[left;lia|right;change(w2n heap_limit)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh & _o & _f & _w & _ & _ & Limit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds);destruct(proj2 Bounds hp (w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_ & _ & EndKey);change(w2n heap_limit)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:dispatch_recipient_word en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:framed_table_word owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc (or_introl Reg)(forget_recipient_order en msg a O)))).
change(memory(state_frame end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed (proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x /\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
End Qze58.

Module Qze59.
Import Qzdf5 Qze19 Qzd65.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1a Qze1b Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qzd66 Qzd62 Qze1d Qze0b Qze1e Qz9a6 Qzdf2 Qze10.
Import Qz621 Qzdc6 Qz4a Qz3d2 Qze11 Qze23 Qze25 Qze27 Qze29 Qze22 Qze2a Qz4e8 Qzde Qze01 Qze09.
Import Qze2b Qze41 Qze31 Qze18 Qzdc8 Qzdfe Qzdc9 Qze06 Qz3e4 Qz870 Qze08 Qze05 Qzd0e.
Import Qze53 Qze58.
Theorem system_dispatch_startup_words input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
handler_frame_cells child ->frame_record child ->leaf_table_slot en child 112 msg ->message_warm_handle en child msg ->
system_recipient_inputs en msg bs ->active_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->dispatch_order en(child+n2w 168)%w ->
dispatch_order en(child+n2w 112)%w ->evaluate(dispatch_body,en)=(preparation_outcome false rv,ended) ->
gas_cell ended child 112=panSem.Word msg /\gas_cell ended msg 136=gas_cell en msg 136 /\(gas_cell ended msg 168=panSem.Word(n2w 1) \/gas_cell ended msg 104=gas_cell en msg 104).
Proof.
intros D start Sys Entry U P Time Cells Fr Link (tab & Ev & ChildSlot & MsgSlot) Inputs G Order Floor Ord OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(finished_system_recipient_site false _ _ en ended child msg rv (reached_root _ _) (proj1 Me) Ev Link (system_recipient_dispatch_inputs en msg bs Inputs) Run)
as(site & last & target & Visit & Eq & Key & Target & Name & Final & Eval).
pose proof Inputs as(ptr & Low & High & Field & _);rewrite Field in Target;injection Target as <-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail recipient_code_site),site)=(preparation_outcome false rv,last))in Eval.
destruct(unary_finished_with_continuation false dispatch_body en site last _ _ _ _ _ _ _ ptr rv (proj1 Ms) (no_dispatch_nonfee_error (strlit "ext_code_of") eq_refl) Visit Fn Key Eval)
as(ex & ef & val & post & end_post & AtEx & Arg & Frame & Call & Post & Tail & FramePost & Exit & Slot & Names).
assert(Gx:active_message_tables ex bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp & old & fresh & warm & _ & _ & _ & Bf & Tf & Mf & Top & Hfirst & _).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,query_words ptr 20 a ->exists b len,base b len /\contained_word b len a).
{ intros a Owned;destruct(preblock_query_covered bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia) ltac:(lia) Fit a Owned)as(b & len & Cover & Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(dispatch_ext_code_words input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base (fun _ _ O=>O) D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia) Q Call)as(Ge & Word).
assert(Mp:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached dispatch_body en delegation_guard_tail gate /\state_frame gate=state_frame post /\evaluate(delegation_guard_tail,gate)=(preparation_outcome false rv,z) /\state_frame end_post=state_frame z).
{ assert(Both:exists gate z,reached dispatch_body en delegation_guard_tail gate /\has_word gate(strlit "msg")msg /\state_frame gate=state_frame post /\evaluate(delegation_guard_tail,gate)=(preparation_outcome false rv,z) /\state_frame end_post=state_frame z).
{ exact(returning_delegation_guard _ _ _ _ msg rv (path_code _ _ (proj1 Me) _ _ Post) Post Mp Tail). }
destruct Both as(gate & z & A & _ & B & R & Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate & z & Site & Gp & R & Z).
assert(Gg:active_message_tables gate bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,dispatch_recipient_word en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(state_frame gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(state_frame ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:message_warm_handle gate child msg).
{ exists tab;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ (proj1 Me) dispatch_keeps_ev Site));exact Ev|split];unfold gas_cell;rewrite Obs;try assumption.
- right;split;[rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(delegation_guard_fields input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr (proj2 Link) Gg Order Floor OrdLink Handle R)as(Flag & Child).
destruct(delegation_guard_startup input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr (proj2 Link) Gg Order Floor Handle R)as[Disabled|Same].
all:change(gas_cell(state_frame ended)child 112=panSem.Word msg /\gas_cell(state_frame ended)msg 136=gas_cell en msg 136 /\(gas_cell(state_frame ended)msg 168=panSem.Word(n2w 1) \/gas_cell(state_frame ended)msg 104=gas_cell en msg 104));rewrite Final,Exit,Z;change(gas_cell z child 112=panSem.Word msg /\gas_cell z msg 136=gas_cell en msg 136 /\(gas_cell z msg 168=panSem.Word(n2w 1) \/gas_cell z msg 104=gas_cell en msg 104)).
all:rewrite Child,Flag;split;[unfold gas_cell;rewrite Obs;[exact(proj2 Link)|right;split;[rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink]]|split;[unfold gas_cell;apply Obs;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|]].
- left;exact Disabled.
- right;pose proof G as(h & _o & _f & _w & _ & _ & Hi & _ & _ & _ & Room & Top' & _).
unfold gas_cell;rewrite Same;[apply Obs;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia| | |].
+ rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);change(w2n heap_limit)with scratchStart in Hi;lia.
+ intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad.
+ intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad.
Qed.
End Qze59.

Module Qze5a.
Import Qzdfe.
Import Qzddd Qzd65.
Import Qz899.
Import Qz150.
Import Qz1da Qz3b5.
Import Qz8f2.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qza9f Qzcda Qz8d7 Qz8cb.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzde0 Qzde8 Qzde9 Qzdeb Qzdec Qzdf1 Qzcca Qz3b7 Qz4a6.
Import Qzdbd Qzdbf Qzdf8 Qzdfb Qzdfc Qz5ff Qzd75 Qz3b1 Qz382 Qz5c0.
Import Qze12 Qze16 Qz3b4 Qz8af Qz8b2 Qzdbe.
Import Qze18 Qzdc6 Qze01 Qz36d Qzdc8 Qz621 Qz899 Qz3d2.
Import Qze04.
Import Qze42 Qze11 Qze44 Qze17 Qz4e8 Qzd0e Qzdf7.
Import Qze47 Qze48 Qz36e Qze50 Qz2b5 Qz2ac Qz8b1.
Import Qze59.
Definition dispatch_startup_fields {F}(s t:state 64 F) child msg:=gas_cell t child 112=Word msg /\gas_cell t msg 136=Word(n2w 0) /\(gas_cell t msg 168=Word(n2w 1) \/gas_cell t msg 104=gas_cell s msg 24).
End Qze5a.

Module Qze5b.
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
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.




Import Qzab3.

Import Qz8b5 Qzd0e Qze07.
Import Qze08 Qzac9 Qz4a2.


Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Import Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2.
Import Qz3df Qz3e1.
Import Qz23 Qz173.
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import Qz621 Qz86f Qz620.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3.
Import Qzaa4 Qzaa5.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaaf.
Import Qzcf7 Qzcf8 Qzcf9 Qzab0.
Import Qzd04 Qzd05 Qzd06 Qzd07 Qzcfa.
Import Qzab4 Qzd08 Qz6b4 Qzd0b Qzd0d Qz63.
Import Qz4cb Qz491 Qz48f Qz48e.
Import Qz5d5 Qz330 Qz8af Qz2bc Qz60f Qz197 Qz56.
Import Qze33 Qz4e8 Qz378 Qzdc0 Qzdbe.
Import Qz31b Qz321 Qz1c6 Qz320 Qze0 Qz896 Qz301 Qz897 Qze34 Qzd0f Qze35 Qz36e Qz2e9 Qz328 Qze3.
Import Qz159 Qz1c7 Qz4f Qzddc Qzd65 Qze50 Qz771 Qz32b Qz8b1.
Theorem preparation_record_bounds input ctxt s0 k lower s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start preparation s ->lower<=clock s ->
exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+104<=dimword 64.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(preparation_open_field_path start s (proj1 M) Site)as(op & z & msg & ret & Open & Arg & K & Msg & Run & End & Clock).
destruct(preparation_message_region start s lower M B U P Site Time)as(m & W & Ext);unfold has_word in W,Msg;rewrite Msg in W;injection W as <-.
pose proof(opening_uses_clock op z ret Run)as Tick;pose proof(opening_entry_arenas start op (lower+1) M B U P Open ltac:(lia))as Arena.
pose proof(installed_frame_words input ctxt s0 k Qz1e.entry_call frame_open_body op (strlit "cur_cont") D Open ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k Qz1e.entry_call frame_open_body op (strlit "ev") D Open ltac:(cbn;auto))as(parent & Ev).
destruct(heap_message_record_layout op z parent(n2w 0)msg ret (path_mapped _ _ _ _ M Open) Arena Ext Ev Cur K Arg Run)as(ch & rec & _ & _ & R & Gap & (Room & _) & _ & Low & _).
exists rec;rewrite(f_equal (@globals _ _) End:globals s=globals z);split;[exact R|split;lia].
Qed.

Theorem snapshot_launch_tables input ctxt s0 k lower s u bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start prepared s ->lower<=clock s ->
caller_path(before_call "frame_start") process_launch_tail u prepared s ->
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
globals u=globals s /\active_message_tables u bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U P Site Time Path Group.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(timed_preparation_origin start s C Site)as(x & en & op & z & out & _ & _ & _ & _ & _ & _ & _ & _ & After & Prep).
assert(At:reached Qz1e.entry_call start preparation en)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
destruct(preparation_record_bounds input ctxt s0 k lower en D U P At ltac:(lia))as(rec & Cur & Floor & Room).
pose proof(normal_preparation_keys en s (path_code _ _ C _ _ At) Prep (strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
destruct(before_mark_state _ _ _ _ _ Path)as(last & E & Data).
destruct(snapshot_effect s last rec (path_code _ _ C _ _ Site) Key E)as(G & Keep).
injection Data as Mt Gt.
assert(Gl:globals u=globals s)by congruence;split;[exact Gl|].
pose proof Group as(hp & old & fresh & warm & Hp & Al & Hi & _).
apply(message_tables_frame s u bs pl rows n bo arr tx log builder msg fence first hp hp Group Hp).
- unfold heap_ptr_at in *;now rewrite Gl.
- exact Al.
- split;[lia|exact Hi].
- now rewrite Gl.
- now rewrite Gl.
- exact(reached_domain _ _ _ _ (path_visits _ _ _ _ _ Path _ _ (reached_root prepared s))).
- exact(Qze50.reached_byte_order _ _ _ _ (path_visits _ _ _ _ _ Path _ _ (reached_root prepared s))).
- intros a Bound;rewrite <-Mt;apply Keep;intro Eq;subst a.
rewrite frame_slot_offset in Bound by lia;change(w2n heap_limit)with scratchStart in Hi;lia.
Qed.
End Qze5b.

Module Qze5c.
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
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.




Import Qzab3.

Import Qz8b5 Qzd0e Qze07.
Import Qze08 Qzac9 Qz4a2.


Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Import Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2.
Import Qz3df Qz3e1.
Import Qz23 Qz173.
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz610 Qz61d.
Import Qz621 Qz86f Qz620.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3.
Import Qzaa4 Qzaa5.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaaf.
Import Qzcf7 Qzcf8 Qzcf9 Qzab0.
Import Qzd04 Qzd05 Qzd06 Qzd07 Qzcfa.
Import Qzab4 Qzd08 Qz6b4 Qzd0b Qzd0d Qz63.
Import Qz4cb Qz491 Qz48f Qz48e.
Import Qz5d5 Qz330 Qz2bc Qz60f Qz197 Qz56.
Import Qze33 Qz4e8 Qz378 Qzdc0 Qzdbe.
Import Qz31b Qz321 Qz1c6 Qz320 Qze0 Qz301 Qz897 Qze34 Qzd0f Qze35 Qz36e Qz2e9 Qze3.
Import Qz159 Qz1c7 Qz4f Qzddc Qzd65 Qze50 Qz771 Qz32b Qz8b1.
Import Qz3b4 Qz51 Qze5b Qzde Qz896 Qz8af Qz4a Qz2c4 Qz328.
Theorem preparation_record_layout input ctxt s0 k lower s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start preparation s ->lower<=clock s ->
exists child rec,active_child s child /\frame_record child /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+104<=w2n child.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(preparation_open_field_path start s (proj1 M) Site)as(op & z & msg & ret & Open & Arg & K & Msg & Run & End & Clock).
destruct(preparation_message_region start s lower M B U P Site Time)as(m & W & Ext);unfold has_word in W,Msg;rewrite Msg in W;injection W as <-.
pose proof(opening_uses_clock op z ret Run)as Tick;pose proof(opening_entry_arenas start op (lower+1) M B U P Open ltac:(lia))as Arena.
pose proof(installed_frame_words input ctxt s0 k Qz1e.entry_call frame_open_body op (strlit "cur_cont") D Open ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k Qz1e.entry_call frame_open_body op (strlit "ev") D Open ltac:(cbn;auto))as(parent & Ev).
pose proof Arena as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & Floor & Order & Top & _ & Af & As_).
assert(A:frame_arena op)by(exists fp,sp;auto 7).
destruct(open_returns_record op z ret (path_code _ _ (proj1 M) _ _ Open) A Run)as(c & Ret & Fr).
destruct(heap_message_record_layout op z parent(n2w 0)msg ret (path_mapped _ _ _ _ M Open) Arena Ext Ev Cur K Arg Run)as(ch & rec & Ret' & Ev' & Rc & Gap & _ & _ & Low & _).
rewrite Ret in Ret';injection Ret' as <-.
exists c,rec;unfold active_child;rewrite(f_equal (@globals _ _) End:globals s=globals z);auto.
Qed.

Theorem initialized_launch_record input ctxt s0 k lower u child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start process_launch_tail u ->lower<=clock u ->active_child u child ->
exists rec,frame_record child /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+104<=w2n child.
Proof.
intros D start U P Site Time Ev.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(timed_snapshot start u C Site)as(post & z & T & Ready & Store & Eq & _).
destruct(timed_preparation_origin start post C Ready)as(x & en & op & fin & out & _ & _ & _ & _ & _ & _ & _ & _ & After & Run).
assert(At:reached Qz1e.entry_call start preparation en)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(preparation_record_layout input ctxt s0 k lower en D U P At ltac:(lia))as(c & rec & E & Fr & R & Low & Gap).
destruct(store_keeps_bindings _ _ _ _ Store)as(_ & G).
pose proof(f_equal snd Eq:globals z=globals post)as Gz.
pose proof(normal_preparation_keys en post(path_code _ _ C _ _ At)Run)as Keys.
unfold active_child in Ev,E;rewrite G,Gz,Keys in Ev by auto;rewrite E in Ev;injection Ev as <-.
exists rec;rewrite G,Gz,Keys by auto;auto.
Qed.
End Qze5c.

Module Qze5d.
Import Qzdfe.
Import Qzd65.
Import Qz899 Qz1da Qz5ff.
Import Qzdf1 Qzcca.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qzde0 Qza9f Qzcda Qz8d7 Qz8cb.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzdff Qzd57 Qzd41 Qzcc3 Qzcc1 Qzcb8.
Import Qz3b4 Qz8af Qz8b2 Qzdbd.

Import Qze04 Qzdc8 Qze01 Qzdf7 Qzdc9 Qze06.
Import Qze11.
Import Qz1da.
Import Qzd7f.
Import Qze5a Qze5c Qz328 Qz321 Qze5b Qzde Qz8b1 Qz2e9.
Theorem snapshot_startup_fields {F}(prior post u:state 64 F) child msg rec:
code post=guest_table ->globals u=globals post ->frame_record child ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->w2n msg+176<=scratchStart ->
caller_path(before_call "frame_start") process_launch_tail u prepared post ->
dispatch_startup_fields prior post child msg ->dispatch_startup_fields prior u child msg.
Proof.
intros C G Fr Cur Low Gap Size Path (Link & Flag & Code).
rewrite G in Cur;destruct(before_mark_state _ _ _ _ _ Path)as(last & Snap & Same).
destruct(snapshot_effect post last rec C Cur Snap)as(_ & Keep);injection Same as Mt _.
assert(Upper:w2n child+280<=dimword 64)by(destruct Fr as(_ & Top & _);change(w2n child+280<=2965299200)in Top;change(dimword 64)with 18446744073709551616;lia).
assert(Msg:forall i,i<=168 ->gas_cell u msg i=gas_cell post msg i).
{ intros i I;unfold gas_cell;rewrite <-Mt;apply Keep;intro Bad;apply(f_equal w2n)in Bad;rewrite !frame_slot_offset in Bad by lia;lia. }
assert(K:gas_cell u child 112=gas_cell post child 112).
{ unfold gas_cell;rewrite <-Mt;apply Keep;intro Bad;apply(f_equal w2n)in Bad;rewrite !frame_slot_offset in Bad by lia;lia. }
unfold dispatch_startup_fields;rewrite K,!Msg by lia;auto.
Qed.
End Qze5d.

Module Qze5e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import panLang.
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qz3dc Qze9 Qz55 Qz42.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition transfer_value:=panLang.Load(Comb [One;One;One;One])(increment(strlit "msg")(n2w 56)):exp 64.
Definition transfer_guard:=match prologue_prefix with If g _ _=>g|_=>Const(n2w 0) end.
Lemma zero_test_run {F}(s:state 64 F):
FLOOKUP(locals s)(strlit "a")=Some zero_value ->
evaluate(function_body guestFn_u256_is_zero,s)=(Some(panSem.Return(ValWord(n2w 1))),empty_locals s).
Proof.
intro V;unfold function_body;cbn [guestFn_u256_is_zero body].
lazymatch goal with |-evaluate(Seq (If ?g _ _) _,_)=_=>assert(G:eval s g=Some(ValWord(n2w 1)))by(cbn [eval extra.OPT_MMAP];rewrite !V;reflexivity)end.
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite G.

rewrite(evaluate_eqn(panLang.Return _));reflexivity.
Qed.
Theorem zero_value_transfer_prefix {F}(s:state 64 F):
code s=guest_table ->eval s transfer_guard=Some(ValWord(n2w 1)) ->
eval s transfer_value=Some zero_value ->
exists t,evaluate(prologue_prefix,s)=((if clock s=?0 then Some TimeOut else None),t) /\
memory_globals t=memory_globals s.
Proof.
intros C G V.
rewrite evaluate_eqn;cbn [prologue_prefix prologue function_body guestFn_frame_prologue body evaluate_body].
change (eval s _) with (eval s transfer_guard);rewrite G;cbn [word_cmp ValWord].
rewrite (evaluate_eqn(Dec _ _ _ _));cbn [evaluate_body];unfold transfer_value,increment in V;rewrite V.
assert(Shape:bool_decide(Comb [One;One;One;One]=shape_of zero_value)=true)by(apply bool_decide_spec;reflexivity).
rewrite Shape;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true;cbn iota.
rewrite(evaluate_eqn(DecCall _ _ _ _ _));cbn [evaluate_body extra.OPT_MMAP eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "v"=strlit "v"))as[_|Bad];[|contradiction];cbn [option.OPTION_BIND].
unfold lookup_code;cbn [code set_var set_locals];rewrite C.
assert(Fn:FLOOKUP guest_table(strlit "u256_is_zero")=Some([(strlit "a",Comb [One;One;One;One])],(function_body guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
rewrite Fn;cbn [option.OPTION_BIND].
lazymatch goal with |-context[if ?test then Some (function_body guestFn_u256_is_zero,_) else None]=>assert(H:test=true)by(apply andb_true_iff;split;[reflexivity|apply bool_decide_spec;repeat constructor]);rewrite H end.
cbn[set_var set_locals clock];destruct(clock s=?0);[eexists;split;reflexivity|];cbn iota;rewrite ?fix_clock_evaluate.
lazymatch goal with |-context[evaluate(function_body guestFn_u256_is_zero,?en)]=>rewrite(zero_test_run en eq_refl)end.
cbn iota;rewrite(evaluate_eqn(If _ _ _));cbn [evaluate_body eval set_var set_locals locals];rewrite FLOOKUP_UPDATE.
assert(OneShape:bool_decide(shape_of(ValWord(n2w 1:word 64))=One)=true)by(apply bool_decide_spec;reflexivity).
rewrite OneShape;destruct(decide(strlit "z"=strlit "z"))as[_|Bad];[|contradiction].
cbn [ValWord word_cmp];rewrite(evaluate_eqn panLang.Skip);eexists;split;reflexivity.
Qed.
End Qze5e.

Module Qze5f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import panLang.
Import Qze5e Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qz3dc Qze9 Qz55 Qz42 Qz1af Qzabb Qz18 Qzd4 Qzaba Qz2c5 Qz2c4 Qz54.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition quiet_transfer {F}(s:state 64 F) msg:=
exists flag,gas_cell s msg 136=panSem.Word flag /\
(flag=n2w 0 \/mem_load (Comb [One;One;One;One]) (msg+n2w 56)%w (memaddrs s)(memory s)(structs s)=Some zero_value).
Lemma quiet_transfer_prefix {F}(s:state 64 F) msg:
code s=guest_table ->memaddrs s(msg+n2w 136)%w ->quiet_transfer s msg ->
exists r t,evaluate(prologue_prefix,prologue_entry s msg)=(r,t) /\
(r=None \/r=Some TimeOut) /\memory_globals t=memory_globals s.
Proof.
intros C D (flag & Cell & Choice).
destruct(classical_dec(flag=n2w 0))as[->|Nz].
- exists None,(prologue_entry s msg);split;[exact(no_transfer_prefix s msg D Cell)|auto].
- destruct Choice as[Bad|Value];[contradiction|].
set(st:=prologue_entry s msg).
pose proof(read_stored_scalar st _ _ flag (increment_eval st (strlit "msg") msg (n2w 136) eq_refl) D Cell)as Read.
assert(G:eval st transfer_guard=Some(ValWord(n2w 1))).
{ change(match eval st (panLang.Load One(increment(strlit "msg")(n2w 136)))with
|Some(Val(Word w))=>Some(ValWord(if word_cmp NotEqual w(n2w 0)then n2w 1 else n2w 0))|_=>None end=Some(ValWord(n2w 1:word 64))).
rewrite Read;cbn [ValWord word_cmp];destruct(bool_decide(flag=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]. }
assert(V:eval st transfer_value=Some zero_value).
{ unfold transfer_value;cbn [eval];rewrite(increment_eval st (strlit "msg")msg(n2w 56)eq_refl);exact Value. }
destruct(zero_value_transfer_prefix st C G V)as(t & E & Mem).
eexists _,t;split;[exact E|split;[destruct(clock st=?0);auto|exact Mem]].
Qed.
Theorem quiet_prologue_dispatch {F}(s t:state 64 F) ev msg r:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 112=panSem.Word msg ->quiet_transfer s msg ->r<>Some Error ->
evaluate(prologue,s)=(r,t) ->
(r=Some TimeOut /\memory_globals t=memory_globals s) \/ exists mid last,evaluate(prologue_prefix,prologue_entry s msg)=(None,mid) /\
has_word mid(strlit "msg")msg /\memory_globals mid=memory_globals s /\
evaluate(prologue_dispatch,mid)=(r,last) /\memory_globals t=memory_globals last.
Proof.
intros C Ev Ptr Quiet Good E.
destruct(prologue_domains s t ev msg r Ev Ptr E Good)as(D & T).
destruct(quiet_transfer_prefix s msg C T Quiet)as(out & mid & Prefix & Choice & Same).
pose proof(prologue_loads_message s ev msg Ev D Ptr)as Read.
rewrite evaluate_eqn in E;cbn [prologue function_body guestFn_frame_prologue body evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;unfold gas_load,gas_addr in Read;rewrite Read in E.
assert(Shape:bool_decide(One=shape_of(ValWord msg))=true)by(apply bool_decide_spec;reflexivity);rewrite Shape in E.
change(match evaluate(Seq prologue_prefix prologue_dispatch,prologue_entry s msg)with
|(res,u)=>(res,set_locals(res_var(locals u)(strlit "msg",FLOOKUP(locals s)(strlit "msg")))u)end=(r,t))in E.
rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate,Prefix in E.
destruct Choice as[->| ->];[right|left;injection E as <- <-;auto].
destruct(evaluate(prologue_dispatch,mid))as[o last]eqn:Run;injection E as -> <-.
exists mid,last;split;[exact Prefix|split;[|auto]].
exact(framed_sound (strlit "msg") prologue_prefix eq_refl _ _ _ Prefix Logic.I).
Qed.
Theorem quiet_missed_prologue_memory {F}(s t:state 64 F) ev msg addr r:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->gas_cell s ev 112=panSem.Word msg ->
quiet_transfer s msg ->gas_cell s msg 104=panSem.Word addr ->(addr=n2w 0 \/ index_misses s addr) ->
r<>Some Error ->evaluate(prologue,s)=(r,t) ->memory_globals t=memory_globals s.
Proof.
intros M Ev Ptr Quiet Code Miss Good Run.
destruct(quiet_prologue_dispatch s t ev msg r (proj1 M) Ev Ptr Quiet Good Run)
as[(_ & Same)|(mid & last & Prefix & Msg & Same & Dispatch & End)];[exact Same|].
assert(Mem:memory mid=memory s)by exact(f_equal fst Same).
assert(Ca:gas_cell mid msg 104=panSem.Word addr)by(unfold gas_cell;rewrite Mem;exact Code).
rewrite End,<-Same;destruct Miss as[->|Miss].
- exact(no_code_dispatch_memory mid last msg r Msg Ca Dispatch).
- apply(missed_dispatch_memory mid last msg addr r (mapped_preserved _ _ _ _ Prefix M) Msg Ca);[|exact Dispatch].
intros en final v Data;exact(Miss en final v(eq_trans Data Same)).
Qed.
End Qze5f.

Module Qze60.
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
Lemma zero_address_dispatch {F} (s t:state 64 F) msg r:
has_word s(strlit "msg")msg ->gas_cell s msg 104=panSem.Word(n2w 0) ->
evaluate(prologue_dispatch,s)=(r,t) ->memory_globals t=memory_globals s /\ (r=Some Error \/r=Some(panSem.Return(ValWord(n2w 0)))).
Proof.
intros Msg Zero Run.
pose proof(increment_eval s (strlit "msg") msg (n2w 104) Msg) as Addr.
rewrite evaluate_eqn in Run;cbn [prologue_dispatch prologue function_body guestFn_frame_prologue body evaluate_body] in Run.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w)) as [Dom|Out].
2:{ pose proof(inaccessible_slot s _ _ Addr Out) as Bad;unfold Qz1.increment in Bad;rewrite Bad in Run;injection Run as <- <-;auto. }
pose proof(read_stored_scalar s _ _ _ Addr Dom Zero) as Read;unfold Qz1.increment in Read;rewrite Read in Run.
assert(Sh:bool_decide(One=shape_of(ValWord(n2w 0:word 64)))=true) by(apply bool_decide_spec;reflexivity);rewrite Sh in Run;cbn iota in Run.
lazymatch type of Run with context[evaluate(Seq ?x ?y,?st)]=>set(entry:=st) in Run;rewrite(evaluate_eqn(Seq x y)) in Run end.
cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Run;cbn [evaluate_body eval] in Run.
change(FLOOKUP(locals entry)(strlit "ca")) with (Some(ValWord(n2w 0:word 64))) in Run.
cbn in Run.
repeat first [rewrite(evaluate_eqn panLang.Skip) in Run;cbn [evaluate_body] in Run
|rewrite(evaluate_eqn(Seq _ _)) in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run
|rewrite(evaluate_eqn(panLang.Return _)) in Run;cbn [evaluate_body eval] in Run].
destruct(_<=?_) in Run;injection Run as <- <-;auto.
Qed.
Import Qz3dd Qz3db Qz2ee.
Theorem frame_start_done_path {F} (s t:state 64 F) ret:
code s=guest_table ->evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
exists (entry z before last:state 64 F),state_frame entry=state_frame s /\code entry=guest_table /\
((exists v,evaluate(prologue,entry)=(Some(panSem.Return v),z) /\memory_globals before=memory_globals z /\FLOOKUP(locals before)(strlit "done")=Some v) \/
(exists err (handler:state 64 F),evaluate(prologue,entry)=(Some(panSem.Exception (strlit "EvmErr") err),z) /\
FLOOKUP(locals handler)(strlit "err")=Some err /\state_frame handler=state_frame z /\code handler=guest_table /\evaluate(startup_catch,handler)=(None,before))) /\
evaluate(startup_tail,before)=(Some(panSem.Return ret),last) /\memory_globals t=memory_globals last.
Proof.
intros C E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (err & z1 & V & B1 & ->);injection V as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1) as (done & last & V & B2 & ->);injection V as <-.
rewrite evaluate_eqn in B2;cbn [evaluate_body] in B2;rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(?call,?st)]=>rewrite(evaluate_eqn call st) in B2 end.
cbn [evaluate_body extra.OPT_MMAP] in B2;unfold lookup_code in B2;cbn [set_var set_locals code] in B2.
assert(Fn:FLOOKUP guest_table(strlit "frame_prologue")=Some([],(prologue,One))) by (vm_compute;reflexivity).
rewrite C,Fn in B2.
destruct(_ && _)%bool in B2;[|discriminate B2].
destruct(clock _=?0) in B2;[discriminate B2|].
rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(prologue,?st)]=>set(entry:=st) in B2 end.
destruct(evaluate(prologue,entry)) as [r z] eqn:Run in B2.
destruct r as [res|];[destruct res|];try discriminate B2.
all:try (lazymatch type of B2 with context[if bool_decide (?tag=strlit "EvmErr") then _ else _] => destruct(bool_decide(tag=strlit "EvmErr")) eqn:Tag in B2;[apply bool_decide_spec in Tag;subst tag|discriminate B2] end).
all:repeat match type of B2 with context[match FLOOKUP ?m ?k with _=>_ end] =>destruct(FLOOKUP m k) in B2;try discriminate B2 end.
all:repeat match type of B2 with context[if ?b then _ else _]=>destruct b in B2;try discriminate B2 end.
all:try solve[lazymatch type of B2 with evaluate(_,?before)=_=>exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[left;exists v;split;[exact Run|split;[reflexivity|unfold set_kvar;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]]|auto]] ] end].
lazymatch type of B2 with context[evaluate(?p,?st)]=>set(handler:=st) in B2;change p with startup_catch in B2 end.
destruct(evaluate(startup_catch,handler)) as [[o|] before] eqn:Catch in B2.
- injection B2 as -> _;exact(False_rect _ (falls_through_sound startup_catch eq_refl _ _ _ Catch)).
- exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[right|auto]]].
exists v,handler;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[|exact Catch]]]].
exact(eq_trans (evaluate_code_invariant _ _ _ _ Run) C).
Qed.
Lemma zero_done_tail {F}(s t:state 64 F) ret:has_word s(strlit "done")(n2w 0) ->
evaluate(startup_tail,s)=(Some(panSem.Return ret),t) ->memory_globals t=memory_globals s.
Proof.
intros Done E;cbv[startup_tail function_body guestFn_frame_start body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
cbn[evaluate_body eval]in E;rewrite Done in E;cbn in E;rewrite(evaluate_eqn panLang.Skip)in E;
cbn[evaluate_body]in E;rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E.
destruct(_<=?_)in E;injection E as _ <-;reflexivity.
Qed.
End Qze60.

Module Qze61.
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
Import Qz4ab.
Import Qzabb Qz12f Qz48d Qz131 Qze60.
Lemma nonthrowing_index {F}(s t:state 64 F) tag err:code s=guest_table ->
evaluate(function_body guestFn_precompile_index,s)<>(Some(Exception tag err),t).
Proof.
intros C E.
lazymatch type of E with evaluate(?body,s)=_=>let form:=eval cbv [function_body guestFn_precompile_index panLang.body] in body in change body with form in E end.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(extra.OPT_MMAP _ _)as[vs|]in E;[|discriminate E].
unfold lookup_code in E;rewrite C,zero_lookup_args in E;destruct(_ && _)%bool in E;[|discriminate E].
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(zero_bytes,_))as[[res|]u]eqn:Call in E;[destruct res|];try discriminate E.
- destruct(_ && _)%bool in E;[|discriminate E].
lazymatch type of E with context[evaluate(?q,?st)]=>destruct(evaluate(q,st))as[o z]eqn:Tail in E;injection E as -> _;exact(nonthrowing_loop_sound(q,st)eq_refl tag err z Tail)end.
- injection E as -> -> <-;lazymatch type of Call with evaluate(?x)=_=>exact(nonthrowing_loop_sound x eq_refl tag err _ Call)end.
Qed.
Definition lookup_falls_through(r:option(result 64)):=match r with
|Some(panSem.Return _)|Some(Exception _ _)=>False|_=>True end.
Lemma missed_lookup_outcome {F} (s t:state 64 F) addr r:
mapped s ->has_word s(strlit "ca")addr ->index_misses s addr ->
evaluate(lookup_branch,s)=(r,t) ->lookup_falls_through r.
Proof.
intros M Ca Miss E;rewrite evaluate_eqn in E;cbn [lookup_branch prologue_dispatch prologue function_body guestFn_frame_prologue body evaluate_body extra.OPT_MMAP eval] in E.
rewrite Ca in E;cbn [option.OPTION_BIND] in E.
unfold lookup_code in E;rewrite(proj1 M),index_declaration in E.
destruct(_ && _)%bool in E;[|injection E as <- _;exact Logic.I].
destruct(clock s=?0) in E;[injection E as <- _;exact Logic.I|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_precompile_index,?st)]=>set(entry:=st) in E end.
destruct(evaluate(function_body guestFn_precompile_index,entry)) as [out last] eqn:Run in E.
destruct out as [res|];[destruct res|];try solve[injection E as <- _;exact Logic.I].
- rewrite(Miss entry last v eq_refl eq_refl Run) in E.
destruct(_ && _)%bool in E;[|injection E as <- _;exact Logic.I].
rewrite(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body eval] in E.
lazymatch type of E with context[FLOOKUP (locals ?st)(strlit "pi")]=>change(FLOOKUP(locals st)(strlit "pi")) with (Some(ValWord(n2w 0:word 64))) in E end.
cbn in E;rewrite(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E;injection E as <- _;exact Logic.I.
- exfalso;eapply nonthrowing_index;[exact(proj1 M:code entry=guest_table)|exact Run].
Qed.
End Qze61.

Module Qze62.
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
Import Qz4ab.
Import Qze61 Qzabb Qze60 Qze5f.
Definition ordinary_dispatch_exit(r:option(result 64)):=match r with
|Some(panSem.Return v)=>v=ValWord(n2w 0)|Some(Exception _ _)=>False|_=>True end.
Lemma missed_dispatch_exit {F} (s t:state 64 F) msg addr r:
mapped s ->has_word s(strlit "msg")msg ->gas_cell s msg 104=panSem.Word addr ->
index_misses s addr ->evaluate(prologue_dispatch,s)=(r,t) ->ordinary_dispatch_exit r.
Proof.
intros M Msg Ca Miss E;destruct(classical_dec(addr=n2w 0)) as [->|Nz].
{ destruct(proj2(zero_address_dispatch s t msg r Msg Ca E))as[->| ->];exact Logic.I || reflexivity. }
pose proof(increment_eval s (strlit "msg") msg (n2w 104) Msg) as Addr.
rewrite evaluate_eqn in E;cbn [prologue_dispatch prologue function_body guestFn_frame_prologue body evaluate_body] in E.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w)) as [Dom|Out].
2:{ pose proof(inaccessible_slot s _ _ Addr Out) as Bad;unfold Qz1.increment in Bad;rewrite Bad in E;injection E as <- _;exact Logic.I. }
pose proof(read_stored_scalar s _ _ _ Addr Dom Ca) as Read;unfold Qz1.increment in Read;rewrite Read in E.
assert(Sh:bool_decide(One=shape_of(ValWord addr))=true) by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
lazymatch type of E with context[evaluate(Seq ?a ?b,?st)]=>set(entry:=st) in E;change b with lookup_suffix in E;rewrite(evaluate_eqn(Seq a lookup_suffix)) in E end.
cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body eval] in E.
change(FLOOKUP(locals entry)(strlit "ca")) with (Some(ValWord addr)) in E.
assert(Guard:bool_decide(addr=n2w 0)=false) by (destruct(bool_decide(addr=n2w 0)) eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
cbn [word_cmp ValWord] in E;rewrite Guard in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
lazymatch type of E with context[evaluate(?p,entry)]=>change p with lookup_branch in E end.
destruct(evaluate(lookup_branch,entry)) as [o u] eqn:P in E.
pose proof(missed_lookup_outcome entry u addr o M eq_refl Miss P) as Choice.
destruct o as[res|].
- injection E as <- _;destruct res;exact Logic.I || contradiction.
- change(negb(bool_decide((if negb false then n2w 1 else n2w 0)=n2w 0:>word 64)))with true in E;cbn iota in E;rewrite(evaluate_eqn lookup_suffix)in E;cbn [lookup_suffix prologue_dispatch prologue function_body guestFn_frame_prologue body evaluate_body]in E.
rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in E;cbn[evaluate_body]in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;injection E as <- _;reflexivity || exact Logic.I.
Qed.
Definition quiet_start_case {F}(s:state 64 F) msg:=
quiet_transfer s msg /\exists addr,gas_cell s msg 104=panSem.Word addr /\(addr=n2w 0 \/index_misses s addr).


Theorem quiet_start_memory {F}(s t:state 64 F) child msg addr ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 112=panSem.Word msg ->
quiet_transfer s msg ->gas_cell s msg 104=panSem.Word addr ->(addr=n2w 0 \/index_misses s addr) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->memory_globals t=memory_globals s.
Proof.
intros M Ev Ptr Quiet Code Miss Run.
destruct(frame_start_done_path s t ret (proj1 M) Run)as(en & z & before & last & Frame & Ce & Path & Tail & End).
assert(Data:memory_globals en=memory_globals s)by exact(f_equal (@memory_globals F) Frame).
assert(Map:mapped en)by(change(mapped(state_frame en));rewrite Frame;exact M).
assert(V:FLOOKUP(globals en)(strlit "ev")=Some(ValWord child))by(change(FLOOKUP(globals(state_frame en))(strlit "ev")=Some(ValWord child));rewrite Frame;exact Ev).
assert(P:gas_cell en child 112=panSem.Word msg)by(change(gas_cell(state_frame en) child 112=panSem.Word msg);rewrite Frame;exact Ptr).
assert(Q:quiet_transfer en msg)by(change(quiet_transfer(state_frame en)msg);rewrite Frame;exact Quiet).
assert(Ca:gas_cell en msg 104=panSem.Word addr)by(change(gas_cell(state_frame en) msg 104=panSem.Word addr);rewrite Frame;exact Code).
assert(H:forall r,r<>Some Error ->evaluate(prologue,en)=(r,z) ->memory_globals z=memory_globals s /\ordinary_dispatch_exit r).
{ intros r Good Body;destruct(quiet_prologue_dispatch en z child msg r Ce V P Q Good Body)
as[(-> & Pure)|(mid & out & Pre & Msg & Pure & Dispatch & Post)].
- split;[exact(eq_trans Pure Data)|exact Logic.I].
- assert(Mid:mapped mid)by exact(mapped_preserved _ _ _ _ Pre Map).
assert(Mem:memory mid=memory en)by exact(f_equal fst Pure).
assert(Z:gas_cell mid msg 104=panSem.Word addr)by(unfold gas_cell;rewrite Mem;exact Ca).
destruct Miss as[->|Miss].
+ destruct(zero_address_dispatch mid out msg r Msg Z Dispatch)as(Keep & Choice).
split;[exact(eq_trans Post(eq_trans Keep(eq_trans Pure Data)))|destruct Choice as[->| ->];exact Logic.I || reflexivity].
+ assert(MissMid:index_misses mid addr)by(intros entry final v Same;apply(Miss entry final v(eq_trans Same(eq_trans Pure Data)))).
split;[exact(eq_trans Post(eq_trans(missed_dispatch_memory mid out msg addr r Mid Msg Z MissMid Dispatch)(eq_trans Pure Data)))|exact(missed_dispatch_exit mid out msg addr r Mid Msg Z MissMid Dispatch)]. }
destruct Path as[(v & B & Same & Done)|(err & handler & B & _)].
- destruct(H (Some(panSem.Return v)) ltac:(discriminate) B)as(Pure & Ret);change(v=ValWord(n2w 0))in Ret;subst v.
exact(eq_trans End(eq_trans(zero_done_tail before last ret Done Tail)(eq_trans Same Pure))).
- exact(False_rect _ (proj2(H (Some(Exception(strlit "EvmErr")err)) ltac:(discriminate) B))).
Qed.
End Qze62.

Module Qze63.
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
Import Qzde Qz50.
Local Opaque guestAst guest_table evaluate.
Import Qz703 Qzd78 Qzabc ProtectedGlobal Qz17c Qze5f Qze62 Qz1 Qz2ac Qz4f Qz159 Qzddc Qzd65 Qz8c Qz18.
Import Parameters.

Definition startup_table_keys:=map strlit ["bs";"ts";"heap_ptr"].
Example handler_table_keys:forallb(fun k=>call_global_check k(preserves_key k 5)exception_fn)startup_table_keys=true.
Proof. vm_compute;reflexivity. Qed.

Lemma exception_frame_keys {F}(s t:state 64 F) ev rec err rv keys:
forallb(fun k=>call_global_check k(preserves_key k 5)exception_fn)keys=true ->
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record ev ->
w2n rec+104<=w2n ev ->has_word s(strlit "err")err ->
evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->
(forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,handler_outside ev rec a ->memory t a=memory s a).
Proof.
intros Checked M [empty Empty] Ev Rec Frame Sep Err Run.
assert(Room:w2n ev+280<=dimword 64) by(destruct Frame as (_ & R & _);change(w2n ev+280<=2965299200) in R;change(dimword 64) with 18446744073709551616;lia).
assert(Dom:forall i,List.In i [64;184;192] ->memaddrs s(ev+n2w i)%w).
{ intros i In;apply(scalar_frame_access _ _ _ M Frame);destruct In as [<-|[<-|[<-|[]]]];vm_compute;congruence. }
destruct(gas_cell s ev 64) as [reg] eqn:R;destruct(gas_cell s ev 192) as [spill] eqn:S;destruct(gas_cell s ev 184) as [spent] eqn:P.
pose proof(frame_slot_read s ev 64 reg Ev (Dom 64 ltac:(cbn;auto)) R) as Left.
pose proof(frame_slot_read s ev 192 spill Ev (Dom 192 ltac:(cbn;auto)) S) as Debt.
split.
- intros k H;rewrite forallb_forall in Checked;exact(full_globals_sound k _ (preserves_key_sound k 5) exception_fn (Checked k H) s t _ (proj1 M) Run).
- exact(handler_writes_only s t ev rec empty err reg spill spent rv (proj1 M) Ev Rec Empty Sep Room Err Left Debt P (Dom 64 ltac:(cbn;auto)) (Dom 184 ltac:(cbn;auto)) Run).
Qed.
Lemma exception_table_frame {F}(s t:state 64 F) ev rec err rv:
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record ev ->
w2n rec+104<=w2n ev ->has_word s(strlit "err")err ->
evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->
(forall k,List.In k startup_table_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,handler_outside ev rec a ->memory t a=memory s a).
Proof. exact(exception_frame_keys s t ev rec err rv startup_table_keys handler_table_keys). Qed.
Import Qz4ab Qzabb Qz1a9 Qz1d5 Qzaba Qzd78 Qz3dc.
Lemma quiet_prologue_data {F}(s entry z:state 64 F) child r:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->quiet_system_message s child ->
state_frame entry=state_frame s ->r<>Some Error ->evaluate(prologue,entry)=(r,z) ->memory_globals z=memory_globals s.
Proof.
intros M Ev (msg & addr & Ptr & Transfer & Code & Miss) Eq Good Body.
pose proof(f_equal (@memory_globals F) Eq) as Mem;change(memory_globals entry=memory_globals s) in Mem.
assert(G:globals entry=globals s) by exact(f_equal snd Mem).
assert(MemEq:memory entry=memory s) by exact(f_equal fst Mem).
assert(V:FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child)) by(rewrite G;exact Ev).
assert(P:gas_cell entry child 112=panSem.Word msg) by(unfold gas_cell;rewrite MemEq;exact Ptr).
destruct(prologue_domains entry z child msg r V P Body Good) as (D & A).
assert(T:gas_cell entry msg 136=panSem.Word(n2w 0)) by(unfold gas_cell;rewrite MemEq;exact Transfer).
destruct(ordinary_prologue_dispatch entry z child msg r V D P A T Body) as (last & Dispatch & End).
assert(Z:gas_cell (prologue_entry entry msg) msg 104=panSem.Word addr) by(change(memory entry (msg+n2w 104)%w=panSem.Word addr);rewrite MemEq;exact Code).
assert(Map:mapped(prologue_entry entry msg)) by(change(mapped(state_frame entry));rewrite Eq;exact M).
assert(Last:memory_globals last=memory_globals(prologue_entry entry msg)).
{ destruct Miss as [->|[Miss|Flag]].
- exact(no_code_dispatch_memory (prologue_entry entry msg) last msg r eq_refl Z Dispatch).
- apply(guarded_dispatch_memory (prologue_entry entry msg) last msg addr r Map eq_refl Z);[left|exact Dispatch].
intros u fin rv Data;apply(Miss u fin rv(eq_trans Data Eq)).
- apply(guarded_dispatch_memory (prologue_entry entry msg) last msg addr r Map eq_refl Z);[right|exact Dispatch].
unfold gas_cell in *;change(memory entry(msg+n2w 168)%w=panSem.Word(n2w 1));rewrite MemEq;exact Flag. }
exact(eq_trans End(eq_trans Last Mem)).
Qed.

Theorem quiet_start_keys {F}(s t:state 64 F) child rec ret keys:
forallb(fun k=>call_global_check k(preserves_key k 5)exception_fn)keys=true ->
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record child ->
w2n rec+104<=w2n child ->quiet_system_message s child ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
(forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,handler_outside child rec a ->memory t a=memory s a).
Proof.
intros Checked M Empty Ev Cur Fr Gap Quiet Run.
destruct(frame_start_path _ _ _ (proj1 M) Run)as(en & z & before & last & Entry & C & Path & Tail & End).
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\
(forall k,List.In k keys ->FLOOKUP(globals before)k=FLOOKUP(globals s)k) /\
forall a,handler_outside child rec a ->memory before a=memory s a).
{ destruct Path as[(v & Body & Eq)|(v & handler & Body & Err & Eq & Hcode & Catch)].
- pose proof(eq_trans Eq (quiet_prologue_data s en z child (Some(panSem.Return v)) M Ev Quiet Entry ltac:(discriminate) Body))as Same.
injection Same as Mt Gt;rewrite Mt,Gt;auto.
- pose proof(quiet_prologue_data s en z child (Some(panSem.Exception(strlit "EvmErr")v)) M Ev Quiet Entry ltac:(discriminate) Body)as Same.
destruct(caught_handler_body handler before v Hcode Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact Eq.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ Body Men)).
pose proof(eq_trans(f_equal (@memory_globals F) Hst) Same)as St;pose proof(f_equal fst St:memory st=memory s)as Mt;pose proof(f_equal snd St:globals st=globals s)as Gt.
assert(Em:empty_word st)by(unfold empty_word in *;now rewrite Gt).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord child))by now rewrite Gt.
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gt.
destruct(exception_frame_keys st u child rec err rv keys Checked Mst Em V R Fr Gap Loc Hand)as(Keys & Keep).
destruct(handler_stops_pc st u child rec rv (proj1 Mst) V R Hand)as(_ & Cu & _).
pose proof(f_equal (@memory_globals F) Res)as Before;change(memory_globals before=memory_globals u)in Before;injection Before as Bm Bg.
rewrite Bg,Bm;split;[exact Cu|split];[intros k H;rewrite(Keys k H),Gt|intros a H;rewrite(Keep a H),Mt];reflexivity. }
destruct Pre as(R & K & W);destruct(startup_tail_writes _ _ _ _ R Tail)as(Gl & Writes).
injection End as Mt Gt;rewrite Mt,Gt,Gl;split;[exact K|intros a Away].
destruct Writes as[E|(_ & Safe)];[rewrite E|rewrite Safe by exact(proj2 Away)];exact(W a Away).
Qed.

Theorem quiet_start_table_words {F}(s t:state 64 F) child rec ret:
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record child ->
w2n rec+104<=w2n child ->quiet_system_message s child ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
(forall k,List.In k startup_table_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,handler_outside child rec a ->memory t a=memory s a).
Proof. exact(quiet_start_keys s t child rec ret startup_table_keys handler_table_keys). Qed.

Theorem quiet_start_owns_tables {F}(s t:state 64 F) child rec ret bs pl rows n bo arr tx log builder msg fence first:
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record child ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->quiet_system_message s child ->
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
active_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Empty Ev Cur Fr Floor Gap Q G Run.
destruct(quiet_start_table_words s t child rec ret M Empty Ev Cur Fr Gap Q Run)as(Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof G as(hp & old & fresh & warm & Hp & Al & Hi & _).
apply(message_tables_frame s t bs pl rows n bo arr tx log builder msg fence first hp hp G Hp);try assumption.
- unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Hp.
- lia.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Bound;apply Keep;destruct Fr as(_ & Top & _);change(w2n child+280<=2965299200)in Top.
change(w2n heap_limit)with scratchStart in Hi;split.
+ intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro Eq;subst a;rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qze63.

Module Qze64.
Import Qzdfe.
Import Qzd65.
Import Qz899 Qz1da Qz5ff.
Import Qzdf1 Qzcca.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6.
Import Qzde0 Qza9f Qzcda Qz8d7 Qz8cb.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzdff Qzd57 Qzd41 Qzcc3 Qzcc1 Qzcb8.
Import Qz3b4 Qz8af Qz8b2 Qzdbd.

Import Qze04 Qzdc8 Qze01 Qzdc9 Qze06.
Import Qze11.

Import Qze5b Qzd7f.
Import Qz2c2 Qze63 Qze5c Qzd78 Qz679 Qz4a Qz321 Qz1da Qz3dd Qz2c4 Qz3de Qzdf7 Qz8b1.
Theorem launch_driver_table_path input ctxt s0 k lower s t child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start process_launch_tail s ->lower<=clock s ->active_child s child ->
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(process_launch_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
exists en mid rv head last out,
reached process_launch_tail s (function_body guestFn_frame_start)en /\state_frame en=state_frame s /\
evaluate(function_body guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\
reached process_launch_tail s driver head /\state_frame head=state_frame mid /\
evaluate(driver,head)=(Some(panSem.Return out),last) /\state_frame t=state_frame last /\
(quiet_system_message s child ->active_message_tables head bs pl rows n bo arr tx log builder msg fence first).
Proof.
intros D start U P Site Time Ev G Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(initialized_launch_record input ctxt s0 k lower s child D U P Site Time Ev)as(rec & Fr & Cur & Floor & Gap).
destruct(returning_sequence start_call driver_tail s t _ eq_refl Run)as(next & Call & Tail).
destruct(returning_local_call s next None _ _ Call)as(p & ls & sh & rv & mid & Ent & Body & End & _).
assert(Fn:FLOOKUP guest_table(strlit "frame_start")=Some([],(function_body guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof Ent as(vs & Args & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Lookup)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(Ren:reached process_launch_tail s (function_body guestFn_frame_start)en)by(eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact Ent]).
assert(Step:reached process_launch_tail s driver_tail next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(returning_sequence drive (panLang.Return(Var Local(strlit "child")))next t _ eq_refl Tail)as(back & Drive & Ret).
destruct(returning_local_call next back None _ _ Drive)as(q & ds & rt & out & last & Enter & Dr & Exit & _).
assert(Fd:FLOOKUP guest_table(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws & As & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mn) Fd L)as ->.
set(head:=set_locals ds(dec_clock next))in *.
assert(Rhead:reached process_launch_tail s driver head)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
assert(Last:state_frame t=state_frame back)by(rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(FLOOKUP(locals back)(strlit "child"))in Ret;[|discriminate Ret];destruct(_<=?_)in Ret;[injection Ret as _ <-;reflexivity|discriminate Ret]).
exists en,mid,rv,head,last,out;split;[exact Ren|split;[reflexivity|split;[exact Body|split;[exact Rhead|split;[exact End|split;[exact Dr|split;[exact(eq_trans Last Exit)|]]]]]]].
intros Quiet;change(active_message_tables(state_frame head)bs pl rows n bo arr tx log builder msg fence first);change(state_frame head)with(state_frame next);rewrite End.
assert(Empty:empty_word en)by(exact(installed_frame_words input ctxt s0 k Qz1e.entry_call (function_body guestFn_frame_start)en(strlit "evm_empty") D (reached_trans _ _ _ _ _ _ Site Ren) ltac:(cbn;auto))).
exact(quiet_start_owns_tables en mid child rec rv bs pl rows n bo arr tx log builder msg fence first Ms Empty Ev Cur Fr Floor Gap Quiet G Body).
Qed.
End Qze64.

Module Qze65.
Import Qz301.
Import Qzdfe.
Import Qzd65.
Import Qz899 Qz1da Qz5ff.
Import Qzdf1 Qzcca.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qzde0 Qza9f Qzcda Qz8d7 Qz8cb.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzdff Qzd57 Qzd41 Qzcc3 Qzcc1 Qzcb8.
Import Qz3b4 Qz8af Qz8b2 Qzdbd.

Import Qze04 Qzdc8 Qze01 Qzdf7 Qzdc9 Qze06.
Import Qze11.
Import Qz1da.
Import Qze5a Qze5c Qze5d Qze5b Qz321 Qzd7f Qzabc Qzd78 Qze64 Qz184.
Import Qz3d2 Qz3c8 Qzde Qz8b4 Qz3c9 Qz4e8 Qz2c2 Qz1af Qzddd Qz17c Qz8b1.
Lemma exception_table_frame {F}(s t:state 64 F)ev rec err rv bs pl rows n bo arr tx log builder msg fence first:
mapped s ->active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
empty_word s ->active_child s ev ->frame_record ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->has_word s(strlit "err")err ->
evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->active_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M G Empty Ev Fr Cur Low Gap Err Run.
pose proof G as(hp & old & fresh & warm & Hp & Al & Hi & _).
set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
assert(Keys:forall k,List.In k (List.map strlit ["heap_ptr";"bs";"ts"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Member;refine(run_keeps_key k helpers _ (exception_fn,s)(proj1 M) _ _ _ Run);
destruct Member as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
apply(frame_message_tables s t bs pl rows n bo arr tx log builder msg fence first hp hp G);constructor.
- exact Hp.
- unfold heap_ptr_at;rewrite Keys by(left;reflexivity);exact Hp.
- exact Al.
- lia.
- apply Keys;right;left;reflexivity.
- apply Keys;right;right;left;reflexivity.
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))).
- intros a Bound;assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 M);apply(scalar_frame_access s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Away:handler_outside ev rec a).
{ change(w2n heap_limit)with scratchStart in Hi;destruct Fr as(Lo & Top & _);split.
- intros i In E;assert(I:i<=192)by(destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(proj1 Cells);lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(w2n_lt ev);lia);lia. }
exact(proj2(proj2(mapped_handler_cell s t ev rec err rv a (memory s a) M Empty (conj Ev(conj Cur eq_refl)) Gap Cells Away Err Run))).
Qed.
End Qze65.

Module Qze66.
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
Lemma returning_push_tail_frame {F}(s t:state 64 F) ev base sp ret:
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->eval s(gas_load(strlit "ev")8)=Some(ValWord base) ->
has_word s(strlit "sp")sp ->w2n base+32*w2n sp+32<dimword 64 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(push_tail,s)=(Some(panSem.Return ret),t) ->
forall a,outside_interval(w2n base+32*w2n sp)32 a ->a<>(ev+n2w 16)%w ->memory t a=memory s a.
Proof.
intros Ev Base Sp Room Width Run a Gap Slot.
assert(A:=push_slot_address s base sp Base Sp).
assert(Addr:w2n(base+n2w(32*w2n sp))%w=w2n base+32*w2n sp)by(apply frame_slot_offset;lia).
rewrite push_tail_shape in Run;destruct(return_after_store _ _ _ _ _ _ Run)as(u & Put & Tail).
destruct(bounded_store_effect push_address (Var Local(strlit "v")) s u None _ 32 A ltac:(lia) ltac:(intros v V;pose proof(Width v V);lia) Put)as(G & Write).
destruct(store_keeps_bindings _ _ _ _ Put)as(Loc & _).
assert(SpU:has_word u(strlit "sp")sp)by(unfold has_word;rewrite Loc;exact Sp).
assert(EvU:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
destruct(return_after_store _ _ _ _ _ _ Tail)as(z & Inc & End).
destruct(stored_word u z _ _ _ _ (gas_address_eval u _ ev 16 EvU)
(Qz1.increment_eval u _ sp (n2w 1) SpU) Inc)as(_ & _ & Fr).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
change(memory z a=memory s a);rewrite(Fr a Slot);apply Write;rewrite Addr;exact Gap.
Qed.
Theorem returning_stack_push_frame {F}(s t:state 64 F) ev base capacity sp ret:
mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 8=panSem.Word base ->gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word capacity ->
w2n sp<w2n capacity ->w2n capacity<=1024 ->w2n base+32*w2n sp+32<dimword 64 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->
forall a,outside_interval(w2n base+32*w2n sp)32 a ->a<>(ev+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Frame Ev Base Sp Cap Room Limit Bound Width E.
assert(D:forall i,List.In i [16;232] ->memaddrs s(ev+n2w i)%w) by(intros i In;apply(scalar_frame_access _ _ _ M Frame);destruct In as [<-|[<-|[]]];vm_compute;congruence).
destruct(scalar_decl_result _ _ _ s t sp (Some(panSem.Return ret)) (frame_slot_read s ev 16 sp Ev (D 16 ltac:(cbn;auto)) Sp) E) as (u & B & Last).
set(x:=set_var(strlit "sp")(ValWord sp)s) in B.
destruct(scalar_decl_result _ _ _ x u capacity (Some(panSem.Return ret)) (frame_slot_read x ev 232 capacity Ev (D 232 ltac:(cbn;auto)) Cap) B) as (v & Body & End).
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
assert(Wid:forall z,FLOOKUP(locals y)(strlit "v")=Some z ->N.of_nat(List.length(flatten z))<=4).
{ intros z V;apply(Width z);unfold y,x in V;cbn [set_var set_locals locals] in V;rewrite !FLOOKUP_UPDATE in V;exact V. }
assert(LoadedValue:eval y(gas_load(strlit "ev")8)=Some(ValWord base)).
{ apply(frame_slot_read y ev 8 base Ev);[apply(scalar_frame_access s ev 8 M Frame);vm_compute;congruence|exact Base]. }
intros a Gap Slot;rewrite(f_equal fst(eq_trans Last End):memory t=memory v).
exact(returning_push_tail_frame y v ev base sp ret Ev LoadedValue S Bound Wid Body a Gap Slot).
Qed.
End Qze66.

Module Qze67.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qze65 Qz2ee Qz2c2 Qz3c8 Qzc Qz10.
Import Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.


Lemma scratch_frame_slot_disjoint ev i a:frame_record ev ->i<280 ->w2n a<scratchStart ->a<>(ev+n2w i)%w.
Proof.
intros(L & H & _) I Low E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(change(w2n ev+280<=2965299200)in H;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.


Example push_table_keys:forallb(fun k=>globals_check k(routine_keeps_global k 6)(function_body guestFn_stack_push))table_global_keys=true.
Proof. vm_compute;reflexivity. Qed.
End Qze67.

Module Qze68.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qz4f5 Qz55 Qz56 Qz60c Qz479 Qz478 Qz477 Qz473 Qze50 Qzdf7 Qz31e Qz2ac Qze1.
Definition writes_or_reads allow f:=arithmetic_reader 5 f || allow f.
Definition checked_effects allow:=invariant_check (arithmetic_read_only(arithmetic_reader 5))(writes_or_reads allow).
Local Opaque arithmetic_reader arithmetic_read_only invariant_check guest_table guestAst evaluate.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,allow f=true ->calls_here site f args ->preserves_invocation root start P site f args.
Hypothesis mapped_start:mapped start.
Lemma checked_effects_sound p:checked_effects allow p=true ->preserves_phrase root start P p.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u /\memaddrs u=memaddrs start /\be u=be start /\memory_globals x=memory_globals u).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->Lift x ->Lift y).
{ intros x y E (u & Pu & Du & Bu & Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B (u & Pu & Du & Bu & Eq);eapply transfer;[exact Eq|exact(eq_trans D (eq_sym Du))|exact(eq_trans B (eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start /\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(mapped_preserved q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(H:preserves_phrase root start Lift p).
{ refine(invariant_check_sound root start Lift Same _ _ _ _ p Check).
- intros q Pass x r t At L E _;apply(Same x t);[exact(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) q Pass x t r (path_code _ _ (proj1 mapped_start) _ _ At) E)|exact L].
- intros site f args Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
apply orb_true_iff in Allowed as[Read|Write].
+ destruct Enter as(vs & A & Look & _);rewrite(proj1 Mx)in Look.
apply(Same x t);[exact(arithmetic_reader_sound 5 f Read vs b ls rt Look (set_locals ls(dec_clock x)) t r (proj1 Mx) E)|exact L].
+ assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(calls site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(mapped_preserved _ _ _ _ E (Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]]. }
intros x r t At Px E Flow;destruct(Run p x r t At E)as(D & B);apply(Get t D B).
apply(H x r t At);[exists x;split;[exact Px|split;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|split;[exact(reached_byte_order _ _ _ _ At)|reflexivity]]]|exact E|exact Flow].
Qed.
End effect_proof.
End Qze68.

Module Qze69.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qz4f5 Qz55 Qz56 Qz60c Qz479 Qz478 Qz477 Qz473 Qze50 Qzdf7 Qz31e Qz2ac Qze1.
Import Qz2c Qzc.
Lemma selected_opcode_reached {F}(root:prog 64)(start s:state 64 F) op:
has_word s(strlit "op")op ->forall p depth leaf,dispatch_route op p=Some(depth,Some leaf) ->
reached root start p s ->reached root start leaf s.
Proof.
intros Arg p;induction p;intros depth leaf R At;cbn[dispatch_route]in R;try discriminate R.
- destruct(call_return p1 p2)eqn:Cut;[injection R as _ <-;exact At|].
destruct(dispatch_route op p1)as[[n[q|]]|]eqn:Left;[| |discriminate R].
+ injection R as _ <-;apply(IHp1 n q eq_refl);eapply reached_child;[exact At|constructor].
+ destruct(dispatch_route op p2)as[[j[l|]]|]eqn:Right;[|discriminate R|discriminate R].
injection R as _ <-;apply(IHp2 j l eq_refl);eapply reached_child;[exact At|apply seq_right_run;exact(proj1(dispatch_route_sound _ _ _ Left s Arg))].
- destruct(dispatch_guard op e)as[b|]eqn:Test;[|discriminate R].
pose proof(dispatch_guard_sound _ _ _ s Arg Test)as Guard;destruct b.
+ destruct(dispatch_route op p1)as[[j[l|]]|]eqn:Path;[|discriminate R|discriminate R].
injection R as _ <-;apply(IHp1 j l eq_refl);eapply reached_child;[exact At|exact(branch_run e p1 p2 s (n2w 1) Guard)].
+ destruct(dispatch_route op p2)as[[j[l|]]|]eqn:Path;[|discriminate R|discriminate R].
injection R as _ <-;apply(IHp2 j l eq_refl);eapply reached_child;[exact At|exact(branch_run e p1 p2 s (n2w 0) Guard)].
- injection R as _ <-;exact At.
- injection R as _ <-;exact At.
Qed.
End Qze69.

Module Qze6a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qz4f5 Qz55 Qz56 Qz60c Qz479 Qz478 Qz477 Qz473 Qze50 Qzdf7 Qz31e Qz2ac Qze1.
Import Qze68 Qze69 Qz173 Qz2c.
Fixpoint effect_function(boundary:funname->bool)(fuel:nat)(f:funname):bool:=
if boundary f then true else match fuel with O=>false|S n=>
match FLOOKUP guest_table f with Some(_,(body,_))=>checked_effects(effect_function boundary n)body|None=>false end end.
Definition opcode_effect_check boundary fuel op:=match dispatch_route op dispatcher with
| Some(_,Some p)=>checked_effects(effect_function boundary fuel)p|_=>false end.
Local Opaque guest_table guestAst dispatcher arithmetic_reader arithmetic_read_only invariant_check evaluate.
Section opcode_effects.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable boundary:funname->bool.
Hypothesis writers:forall site f args,boundary f=true ->calls_here site f args ->preserves_invocation root start P site f args.
Hypothesis M:mapped start.
Lemma checked_function_invocation fuel:forall site f args,effect_function boundary fuel f=true ->calls_here site f args ->preserves_invocation root start P site f args.
Proof using Type*.
induction fuel as[|n IH];intros site f args Check Here;cbn[effect_function]in Check;destruct(boundary f)eqn:Action.
1,3:exact(writers site f args Action Here).
1:discriminate Check.
intros x p ls rt r t At Px Enter Run Flow;destruct(FLOOKUP guest_table f)as[[params[b sh]]|]eqn:Fn in Check;[|discriminate Check].
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
assert(Inside:reached root start b(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
apply(checked_effects_sound root start P transfer _ IH M b Check _ r t Inside (transfer x (set_locals ls(dec_clock x)) eq_refl eq_refl eq_refl Px) Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
Qed.
Theorem checked_opcode_effects fuel op s t r:
opcode_effect_check boundary fuel op=true ->has_word s(strlit "op")op ->reached root start dispatcher s ->P s ->
evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->P t.
Proof using Type*.
intros Check Arg At Prior Run Flow;unfold opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[j[p|]]|]eqn:R in Check;[|discriminate Check|discriminate Check].
pose proof(selected_opcode_reached root start s op Arg dispatcher j p R At)as Site.
destruct(dispatch_route_sound _ _ _ R s Arg)as(_ & Route & _);rewrite Route in Run.
apply(checked_effects_sound root start P transfer _ (checked_function_invocation fuel) M p Check s r t Site Prior Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
Qed.
End opcode_effects.
End Qze6a.

Module Qze6b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qze65 Qz2ee Qz2c2 Qz3c8 Qzc Qz10.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Definition stack_effect f:=member_name mark_slot_helpers f || bool_decide(f=strlit "stack_pop") || bool_decide(f=strlit "stack_push").
Definition writable_stack {F}(s:state 64 F)ev:=exists base sp cap fp top,
gas_cell s ev 8=panSem.Word base /\gas_cell s ev 16=panSem.Word sp /\gas_cell s ev 232=panSem.Word cap /\w2n sp<=w2n cap /\0<w2n cap<=1024 /\
scratchStart<=w2n base /\w2n base+32*w2n cap<dimword 64 /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\scratchStart<=w2n fp /\w2n fp<=w2n top.
Lemma stack_push_entry_width {F}(s:state 64 F) args b ls rt:
code s=guest_table ->Qz81.entry_call s(strlit "stack_push")args b ls rt ->
b=function_body guestFn_stack_push /\forall v,FLOOKUP ls(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4.
Proof.
intros C(vs & _ & L & _).
assert(D:FLOOKUP guest_table(strlit "stack_push")=Some([(strlit "v",quad_shape)],(function_body guestFn_stack_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool eqn:Accept in L;[injection L as <- <- <-|discriminate L].
split;[reflexivity|]. apply andb_true_iff in Accept as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|? v ? tl Shape Tail];subst;inversion Tail;subst.
destruct(shape_is_quad v(eq_sym Shape))as(a & b & c & d & ->).
intros val V;injection V as <-;reflexivity.
Qed.
End Qze6b.

Module Qze6c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qze65 Qz2ee Qz2c2 Qz3c8 Qzc Qz10.
Definition handler_global_keys:=List.map strlit ["ev";"cur_cont";"evm_empty"].




Local Opaque dispatcher evaluate guest_table.
End Qze6c.

Module Qze6d.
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
Import Parameters.
Import Qz8b1 Qze67 Qz4bb Qz4bd Qz4bf.
Definition scratch_heap_frame {F}(s t:state 64 F):=forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Lemma growth_install_heap {F}(s t:state 64 F)ev ns sp cap:
mapped s ->frame_record ev ->active_child s ev ->has_word s(strlit "ns")ns ->has_word s(strlit "sp")sp ->has_word s(strlit "ncap")cap ->
scratchStart<=w2n ns ->w2n sp<=1024 ->w2n ns+32*w2n sp<=dimword 64 ->evaluate(grow_install,s)=(None,t) ->scratch_heap_frame s t /\active_child t ev /\gas_cell t ev 8=panSem.Word ns /\locals t=locals s /\gas_cell t ev 232=panSem.Word cap /\globals t=globals s.
Proof.
intros M Fr Ev Ns Sp Cap Low Limit Fit Run;destruct(seq_done _ _ _ _ Run)as(u & Copy & Rest).
destruct(seq_done _ _ _ _ Rest)as(v & Base & Size).
destruct(Qz156.copy_call_range s u (Var Local(strlit "ns")) (gas_load(strlit "ev")8) (Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)]) ns (32*w2n sp) (proj1 M) Ns (times_slot_bytes _ _ _ Sp)
ltac:(change(dimword 64)with 18446744073709551616;lia) Fit Copy)as(Loc & Around).
pose proof(globals_check_sound _ copy_globals_env grow_copy eq_refl s u _ (proj1 M) Copy)as Gu.
assert(Eu:active_child u ev)by(unfold active_child;rewrite Gu;exact Ev).
assert(Nu:has_word u(strlit "ns")ns)by(unfold has_word;rewrite Loc;exact Ns).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval u _ ev 8 Eu) (Nu:eval u(Var Local(strlit "ns"))=Some(ValWord ns)) Base)as(_ & New & B).
destruct(store_keeps_bindings _ _ _ _ Base)as(Lv & Gv).
assert(Ev':active_child v ev)by(unfold active_child;now rewrite Gv,Gu).
assert(Cv:has_word v(strlit "ncap")cap)by(unfold has_word;rewrite Lv,Loc;exact Cap).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval v _ ev 232 Ev') (Cv:eval v(Var Local(strlit "ncap"))=Some(ValWord cap)) Size)as(_ & NewCap & Z).
destruct(store_keeps_bindings _ _ _ _ Size)as(Lt & Gt).
split;[intros a Small;rewrite Z,B by(apply scratch_frame_slot_disjoint;[exact Fr|lia|lia]);apply Around;left;lia|].
split;[unfold active_child;now rewrite Gt,Gv,Gu|split;[unfold gas_cell;rewrite Z;[exact New|intro E;apply offset_equal in E;[discriminate|reflexivity|reflexivity]]|split;[congruence|split;[exact NewCap|congruence]]]].
Qed.
Theorem growth_alloc_heap {F}(s t:state 64 F)ev sp capacity fp top:
mapped s ->frame_record ev ->active_child s ev ->has_word s(strlit "sp")sp ->has_word s(strlit "ncap")capacity ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp<w2n capacity ->w2n capacity<=1024 ->
evaluate(grow_alloc,s)=(None,t) ->scratch_heap_frame s t /\active_child t ev /\locals t=locals s /\exists base,gas_cell t ev 8=panSem.Word base /\scratchStart<=w2n base /\w2n base+32*w2n capacity<=w2n top /\gas_cell t ev 232=panSem.Word capacity /\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base.
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor Ordered Bigger Limit E.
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
lazymatch type of Install with evaluate(_,?st)=_=>set(x:=st)in Install end.
assert(Map:mapped x)by exact(mapped_preserved _ _ _ _ B M).
assert(Ex:active_child x ev)by(change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev));rewrite G,FLOOKUP_UPDATE;exact Ev).
assert(K:has_word x(strlit "sp")sp /\has_word x(strlit "ncap")capacity)by(unfold x,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
pose proof(growth_install_heap x z ev ns sp capacity Map Fr Ex eq_refl (proj1 K)(proj2 K) ltac:(lia) ltac:(lia) ltac:(pose proof(w2n_lt top);lia) Install)as(Copy & Active & Ptr & Loc & NewCap & Gl).
split;[|split;[exact Active|split;[unfold leave_local;cbn[locals set_locals];rewrite Loc;apply restore_single|exists ns;split;[exact Ptr|split;[lia|split;[lia|split;[exact NewCap|]]]];change(globals(leave_local s z(strlit "ns")))with(globals z);rewrite Gl;change(globals x)with(globals u);rewrite G,!FLOOKUP_UPDATE;auto]]].
intros a Small;change(memory z a=memory s a);rewrite(Copy a Small);exact(f_equal(fun mem=>mem a) Mem).
Qed.
End Qze6d.

Module Qze6e.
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
Import Parameters.
Import Qz8b1 Qze67 Qz4bb Qz4bd Qz4bf.
Import Qz4be Qze6d Qz4bc Qze66 Qzf0 Qzdde Qz17c Qz17a.
Lemma growth_body_heap {F} (s t:state 64 F) ev sp cap fp top:
mapped s ->frame_record ev ->active_child s ev ->has_word s(strlit "sp")sp ->has_word s(strlit "cap")cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp=w2n cap ->0<w2n cap<1024 ->
evaluate(grow_body,s)=(None,t) ->scratch_heap_frame s t /\active_child t ev /\locals t=locals s /\exists base,gas_cell t ev 8=panSem.Word base /\scratchStart<=w2n base /\w2n base+32*increase_capacity cap<=w2n top /\gas_cell t ev 232=panSem.Word(n2w(increase_capacity cap)) /\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base.
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor O At Range E.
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
assert(Keys:has_word y(strlit "sp")sp /\has_word y(strlit "ncap")(n2w n))by(unfold has_word;rewrite Loc,!FLOOKUP_UPDATE;auto).
assert(Ey:active_child y ev)by(unfold active_child;now rewrite G).
destruct(growth_alloc_heap y u ev sp (n2w n) fp top My Fr Ey (proj1 Keys)(proj2 Keys)
ltac:(rewrite G;exact Hi) ltac:(rewrite G;exact Lo) Floor O ltac:(rewrite Ncap;unfold n,increase_capacity;lia) ltac:(rewrite Ncap;apply N.le_min_l) Alloc)as(Keep & Eu & Lu & ns & Base & Low & Span & CapU & FpU & TopU & Bound).
split;[intros a Small;change(memory u a=memory s a);rewrite(Keep a Small);exact(f_equal(fun mem=>mem a)(f_equal fst Eq))|].
split;[exact Eu|split;[unfold leave_local;cbn[set_locals locals];rewrite Lu,Loc;apply restore_single|exists ns;rewrite Ncap in Span;repeat split;assumption]].
Qed.
Theorem grown_push_heap_and_fields {F}(s t:state 64 F)ev sp cap fp top ret:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp=w2n cap ->0<w2n cap<1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->scratch_heap_frame s t /\(w2n top<=w2n ev ->exists base,gas_cell t ev 8=panSem.Word base /\gas_cell t ev 16=panSem.Word(sp+n2w 1)%w /\gas_cell t ev 232=panSem.Word(n2w(increase_capacity cap)) /\scratchStart<=w2n base /\w2n base+32*increase_capacity cap<=w2n top /\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base).
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor Ordered At Range Width E.
assert(D:forall i,List.In i [16;232] ->memaddrs s(ev+n2w i)%w) by(intros i In;apply(scalar_frame_access _ _ _ M Fr);destruct In as [<-|[<-|[]]];vm_compute;congruence).
destruct(scalar_decl_result _ _ _ s t sp _ (frame_slot_read s ev 16 sp Ev (D 16 ltac:(cbn;auto)) Sp) E) as (u & B & Last).
set(x:=set_var(strlit "sp")(ValWord sp)s) in B.
destruct(scalar_decl_result _ _ _ x u cap _ (frame_slot_read x ev 232 cap Ev (D 232 ltac:(cbn;auto)) Cap) B) as (v & Body & End).
set(y:=set_var(strlit "cap")(ValWord cap)x) in Body.
assert(K:has_word y(strlit "sp")sp /\has_word y(strlit "cap")cap) by(unfold y,x,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq stack_growth_test after_growth,y)=(Some(panSem.Return ret),v)) in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(stack_growth_test,y)) as [[out|] mid] eqn:Test.
{ injection Body as -> ->;pose proof(growth_test_normal y v sp cap _ (proj1 K) (proj2 K) At (proj2 Range) Test) as R.
exfalso;exact(falls_through_sound grow_body eq_refl y v _ R). }
rename Body into After.
destruct(growth_body_heap y mid ev sp cap fp top M Fr Ev (proj1 K)(proj2 K) Hi Lo Floor Ordered At Range (growth_test_normal y mid sp cap _ (proj1 K)(proj2 K) At (proj2 Range) Test))as(Keep & Em & Loc & ns & Base & Low & Span & CapU & FpU & TopU & Bound).
assert(Sm:has_word mid(strlit "sp")sp) by(unfold has_word;rewrite Loc;apply K).
pose proof(below_limit_tail mid v sp _ Sm ltac:(lia) After) as Tail.
assert(Wid:forall z,FLOOKUP(locals mid)(strlit "v")=Some z ->N.of_nat(List.length(flatten z))<=4).
{ intros z V;apply(Width z);rewrite Loc in V;unfold y,x in V;cbn [set_var set_locals locals] in V;rewrite !FLOOKUP_UPDATE in V;exact V. }
pose proof(mapped_preserved _ _ _ _ Test (M:mapped y))as Mm.
assert(Read:eval mid(gas_load(strlit "ev")8)=Some(ValWord ns))by(apply(frame_slot_read mid ev 8 ns Em);[apply(scalar_frame_access mid ev 8 Mm Fr);vm_compute;congruence|exact Base]).
split.
- intros a Small;rewrite(f_equal fst(eq_trans Last End):memory t=memory v).
pose proof(returning_push_tail_frame mid v ev ns sp ret Em Read Sm ltac:(unfold increase_capacity in Span;pose proof(w2n_lt top);lia) Wid Tail a)as W.
rewrite W;[exact(Keep a Small)|left;lia|exact(scratch_frame_slot_disjoint ev 16 a Fr ltac:(lia) ltac:(lia))].
- intro Top;assert(Sz:w2n(n2w(increase_capacity cap):word 64)=increase_capacity cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold increase_capacity;change(dimword 64)with 18446744073709551616;lia]).
destruct(push_tail_updates_height mid v ev ns sp (n2w(increase_capacity cap)) ret Mm Fr Em Base CapU Sm ltac:(rewrite Sz;lia) ltac:(rewrite Sz;unfold increase_capacity;lia) Wid Tail)as(Gl & Ptr & CapV & Height).
exists ns;pose proof(eq_trans Last End)as Eq;injection Eq as Mem Globals.
unfold gas_cell in *;rewrite Mem,Globals,Gl;repeat split;assumption.
Qed.
Theorem returning_grown_push_heap {F}(s t:state 64 F)ev sp cap fp top ret:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp=w2n cap ->0<w2n cap<1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->scratch_heap_frame s t.
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor Ordered At Range Width E.
exact(proj1(grown_push_heap_and_fields s t ev sp cap fp top ret M Fr Ev Sp Cap Hi Lo Floor Ordered At Range Width E)).
Qed.
End Qze6e.

Module Qze6f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qze65 Qz2ee Qz2c2 Qz3c8 Qzc Qz10.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qzd4.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qz4eb Qz4e9 Qzf2 Qz4b7 Qz63 Qz2c0 Qz4a.
Import Qz55 Qz4c4 Qz4be Qz4b9 Qze6d Qze6e Qz4bf Qz4bd Qz4bc Qz50 Qz51 Qz3d2 Qz149.
Definition placed_stack {F}(s:state 64 F)ev:=exists base sp cap fp top,
gas_cell s ev 8=panSem.Word base /\gas_cell s ev 16=panSem.Word sp /\gas_cell s ev 232=panSem.Word cap /\
w2n sp<=w2n cap /\0<w2n cap<=1024 /\scratchStart<=w2n base /\w2n base+32*w2n cap<=w2n ev /\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) /\FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
scratchStart<=w2n fp /\w2n fp<=w2n top /\w2n top<=w2n ev.
Lemma placed_stack_writable {F}(s:state 64 F)ev:placed_stack s ev ->writable_stack s ev.
Proof.
intros(b & h & cap & fp & top & B & H & C & Size & Limit & Floor & Gap & T & Fp & Low & Order & _).
exists b,h,cap,fp,top;repeat first[assumption|split|pose proof(w2n_lt ev);lia].
Qed.
Lemma placed_stack_same_data {F}(s t:state 64 F)ev:memory_globals t=memory_globals s ->placed_stack s ev ->placed_stack t ev.
Proof.
intros E(b & h & cap & fp & top & Facts);exists b,h,cap,fp,top;unfold gas_cell in *;rewrite(f_equal fst E:memory t=memory s),(f_equal snd E:globals t=globals s);exact Facts.
Qed.
Lemma room_push_placed {F}(s t:state 64 F)ev base sp cap fp top rv:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 8=panSem.Word base ->gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word cap ->
w2n sp<w2n cap ->w2n cap<=1024 ->scratchStart<=w2n base ->w2n base+32*w2n cap<=w2n ev ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n top<=w2n ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(Some(panSem.Return rv),t) ->placed_stack t ev.
Proof.
intros M Fr Ev Base Sp Cap Room Limit Low Gap Hi Lo Floor Ordered Top Width E.
assert(D:forall i,List.In i [16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(scalar_frame_access _ _ _ M Fr);destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(scalar_decl_result _ _ _ s t sp _ (frame_slot_read s ev 16 sp Ev (D 16 ltac:(cbn;auto)) Sp) E)as(u & B & Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(scalar_decl_result _ _ _ x u cap _ (frame_slot_read x ev 232 cap Ev (D 232 ltac:(cbn;auto)) Cap) B)as(v & Body & End).
set(y:=set_var(strlit "cap")(ValWord cap)x)in Body.
assert(K:has_word y(strlit "sp")sp /\has_word y(strlit "cap")cap)by(unfold y,x,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq stack_growth_test after_growth,y)=(Some(panSem.Return rv),v))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(room_growth_skipped y sp cap (proj1 K)(proj2 K) Room)in Body.
assert(Wid:forall a,FLOOKUP(locals y)(strlit "v")=Some a ->N.of_nat(List.length(flatten a))<=4)by(intros a V;apply Width;unfold y,x in V;cbn[set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;exact V).
destruct(push_tail_updates_height y v ev base sp cap rv M Fr Ev Base Cap (proj1 K) Gap Room Wid (below_limit_tail y v sp _ (proj1 K) ltac:(lia) Body))as(Gl & New & Capacity & Height).
pose proof(eq_trans Last End)as Eq;injection Eq as Mem Globals.
exists base,(sp+n2w 1)%w,cap,fp,top;unfold gas_cell in *;rewrite Mem,Globals,Gl.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
repeat first[assumption|split|lia].
Qed.
End Qze6f.

Module Qze70.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import asm.
Import panLang.
Import Qz8c Qz51 Qz1bc Qz2ca Qz1b4 Qz1af Qz2e4 Qz4a Qz50 Qz464 Qzc Qz10 Qz2e5 Qz1b0 Qz1b9.
Import lemmas.
Import Qz150 Qz185 Qz42 Qz64 Qz40 Qz11.
Definition no_continuation (r:option(result 64)):=match r with None|Some(panSem.Return _)=>False|_=>True end.
Definition rejects_empty_stack (p:prog 64):=forall F(s:state 64 F),
code s=guest_table ->eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)) ->
let '(r,t):=evaluate(p,s)in no_continuation r /\state_frame t=state_frame s.
Local Opaque guest_table evaluate.
Lemma empty_stack_pop_rejects:rejects_empty_stack(function_body guestFn_stack_pop).
Proof.
intros F s C Empty;rewrite evaluate_eqn;cbn[function_body guestFn_stack_pop body evaluate_body].
lazymatch goal with |-context[eval s ?e]=>change(eval s e)with(eval s(gas_load(strlit "ev")16))end;rewrite Empty.
destruct(bool_decide _);[|split;exact I || reflexivity].
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body].
lazymatch goal with |-context[eval ?st ?g]=>assert(On:eval st g=Some(ValWord(n2w 1)))by reflexivity;rewrite On end.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true;cbn iota;rewrite(evaluate_eqn(Raise _ _));cbn[evaluate_body eval].
destruct(FLOOKUP _ _);[destruct(_ && _)%bool|];split;exact I || reflexivity.
Qed.
Definition starts_stack_pop(p:prog 64):=match p with DecCall _ _ f [] _=>bool_decide(f=strlit "stack_pop")|_=>false end.
Lemma starts_pop_rejects p:starts_stack_pop p=true ->rejects_empty_stack p.
Proof.
unfold starts_stack_pop;destruct p;try (intro Bad;discriminate Bad).
lazymatch goal with |-context[DecCall _ _ _ ?args _]=>destruct args as[|x xs]end;[|intro Bad;discriminate Bad].
intro Name;apply bool_decide_spec in Name;subst.
intros F st C Empty;rewrite evaluate_eqn;cbn[evaluate_body extra.OPT_MMAP];rewrite C.
assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_ && _)%bool;[|split;exact I || reflexivity];destruct(clock st=?0);[split;exact I || reflexivity|];rewrite fix_clock_evaluate.
lazymatch goal with |-context[evaluate(function_body guestFn_stack_pop,?en0)]=>set(en:=en0)end;pose proof(empty_stack_pop_rejects F en C Empty)as Out.
destruct(evaluate(function_body guestFn_stack_pop,en))as[[r|]z];[destruct r|];destruct Out as(No & Same);try contradiction No;split;exact I || exact Same.
Qed.
Definition pop_leaf(p:prog 64):=match p with Seq(Call(Some(None,None))f _) _=>
match FLOOKUP guest_table f with Some(_,(b,_))=>starts_stack_pop b|_=>false end|_=>false end.
Lemma pop_leaf_rejects p:pop_leaf p=true ->rejects_empty_stack p.
Proof.
unfold pop_leaf;destruct p;try(intro Bad;discriminate Bad);destruct p1;try(intro Bad;discriminate Bad).
match goal with k:option(option _ * option _) |- _=>destruct k as[[[d|][h|]]|]end.
all:try solve [intro B;change(false=true)in B;discriminate B].
intro Check;cbn iota in Check.
lazymatch type of Check with context[FLOOKUP guest_table ?fn]=>destruct(FLOOKUP guest_table fn)as[[params[b rt]]|]eqn:Fn in Check end;[|discriminate Check].
intros F st C Empty.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(Call _ _ _));cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _);[|split;exact I || reflexivity];unfold lookup_code;rewrite C,Fn.
destruct(_ && _)%bool;[|split;exact I || reflexivity];destruct(clock st=?0);[split;exact I || reflexivity|];rewrite fix_clock_evaluate.
lazymatch goal with |-context[evaluate(b,?st)]=>set(en:=st)end.
pose proof(starts_pop_rejects b Check F en C Empty)as Out.
destruct(evaluate(b,en))as[[r|]z];[destruct r|];destruct Out as(No & Same);try contradiction No;split;exact I || exact Same.
Qed.
Definition pop_opcode op:=match dispatch_route op dispatcher with Some(_,Some leaf)=>pop_leaf leaf|_=>false end.
Local Opaque dispatcher.
Theorem empty_pop_dispatch {F}(s t:state 64 F) op r:
pop_opcode op=true ->has_word s(strlit "op")op ->code s=guest_table ->
eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)) ->evaluate(dispatcher,s)=(r,t) ->
no_continuation r /\state_frame t=state_frame s.
Proof.
intros Check Arg C Empty Run;unfold pop_opcode in Check;destruct(dispatch_route op dispatcher)as[[depth[p|]]|]eqn:R in Check;[|discriminate Check|discriminate Check].
destruct(dispatch_route_sound _ _ _ R s Arg)as(_ & Route & _);rewrite Route in Run.
pose proof(pop_leaf_rejects p Check F s C Empty)as Out;rewrite Run in Out;exact Out.
Qed.
End Qze70.

Module Qze71.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Definition effect_helpers:=mark_slot_helpers++List.map strlit ["stack_pop";"stack_push"].
Example effect_handler_keys:forallb(fun k=>forallb(preserves_key k 7)effect_helpers)handler_global_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma effect_member f:stack_effect f=true ->List.In f effect_helpers.
Proof.
unfold stack_effect,effect_helpers;repeat rewrite orb_true_iff;intros[[Slot|Pop]|Push];apply in_or_app.
- left;exact(member_name_in _ _ Slot).
- right;apply bool_decide_spec in Pop;subst;now left.
- right;apply bool_decide_spec in Push;subst;right;now left.
Qed.
End Qze71.

Module Qze72.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qze65 Qz2ee Qz2c2 Qz3c8 Qzc Qz10.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qzd4.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qz4eb Qz4e9 Qzf2 Qz4b7 Qz63 Qz2c0 Qz4a.
Import Qz55 Qz4c4 Qz4be Qz4b9 Qze6d Qze6e Qz4bf Qz4bd Qz4bc Qz50 Qz51 Qz3d2 Qz149.
Import lemmas.
Import Qze6f Qz68 Qze70 Qz2c8 Qz8b6 Qz17c Qze71 Qze68.
Lemma stack_push_placed {F}(s t:state 64 F)ev r:
mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->placed_stack t ev.
Proof.
intros M Fr Ev Live Width Run Flow;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct Live as(base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Gap & Hi & Lo & Floor & Ordered & Top).
destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ exact(room_push_placed s t ev base sp cap fp top rv M Fr Ev B S C Room (proj2 Limit) Low Gap Hi Lo Floor Ordered Top Width Run).
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* destruct(proj2(grown_push_heap_and_fields s t ev sp cap fp top rv M Fr Ev S C Hi Lo Floor Ordered ltac:(lia) ltac:(lia) Width Run)Top)as(ns & Ptr & Height & Cap & Low' & Span & Lo' & Hi' & Order').
exists ns,(sp+n2w 1)%w,(n2w(increase_capacity cap)),fp,ns.
split;[exact Ptr|split;[exact Height|split;[exact Cap|]]].
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
rewrite w2n_n2w,N.mod_small by(unfold increase_capacity;change(dimword 64)with 18446744073709551616;lia).
unfold increase_capacity in *;repeat first[assumption|split|lia].
* destruct(full_stack_exit s t ev sp cap _ M Fr Ev S C Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;pose proof Live as(base & sp & cap & fp & top & _ & S & C & Size & Limit & _).
destruct(caught_stack_push s t ev sp cap ex M Fr Ev S C Size (proj2 Limit) Run)as(_ & _ & Eq).
exact(placed_stack_same_data s t ev Eq Live).
Qed.
Lemma stack_pop_placed {F}(s t:state 64 F)ev r:
mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->
evaluate(function_body guestFn_stack_pop,s)=(r,t) ->finish_or_error r ->placed_stack t ev.
Proof.
intros M Fr Ev Live Run Flow;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct Live as(base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Gap & Hi & Lo & Floor & Ordered & Top).
assert(Read:eval s(gas_load(strlit "ev")16)=Some(ValWord sp))by(apply(frame_slot_read s ev 16 sp Ev);[apply(scalar_frame_access s ev 16 M Fr);[lia|reflexivity]|exact S]).
assert(Nonzero:sp<>n2w 0)by(intro E;rewrite E in Read;pose proof(empty_stack_pop_rejects F s (proj1 M) Read)as Bad;rewrite Run in Bad;exact(proj1 Bad)).
assert(Pos:0<w2n sp)by(destruct(N.eq_dec(w2n sp)0);[exfalso;apply Nonzero;rewrite <-(n2w_w2n sp)at 1;now f_equal|lia]).
destruct(stack_pop_frame s t ev sp rv Ev Read Run)as(Gl & Height & Rest).
exists base,(sp-n2w 1)%w,cap,fp,top.
assert(H:w2n(sp-n2w 1)%w=w2n sp-1)by(apply word_sub_w2n;rewrite word_ls_w2n;apply N.leb_le;change(1<=w2n sp);lia).
split;[unfold gas_cell;rewrite Rest;[exact B|intro E;apply offset_equal in E;[discriminate|reflexivity|reflexivity]]|split;[exact Height|split;[unfold gas_cell;rewrite Rest;[exact C|intro E;apply offset_equal in E;[discriminate|reflexivity|reflexivity]]|]]].
rewrite Gl,H;repeat first[assumption|split|lia].
- exact(placed_stack_same_data s t ev (pop_exception_memory s t tag ex (proj1 M) Run) Live).
Qed.
End Qze72.

Module Qze73.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze71 Qze6f Qz68.
Example placed_slot_keys:forallb(fun k=>forallb(preserves_key k 5)mark_slot_helpers)(List.map strlit ["scratch_ptr";"frame_mem_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma slot_helper_placed {F}(s t:state 64 F)f args p ls rt ev r:
member_name mark_slot_helpers f=true ->mapped s ->active_child s ev ->placed_stack s ev ->
Qz81.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->placed_stack t ev.
Proof.
intros Name M Ev (base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Gap & Hi & Lo & Floor & Ordered & Top) Enter Run.
destruct mark_slot_programs as(Calls & Globals);pose proof Enter as(vs & _ & L & _);rewrite(proj1 M)in L.
set(en:=set_locals ls(dec_clock s))in *;pose proof(slot_calls_checked _ _ Calls f vs p ls rt Name L)as Check.
assert(Keep:forall i,List.In i [8;16;232] ->gas_cell t ev i=gas_cell s ev i).
{ intros i In;assert(Away:forall j,List.In j mark_safe_slots ->(ev+n2w i)%w<>(ev+n2w j)%w).
{ intros j J Eq;apply offset_equal in Eq;destruct In as[<-|[<-|[<-|[]]]],J as[<-|[<-|[<-|[<-|[]]]]];try discriminate Eq;try reflexivity. }
pose proof(frame_slots_separate p en ev _ _ _ (proj1 M) Ev (slot_globals_checked _ _ Globals) (slot_calls_checked _ _ Calls) Check Away)as Safe.
exact(run_memory_cell p en _ (proj1 M) Safe (p,en)(reached_root _ _) (Qz17b.checked_callee _ _ _ _ _ _ (proj1 M) Enter) r t Run). }
assert(Keys:forall k,List.In k (List.map strlit ["scratch_ptr";"frame_mem_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof((proj1(forallb_forall _ _))placed_slot_keys k K)as Q;exact(preserves_key_sound k 5 f ((proj1(forallb_forall _ _))Q f (member_name_in _ _ Name)) vs p ls rt L en t r (proj1 M) Run). }
exists base,sp,cap,fp,top;rewrite !Keep by(cbn;auto);rewrite !Keys by(cbn;auto).
repeat first[assumption|split].
Qed.
End Qze73.

Module Qze74.
Import Base Classical.
Import words alignment.
Import string.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz16f Qz17b Qz44a.
Open Scope N_scope.
(* Writes that happen at or after a clock cutoff (that is, not later than the state the cutoff
   comes from) miss a given word. *)
Definition clocked_writes_separate {F} root (start:state 64 F) addr cut:=
(forall e value s dst v,reached root start (Store e value) s ->cut<=clock s ->eval s e=Some(ValWord dst) ->
eval s value=Some v ->misses_words addr dst (flatten v)) /\
(forall e value s dst,reached root start (StoreByte e value) s ->cut<=clock s ->eval s e=Some(ValWord dst) ->addr<>byte_align dst).


Section Clocked.
Context {F:Type} (root:prog 64) (start:state 64 F) (addr:word 64) (cut:N).
Hypothesis Code:code start=guest_table.
Hypothesis Layout:clocked_writes_separate root start addr cut.
Lemma leaf_layout cmd st:reached root start cmd st ->cut<=clock st ->(forall q u,~child_run cmd st q u) ->
table_writes_separate cmd st addr.
Proof.
intros Reach Cst Leaf;split.
- intros e value s dst v R;destruct(reach_first _ _ _ _ R)as[(-> & ->)|(q & u & Step & _)];[|exfalso;exact(Leaf _ _ Step)].
exact(proj1 Layout e value s dst v Reach Cst).
- intros e value s dst R;destruct(reach_first _ _ _ _ R)as[(-> & ->)|(q & u & Step & _)];[|exfalso;exact(Leaf _ _ Step)].
exact(proj2 Layout e value s dst Reach Cst).
Qed.
Ltac clk:=cbn [clock set_var set_locals dec_clock set_clock set_memory set_globals set_kvar set_global empty_locals] in *;lia.
Lemma clocked_run_cell (x:prog 64*state 64 F):
reached root start (fst x)(snd x) ->checked_writes (fst x)=true ->
forall r t,evaluate x=(r,t) ->cut<=clock t ->memory t addr=memory(snd x) addr.
Proof.
induction x as [[p st] IH] using (well_founded_induction eval_lt_wf);cbn [fst snd];intros Reach Q r t E Cut.
pose proof(path_code _ _ Code _ _ Reach) as Cs.
pose proof(evaluate_clock _ _ _ _ E) as Ct.
assert(Desc:forall q u,child_run p st q u ->forall rr v,evaluate(q,u)=(rr,v) ->cut<=clock v ->memory v addr=memory u addr).
{ intros q u Step;exact(IH (q,u) (child_decreases _ _ _ _ Step)
(reached_child _ _ _ _ _ _ Reach Step) (checked_child _ _ _ _ Step Cs Q)). }
clear IH.
assert(Cst:cut<=clock st) by lia.
destruct p;try solve [exact(f_equal (fun m=>m addr) (shared_store_memory _ _ _ _ _ _ E))|
exact(f_equal (fun m=>m addr) (shared_read_memory _ _ _ _ _ _ _ E))|
lazymatch type of Reach with reached _ _ ?cmd _=>exact(proj1 (separated_stores cmd st addr (leaf_layout cmd st Reach Cst ltac:(intros ? ? Step;inversion Step))) cmd eq_refl _ _ _ (reached_root _ _) E) end|
exact(proj2 (separated_stores _ st addr (leaf_layout _ st Reach Cst ltac:(intros ? ? Step;inversion Step))) _ _ eq_refl _ _ _ (reached_root _ _) E)|discriminate Q].
all:try lazymatch type of E with evaluate(ExtCall _ _ _ _ ?len,_)=_=>destruct len;try discriminate Q;
apply bool_decide_spec in Q;subst;exact(f_equal (fun m=>m addr) (zero_output_memory _ _ _ _ _ _ _ E)) end.
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
all:try solve [repeat first [solve[injection E as <- <-;reflexivity]|match type of E with context [match ?x with _=>_ end]=>destruct x in E end];
injection E as <- <-;destruct v;reflexivity].
- destruct(eval st e) as [val|] eqn:V;[|injection E as <- <-;reflexivity];destruct(bool_decide _) eqn:S;[apply bool_decide_spec in S|injection E as <- <-;reflexivity].
destruct(evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;exact(Desc _ _ (dec_run _ _ _ _ _ _ V S) _ _ B ltac:(clk)).
- destruct(evaluate(p1,st)) as [o u] eqn:L;pose proof(Desc _ _ (seq_left_run p1 p2 st) _ _ L) as D.
destruct o;[injection E as <- <-;exact(D Cut)|].
pose proof(evaluate_clock _ _ _ _ E) as Cr.
rewrite(Desc _ _ (seq_right_run _ _ _ _ L) _ _ E Cut);exact(D ltac:(lia)).
- destruct(eval st e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;reflexivity].
pose proof(branch_run _ p1 p2 _ _ G) as Step;destruct(negb _);exact(Desc _ _ Step _ _ E Cut).
- destruct(eval st e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;reflexivity].
destruct(negb _) eqn:Z;[|injection E as <- <-;reflexivity].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st)) as [o u] eqn:B.
pose proof(Desc _ _ (while_body_run _ _ _ _ G Nz C) _ _ B) as D.
destruct o as [[]|];try solve[injection E as <- <-;exact(D Cut)].
all:pose proof(evaluate_clock _ _ _ _ E) as Cr.
all:refine(eq_trans (Desc _ _ (while_next_run _ _ _ _ _ _ G Nz C B _) _ _ E Cut) (D ltac:(lia)));auto.
- destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m l b ls sh) by (exists vs;auto).
destruct(evaluate(b,_)) as [o1 u] eqn:B;pose proof(Desc _ _ (called_run o _ _ _ _ _ _ Entry) _ _ B) as D.
destruct o1 as [[| | | |val|tag exn|event]|];try solve[injection E as <- <-;exact(D ltac:(clk))].
+ destruct(negb _) in E;[injection E as <- <-;exact(D ltac:(clk))|].
destruct o as [[[[k name]|] handler]|];try solve[injection E as <- <-;exact(D ltac:(clk))].
destruct(is_valid_value _ _ _ _) in E;injection E as <- <-;destruct k;exact(D ltac:(clk)).
+ destruct o as [[dst [[label [key body]]|]]|];try solve[injection E as <- <-;exact(D ltac:(clk))].
destruct(bool_decide(tag=label)) eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;exact(D ltac:(clk))].
destruct(FLOOKUP(eshapes st)tag) as [shape|] eqn:Sh;[|injection E as <- <-;exact(D ltac:(clk))].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- <-;exact(D ltac:(clk))].
apply Bool.andb_true_iff in Ok as [T V];apply bool_decide_spec in T.
pose proof(evaluate_clock _ _ _ _ E) as Cr.
exact(eq_trans(Desc _ _ (handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V) _ _ E Cut) (D ltac:(clk))).
- destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l b ls sh) by (exists vs;auto).
destruct(evaluate(b,_)) as [o u] eqn:B;pose proof(Desc _ _ (bound_run _ _ _ _ _ _ _ _ _ Entry) _ _ B) as D.
destruct o as [[]|];try solve[injection E as <- <-;exact(D ltac:(clk))].
destruct(_ && _)%bool eqn:Sh;[|injection E as <- <-;exact(D ltac:(clk))];apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_)) as [o z] eqn:Tail;injection E as <- <-.
pose proof(evaluate_clock _ _ _ _ Tail) as Cr.
exact(eq_trans(Desc _ _ (continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T) _ _ Tail ltac:(clk)) (D ltac:(clk))).
Qed.
End Clocked.


(* A word at a reached state equals its value at the root when every store executed on the way
   (at a clock no smaller than the reached state's) misses it. *)
End Qze74.

Module Qze75.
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
Import Qz4c Qz42.
Import Qz3a0 Qz2b5 Qzf3 Qz2c5 Qz18 Qz4e8 Qz610 Qzf2 Qz2ec Qz17c Qz3e4 Qz55.
Example prelude_active_pointers:keeps_key(strlit "ev")leaves_active child_prelude=true /\keeps_key(strlit "cur_cont")leaves_active child_prelude=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qz81 Qz88c.
Lemma returning_discard_normal {F} fn args p (s t:state 64 F) out vs pc ls sh value u :
evaluate(Seq(Call(Some(None,None))fn args)p,s)=(Some(panSem.Return out),t) ->
extra.OPT_MMAP (eval s) args=Some vs -> lookup_code(code s)fn vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),u) ->
evaluate(Call(Some(None,None))fn args,s)=(None,set_locals(locals s)u).
Proof.
intros Run A L Body;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
rewrite (evaluate_eqn (Call _ _ _)) in Run |- *; cbn [evaluate_body] in Run |- *;rewrite A,L in Run |- *.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate,Body in Run |- *.
destruct(negb _);[discriminate Run|reflexivity].
Qed.
End Qze75.

Module Qze76.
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
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qz18 Qz4a Qzd4 Qz304 Qzde Qzf2 Qz2b5 Qz2c4 Qz4d Qz2c2 Qzdd.
Open Scope N_scope.
Local Opaque evaluate guest_table.
(* Frame placement for the interpreter's frame stack. The continuation records installed by
   frame_open form a chain in scratch memory from cur_cont down to the base record of the
   top-level process_message (kind 0). Each nested record (kind 1 or 2) saves a parent frame
   record at +0 and the previous continuation at +8. Every record and saved frame lies at or
   above a floor, so the chain only depends on memory above that floor. *)
Inductive cont_chain {F}(s:state 64 F)(base:word 64)(floor:N):word 64->Prop:=
| chain_base:cont_chain s base floor base
| chain_link rec parent prev kind:floor<=w2n rec ->w2n rec+104<=scratchEnd ->
gas_cell s rec 0=panSem.Word parent ->gas_cell s rec 8=panSem.Word prev ->gas_cell s rec 16=panSem.Word kind ->
kind<>n2w 0 ->frame_record parent ->floor<=w2n parent ->cont_chain s base floor prev ->cont_chain s base floor rec.
(* The base record carries kind 0; ev is a frame record above the floor. *)


Lemma record_cell_above (rec:word 64) floor off:floor<=w2n rec ->w2n rec+104<=scratchEnd ->off<=16 ->
floor<=w2n(rec+n2w off)%w.
Proof.
intros Lo Hi Off;rewrite frame_slot_offset;[lia|].
unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia.
Qed.
Lemma record_cell_frame {F}(s t:state 64 F) floor (rec:word 64) off:
(forall a,floor<=w2n a ->memory t a=memory s a) ->floor<=w2n rec ->w2n rec+104<=scratchEnd ->off<=16 ->
gas_cell t rec off=gas_cell s rec off.
Proof. intros Keep Lo Hi Off;unfold gas_cell;apply Keep;exact(record_cell_above rec floor off Lo Hi Off). Qed.
(* The chain depends only on memory at or above the floor. *)
Lemma chain_frame {F}(s t:state 64 F) base floor rec:
(forall a,floor<=w2n a ->memory t a=memory s a) ->cont_chain s base floor rec ->cont_chain t base floor rec.
Proof.
intros Keep Chain;induction Chain as[|rec parent prev kind Lo Hi P V K Nz Fr Fl _ IH];[apply chain_base|].
apply(chain_link t base floor rec parent prev kind Lo Hi);try assumption;
rewrite(record_cell_frame s t floor rec);try assumption;lia.
Qed.




(* A record whose kind word is nonzero is not the base record, so it is a nested link. *)


(* Reading the kind word 0 at a chained record identifies the base record. *)


Lemma global_assign_effect {F} k e(s t:state 64 F):evaluate(Assign Global k e,s)=(None,t) ->
exists v,eval s e=Some v /\t=set_global k v s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e)as[v|];[|discriminate].
destruct(is_valid_value _ _ _ _);[|discriminate];intro E;injection E as <-;exists v;split;reflexivity.
Qed.
(* The pop in finish_child: ev = parent; cur_cont = lds(rec+8). *)
Definition finish_pop_ev:prog 64:=Assign Global(strlit "ev")(Var Local(strlit "parent")).
Definition finish_pop_cont:prog 64:=Assign Global(strlit "cur_cont")(panLang.Load One(increment(strlit "rec")(n2w 8))).
Definition is_finish_pop(x y:prog 64):bool:=match x,y with
| Assign Global k(Var Local p),Seq(Assign Global k'(panLang.Load One(Op asm.Add[Var Local r;panLang.Const c])))_=>
bool_decide(k=strlit "ev") && bool_decide(p=strlit "parent") && bool_decide(k'=strlit "cur_cont") &&
bool_decide(r=strlit "rec") && bool_decide(c=n2w 8)
| _,_=>false end.
Fixpoint pops_at(p:prog 64):bool:=match p with
| Seq x y=>is_finish_pop x y || pops_at x || pops_at y
| If _ x y=>pops_at x || pops_at y
| While _ x|Dec _ _ _ x|DecCall _ _ _ _ x=>pops_at x
| _=>false end.




(* frame_open allocates a frame record below the scratch pointer, independently of its parent. *)
Lemma frame_open_child_record {F}(s t:state 64 F) fp sp ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
scratchStart<=w2n fp ->w2n fp<=w2n sp ->w2n sp<=scratchEnd ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\frame_record child /\w2n child+280<=w2n sp.
Proof.
intros C Fp Sp Low Order Hi E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv & last & P & Body & _).
destruct(scoped_call _ _ _ _ _ _ _ _ (or_intror(ex_intro _ ret eq_refl)) Body)
as(vs & p & ls & sh & value & u & z & Args & Look & New & Tail & _).
assert(Fn:FLOOKUP guest_table(strlit "frame_new")=Some([(strlit "msg",One)],(function_body guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;cbn [set_var set_locals code] in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(frame_new_record entry u fp sp value C Fp Sp Low Order Hi New)as(child & -> & Record & Gap).
exists child;split;[|exact(conj Record Gap)].
eapply(returns_binding_sound _ _ checked_open_return);[|exact Tail];unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
(* The common effect of frame_open used by both pushes. *)
Lemma frame_open_push_effect {F}(s t:state 64 F) parent prev kind msg fp sp len gas bank ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
has_word s(strlit "kind")kind ->has_word s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
scratchStart<=w2n fp ->w2n fp<=w2n sp ->w2n sp<=scratchEnd ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->gas_cell s msg 40=panSem.Word gas ->gas_cell s msg 48=panSem.Word bank ->
empty_word s ->evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists (child rec:word 64),ret=ValWord child /\frame_record child /\w2n child+280<=w2n sp /\w2n rec+104<=w2n child /\
FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
gas_cell t rec 0=panSem.Word parent /\gas_cell t rec 8=panSem.Word prev /\gas_cell t rec 16=panSem.Word kind /\
(forall a,w2n sp<=w2n a ->memory t a=memory s a).
Proof.
intros M Ev Cc K Msg Fp Sp Low Order Hi Place Room Len Fit Gas Bank Empty Run.
destruct(frame_open_disjoint_memory s t parent kind msg fp sp len gas bank ret M Ev(ex_intro _ prev Cc)K Msg Fp Sp Order Place Room Len Fit Gas Bank Run)
as(child & Keep & -> & Evt & Gap & _ & _ & _ & (rec & Rt & Below)).
destruct(frame_open_child_record s t fp sp _ (proj1 M) Fp Sp Low Order Hi Run)as(child' & E' & Record & _);injection E' as <-.
destruct(frame_open_saved_link s t parent prev kind msg _ (proj1 M) Ev Cc K Msg Run)as(child' & rec' & _ & _ & Rt' & L0 & L8 & L16 & _).
rewrite Rt in Rt';injection Rt' as <-.
exists child,rec;split;[reflexivity|split;[exact Record|split;[exact Gap|split;[exact Below|split;[exact Evt|split;[exact Rt|]]]]]].
split;[unfold gas_cell;rewrite(proj1 WORD_ADD_0 rec);exact L0|split;[exact L8|split;[exact L16|exact(Keep Empty)]]].
Qed.
(* Nested push (start_child, kind 1 or 2): the saved parent is the current frame, so the chain
   grows by one link and the new floor is the new record. *)


(* Base push (process_message, kind 0): the new record is the base of a fresh chain whatever the
   outer ev is. *)
End Qze76.

Module Qze77.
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
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qz18 Qz4a Qzd4 Qz304 Qzde Qzf2 Qz2c2 Qze76 Qz17a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
(* The ordered frame stack. The top continuation record rec lies just below its frame ev
   (rec+104 <= ev). A nested record saves the parent frame at +0, the previous record at +8 and
   kind <> 0 at +16, and the older stack starts above the frame (ev+280 <= prev). The base record
   has kind 0 at +16 and also keeps the outer ev and cur_cont at +0 and +8. All link cells
   therefore lie in [rec, rec+24) or at or above ev+280, so any write into [rec+24, ev+280),
   which covers the current frame and the rest of the current record, keeps the stack. *)
Inductive framed_chain {F}(s:state 64 F)(base:word 64):word 64->word 64->Prop:=
| framed_base ev:w2n base+104<=w2n ev ->frame_record ev ->gas_cell s base 16=panSem.Word(n2w 0) ->framed_chain s base base ev
| framed_link rec ev parent prev kind:w2n rec+104<=w2n ev ->frame_record ev ->
gas_cell s rec 0=panSem.Word parent ->gas_cell s rec 8=panSem.Word prev ->gas_cell s rec 16=panSem.Word kind ->
kind<>n2w 0 ->w2n ev+280<=w2n prev ->framed_chain s base prev parent ->framed_chain s base rec ev.
Definition stack_placement {F}(s:state 64 F) base oev ocont rec ev:=
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
framed_chain s base rec ev /\gas_cell s base 0=panSem.Word oev /\gas_cell s base 8=panSem.Word ocont.
(* Addresses that hold the stack: the cells of the top record or anything above the frame. *)
Definition stack_cells(rec ev a:word 64):=w2n rec<=w2n a<w2n rec+24 \/w2n ev+280<=w2n a.
Lemma framed_top {F}(s:state 64 F) base rec ev:framed_chain s base rec ev ->w2n rec+104<=w2n ev /\frame_record ev.
Proof. intros[ev' B R _|rec' ev' parent prev kind B R _ _ _ _ _ _];exact(conj B R). Qed.
Lemma frame_record_room ev:frame_record ev ->w2n ev+280<=scratchEnd /\scratchStart<=w2n ev.
Proof. intros(Lo & Hi & _);lia. Qed.
Lemma cell_offset(rec ev:word 64) k:frame_record ev ->w2n rec+104<=w2n ev ->k<=104 ->w2n(rec+n2w k)%w=w2n rec+k.
Proof.
intros R B K;destruct(frame_record_room ev R)as(Hi & _);apply frame_slot_offset.
unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia.
Qed.
Lemma framed_base_above {F}(s:state 64 F) base rec ev:framed_chain s base rec ev ->rec=base \/w2n ev+280<=w2n base.
Proof.
intros Chain;induction Chain as[ev B R K|rec ev parent prev kind B R P V K Nz Gap Tail IH];[left;reflexivity|right].
destruct IH as[<-|Far];[lia|destruct(framed_top s base prev parent Tail)as(Bp & _);lia].
Qed.
Lemma framed_base_room {F}(s:state 64 F) base rec ev:framed_chain s base rec ev ->w2n base+104<=scratchEnd.
Proof.
intros Chain;induction Chain as[ev B R K|rec ev parent prev kind B R P V K Nz Gap Tail IH];[|exact IH].
destruct(frame_record_room ev R);lia.
Qed.
Lemma base_offset {F}(s:state 64 F) base rec ev k:framed_chain s base rec ev ->k<=104 ->w2n(base+n2w k)%w=w2n base+k.
Proof.
intros Chain Kk;pose proof(framed_base_room s base rec ev Chain)as Hi;apply frame_slot_offset.
unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia.
Qed.




(* Nested push at frame_open (kind <> 0, from start_child). *)


(* Base push at process_message's frame_open (kind 0): the outer ev and cur_cont are saved in
   the base record. *)
Theorem stack_base_push {F}(s t:state 64 F) oev ocont msg fp sp len gas bank ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord oev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord ocont) ->
has_word s(strlit "kind")(n2w 0) ->has_word s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
scratchStart<=w2n fp ->w2n fp<=w2n sp ->w2n sp<=scratchEnd ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->gas_cell s msg 40=panSem.Word gas ->gas_cell s msg 48=panSem.Word bank ->
empty_word s ->evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists(child rec:word 64),ret=ValWord child /\w2n child+280<=w2n sp /\stack_placement t rec oev ocont rec child.
Proof.
intros M Ev Cc K Msg Fp Sp Low Order Hi Place Room Len Fit Gas Bank Empty Run.
destruct(frame_open_push_effect s t oev ocont(n2w 0)msg fp sp len gas bank ret M Ev Cc K Msg Fp Sp Low Order Hi
Place Room Len Fit Gas Bank Empty Run)as(child & rec & -> & Record & Gap & Below & Evt & Rt & L0 & L8 & L16 & _).
exists child,rec;split;[reflexivity|split;[exact Gap|]].
exact(conj Evt(conj Rt(conj(framed_base t rec child Below Record L16)(conj L0 L8)))).
Qed.
(* finish_child pop: ev = parent; cur_cont = lds(rec+8). *)


(* run_frames exit (kind word 0): ev = lds(cur_cont+0); cur_cont = lds(cur_cont+8) restores the
   outer ev and cur_cont saved in the base record. *)
Definition exit_ev:prog 64:=Assign Global(strlit "ev")(panLang.Load One(Op asm.Add[Var Global(strlit "cur_cont");panLang.Const(n2w 0)])).
Definition exit_cont:prog 64:=Assign Global(strlit "cur_cont")(panLang.Load One(Op asm.Add[Var Global(strlit "cur_cont");panLang.Const(n2w 8)])).
Definition is_frames_exit(x y:prog 64):bool:=match x,y with
| Assign Global k(panLang.Load One(Op asm.Add[Var Global c;panLang.Const z])),
Seq(Assign Global k'(panLang.Load One(Op asm.Add[Var Global c';panLang.Const e])))_=>
bool_decide(k=strlit "ev") && bool_decide(c=strlit "cur_cont") && bool_decide(z=n2w 0) &&
bool_decide(k'=strlit "cur_cont") && bool_decide(c'=strlit "cur_cont") && bool_decide(e=n2w 8)
| _,_=>false end.
Fixpoint exits_at(p:prog 64):bool:=match p with
| Seq x y=>is_frames_exit x y || exits_at x || exits_at y
| If _ x y=>exits_at x || exits_at y
| While _ x|Dec _ _ _ x|DecCall _ _ _ _ x=>exits_at x
| _=>false end.


Lemma global_increment_eval {F}(s:state 64 F) k w step:FLOOKUP(globals s)k=Some(ValWord w) ->
eval s(Op asm.Add[Var Global k;panLang.Const step])=Some(ValWord(w+step)%w).
Proof.
intro H;cbn [eval extra.OPT_MMAP];rewrite H.
change(Some(ValWord(w+(step+n2w 0))%w)=Some(ValWord(w+step)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem stack_exit {F}(u u1 u2:state 64 F) base oev ocont rec ev:
stack_placement u base oev ocont rec ev ->gas_cell u rec 16=panSem.Word(n2w 0) ->
evaluate(exit_ev,u)=(None,u1) ->evaluate(exit_cont,u1)=(None,u2) ->
rec=base /\FLOOKUP(globals u2)(strlit "ev")=Some(ValWord oev) /\FLOOKUP(globals u2)(strlit "cur_cont")=Some(ValWord ocont) /\
memory u2=memory u.
Proof.
intros(Ev & Cc & Chain & O0 & O8)K E1 E2.
assert(Rb:rec=base).
{ destruct Chain as[|rec' ev' parent prev kind _ _ _ _ K' Nz _ _];[reflexivity|rewrite K' in K;injection K as ->;contradiction]. }
subst rec.
destruct(global_assign_effect _ _ _ _ E1)as(v1 & V1 & ->).
destruct(load_scalar_word _ _ _ _ (global_increment_eval _ _ _ (n2w 0) Cc) V1)as(w1 & -> & M1).
change(gas_cell u base 0=panSem.Word w1)in M1;rewrite O0 in M1;injection M1 as <-.
destruct(global_assign_effect _ _ _ _ E2)as(v2 & V2 & ->).
assert(Cc1:FLOOKUP(globals(set_global(strlit "ev")(ValWord oev)u))(strlit "cur_cont")=Some(ValWord base))
by(cbn [set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact Cc).
destruct(load_scalar_word _ _ _ _ (global_increment_eval _ _ _ (n2w 8) Cc1) V2)as(w2 & -> & M2).
change(gas_cell u base 8=panSem.Word w2)in M2;rewrite O8 in M2;injection M2 as <-.
split;[reflexivity|];cbn [set_global set_globals globals memory];rewrite !FLOOKUP_UPDATE;cbn.
exact(conj eq_refl(conj eq_refl eq_refl)).
Qed.
(* Word stores into the current record above its link cells (start_child's cur_cont+24..96,
   frame_start/frame_exception's cur_cont+32) keep the stack. *)
Lemma store_effect {F} a e(s t:state 64 F):evaluate(panLang.Store a e,s)=(None,t) ->
exists dst v m,eval s a=Some(ValWord dst) /\eval s e=Some v /\mem_stores dst(flatten v)(memaddrs s)(memory s)=Some m /\t=set_memory m s.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body].
destruct(eval s a)as[[[dst]| |]|];try discriminate;destruct(eval s e)as[v|];try discriminate.
destruct(mem_stores _ _ _ _)as[m|]eqn:S;[|discriminate];intro E;injection E as <-.
exists dst,v,m;repeat split;assumption.
Qed.
End Qze77.

Module Qze78.
Import Base Classical.
Import words.
Import lemmas.
Import list.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import Qz5 Qz81 Qz17a Qze1 Qz17b Qz17c Qze74 Qze3 Qz4a Qzd4 Qzde Qze76 Qze77.
Open Scope N_scope.
(* Frame-neutral functions: those whose call closure avoids the five functions that assign ev
   or cur_cont. Their runs keep both globals, so a run from a placed state stays placed as long
   as its stores miss the stack cells. Stores at ev+k with k+8n <= 280 land inside the current
   frame and miss both the stack cells and everything below scratchStart. *)
Definition frame_specials:list funname:=map strlit["frame_open";"finish_child";"run_frames";"process_message";"process_create_message"].
Fixpoint callees(p:prog 64):list funname:=match p with
| Seq a b|If _ a b=>callees a++callees b
| While _ b|Dec _ _ _ b=>callees b
| DecCall _ _ f _ b=>f::callees b
| panLang.Call(Some(_,Some(_,(_,b))))f _=>f::callees b
| panLang.Call _ f _=>[f]
| _=>[] end.
Definition body_named(f:funname):prog 64:=match List.find(fun x=>bool_decide(fst x=f))(functions guestAst)with
| Some(_,(_,(b,_)))=>b | None=>panLang.Skip end.
Fixpoint call_closure(n:nat)(seen todo:list funname):list funname:=match n with O=>seen|S n=>
match todo with []=>seen|f::r=>if existsb(fun g=>bool_decide(g=f))seen then call_closure n seen r
else call_closure n(f::seen)(callees(body_named f)++r)end end.
Definition reaches_special(f:funname):bool:=
existsb(fun g=>existsb(fun h=>bool_decide(g=h))frame_specials)(call_closure 5000 [] [f]).
Definition neutral_names:list funname:=Eval vm_compute in
List.filter(fun f=>negb(reaches_special f))(map fst(functions guestAst)).
Definition neutral(f:funname):bool:=existsb(fun g=>bool_decide(g=f))neutral_names.
Example neutral_frame_globals:
List.forallb(Qz17c.entry_ok(strlit "ev")neutral)(functions guestAst)=true /\
List.forallb(Qz17c.entry_ok(strlit "cur_cont")neutral)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate guest_table.
Section Neutral.
Context {F:Type}.
(* Inside a neutral call every reached state has the caller's ev and cur_cont. *)
Lemma neutral_reached_globals(st:state 64 F) f args pc ls sh p u:
code st=guest_table ->neutral f=true ->Qz81.entry_call st f args pc ls sh ->
reached pc(set_locals ls(dec_clock st))p u ->
FLOOKUP(globals u)(strlit "ev")=FLOOKUP(globals st)(strlit "ev") /\
FLOOKUP(globals u)(strlit "cur_cont")=FLOOKUP(globals st)(strlit "cur_cont").
Proof.
intros C N Entry Path;destruct neutral_frame_globals as(Gev & Gcc).
split;[exact(proj2(reached_keeps_key(strlit "ev")neutral Gev pc(set_locals ls(dec_clock st))p u C(allowed_callee(strlit "ev")neutral Gev st f args pc ls sh C Entry N)Path))|
exact(proj2(reached_keeps_key(strlit "cur_cont")neutral Gcc pc(set_locals ls(dec_clock st))p u C(allowed_callee(strlit "cur_cont")neutral Gcc st f args pc ls sh C Entry N)Path))].
Qed.
(* A neutral call keeps the placement when its reached stores miss the stack cells. *)


End Neutral.
(* Frame geometry: words written at ev+k, ev+k+8, ... with k+8n <= 280 miss every address
   outside [ev, ev+280). *)
Lemma frame_words_miss(ev a:word 64) k ws:frame_record ev ->k+8*N.of_nat(length ws)<=280 ->
(w2n a<w2n ev \/w2n ev+280<=w2n a) ->misses_words a(ev+n2w k)%w ws.
Proof.
intros R;destruct(frame_record_room ev R)as(Hi & Lo);revert k;induction ws as[|w ws IH];intros k Fit Out;[exact I|].
cbn [misses_words length]in *;split.
- intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite frame_slot_offset in Eq;
[|unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia];lia.
- assert(Step:(ev+n2w k+byte.bytes_in_word)%w=(ev+n2w(k+8))%w).
{ change(byte.bytes_in_word:word 64)with(n2w 8:word 64);rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity. }
rewrite Step;apply IH;[lia|exact Out].
Qed.
End Qze78.

Module Qze79.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qze1 Qz17b.
Open Scope N_scope.
(* A generic local-shape invariant: for any per-name predicate good on shapes satisfied by every
   declaration in the guest (parameters, Dec, DecCall), every bound local at every reached state
   of guest code has a good shape. *)
Fixpoint body_decls(p:prog 64):list(varname*shape):=match p with
| Dec v sh _ b=>(v,sh)::body_decls b
| DecCall v sh _ _ b=>(v,sh)::body_decls b
| Seq a b|If _ a b=>body_decls a++body_decls b
| While _ b=>body_decls b
| Call(Some(_,Some(_,(_,h))))_ _=>body_decls h
| _=>[] end.
Definition all_decls:list(varname*shape):=
List.concat(map(fun d=>fst(snd d)++body_decls(fst(snd(snd d))))(functions guestAst)).
Lemma guest_table_in f d:FLOOKUP guest_table f=Some d ->In(f,d)(functions guestAst).
Proof.
unfold guest_table at 1;rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros E;injection E as ->;apply ALOOKUP_In in L;apply List.in_rev in L;exact L.
Qed.
Lemma valid_local {F}(s:state 64 F) x v:is_valid_value s Local x v=true ->exists w,FLOOKUP(locals s)x=Some w /\shape_of v=shape_of w.
Proof.
unfold is_valid_value,lookup_kvar;destruct(FLOOKUP(locals s)x)as[w|];[|discriminate].
intros S;exists w;split;[reflexivity|exact(proj1(bool_decide_spec _)S)].
Qed.
Lemma zip_shapes(ps:list(varname*shape))(args:list(v 64)) x v:
LIST_REL(fun p a=>snd p=shape_of a)ps args ->In(x,v)(ZIP(MAP fst ps,args)) ->In(x,shape_of v)ps.
Proof.
revert args;induction ps as[|[y sh]ps IH];intros args R I;inversion R;subst;[destruct I|].
cbn [MAP ZIP] in I;destruct I as[E|I];[injection E as <- <-;left;cbn in *;subst;reflexivity|right;exact(IH _ H3 I)].
Qed.
Section Good.
Variable good:varname->shape->bool.
Fixpoint decls_good(p:prog 64):bool:=match p with
| Dec v sh _ b=>good v sh && decls_good b
| DecCall v sh _ _ b=>good v sh && decls_good b
| Seq a b|If _ a b=>decls_good a && decls_good b
| While _ b=>decls_good b
| Call(Some(_,Some(_,(_,h))))_ _=>decls_good h
| _=>true end.
Definition function_good(d:funname*(list(varname*shape)*(prog 64*shape))):bool:=
decls_good(fst(snd(snd d))) && forallb(fun ps=>good(fst ps)(snd ps))(fst(snd d)).
Hypothesis guest_good:forallb function_good(functions guestAst)=true.
Lemma guest_function_good f d:FLOOKUP guest_table f=Some d ->function_good(f,d)=true.
Proof.
intros L;pose proof guest_good as All;rewrite forallb_forall in All;exact(All _(guest_table_in f d L)).
Qed.
Definition gl_map(m:fmap varname(v 64)):=forall x v,FLOOKUP m x=Some v ->good x(shape_of v)=true.
Definition good_locals {F}(s:state 64 F):=gl_map(locals s).
Lemma gl_empty:gl_map FEMPTY.
Proof. intros x v L;rewrite FLOOKUP_EMPTY in L;discriminate L. Qed.
Lemma gl_update m x v:gl_map m ->good x(shape_of v)=true ->gl_map(m |+ (x,v)).
Proof.
intros W S y w L;rewrite FLOOKUP_UPDATE in L;destruct(decide(x=y))as[<-|_];[injection L as <-;exact S|exact(W y w L)].
Qed.
Lemma gl_valid m x v w:gl_map m ->FLOOKUP m x=Some w ->shape_of v=shape_of w ->gl_map(m |+ (x,v)).
Proof. intros W L S;apply(gl_update m x v W);rewrite S;exact(W x w L). Qed.
Lemma gl_restore m x o:gl_map m ->(forall v,o=Some v ->good x(shape_of v)=true) ->gl_map(res_var m(x,o)).
Proof.
intros W O;destruct o as[v|];cbn [res_var].
- exact(gl_update m x v W(O v eq_refl)).
- intros y w L;rewrite DOMSUB_FLOOKUP_THM in L;destruct(decide(x=y));[discriminate L|exact(W y w L)].
Qed.
Lemma entry_good_locals {F}(s:state 64 F) f vs b ls rt:code s=guest_table ->
lookup_code(code s)f vs=Some(b,(ls,rt)) ->gl_map ls /\decls_good b=true.
Proof.
intros C L;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f)as[[ps[body r]]|]eqn:T;[|discriminate L].
destruct(_ && _)%bool eqn:Good in L;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in Good as(_ & Shapes);apply bool_decide_spec in Shapes.
pose proof(guest_function_good f _ T)as Ok;unfold function_good in Ok;cbn [fst snd] in Ok.
apply Bool.andb_true_iff in Ok as(Body & Params);split;[|exact Body].
intros x v Lk;rewrite FLOOKUP_FUPDATE_LIST,FLOOKUP_EMPTY in Lk;destruct(ALOOKUP _ x)as[w|]eqn:A;[injection Lk as ->|discriminate Lk].
apply ALOOKUP_In in A;apply List.in_rev in A.
pose proof(zip_shapes ps vs x v Shapes A)as In_.
rewrite forallb_forall in Params;exact(Params _ In_).
Qed.
Local Opaque evaluate guest_table.
Lemma child_decls_good {F} p(s:state 64 F) q u:child_run p s q u ->code s=guest_table ->decls_good p=true ->decls_good q=true.
Proof.
intros Step C Q;destruct Step;cbn [decls_good] in Q;repeat match type of Q with(_ && _)%bool=true=>apply Bool.andb_true_iff in Q as[? Q]end;
try assumption;try(destruct(negb _);assumption);
try match goal with H:entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & _ & L & _);exact(proj2(entry_good_locals _ _ vs _ _ _ C L))end.
Qed.
Ltac gl_close W:=first[exact W|exact gl_empty].
Lemma run_good_locals {F}(x:prog 64*state 64 F):code(snd x)=guest_table ->decls_good(fst x)=true ->good_locals(snd x) ->
forall r t,evaluate x=(r,t) ->good_locals t.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn [fst snd];intros Cs Q W r t E.
assert(Desc:forall q u,child_run p st q u ->good_locals u ->forall rr v,evaluate(q,u)=(rr,v) ->good_locals v).
{ intros q u Step Wu;exact(IH(q,u)(child_decreases _ _ _ _ Step)
(path_code _ _ Cs _ _(reached_child _ _ _ _ _ _(reached_root p st)Step))(child_decls_good _ _ _ _ Step Cs Q)Wu). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- <-;exact W.
- (* Dec *) cbn [decls_good] in Q;apply Bool.andb_true_iff in Q as(D & _).
destruct(eval st e)as[val|]eqn:V;[|injection E as <- <-;exact W].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as <- <-;exact W].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-.
assert(Wd:good_locals(set_var x val st)).
{ apply(gl_update(locals st)x val W);rewrite <-S;exact D. }
pose proof(Desc _ _(dec_run _ _ _ _ _ _ V S)Wd _ _ B)as Du.
apply(gl_restore(locals u)x _ Du);intros w L;exact(W x w L).
- (* Assign *) destruct(eval st e)as[val|];[|injection E as <- <-;exact W].
destruct(is_valid_value _ _ _ _)eqn:Valid;[|injection E as <- <-;exact W];injection E as <- <-.
destruct vk;[|exact W].
destruct(valid_local _ _ _ Valid)as(w & L & Sh);exact(gl_valid _ _ _ _ W L Sh).
- (* Primitive *) destruct(OPT_MMAP _ _);[|injection E as <- <-;exact W].
destruct(pan_primop _ _)as[val|];[|injection E as <- <-;exact W].
destruct(is_valid_value _ _ _ _)eqn:Valid;[|injection E as <- <-;exact W];injection E as <- <-.
destruct(valid_local _ _ _ Valid)as(w & L & Sh);exact(gl_valid _ _ _ _ W L Sh).
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;exact W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;exact W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;exact W.
- (* Seq *) destruct(evaluate(p1,st))as[o u]eqn:L;pose proof(Desc _ _(seq_left_run p1 p2 st)W _ _ L)as D.
destruct o;[injection E as <- <-;exact D|exact(Desc _ _(seq_right_run _ _ _ _ L)D _ _ E)].
- (* If *) destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;exact W].
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);exact(Desc _ _ Step W _ _ E).
- (* While *) destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;exact W].
destruct(negb _)eqn:Z;[|injection E as <- <-;exact W].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[injection E as <- <-;exact gl_empty|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
pose proof(Desc _ _(while_body_run _ _ _ _ G Nz C)W _ _ B)as D.
destruct o as[[]|];try solve[injection E as <- <-;exact D].
all:refine(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B _)D _ _ E);auto.
- injection E as <- <-;exact W.
- injection E as <- <-;exact W.
- (* Call *) destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;exact W].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;exact W].
destruct(clock st=?0)eqn:C;[injection E as <- <-;exact gl_empty|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls sh)by(exists vs;auto).
pose proof(proj1(entry_good_locals st f vs b ls sh Cs L))as We.
destruct(evaluate(b,_))as[o1 u]eqn:B;pose proof(Desc _ _(called_run o _ _ _ _ _ _ Entry)We _ _ B)as D.
destruct o1 as[[| | | |val|tag exn|event]|];try solve[injection E as <- <-;first[exact D|exact gl_empty]].
+ destruct(negb _)in E;[injection E as <- <-;exact D|].
destruct o as[[[[k name]|]handler]|];try solve[injection E as <- <-;first[exact D|exact gl_empty|exact W]].
destruct(is_valid_value _ _ _ _)eqn:Valid in E;injection E as <- <-;[|exact D].
destruct k;[|exact W].
destruct(valid_local _ _ _ Valid)as(w & Lw & Sh);exact(gl_valid _ _ _ _ W Lw Sh).
+ destruct o as[[dst[[label[binding body]]|]]|];try solve[injection E as <- <-;exact gl_empty].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;exact gl_empty].
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|injection E as <- <-;exact D].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- <-;exact D].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
destruct(valid_local _ _ _ V)as(w & Lw & Shw).
exact(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)(gl_valid _ _ _ _ W Lw Shw)_ _ E).
- (* DecCall *) cbn [decls_good] in Q;apply Bool.andb_true_iff in Q as(Dk & _).
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;exact W].
destruct(lookup_code _ _ _)as[[b[ls rsh]]|]eqn:L;[|injection E as <- <-;exact W].
destruct(clock st=?0)eqn:C;[injection E as <- <-;exact gl_empty|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls rsh)by(exists vs;auto).
pose proof(proj1(entry_good_locals st f vs b ls rsh Cs L))as We.
destruct(evaluate(b,_))as[o u]eqn:B;pose proof(Desc _ _(bound_run _ _ _ _ _ _ _ _ _ Entry)We _ _ B)as D.
destruct o as[[| | | |val| |]|];try solve[injection E as <- <-;first[exact D|exact gl_empty]].
destruct(_ && _)%bool eqn:Shp;[|injection E as <- <-;exact D];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
assert(Wk:good_locals(set_var x val(set_locals(locals st)u))).
{ apply(gl_update(locals st)x val W);rewrite S;exact Dk. }
pose proof(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)Wk _ _ Tail)as Dz.
apply(gl_restore(locals z)x _ Dz);intros w Lw;exact(W x w Lw).
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;gl_close W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;gl_close W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;gl_close W.
- (* ShMemLoad *) destruct vk.
+ destruct(eval st e)as[[[w]| | ]|];try solve[injection E as <- <-;exact W].
destruct(lookup_kvar Local x st)as[[[old]| | ]|]eqn:Lk;try solve[injection E as <- <-;exact W].
unfold sh_mem_load in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;
injection E as <- <-;first[exact W|exact gl_empty|(apply(gl_update(locals st)x _ W);exact(W x _ Lk))].
+ repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;
try(unfold sh_mem_load in E);repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;
injection E as <- <-;gl_close W.
- unfold sh_mem_store in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;gl_close W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;gl_close W.
- injection E as <- <-;exact W.
Qed.
(* Every state reached from a word-local state inside guest code is word-local. *)
Theorem reached_good_locals {F} root(start:state 64 F) p s:code start=guest_table ->decls_good root=true ->good_locals start ->
reached root start p s ->good_locals s /\decls_good p=true.
Proof.
intros C Q W Path;induction Path as[|p s q u Path IH Step];[exact(conj W Q)|].
destruct IH as(Ws & Qp);pose proof(path_code _ _ C _ _ Path)as Cs;split;[|exact(child_decls_good _ _ _ _ Step Cs Qp)].
destruct Step.
- cbn [decls_good] in Qp;apply Bool.andb_true_iff in Qp as(D & _).
apply(gl_update(locals s)x val Ws);rewrite <-H0;exact D.
- exact Ws.
- cbn [decls_good] in Qp;apply Bool.andb_true_iff in Qp as(Q1 & _);exact(run_good_locals(p,s)Cs Q1 Ws _ _ H).
- exact Ws.
- destruct H as(vs & _ & L & _);exact(proj1(entry_good_locals s _ vs body ls rt Cs L)).
- destruct H as(vs & _ & L & _);exact(proj1(entry_good_locals s _ vs body ls rt Cs L)).
- exact Ws.
- exact(run_good_locals(p,dec_clock s)Cs Qp Ws _ _ H2).
- destruct(valid_local _ _ _ H3)as(w & Lw & Sh);exact(gl_valid _ _ _ _ Ws Lw Sh).
- cbn [decls_good] in Qp;apply Bool.andb_true_iff in Qp as(D & _).
apply(gl_update(locals s)key val Ws);rewrite H1;exact D.
Qed.
End Good.
End Qze79.

Module Qze7a.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import Qz5 Qz81 Qz17a Qze1 Qz17b Qz17c Qze74 Qze3 Qz4a Qzd4 Qzde Qze76 Qze77 Qze78.
Open Scope N_scope.
(* stack_keep at the interpreter's own writes. Inside a neutral call every store of the form
   Store(ev+k) value, with k <= 272 and a scalar value, is a geometry site: it writes one word
   inside the current frame, so it misses every stack cell and everything below scratchStart.
   Only the remaining stores stay as obligations. *)
Definition scalar_exp(e:exp 64):bool:=match e with
| panLang.Const _|panLang.Op _ _|panLang.Panop _ _|panLang.Cmp _ _ _|panLang.Shift _ _ _|panLang.Load One _|panLang.Load32 _|panLang.LoadByte _|panLang.BaseAddr|panLang.TopAddr|panLang.BytesInWord=>true
| _=>false end.
Lemma scalar_eval {F}(s:state 64 F) e v:scalar_exp e=true ->eval s e=Some v ->exists w,v=ValWord w.
Proof.
destruct e;cbn [scalar_exp];intros S E;try discriminate S;cbn [eval] in E.
- injection E as <-;eexists;reflexivity.
- destruct s0;try discriminate S.
destruct(is_wf_shape _ _);[|discriminate E];destruct(eval s e)as[[[p]| |]|];try discriminate E.
cbn [ValWord mem_load mem_load_f] in E;destruct(classical_dec _);[|discriminate E].
destruct(memory s p)as[w];injection E as <-;exists w;reflexivity.
- destruct(eval s e)as[[[p]| |]|];try discriminate E;destruct(mem_load_32 _ _ _ _);[|discriminate E];injection E as <-;eexists;reflexivity.
- destruct(eval s e)as[[[p]| |]|];try discriminate E;destruct(mem_load_byte _ _ _ _);[|discriminate E];injection E as <-;eexists;reflexivity.
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(EVERY _ _);[|discriminate E];destruct(wordLang.word_op _ _);[|discriminate E];
injection E as <-;eexists;reflexivity.
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(EVERY _ _);[|discriminate E];destruct(pan_op _ _);[|discriminate E];
injection E as <-;eexists;reflexivity.
- destruct(eval s e1)as[[[p]| |]|];try discriminate E;destruct(eval s e2)as[[[q]| |]|];try discriminate E;injection E as <-;eexists;reflexivity.
- destruct(eval s e1)as[[[p]| |]|];try discriminate E;destruct(eval s e2)as[[[q]| |]|];try discriminate E;
destruct(wordLang.word_sh _ _ _);[|discriminate E];injection E as <-;eexists;reflexivity.
- injection E as <-;eexists;reflexivity.
- injection E as <-;eexists;reflexivity.
- injection E as <-;eexists;reflexivity.
Qed.
Definition ev_offset(e:exp 64):option(word 64):=match e with
| Op asm.Add[Var Global g;panLang.Const k]=>if bool_decide(g=strlit "ev") then Some k else None
| _=>None end.


Lemma ev_offset_eval {F}(s:state 64 F) e k ev dst:ev_offset e=Some k ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
eval s e=Some(ValWord dst) ->dst=(ev+n2w(w2n k))%w.
Proof.
intros O G E;destruct e;try discriminate O;destruct b;try discriminate O.
destruct l as[|e1[|e2[|]]];try discriminate O;destruct e1;try discriminate O;destruct v;try discriminate O;destruct e2;try discriminate O.
cbn [ev_offset] in O;destruct(bool_decide _)eqn:B;[|discriminate O];apply bool_decide_spec in B;subst m;injection O as <-.
rewrite(global_increment_eval s _ _ w G)in E;injection E as <-;rewrite n2w_w2n;reflexivity.
Qed.
(* A geometry site reached with ev placed writes inside the frame. *)


Section Sites.
Context {F:Type}.
(* The neutral-call placement with geometry sites discharged; only other writes remain. *)


(* The same geometry sites miss any address below scratchStart, such as bo+off. *)


End Sites.
End Qze7a.

Module Qze7b.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qze1 Qz17b.
Open Scope N_scope.
(* Locals whose every declaration in the guest (parameter, Dec or DecCall) has shape One. At
   every state of a guest run such a local, when bound, holds a single word: new bindings are
   checked against their declared shape, and Assign, Primitive, ShMemLoad, call returns and
   handlers keep the shape of the existing value (is_valid_value). *)
Definition is_one(sh:shape):bool:=match sh with One=>true|_=>false end.
Lemma is_one_spec sh:is_one sh=true ->sh=One.
Proof. destruct sh;[reflexivity|discriminate..]. Qed.
Fixpoint body_decls(p:prog 64):list(varname*shape):=match p with
| Dec v sh _ b=>(v,sh)::body_decls b
| DecCall v sh _ _ b=>(v,sh)::body_decls b
| Seq a b|If _ a b=>body_decls a++body_decls b
| While _ b=>body_decls b
| Call(Some(_,Some(_,(_,h))))_ _=>body_decls h
| _=>[] end.
Definition all_decls:list(varname*shape):=
List.concat(map(fun d=>fst(snd d)++body_decls(fst(snd(snd d))))(functions guestAst)).
Definition bad_names:list varname:=Eval vm_compute in
map fst(List.filter(fun d=>negb(is_one(snd d)))all_decls).
Definition word_name(x:varname):bool:=negb(existsb(fun n=>bool_decide(n=x))bad_names).
Definition decl_ok(v:varname)(sh:shape):bool:=negb(word_name v) || is_one sh.
Fixpoint decls_ok(p:prog 64):bool:=match p with
| Dec v sh _ b=>decl_ok v sh && decls_ok b
| DecCall v sh _ _ b=>decl_ok v sh && decls_ok b
| Seq a b|If _ a b=>decls_ok a && decls_ok b
| While _ b=>decls_ok b
| Call(Some(_,Some(_,(_,h))))_ _=>decls_ok h
| _=>true end.
Definition function_ok(d:funname*(list(varname*shape)*(prog 64*shape))):bool:=
decls_ok(fst(snd(snd d))) && forallb(fun ps=>decl_ok(fst ps)(snd ps))(fst(snd d)).
Example guest_functions_ok:forallb function_ok(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma decl_ok_one v sh:decl_ok v sh=true ->word_name v=true ->sh=One.
Proof. unfold decl_ok;intros D W;rewrite W in D;cbn in D;exact(is_one_spec _ D). Qed.
Lemma guest_table_in f d:FLOOKUP guest_table f=Some d ->In(f,d)(functions guestAst).
Proof.
unfold guest_table at 1;rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros E;injection E as ->;apply ALOOKUP_In in L;apply List.in_rev in L;exact L.
Qed.
Lemma guest_function_ok f d:FLOOKUP guest_table f=Some d ->function_ok(f,d)=true.
Proof.
intros L;pose proof guest_functions_ok as All;rewrite forallb_forall in All;exact(All _(guest_table_in f d L)).
Qed.
(* Map-level invariant. *)
Definition wl_map(m:fmap varname(v 64)):=forall x v,word_name x=true ->FLOOKUP m x=Some v ->shape_of v=One.
Definition word_locals {F}(s:state 64 F):=wl_map(locals s).
Lemma wl_empty:wl_map FEMPTY.
Proof. intros x v _ L;rewrite FLOOKUP_EMPTY in L;discriminate L. Qed.
Lemma wl_update m x v:wl_map m ->(word_name x=true ->shape_of v=One) ->wl_map(m |+ (x,v)).
Proof.
intros W S y w N L;rewrite FLOOKUP_UPDATE in L;destruct(decide(x=y))as[<-|_];[injection L as <-;exact(S N)|exact(W y w N L)].
Qed.
Lemma wl_valid m x v w:wl_map m ->FLOOKUP m x=Some w ->shape_of v=shape_of w ->wl_map(m |+ (x,v)).
Proof. intros W L S;apply(wl_update m x v W);intros N;rewrite S;exact(W x w N L). Qed.
Lemma wl_restore m x o:wl_map m ->(forall v,o=Some v ->word_name x=true ->shape_of v=One) ->wl_map(res_var m(x,o)).
Proof.
intros W O;destruct o as[v|];cbn [res_var].
- exact(wl_update m x v W(O v eq_refl)).
- intros y w N L;rewrite DOMSUB_FLOOKUP_THM in L;destruct(decide(x=y));[discriminate L|exact(W y w N L)].
Qed.
Lemma valid_local {F}(s:state 64 F) x v:is_valid_value s Local x v=true ->exists w,FLOOKUP(locals s)x=Some w /\shape_of v=shape_of w.
Proof.
unfold is_valid_value,lookup_kvar;destruct(FLOOKUP(locals s)x)as[w|];[|discriminate].
intros S;exists w;split;[reflexivity|exact(proj1(bool_decide_spec _)S)].
Qed.
Lemma zip_shapes(ps:list(varname*shape))(args:list(v 64)) x v:
LIST_REL(fun p a=>snd p=shape_of a)ps args ->In(x,v)(ZIP(MAP fst ps,args)) ->In(x,shape_of v)ps.
Proof.
revert args;induction ps as[|[y sh]ps IH];intros args R I;inversion R;subst;[destruct I|].
cbn [MAP ZIP] in I;destruct I as[E|I];[injection E as <- <-;left;cbn in *;subst;reflexivity|right;exact(IH _ H3 I)].
Qed.
Lemma entry_word_locals {F}(s:state 64 F) f vs b ls rt:code s=guest_table ->
lookup_code(code s)f vs=Some(b,(ls,rt)) ->wl_map ls /\decls_ok b=true.
Proof.
intros C L;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f)as[[ps[body r]]|]eqn:T;[|discriminate L].
destruct(_ && _)%bool eqn:Good in L;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in Good as(_ & Shapes);apply bool_decide_spec in Shapes.
pose proof(guest_function_ok f _ T)as Ok;unfold function_ok in Ok;cbn [fst snd] in Ok.
apply Bool.andb_true_iff in Ok as(Body & Params);split;[|exact Body].
intros x v N Lk;rewrite FLOOKUP_FUPDATE_LIST,FLOOKUP_EMPTY in Lk;destruct(ALOOKUP _ x)as[w|]eqn:A;[injection Lk as ->|discriminate Lk].
apply ALOOKUP_In in A;apply List.in_rev in A.
pose proof(zip_shapes ps vs x v Shapes A)as In_.
rewrite forallb_forall in Params;exact(decl_ok_one _ _(Params _ In_)N).
Qed.
Local Opaque evaluate guest_table.
Lemma child_decls_ok {F} p(s:state 64 F) q u:child_run p s q u ->code s=guest_table ->decls_ok p=true ->decls_ok q=true.
Proof.
intros Step C Q;destruct Step;cbn [decls_ok] in Q;repeat match type of Q with(_ && _)%bool=true=>apply Bool.andb_true_iff in Q as[? Q]end;
try assumption;try(destruct(negb _);assumption);
try match goal with H:entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & _ & L & _);exact(proj2(entry_word_locals _ _ vs _ _ _ C L))end.
Qed.
Ltac wl_close W:=first[exact W|exact wl_empty|
(unfold word_locals;cbn [set_ffi set_kvar set_var set_locals locals set_memory set_globals set_global dec_clock set_clock empty_locals];
apply wl_update;[exact W|intros;reflexivity])].
Lemma run_word_locals {F}(x:prog 64*state 64 F):code(snd x)=guest_table ->decls_ok(fst x)=true ->word_locals(snd x) ->
forall r t,evaluate x=(r,t) ->word_locals t.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn [fst snd];intros Cs Q W r t E.
assert(Desc:forall q u,child_run p st q u ->word_locals u ->forall rr v,evaluate(q,u)=(rr,v) ->word_locals v).
{ intros q u Step Wu;exact(IH(q,u)(child_decreases _ _ _ _ Step)
(path_code _ _ Cs _ _(reached_child _ _ _ _ _ _(reached_root p st)Step))(child_decls_ok _ _ _ _ Step Cs Q)Wu). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- <-;exact W.
- (* Dec *) cbn [decls_ok] in Q;apply Bool.andb_true_iff in Q as(D & _).
destruct(eval st e)as[val|]eqn:V;[|injection E as <- <-;exact W].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as <- <-;exact W].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-.
assert(Wd:word_locals(set_var x val st)).
{ apply(wl_update(locals st)x val W);intros N;rewrite <-S;exact(decl_ok_one _ _ D N). }
pose proof(Desc _ _(dec_run _ _ _ _ _ _ V S)Wd _ _ B)as Du.
apply(wl_restore(locals u)x _ Du);intros w L N;exact(W x w N L).
- (* Assign *) destruct(eval st e)as[val|];[|injection E as <- <-;exact W].
destruct(is_valid_value _ _ _ _)eqn:Valid;[|injection E as <- <-;exact W];injection E as <- <-.
destruct vk;[|exact W].
destruct(valid_local _ _ _ Valid)as(w & L & Sh);exact(wl_valid _ _ _ _ W L Sh).
- (* Primitive *) destruct(OPT_MMAP _ _);[|injection E as <- <-;exact W].
destruct(pan_primop _ _)as[val|];[|injection E as <- <-;exact W].
destruct(is_valid_value _ _ _ _)eqn:Valid;[|injection E as <- <-;exact W];injection E as <- <-.
destruct(valid_local _ _ _ Valid)as(w & L & Sh);exact(wl_valid _ _ _ _ W L Sh).
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;exact W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;exact W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;exact W.
- (* Seq *) destruct(evaluate(p1,st))as[o u]eqn:L;pose proof(Desc _ _(seq_left_run p1 p2 st)W _ _ L)as D.
destruct o;[injection E as <- <-;exact D|exact(Desc _ _(seq_right_run _ _ _ _ L)D _ _ E)].
- (* If *) destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;exact W].
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);exact(Desc _ _ Step W _ _ E).
- (* While *) destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;exact W].
destruct(negb _)eqn:Z;[|injection E as <- <-;exact W].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[injection E as <- <-;exact wl_empty|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
pose proof(Desc _ _(while_body_run _ _ _ _ G Nz C)W _ _ B)as D.
destruct o as[[]|];try solve[injection E as <- <-;exact D].
all:refine(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B _)D _ _ E);auto.
- injection E as <- <-;exact W.
- injection E as <- <-;exact W.
- (* Call *) destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;exact W].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;exact W].
destruct(clock st=?0)eqn:C;[injection E as <- <-;exact wl_empty|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls sh)by(exists vs;auto).
pose proof(proj1(entry_word_locals st f vs b ls sh Cs L))as We.
destruct(evaluate(b,_))as[o1 u]eqn:B;pose proof(Desc _ _(called_run o _ _ _ _ _ _ Entry)We _ _ B)as D.
destruct o1 as[[| | | |val|tag exn|event]|];try solve[injection E as <- <-;first[exact D|exact wl_empty]].
+ destruct(negb _)in E;[injection E as <- <-;exact D|].
destruct o as[[[[k name]|]handler]|];try solve[injection E as <- <-;first[exact D|exact wl_empty|exact W]].
destruct(is_valid_value _ _ _ _)eqn:Valid in E;injection E as <- <-;[|exact D].
destruct k;[|exact W].
destruct(valid_local _ _ _ Valid)as(w & Lw & Sh);exact(wl_valid _ _ _ _ W Lw Sh).
+ destruct o as[[dst[[label[binding body]]|]]|];try solve[injection E as <- <-;exact wl_empty].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;exact wl_empty].
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|injection E as <- <-;exact D].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- <-;exact D].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
destruct(valid_local _ _ _ V)as(w & Lw & Shw).
exact(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)(wl_valid _ _ _ _ W Lw Shw)_ _ E).
- (* DecCall *) cbn [decls_ok] in Q;apply Bool.andb_true_iff in Q as(Dk & _).
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;exact W].
destruct(lookup_code _ _ _)as[[b[ls rsh]]|]eqn:L;[|injection E as <- <-;exact W].
destruct(clock st=?0)eqn:C;[injection E as <- <-;exact wl_empty|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls rsh)by(exists vs;auto).
pose proof(proj1(entry_word_locals st f vs b ls rsh Cs L))as We.
destruct(evaluate(b,_))as[o u]eqn:B;pose proof(Desc _ _(bound_run _ _ _ _ _ _ _ _ _ Entry)We _ _ B)as D.
destruct o as[[| | | |val| |]|];try solve[injection E as <- <-;first[exact D|exact wl_empty]].
destruct(_ && _)%bool eqn:Shp;[|injection E as <- <-;exact D];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
assert(Wk:word_locals(set_var x val(set_locals(locals st)u))).
{ apply(wl_update(locals st)x val W);intros N;rewrite S;exact(decl_ok_one _ _ Dk N). }
pose proof(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)Wk _ _ Tail)as Dz.
apply(wl_restore(locals z)x _ Dz);intros w Lw N;exact(W x w N Lw).
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;wl_close W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;wl_close W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;wl_close W.
- (* ShMemLoad *) destruct vk;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;
try(unfold sh_mem_load in E);repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;
injection E as <- <-;wl_close W.
- unfold sh_mem_store in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;wl_close W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;wl_close W.
- injection E as <- <-;exact W.
Qed.
(* Every state reached from a word-local state inside guest code is word-local. *)
Theorem reached_word_locals {F} root(start:state 64 F) p s:code start=guest_table ->decls_ok root=true ->word_locals start ->
reached root start p s ->word_locals s /\decls_ok p=true.
Proof.
intros C Q W Path;induction Path as[|p s q u Path IH Step];[exact(conj W Q)|].
destruct IH as(Ws & Qp);pose proof(path_code _ _ C _ _ Path)as Cs;split;[|exact(child_decls_ok _ _ _ _ Step Cs Qp)].
destruct Step.
- cbn [decls_ok] in Qp;apply Bool.andb_true_iff in Qp as(D & _).
apply(wl_update(locals s)x val Ws);intros N;rewrite <-H0;exact(decl_ok_one _ _ D N).
- exact Ws.
- cbn [decls_ok] in Qp;apply Bool.andb_true_iff in Qp as(Q1 & _);exact(run_word_locals(p,s)Cs Q1 Ws _ _ H).
- exact Ws.
- destruct H as(vs & _ & L & _);exact(proj1(entry_word_locals s _ vs body ls rt Cs L)).
- destruct H as(vs & _ & L & _);exact(proj1(entry_word_locals s _ vs body ls rt Cs L)).
- exact Ws.
- exact(run_word_locals(p,dec_clock s)Cs Qp Ws _ _ H2).
- destruct(valid_local _ _ _ H3)as(w & Lw & Sh);exact(wl_valid _ _ _ _ Ws Lw Sh).
- cbn [decls_ok] in Qp;apply Bool.andb_true_iff in Qp as(D & _).
apply(wl_update(locals s)key val Ws);intros N;rewrite H1;exact(decl_ok_one _ _ D N).
Qed.
(* A word-named local evaluates to a single word. *)
Lemma word_local_eval {F}(s:state 64 F) x v:word_locals s ->word_name x=true ->eval s(Var Local x)=Some v ->exists w,v=Val w.
Proof.
intros W N E;cbn [eval] in E;pose proof(W x v N E)as S.
destruct v as[w| |];[exists w;reflexivity|discriminate S..].
Qed.
End Qze7b.

Module Qze7c.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import Qz5 Qz81 Qz17a Qze1 Qz17b Qz17c Qze74 Qze3 Qz4a Qzd4 Qzde Qze76 Qze77 Qze78 Qze7a Qze7b.
Open Scope N_scope.
Open Scope N_scope.
(* Geometry sites widened to stored values that are word-named locals, which hold single
   words at every reached state (LocalWordShapes). *)
Definition word_value(e:exp 64):bool:=scalar_exp e || match e with Var Local x=>word_name x | _=>false end.


Lemma word_value_length {F}(u:state 64 F) e v:word_locals u ->word_value e=true ->eval u e=Some v ->length(flatten v)=1%nat.
Proof.
intros W Wv E;unfold word_value in Wv;apply Bool.orb_true_iff in Wv as[S|L].
- destruct(scalar_eval u e v S E)as(w & ->);reflexivity.
- destruct e as[| [] x| | | | | | | | | | | | | | ];try discriminate L.
destruct(word_local_eval u x v W L E)as(w & ->);reflexivity.
Qed.


Section Sites.
Context {F:Type}.






End Sites.
End Qze7c.

Module Qze7d.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import Qz5 Qz81 Qz17a Qze1 Qz17b Qz17c Qze74 Qze3 Qz4a Qzd4 Qzde Qze76 Qze77 Qze78 Qze7a Qze7b Qze79 Qze7c.
Open Scope N_scope.
(* Size-bounded locals. A name whose declared shapes are all struct-free has a bound: the
   largest declared size. By the generic local-shape invariant, the value it holds at any
   reached state flattens to at most that many words. A Store(ev+k) of such a local, with
   k+8*bound <= 280, stays inside the frame. *)
Definition nil_shape(sh:shape):bool:=is_wf_shape([]:list(stcname*struct_info))sh.
Definition nonwf_names:list varname:=Eval vm_compute in
map fst(List.filter(fun d=>negb(nil_shape(snd d)))Qze79.all_decls).
Fixpoint add_bound(x:varname)(n:N)(t:list(varname*N)):list(varname*N):=match t with
| []=>[(x,n)] | (y,m)::r=>if bool_decide(y=x) then (y,N.max m n)::r else (y,m)::add_bound x n r end.
Definition bound_table:list(varname*N):=Eval vm_compute in
List.fold_left(fun t d=>add_bound(fst d)(size_of_shape(snd d))t)Qze79.all_decls [].
Definition name_bound(x:varname):option N:=
if existsb(fun n=>bool_decide(n=x))nonwf_names then None else
match List.find(fun p=>bool_decide(fst p=x))bound_table with Some(_,n)=>Some n | None=>None end.
Definition size_good(x:varname)(sh:shape):bool:=match name_bound x with
| None=>true | Some b=>nil_shape sh && (size_of_shape sh<=?b) end.
Example guest_sizes_good:forallb(function_good size_good)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma LENGTH_length {A}(l:list A):LENGTH l=N.of_nat(length l).
Proof. induction l as[|x l IH];[reflexivity|cbn [LENGTH length];rewrite IH;lia]. Qed.
Lemma bounded_local_length {F}(s:state 64 F) x b v:good_locals size_good s ->name_bound x=Some b ->
eval s(Var Local x)=Some v ->N.of_nat(length(flatten v))<=b.
Proof.
intros W B E;cbn [eval] in E;pose proof(W x v E)as G;unfold size_good in G;rewrite B in G.
apply Bool.andb_true_iff in G as(Wf & Le);apply N.leb_le in Le.
rewrite <-LENGTH_length,(length_flatten_eq_size_of_shape v Wf);exact Le.
Qed.
Definition value_bound(e:exp 64):option N:=if scalar_exp e then Some 1 else
match e with Var Local x=>name_bound x | _=>None end.


Lemma value_bound_length {F}(u:state 64 F) e n v:good_locals size_good u ->value_bound e=Some n ->eval u e=Some v ->
N.of_nat(length(flatten v))<=n.
Proof.
unfold value_bound;intros W B E;destruct(scalar_exp e)eqn:S.
- injection B as <-;destruct(scalar_eval u e v S E)as(w & ->);cbn;lia.
- destruct e as[| [] x| | | | | | | | | | | | | | ];try discriminate B;exact(bounded_local_length u x n v W B E).
Qed.


Section Sites.
Context {F:Type}.


(* Frame placement through a neutral call: every store that is a sized ev site is discharged. *)




End Sites.
End Qze7d.

Module Qze7e.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import Qz5 Qz81 Qz17a Qze1 Qz17b Qz17c Qze74 Qze3 Qz4a Qzd4 Qzde Qze76 Qze77 Qze78 Qze7a Qze7b Qze79 Qze7c Qze7d Qz2c2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
(* The last ev-relative stores: struct fields of bounded locals (RField i x) and the word
   global evm_empty, whose shape is kept along every reached path. *)
Lemma reached_global_shape {F} root(start:state 64 F) p s n v0:reached root start p s ->FLOOKUP(globals start)n=Some v0 ->
exists v,FLOOKUP(globals s)n=Some v /\shape_of v=shape_of v0.
Proof.
intros Path G;induction Path as[|p s q u Path IH Step];[exists v0;split;[exact G|reflexivity]|].
destruct IH as(v & Gs & Sv);destruct Step;
try solve[exists v;split;[exact Gs|exact Sv]].
- destruct(evaluate_global_shape_invariant _ _ _ _ _ _(conj H Gs))as(w0 & Gw & Sw);exists w0;split;[exact Gw|congruence].
- destruct(evaluate_global_shape_invariant _ _ _ _ _ _(conj H2 Gs))as(w0 & Gw & Sw);exists w0;split;[exact Gw|congruence].
- destruct(evaluate_global_shape_invariant _ _ _ _ _ _(conj H0 Gs))as(w0 & Gw & Sw);exists w0;split;[exact Gw|congruence].
- destruct(evaluate_global_shape_invariant _ _ _ _ _ _(conj H0 Gs))as(w0 & Gw & Sw);exists w0;split;[exact Gw|congruence].
Qed.
Lemma nth_flatten_length(vs:list(v 64)) k d:(k<length vs)%nat ->
(length(flatten(nth k vs d))<=length(List.concat(List.map flatten vs)))%nat.
Proof.
revert k;induction vs as[|x vs IH];intros k K;cbn in K;[lia|].
cbn [List.map List.concat];rewrite List.length_app;destruct k as[|k];cbn [nth];[lia|].
specialize(IH k ltac:(lia));lia.
Qed.
Lemma field_local_length {F}(s:state 64 F) x i b v:good_locals size_good s ->name_bound x=Some b ->
eval s(RField i(Var Local x))=Some v ->N.of_nat(length(flatten v))<=b.
Proof.
intros W B E;cbn [eval] in E;destruct(FLOOKUP(locals s)x)as[[w|vs|nm fl]|]eqn:L;try discriminate E.
destruct(i<?LENGTH vs)eqn:I;[|discriminate E];injection E as <-;apply N.ltb_lt in I.
assert(Whole:N.of_nat(length(flatten(RStruct vs)))<=b)by(apply(bounded_local_length s x b _ W B);cbn [eval];exact L).
rewrite LENGTH_length in I;rewrite(EL_nth i vs ltac:(rewrite LENGTH_length;exact I)).
cbn [flatten] in Whole;pose proof(nth_flatten_length vs(N.to_nat i)ARB ltac:(lia))as Le;lia.
Qed.
Definition full_bound(e:exp 64):option N:=match value_bound e with Some n=>Some n | None=>
match e with RField _(Var Local x)=>name_bound x
| Var Global g=>if bool_decide(g=strlit "evm_empty") then Some 1 else None | _=>None end end.
Definition full_site(dst value:exp 64):bool:=match ev_offset dst,full_bound value with
| Some k,Some n=>w2n k+8*n<=?280 | _,_=>false end.
Definition empty_shaped {F}(u:state 64 F):=exists v,FLOOKUP(globals u)(strlit "evm_empty")=Some v /\shape_of v=One.
Lemma full_bound_length {F}(u:state 64 F) e n v:good_locals size_good u ->empty_shaped u ->full_bound e=Some n ->eval u e=Some v ->
N.of_nat(length(flatten v))<=n.
Proof.
unfold full_bound;intros W Em B E;destruct(value_bound e)eqn:Vb.
- injection B as <-;exact(value_bound_length u e _ v W Vb E).
- destruct e as[| [] x| | i e| | | | | | | | | | | | ];try discriminate B.
+ destruct(bool_decide _)eqn:G;[apply bool_decide_spec in G;subst x|discriminate B];injection B as <-.
destruct Em as(w & Gw & Sw);cbn [eval] in E;rewrite Gw in E;injection E as ->.
destruct v as[l| |];try discriminate Sw;cbn;lia.
+ destruct e as[| [] x| | | | | | | | | | | | | | ];try discriminate B;exact(field_local_length u x i n v W B E).
Qed.


Section Sites.
Context {F:Type}.


(* Frame placement through a neutral call with every full ev site discharged. *)




End Sites.
End Qze7e.

Module Qze7f.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import Qz5 Qz81 Qz17a Qze1 Qz17b Qz17c Qze74 Qze3 Qz4a Qzd4 Qzde Qze76 Qze77 Qze78 Qze7a Qze7b Qze79 Qze7c Qze7d Qz2c2 Qze7e Qz31e.
Open Scope N_scope.
(* The residual store obligation of the joint induction, stated over a whole run from root:
   every reached Store that is not a full ev site, and every StoreByte, misses the stack
   cells of the ev and cur_cont current at that store, whenever those form a frame. It
   mentions only globals and frame geometry, not the memory chain, so it does not presuppose
   the placement being proved. *)
Definition residual_stores {F} root(start:state 64 F):=
(forall dst_e val_e u dst v rec ev,reached root start(panLang.Store dst_e val_e)u ->full_site dst_e val_e=false ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->
forall a,stack_cells rec ev a ->misses_words a dst(flatten v)) /\
(forall dst_e val_e u dst rec ev,reached root start(StoreByte dst_e val_e)u ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->forall a,stack_cells rec ev a ->a<>byte_align dst).
(* A neutral call reached inside such a run keeps the placement. *)


(* The reached lift for a call site reached from root. *)
Lemma call_lift {F} root(start st:state 64 F) p f args pc ls sh:reached root start p st ->calls_here p f args ->
Qz81.entry_call st f args pc ls sh ->forall q w,reached pc(set_locals ls(dec_clock st))q w ->reached root start q w.
Proof.
intros At Here Entry q w Path.
assert(Step:child_run p st pc(set_locals ls(dec_clock st))).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]. }
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _ At Step)Path).
Qed.
End Qze7f.
