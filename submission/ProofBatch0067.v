From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0005 ProofBatch0030 ProofBatch0023 ProofBatch0012 ProofBatch0042 ProofBatch0006 ProofBatch0013 ProofBatch0014 ProofBatch0016 ProofBatch0015 ProofBatch0038 ProofBatch0037 ProofBatch0034 ProofBatch0028 ProofBatch0043 ProofBatch0009 ProofBatch0046 ProofBatch0022 ProofBatch0024 ProofBatch0025 ProofBatch0026 ProofBatch0018 ProofBatch0035 ProofBatch0044 ProofBatch0011 ProofBatch0001 ProofBatch0029 ProofBatch0045 ProofBatch0047 ProofBatch0060 ProofBatch0003 ProofBatch0051 ProofBatch0039 ProofBatch0057 ProofBatch0036 ProofBatch0059 ProofBatch0019 ProofBatch0052 ProofBatch0061 ProofBatch0053 ProofBatch0056 ProofBatch0054 ProofBatch0049 ProofBatch0050 ProofBatch0040 ProofBatch0055 ProofBatch0027 ProofBatch0007 ProofBatch0041 ProofBatch0063 ProofBatch0066 ProofBatch0058 ProofBatch0010 ProofBatch0062 ProofBatch0033 ProofBatch0020 ProofBatch0008 ProofBatch0065.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.coretypes Require option.

Module QSt.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.

Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV Qad.
Import QjG Qg9 Qie Qac.
Import QcH Qft QhO QaP.
Import Qg5 Qe9 QeQ.
Import alignment.
Import Qj9 Qg4 QdT.
Import QjO.
Import Qkg Qeb Qgi.

Import QiN QjN.

Import Qki Qkj.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjQ Qei Qam Qe8.
Import QcT Qdt QaD QbI.
Import QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP QY.
Import Qg7 QQ0 QQG.
Import Qjz QDo.
Import QWQ.

Import Qjb Qeb Qb9.


Import Qnm Qbx.
Import Qdu QaA.
Import QlX QQ9 Qq5.
Local Abbreviation optional_tail:=(after_account_mark(function_body guestFn_get_account_optional)).
Local Abbreviation pre:=(function_body guestFn_get_pre_state_account_optional).
Import Qj3 Qao.
Import Qb7 QaL.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Import QdL Qdj.
Local Abbreviation storage_get := (function_body guestFn_get_pre_tx_storage).
Definition after_storage_mark := match storage_get with DecCall _ _ _ _ (Seq _ (Seq _ q)) => q | _ => Skip end.
Lemma storage_lookup_return_frame {F}(s t:state 64 F) v:code s=guest_table ->
evaluate(function_body guestFn_stor_lookup,s)=(Some(panSem.Return v),t) ->state_frame t=state_frame s.
Proof.
intros C Run;set (p:=function_body guestFn_stor_lookup) in *.
refine(checked_normal_frame_control p s (fun st=>st=state_frame s) C (fun _=>false)
(fun f=>bool_decide(f=strlit "htab_get")) _ ltac:(intros q H;discriminate H) p eq_refl s t _ (reached_root _ _) Run I eq_refl).
intros f vs q ls rt H L entry finish r At E Initial;apply bool_decide_spec in H;subst f.
lookup_merge_table_body L (function_body guestFn_htab_get).
rewrite(get_return_frame entry finish r (path_code _ _ C _ _ At) E);exact Initial.
Qed.
Theorem storage_lookup_frame_reached_read {F} root (start s t:state 64 F) addr val:
reached root start storage_get s ->code s=guest_table ->has_word s(strlit "addr")addr ->
evaluate(storage_get,s)=(Some(panSem.Return val),t) ->
state_frame t=state_frame s \/exists en fin before last rv,
reached root start (function_body guestFn_record_pre_state_read) en /\state_frame en=state_frame s /\has_word en(strlit "addr")addr /\
evaluate(function_body guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
state_frame before=state_frame fin /\has_word before(strlit "addr")addr /\
reached root start after_storage_mark before /\evaluate(after_storage_mark,before)=(Some(panSem.Return val),last) /\state_frame t=state_frame last.
Proof.
intros At C Key Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & p & ls & rt & v & mid & last & A & L & Get & Tail & ->).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ At Run)as(vs1 & b1 & ls1 & rt1 & v1 & mid1 & last1 & A1 & L1 & ReachEntry & Get1 & Post & Tail1).
rewrite A in A1;injection A1 as <-;rewrite L in L1;injection L1 as <- <- <-;rewrite Get in Get1;injection Get1 as <- <-.
assert(D:FLOOKUP guest_table(strlit "stor_lookup")=Some([(strlit "outer",One);(strlit "addr",One);(strlit "key",One)],(function_body guestFn_stor_lookup,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(storage_lookup_return_frame st mid v C Get)as Frame end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(K:has_word after(strlit "addr")addr)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
change(evaluate(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "v")))(Const(n2w 0)))(panLang.Return(panLang.Load (Comb[One;One;One;One])(RField 1(Var Local(strlit "v")))))Skip)(Seq record_call after_storage_mark),after)=(Some(panSem.Return val),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval after (Cmp NotEqual(RField 0(Var Local(strlit "v")))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Zero in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval after _)as[x|]in Tail;try discriminate Tail;destruct(_ <=? 32)in Tail;try discriminate Tail;injection Tail as _ <-;left;exact Frame.
- change(evaluate(Seq record_call after_storage_mark,after)=(Some(panSem.Return val),last))in Tail.
destruct(returning_sequence record_call _ _ _ _ eq_refl Tail)as(before & Mark & End).
assert(SeqVisit:reached root start (Seq record_call after_storage_mark) after).
{ eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Zero;reflexivity]. }
assert(Visit:reached root start after_storage_mark before)by(eapply reached_child;[exact SeqVisit|apply seq_right_run;exact Mark]).
destruct(returning_local_call after before None _ _ Mark)as(pc & l & sh & rv & fin & (vs' & Args & Lookup & Tick) & Body & Exit & Loc).
assert(Enter:QJ.entry_call after (strlit "record_pre_state_read") [Var Local(strlit "addr")] pc l sh)by(exists vs';auto).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(function_body guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
assert(Ca:code after=guest_table)by(change(code mid=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
unfold lookup_code in Lookup;rewrite Ca,Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?en)=_=>right;exists en,fin,before,last,rv end.
split;[eapply reached_child;[eapply reached_child;[exact SeqVisit|apply seq_left_run]|eapply called_run;exact Enter]|].
split;[exact Frame|split;[reflexivity|split;[exact Body|split;[exact Exit|split;[unfold has_word;rewrite Loc;exact K|auto]]]]].
Qed.
End QSt.

Module Qanf.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO QEP QaB QY.
Import Q0X Qbp Qao.
Import QcX Qaj.
Import Qax.
Import Qg9 Qid QSt.
Definition storage_reader_names:=Eval vm_compute in grow_preparation 18 [strlit "ws_get_storage"].
Definition storage_reader f:=negb(bool_decide(f=strlit "htab_set")) && existsb(fun k=>bool_decide(f=k))storage_reader_names.
Definition cache_free_body:=excludes_site setter_header storage_reader.
Definition cache_body:=function_body guestFn_ws_storage_trie.
Definition cache_call_check(d:funname*(list(varname*shape)*(prog 64*shape))):=bool_decide(fst d=strlit "ws_storage_trie")||excluded_entry setter_header storage_reader d.
Example closed_cache_call_check:forallb cache_call_check(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example cache_decl:FLOOKUP guest_table(strlit "ws_storage_trie")=Some([(strlit "root",One)],(cache_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma cache_table_entry fs f ps b sh:FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(b,sh)) ->forallb cache_call_check fs=true ->
f<>strlit "ws_storage_trie" ->storage_reader f=true ->cache_free_body b=true.
Proof.
intros L T N A;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(ALOOKUP _ _) as [v|] eqn:V;[|discriminate L];injection L as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;rewrite forallb_forall in T;specialize(T _ V).
unfold cache_call_check,excluded_entry in T;cbn [fst snd] in T;rewrite A in T;destruct(bool_decide _) eqn:B;[apply bool_decide_spec in B;contradiction|exact T].
Qed.
Local Opaque guestAst.
Lemma enter_cache_or_safe {F}(s:state 64 F) f args b ls rt:code s=guest_table ->QJ.entry_call s f args b ls rt ->storage_reader f=true ->cache_free_body b=true \/b=cache_body.
Proof.
intros C (vs & _ & L & _) A;destruct(decide(f=strlit "ws_storage_trie")) as [->|N];[right;exact(mapped_body _ _ _ _ _ _ _ _ _ C cache_decl L)|left].
unfold lookup_code in L;rewrite C in L;destruct(FLOOKUP guest_table f) as [[ps [q sh]]|] eqn:D;[|discriminate L];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(cache_table_entry _ _ _ _ _ D closed_cache_call_check N A).
Qed.
Lemma cache_path_step {F} p (s:state 64 F) q u:code s=guest_table ->child_run p s q u ->cache_free_body p=true ->cache_free_body q=true \/q=cache_body.
Proof.
intros C Step;destruct Step;unfold cache_free_body;cbn [excludes_site];intros Q;try solve[left;exact Q];apply andb_true_iff in Q as [_ Q];try solve[left;exact Q].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;destruct(negb _);tauto.
- apply(enter_cache_or_safe _ _ _ _ _ _ C H);destruct kind as [[dst [[tag [k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
- apply(enter_cache_or_safe _ _ _ _ _ _ C H);apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.
Theorem storage_cache_dominates_setter {F}(start s:state 64 F):code start=guest_table ->
reached after_storage_mark start (function_body guestFn_htab_set) s ->exists en,reached after_storage_mark start cache_body en /\reached cache_body en (function_body guestFn_htab_set) s.
Proof.
intros C R;assert(All:forall p u,reached after_storage_mark start p u ->cache_free_body p=true \/exists en,reached after_storage_mark start cache_body en /\reached cache_body en p u).
{ intros p u Site;induction Site;[left;reflexivity|].
destruct IHSite as [Safe|(en & At & Within)].
- destruct(cache_path_step _ _ _ _ (path_code _ _ C _ _ Site) H Safe) as [S| ->];[left;exact S|right;eexists;split;[eapply reached_child;eassumption|apply reached_root]].
- right;exists en;split;[exact At|eapply reached_child;eassumption]. }
destruct(All _ _ R) as [Bad|Ok];[discriminate Bad|exact Ok].
Qed.
End Qanf.

Module QbcW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qie Qid Qcy QN QT QJ Qaf Qax QzK QU Qaa QY Qbc.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_merge_tx_into_block).


Definition merge_helpers:=Eval vm_compute in grow_preparation 18 [strlit "htab_union_into";strlit "htab_new";strlit "htab_get";strlit "htab_item";strlit "htab_set"].
Definition merge_helper f:=existsb(fun k=>bool_decide(f=k))merge_helpers.
Definition after_outer:=match declaration_named(strlit "bouter")body with Some(Dec _ _ _ q)=>q|_=>Skip end.
End QbcW.

Module QZJ.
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
Import QN QT QU Qcy Qfo QZ QaI QaU QaA Qau QaC QmI Qa9 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition remove_last:=Op Sub [loc "n";Const(n2w 1)].
Definition remove_slot i:=Op Add[loc "p";Panop Mul[i;loc "esz"]].
Definition shuffle_last:=If(Cmp NotEqual(loc "i")remove_last)
(copy_call(remove_slot(loc "i"))(remove_slot remove_last)(loc "esz")) Skip.
Definition shorten_list:=Store(Op Add[loc "l";Const(n2w 8)])remove_last.
Definition remove_match:=Seq shuffle_last(Seq shorten_list(panLang.Return(Const(n2w 0)))).
Lemma shuffle_last_frame {F}(s t:state 64 F) data i n width:
code s=guest_table ->has_word s(strlit "p")data ->has_word s(strlit "i")(n2w i) ->has_word s(strlit "esz")(n2w width) ->
i<n ->0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
evaluate(shuffle_last,s)=(None,t) ->
locals t=locals s /\unchanged_around_bytes s t (w2n data)(n*width).
Proof.
intros C P I W Less Pos Small Fit E.
unfold shuffle_last in E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E.
destruct(eval s(Cmp NotEqual(loc "i")remove_last))as[[[test]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[|rewrite(evaluate_eqn Skip)in E;injection E as <-;split;[reflexivity|intros a _;reflexivity]].
assert(D:eval s(remove_slot(loc "i"))=Some(ValWord(data+n2w(i*width))%w)).
{ unfold remove_slot;cbn [eval extra.OPT_MMAP loc];rewrite P,I,W.
change(Some(ValWord(data+((n2w i*n2w width)+n2w 0))%w)=Some(ValWord(data+n2w(i*width))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
assert(End:(i+1)*width<=n*width)by(apply N.mul_le_mono_r;lia).
assert(Addr:w2n(data+n2w(i*width))%w=w2n data+i*width)by(apply frame_slot_offset;nia).
destruct(copy_call_range s t (remove_slot(loc "i")) (remove_slot remove_last) (loc "esz") _ width C D W Small ltac:(rewrite Addr;nia) E)as(L & Writes).
split;[exact L|intros a [Before|After];apply Writes;rewrite Addr;[left|right];nia].
Qed.
Theorem remove_match_frame {F}(s t:state 64 F) l data i n width ret:
code s=guest_table ->has_word s(strlit "l")l ->has_word s(strlit "p")data ->has_word s(strlit "i")(n2w i) ->
has_word s(strlit "n")(n2w n) ->has_word s(strlit "esz")(n2w width) ->
i<n ->0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
evaluate(remove_match,s)=(Some(panSem.Return ret),t) ->
forall a,a<>(l+n2w 8)%w ->(w2n a+8<=w2n data \/w2n data+n*width<=w2n a) ->memory t a=memory s a.
Proof.
intros C L P I Nn W Less Pos Small Fit E a NotHeader Outside.
destruct(returning_sequence shuffle_last _ s t ret eq_refl E)as(u & Move & Tail).
destruct(shuffle_last_frame s u data i n width C P I W Less Pos Small Fit Move)as(Loc & Frame).
destruct(returning_sequence shorten_list _ u t ret eq_refl Tail)as(z & Store & Exit).
pose proof(return_state _ _ _ _ Exit)as ->.
assert(A:eval u(Op Add[loc "l";Const(n2w 8)])=Some(ValWord(l+n2w 8)%w)).
{ cbn [eval extra.OPT_MMAP loc];rewrite Loc,L;reflexivity. }
assert(V:eval u remove_last=Some(ValWord(n2w n-n2w 1)%w)).
{ unfold remove_last;cbn [eval extra.OPT_MMAP loc];rewrite Loc,Nn;reflexivity. }
destruct(stored_word u z _ _ _ _ A V Store)as(_ & _ & Other).
change(memory z a=memory s a);rewrite Other by exact NotHeader;exact(Frame a Outside).
Qed.
End QZJ.

Module QYv.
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
Import QN QT QU Qcy Qfo QZ QaI QaU QaA Qau QaC QmI Qa9 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZJ Qcu QfP QaZ.
Definition row_matches:=Cmp Equal(panLang.Load One(remove_slot(loc "i")))(loc "idx").
Definition remove_step:=Seq(If row_matches remove_match Skip)(Assign Local(strlit "i")(increment(strlit "i")(n2w 1))).
Definition remove_guard:=Cmp Less(loc "i")(loc "n").
Lemma remove_match_exit {F}(s t:state 64 F) r:evaluate(remove_match,s)=(r,t) ->
match r with None|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
unfold remove_match;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(shuffle_last,s))as[[z|]u]eqn:A.
- intros [= <- <-];pose proof(falls_through_sound shuffle_last eq_refl _ _ _ A)as E;destruct z;simpl in *;auto.
- rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(shorten_list,u))as[[z|]v]eqn:B.
+ intros [= <- <-];pose proof(falls_through_sound shorten_list eq_refl _ _ _ B)as E;destruct z;simpl in *;auto.
+ rewrite evaluate_eqn;cbn [evaluate_body];intros[= <- <-];exact I.
Qed.
Lemma remove_step_cases {F}(s t:state 64 F)i r:has_word s(strlit "i")(n2w i) ->evaluate(remove_step,s)=(r,t) ->
match r with None=>t=set_var(strlit "i")(ValWord(n2w(i+1)))s
|Some(panSem.Return rv)=>evaluate(remove_match,s)=(Some(panSem.Return rv),t)
|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
intros Id E;unfold remove_step in E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn [evaluate_body]in E.
destruct(eval s row_matches)as[[[w]| | ]|]in E;try solve[injection E as <- <-;exact I].
destruct(negb _)in E.
- destruct(evaluate(remove_match,s))as[[res|]u]eqn:R in E;[|contradiction(remove_match_exit _ _ _ R)].
injection E as <- <-;pose proof(remove_match_exit _ _ _ R)as X;destruct res;cbn in *;auto.
- rewrite(evaluate_eqn Skip)in E;cbn in E.
rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite(increment_eval _ _ _ _ Id)in E.
destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;[rewrite word_add_n2w;reflexivity|exact I].
Qed.

Theorem remove_loop_frame {F}(l data:word 64)n width a:
0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
a<>(l+n2w 8)%w ->(w2n a+8<=w2n data \/w2n data+n*width<=w2n a) ->
forall i(s t:state 64 F)r,i<=n ->code s=guest_table ->has_word s(strlit "l")l ->has_word s(strlit "p")data ->
has_word s(strlit "i")(n2w i) ->has_word s(strlit "n")(n2w n) ->has_word s(strlit "esz")(n2w width) ->
evaluate(While remove_guard remove_step,s)=(r,t) ->(r=None \/ exists rv,r=Some(panSem.Return rv)) ->memory t a=memory s a.
Proof.
intros Pos Small Fit Head Away i s;remember(clock s)as fuel;revert i s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros i s -> t r Le C L P Id Nn W E G.
rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s remove_guard)as[[[test]| | ]|]eqn:Guard in E;try solve[injection E as <- <-;destruct G as[H|[rv H]];discriminate H].
destruct(negb _)eqn:On in E;[|injection E as <- <-;reflexivity].
assert(Lt:i<n).
{ destruct(N.eq_dec i n)as[->|Ne];[|lia];cbn [remove_guard loc eval]in Guard;rewrite Id,Nn in Guard.
cbn [ValWord word_cmp]in Guard;rewrite word_lt_Zs,Z.ltb_irrefl in Guard;injection Guard as <-;discriminate On. }
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;destruct G as[H|[rv H]];discriminate H|apply N.eqb_neq in Tick].
destruct(evaluate(remove_step,dec_clock s))as[[res|]u]eqn:Row in E;
pose proof(remove_step_cases (dec_clock s)u i _ Id Row)as Case.
- destruct res;try contradiction;try solve[injection E as <- <-;destruct G as[H|[rv H]];discriminate H].
injection E as <- <-;eapply(remove_match_frame (dec_clock s)u l data i n width);eassumption.
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s)) in Case.
specialize(IH (clock u) ltac:(lia) (i+1) u eq_refl t r ltac:(lia));rewrite Case in IH,E;apply(IH C);try exact E;try exact G;
unfold has_word in *;cbn [set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.

Import QY Qaj Qci QJD Qdb.
Lemma returning_list_field {F}(s:state 64 F)l off value v:
has_word s(strlit "l")l ->gas_cell s l off=panSem.Word value ->
eval s(header_load(strlit "l")off)=Some v ->v=ValWord value.
Proof.
intros L H E;destruct(scalar_load_word _ _ _ E)as(w & ->).
destruct(local_field_pointer s _ _ w E)as(p & P & Cell);unfold has_word in P;rewrite L in P;injection P as <-;congruence.
Qed.
Theorem builder_remove_list_frame {F}(s t:state 64 F)l data n width ret:
code s=guest_table ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->
gas_cell s l 0=panSem.Word data ->gas_cell s l 8=panSem.Word(n2w n) ->
0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
evaluate(function_body guestFn_bal_list_remove_idx,s)=(Some(panSem.Return ret),t) ->
forall a,a<>(l+n2w 8)%w ->(w2n a+8<=w2n data \/w2n data+n*width<=w2n a) ->memory t a=memory s a.
Proof.
intros C L W D Nn Pos Small Fit E a Head Away.
destruct(returned_decl _ _ _ _ _ _ _ E)as(count & u & Read & Tail & ->).
pose proof(returning_list_field s l 8 (n2w n) count L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p & v & ReadP & Rest & ->).
assert(L1:has_word(set_var(strlit "n")(ValWord(n2w n))s)(strlit "l")l)by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(returning_list_field _ l 0 data p L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i & z & ReadI & Final & ->);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(start:=st)in * end.
change(evaluate(Seq(While remove_guard remove_step)(panLang.Return(Const(n2w 0))),start)=(Some(panSem.Return ret),z))in Final.
assert(H:forall u r,evaluate(While remove_guard remove_step,start)=(r,u) ->(r=None \/exists v,r=Some(panSem.Return v)) ->memory u a=memory s a).
{ intros q r Run Flow;apply(remove_loop_frame l data n width a Pos Small Fit Head Away 0 start q r ltac:(lia) C);try assumption;
unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;assumption. }
rewrite evaluate_eqn in Final;cbn [evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard remove_step,start))as[[res|]q]eqn:R in Final.
- injection Final as -> ->;apply(H z _ R);right;eauto.
- pose proof(return_state _ _ _ _ Final)as ->;apply(H q _ R);auto.
Qed.
End QYv.

Module QMh.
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
Import QN QT QU Qaj QY QaU QaC QaI Qi9 Qa8 QhC.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qof QDD Qat QQ Qad Qae Qfo Qa9 QlJ QZ Qau QaB.
Import QH4 QaZ.
Theorem growing_builder_list {F}(s t:state 64 F) l hp count width:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->width*count*2<dimword 64 ->
has_word s(strlit "esz")(n2w width) ->has_word s(strlit "cap")(n2w count) ->
has_word s(strlit "n")(n2w count) ->has_word s(strlit "l")l ->
evaluate(list_growth,s)=(None,t) ->
gas_cell t l 0=panSem.Word hp /\gas_cell t l 16=panSem.Word(n2w(count*2)) /\
(forall key,FLOOKUP(locals t)key=FLOOKUP(locals s)key) /\w2n hp+width*count*2<=w2n heap_limit /\
forall a,(w2n a+8<=w2n hp \/w2n hp+width*count<=w2n a) ->a<>(l+n2w 0)%w ->a<>(l+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Hp Limit Size Es Cap N L Run.
cbv[list_growth function_body guestFn_lst_push body]in Run.
lazymatch type of Run with evaluate(DecCall _ _ _ [?e] ?tail,_)=_ =>
assert(A:eval s e=Some(ValWord(n2w(width*count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Es,Cap;change(Some(ValWord((((n2w width:word 64)*n2w count)*n2w 2)%w))=Some(ValWord(n2w(width*count*2))));now rewrite !word_mul_n2w);
destruct(normal_allocate_binding s t _ e tail _ hp M Hp Limit A Run)as(b & fin & Mb & Lb & Mem & H & Room & Hi & Tail & Mt & _ & _ & End)
end.
rewrite w2n_n2w in Room;rewrite N.mod_small in Room by exact Size.
destruct(seq_done _ _ _ _ Tail)as(u & Copy & Stores);destruct(seq_done _ _ _ _ Stores)as(v & Put & SetCap).
assert(B:has_word b(strlit "np")hp /\has_word b(strlit "esz")(n2w width) /\has_word b(strlit "n")(n2w count) /\has_word b(strlit "cap")(n2w count) /\has_word b(strlit "l")l)by(unfold has_word;rewrite Lb,!FLOOKUP_UPDATE;auto).
destruct B as(Np & Esb & Nb & Cb & Lb').
lazymatch type of Copy with evaluate(Call _ _ [?dst;?src;?len],_)=_ =>
assert(Len:eval b len=Some(ValWord(n2w(width*count))))by(cbn[eval extra.OPT_MMAP];rewrite Esb,Nb;change(Some(ValWord(((n2w width:word 64)*n2w count)%w))=Some(ValWord(n2w(width*count))));now rewrite word_mul_n2w);
destruct(copy_call_range b u dst src len hp (width*count) (proj1 Mb) Np Len ltac:(change(w2n(heap_next hp(n2w(width*count*2)))<=2952790016)in Hi;change(dimword 64)with 18446744073709551616;lia) ltac:(pose proof(w2n_lt heap_limit);lia) Copy)as(Loc & Keep)
end.
assert(Lu:has_word u(strlit "l")l)by(unfold has_word;now rewrite Loc).
assert(Npu:has_word u(strlit "np")hp)by(unfold has_word;now rewrite Loc).
destruct(stored_word u v _ (Var Local(strlit "np")) _ hp (increment_eval u _ l (n2w 0) Lu) Npu Put)as(_ & Base & Other).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as Lv.
assert(Lv':has_word v(strlit "l")l)by(unfold has_word;now rewrite Lv,Loc).
assert(Cv:has_word v(strlit "cap")(n2w count))by(unfold has_word;now rewrite Lv,Loc).
lazymatch type of SetCap with evaluate(Store _ ?e,_)=_ =>
assert(Val:eval v e=Some(ValWord(n2w(count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Cv;change(Some(ValWord(((n2w count:word 64)*n2w 2)%w))=Some(ValWord(n2w(count*2))));now rewrite word_mul_n2w);
destruct(stored_word _ _ _ _ _ _ (increment_eval v _ l (n2w 16) Lv') Val SetCap)as(_ & NewCap & OtherCap)end.
split;[unfold gas_cell;rewrite Mt,OtherCap;[exact Base|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]|split;[unfold gas_cell;now rewrite Mt|]].
split.
- intro key;rewrite End;unfold leave_local;cbn[locals set_locals];rewrite FLOOKUP_pan_res_var_thm,(proj1(store_keeps_bindings _ _ _ _ SetCap)),Lv,Loc,Lb,FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- split;[lia|intros a Side NotBase NotCap;rewrite Mt,OtherCap,Other by assumption;rewrite Keep by exact Side;now rewrite Mem].
Qed.
End QMh.

Module QMs.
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
Import QN QT QU Qaj QY QaU QaC QaI Qi9 Qa8 QhC.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qof QDD Qat QQ Qad Qae Qfo Qa9 QlJ QZ Qau QaB.
Import QH4 QaA.
Import QMh.
Theorem full_builder_slot {F}(s t:state 64 F) l hp count width rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->width*count*2<dimword 64 ->
has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->
gas_cell s l 8=panSem.Word(n2w count) ->gas_cell s l 16=panSem.Word(n2w count) ->
evaluate(function_body guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
rv=ValWord(hp+n2w count*n2w width)%w /\gas_cell t l 0=panSem.Word hp /\gas_cell t l 8=panSem.Word(n2w(count+1)) /\gas_cell t l 16=panSem.Word(n2w(count*2)) /\w2n hp+width*count*2<=w2n heap_limit /\
forall a,(w2n a+8<=w2n hp \/w2n hp+width*count<=w2n a) ->
(forall i,List.In i [0;8;16] ->a<>(l+n2w i)%w) ->memory t a=memory s a.
Proof.
intros M H Lim Room List Size N Cap Run.
set(n:=n2w count:word 64)in *;set(esz:=n2w width:word 64)in *.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & Read & B & ->).
pose proof(list_field_value s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in *.
assert(L:has_word one(strlit "l")l)by(unfold one,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v & last & ReadCap & SeqRun & ->).
pose proof(list_field_value one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in SeqRun end.
assert(Bind:has_word entry(strlit "l")l /\has_word entry(strlit "n")n /\has_word entry(strlit "cap")n /\has_word entry(strlit "esz")esz).
{ unfold entry,one,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Le & Ne & Ce & Se).
lazymatch type of SeqRun with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q _ _ _ eq_refl SeqRun)as(g & Guard & Tail)end.
rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;rewrite Ne,Ce in Guard;cbn[ValWord word_cmp]in Guard.
assert(Low:(n<+n)%w=false)by(rewrite word_lo_w2n,N.ltb_irrefl;reflexivity).
rewrite Low in Guard;cbn iota in Guard.
destruct(growing_builder_list entry g l hp count width M H Lim Room Se Ce Ne Le Guard)as(Data & Cap' & Bindings & Span & Keep).
assert(Lg:has_word g(strlit "l")l /\has_word g(strlit "n")n /\has_word g(strlit "esz")esz)by(unfold has_word;rewrite !Bindings;auto).
destruct Lg as(Lg & Ng & Sg).
destruct(return_after_store _ _ _ _ _ _ Tail)as(u & Put & End).
destruct(stored_word _ _ _ _ _ _ (increment_eval g _ l (n2w 8) Lg) (increment_eval g _ n (n2w 1) Ng) Put)as(_ & New & Other).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as Loc.
assert(Lu:has_word u(strlit "l")l /\has_word u(strlit "n")n /\has_word u(strlit "esz")esz)by(unfold has_word;rewrite Loc;auto).
destruct Lu as(Lu & Nu & Su).
assert(Du:gas_cell u l 0=panSem.Word hp).
{ unfold gas_cell;rewrite Other;[exact Data|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]. }
rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
lazymatch type of End with context[eval u (Op Add [?a;?b])]=>set(addr:=a)in End;set(scale:=b)in End end.
assert(Bs:eval u scale=Some(ValWord(n*esz)%w)).
{ unfold scale;cbn [eval extra.OPT_MMAP];rewrite Nu,Su;reflexivity. }
cbn [eval extra.OPT_MMAP]in End;destruct(eval u addr)as[base|]eqn:R;[|discriminate End].
pose proof(list_field_value u _ l 0 _ _ Lu Du R)as ->.
rewrite Bs in End;cbn in End;rewrite(proj1 WORD_ADD_0)in End.
injection End as <- <-;split;[reflexivity|split;[exact Du|split]].
- change(memory u (l+n2w 8)%w=panSem.Word(n2w(count+1)));rewrite New;unfold n;now rewrite word_add_n2w.
- split;[change(memory u (l+n2w 16)%w=panSem.Word(n2w(count*2)));rewrite Other;[exact Cap'|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]|split;[exact Span|]].
intros a Side Apart;change(memory u a=memory entry a);rewrite Other by(apply Apart;cbn;auto);apply Keep;[exact Side|apply Apart;cbn;auto|apply Apart;cbn;auto].
Qed.
End QMs.

Module Qo9.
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
Import QN QT QU Qaj QY QaU QaC QaI Qi9 Qa8 QhC.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qof QDD Qat QQ Qad Qae Qfo Qa9 QlJ QZ Qau QaB.
Import QH4 QaA.
Import QMh.
Import QMs QaG Qfq.
Definition outside_bytes(a ptr:word 64)(bytes:N):=w2n a+8<=w2n ptr \/w2n ptr+bytes<=w2n a.
Definition builder_list_layout {F}(s:state 64 F) l data (hp:word 64) count cap width frame:=
vector_words s l data count cap /\count<=cap /\0<cap /\0<width /\w2n data+cap*width<=w2n heap_limit /\
forall a,cells frame a ->w2n a+8<=w2n hp /\outside_bytes a data(cap*width) /\forall off,List.In off[0;8;16] ->a<>(l+n2w off)%w.
Theorem pushed_builder_slot {F}(s t:state 64 F)l data hp count cap width frame rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->
builder_list_layout s l data hp count cap width frame ->
evaluate(function_body guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
exists ptr,rv=ValWord ptr /\w2n ptr+width<=w2n heap_limit /\
forall a,cells frame a ->outside_bytes a ptr width /\memory t a=memory s a.
Proof.
intros M H Limit L W ((D & Nn & K) & Size & Cap & Width & Span & Apart) Run.
assert(Fit:cap<dimword 64 /\width*cap*2<dimword 64).
{ change(w2n heap_limit)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia. }
destruct(N.lt_ge_cases count cap)as[Spare|Full].
- assert(Lt:w2n(n2w count:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;exact Spare).
destruct(spare_list_slot s t l data (n2w count)(n2w cap)(n2w width) rv L W D Nn K Lt Run)as(-> & New & Keep).
exists(data+n2w count*n2w width)%w;split;[reflexivity|].
assert(R:count*width+width<=cap*width)by nia.
rewrite word_mul_n2w;assert(Index:w2n(data+n2w(count*width))%w=w2n data+count*width)by(apply frame_slot_offset;pose proof(w2n_lt heap_limit);lia).
split;[rewrite Index;lia|intros a Own;destruct(Apart a Own)as(Old & Away & Head);split;[unfold outside_bytes in *;rewrite Index;lia|apply Keep,Head;cbn;auto]].
- assert(Eq:count=cap)by lia;subst cap.
destruct(full_builder_slot s t l hp count width rv M H Limit (proj2 Fit) L W Nn K Run)as(-> & _ & _ & _ & Room & Keep).
exists(hp+n2w count*n2w width)%w;split;[reflexivity|];rewrite word_mul_n2w.
assert(End:count*width+width<=width*count*2)by nia.
assert(Index:w2n(hp+n2w(count*width))%w=w2n hp+count*width)by(apply frame_slot_offset;pose proof(w2n_lt heap_limit);nia).
split;[rewrite Index;nia|intros a Own;destruct(Apart a Own)as(Old & Away & Head);split;[left;rewrite Index;lia|apply Keep;[left;exact Old|exact Head]]].
Qed.
End Qo9.

Module Q5w.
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
Import QN QT QU Qcy Qfo QZ QaI QaU QaA Qau QaC QmI Qa9 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZJ Qcu QfP QaZ.
Import QYv QaM Qac QkN QdV.
Definition upsert_hit:=panLang.Return(remove_slot(loc "i")).
Definition upsert_step:=Seq(If row_matches upsert_hit Skip)(Assign Local(strlit "i")(increment(strlit "i")(n2w 1))).
Definition upsert_search:=While remove_guard upsert_step.
Lemma upsert_step_cases {F}(s t:state 64 F)data i width r:has_word s(strlit "i")(n2w i) ->
has_word s(strlit "p")data ->has_word s(strlit "esz")(n2w width) ->evaluate(upsert_step,s)=(r,t) ->
match r with None=>t=set_var(strlit "i")(ValWord(n2w(i+1)))s
|Some(panSem.Return rv)=>rv=ValWord(data+n2w(i*width))%w
|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
intros Id P W E;unfold upsert_step in E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn [evaluate_body]in E.
destruct(eval s row_matches)as[[[test]| | ]|]in E;try solve[injection E as <- <-;exact I].
destruct(negb _)in E.
- unfold upsert_hit in E;rewrite(evaluate_eqn(panLang.Return _))in E;cbn [evaluate_body remove_slot loc eval extra.OPT_MMAP]in E;rewrite P,Id,W in E.
injection E as <- <-;change(ValWord(data+((n2w i*n2w width)+n2w 0))%w=ValWord(data+n2w(i*width))%w);rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity.
- rewrite(evaluate_eqn Skip)in E;cbn in E.
rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite(increment_eval _ _ _ _ Id)in E.
destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;[rewrite word_add_n2w;reflexivity|exact I].
Qed.
Theorem upsert_found_slot {F}data n width i(s t:state 64 F)rv:
i<=n ->has_word s(strlit "p")data ->has_word s(strlit "i")(n2w i) ->has_word s(strlit "n")(n2w n) ->has_word s(strlit "esz")(n2w width) ->
evaluate(upsert_search,s)=(Some(panSem.Return rv),t) ->
exists j,j<n /\rv=ValWord(data+n2w(j*width))%w.
Proof.
remember(clock s)as fuel;revert i s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros i s -> Le P Id Nn W E.
unfold upsert_search in E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s remove_guard)as[[[test]| | ]|]eqn:Guard in E;try discriminate E.
destruct(negb _)eqn:On in E;[|discriminate E].
assert(Lt:i<n).
{ destruct(N.eq_dec i n)as[->|Ne];[|lia];cbn [remove_guard loc eval]in Guard;rewrite Id,Nn in Guard.
cbn [ValWord word_cmp]in Guard;rewrite word_lt_Zs,Z.ltb_irrefl in Guard;injection Guard as <-;discriminate On. }
destruct(clock s=?0)eqn:Tick in E;[discriminate E|apply N.eqb_neq in Tick].
destruct(evaluate(upsert_step,dec_clock s))as[[res|]u]eqn:Row in E;
pose proof(upsert_step_cases (dec_clock s)u data i width _ Id P W Row)as Case.
- destruct res;try discriminate E;try contradiction;injection E as <- <-;exists i;auto.
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s)) in Case.
specialize(IH (clock u) ltac:(lia) (i+1) u eq_refl ltac:(lia));rewrite Case in IH,E;apply IH;try exact E;
unfold has_word in *;cbn [set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.
End Q5w.

Module QbDe.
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
Import QN QT QU Qcy Qfo QZ QaI QaU QaA Qau QaC QmI Qa9 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZJ Qcu QfP QaZ.
Import QYv QaM Qac QkN QdV.
Import Qo9 Q5w Qaj QY Qi9 Qof QaG Qfq QQ Qae Qbx Qaa Qad QaC Qat.
Definition upsert_append:=DecCall(strlit "e")One(strlit "lst_push")[loc "l";loc "esz"]
(Seq(Store(loc "e")(loc "idx"))(panLang.Return(loc "e"))).
Lemma append_indexed_slot {F}(s t:state 64 F)l data hp count cap width frame idx rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->has_word s(strlit "idx")idx ->
builder_list_layout s l data hp count cap width frame ->
evaluate(upsert_append,s)=(Some(panSem.Return rv),t) ->
exists ptr,rv=ValWord ptr /\w2n ptr+width<=w2n heap_limit /\forall a,cells frame a ->outside_bytes a ptr width /\memory t a=memory s a.
Proof.
intros M H High L W Id Layout E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & body & ls & rt & slot & z & last & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP loc eval]in Args;rewrite L,W in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(En:builder_list_layout entry l data hp count cap width frame)by exact Layout.
destruct(pushed_builder_slot entry z l data hp count cap width frame slot M H High eq_refl eq_refl En Call)as(ptr & -> & End & Keep).
destruct(return_after_store _ _ _ _ _ _ Tail)as(u & Put & Back).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(S:has_word writer(strlit "e")ptr)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ix:has_word writer(strlit "idx")idx)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Id).
destruct(stored_word writer u (loc "e")(loc "idx") ptr idx S Ix Put)as(_ & _ & Cells).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as LU.
rewrite evaluate_eqn in Back;cbn [evaluate_body loc eval]in Back;rewrite LU,S in Back;injection Back as <- <-.
exists ptr;split;[reflexivity|split;[exact End|]].
intros a Owned;destruct(Keep a Owned)as(Away & Before);split;[exact Away|change(memory u a=memory s a);rewrite Cells;[exact Before|]].
intros ->;destruct Layout as(_ & _ & _ & Pos & _);unfold outside_bytes in Away;lia.
Qed.
End QbDe.

Module QWS.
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
Import QN QT QU Qcy Qfo QZ QaI QaU QaA Qau QaC QmI Qa9 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZJ Qcu QfP QaZ.
Import QYv QaM Qac QkN QdV.
Import Qo9 Q5w Qaj QY Qi9 Qof QaG Qfq QQ Qae Qbx Qaa Qad QaC Qat.
Import QbDe QmI.
Theorem builder_upsert_slot {F}(s t:state 64 F)l data hp count cap width frame idx rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->has_word s(strlit "idx")idx ->
builder_list_layout s l data hp count cap width frame ->
evaluate(function_body guestFn_lst_upsert_idx,s)=(Some(panSem.Return rv),t) ->
exists ptr,rv=ValWord ptr /\w2n ptr+width<=w2n heap_limit /\forall a,cells frame a ->outside_bytes a ptr width /\memory t a=memory s a.
Proof.
intros M H High L W Id Layout Run;pose proof Layout as((D & Nn & K) & Count & Cap & Width & Span & Apart).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & Tail & ->).
pose proof(list_field_value s _ l 8 _ _ L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p & v & ReadP & Rest & ->).
assert(L1:has_word(set_var(strlit "n")(ValWord(n2w count))s)(strlit "l")l)by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(list_field_value _ _ l 0 _ _ L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i & z & ReadI & Final & ->);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(start:=st)in * end.
change(evaluate(Seq upsert_search upsert_append,start)=(Some(panSem.Return rv),z))in Final.
assert(At:has_word start(strlit "p")data /\has_word start(strlit "i")(n2w 0) /\has_word start(strlit "n")(n2w count) /\has_word start(strlit "esz")(n2w width) /\has_word start(strlit "l")l /\has_word start(strlit "idx")idx).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct At as(P & J & N & Sz & Ll & Ix).
rewrite evaluate_eqn in Final;cbn [evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(upsert_search,start))as[[res|]q]eqn:R in Final.
- injection Final as -> ->.
destruct(upsert_found_slot data count width 0 start z rv ltac:(lia) P J N Sz R)as(j & Lt & ->).
pose proof(pure_frame upsert_search eq_refl start z _ (proj1 M) R)as Fr.
assert(End:j*width+width<=cap*width)by nia.
assert(Addr:w2n(data+n2w(j*width))%w=w2n data+j*width)by(apply frame_slot_offset;pose proof(w2n_lt heap_limit);lia).
exists(data+n2w(j*width))%w;split;[reflexivity|split;[rewrite Addr;lia|]].
intros a A;destruct(Apart a A)as(_ & Away & _);split;[unfold outside_bytes in *;rewrite Addr;lia|exact(f_equal(fun x=>memory x a)Fr)].
- pose proof(pure_frame upsert_search eq_refl start q _ (proj1 M) R)as Fr.
assert(Mem:memory q=memory s)by exact(f_equal (@memory 64 F) Fr).
assert(G:globals q=globals s)by exact(f_equal (@globals 64 F) Fr).
assert(Lq:has_word q(strlit "l")l)by(unfold has_word;rewrite(framed_sound(strlit "l")upsert_search eq_refl _ _ _ R Logic.I);exact Ll).
assert(Wq:has_word q(strlit "esz")(n2w width))by(unfold has_word;rewrite(framed_sound(strlit "esz")upsert_search eq_refl _ _ _ R Logic.I);exact Sz).
assert(Iq:has_word q(strlit "idx")idx)by(unfold has_word;rewrite(framed_sound(strlit "idx")upsert_search eq_refl _ _ _ R Logic.I);exact Ix).
assert(Hq:heap_ptr_at q hp)by(unfold heap_ptr_at;rewrite G;exact H).
assert(Aq:builder_list_layout q l data hp count cap width frame)by(unfold builder_list_layout,vector_words,gas_cell;rewrite Mem;exact Layout).
destruct(append_indexed_slot q z l data hp count cap width frame idx rv (mapped_preserved _ _ _ _ R M) Hq High Lq Wq Iq Aq Final)as(ptr & V & End & Keep).
exists ptr;split;[exact V|split;[exact End|]];intros a Own;destruct(Keep a Own)as(SlotAway & E);split;[exact SlotAway|change(memory z a=memory s a);now rewrite E,Mem].
Qed.
End QWS.

Module QVH.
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
Import QN QT QU Qcy Qfo QZ QaI QaU QaA Qau QaC QmI Qa9 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZJ Qcu QfP QaZ.
Import QYv QaM Qac QkN QdV.
Import Qo9 Q5w Qaj QY Qi9 Qof QaG Qfq QQ Qae Qbx Qaa Qad QaC Qat.
Import Qba QWS Qey Qao QJ Qaf.
Import QaJd.
Definition index_tag:=scalar_writer(strlit "st_le64")(loc "kb")(Var Global(strlit "bal_index")).
Definition index_part src off len:=copy_call(increment(strlit "kb")(n2w off))(Var Local src)(Const(n2w len)).
Definition index_key_piece p:=p=index_tag \/p=index_part(strlit "addr")8 20 \/p=index_part(strlit "key")28 32.
Lemma builder_key_piece_frame {F}(s t:state 64 F) buf p:
index_key_piece p ->code s=guest_table ->has_word s(strlit "kb")buf ->w2n buf+64<=dimword 64 ->
evaluate(p,s)=(None,t) ->locals t=locals s /\unchanged_around_bytes s t(w2n buf)64.
Proof.
intros Piece C K Fit Run.
assert(Part:forall src off len,0<len ->off+len<=64 ->evaluate(index_part src off len,s)=(None,t) ->
locals t=locals s /\unchanged_around_bytes s t(w2n buf)64).
{ intros src off len Pos Room E;assert(A:w2n(buf+n2w off)%w=w2n buf+off)by(apply frame_slot_offset;lia).
destruct(Qfo.copy_call_range s t _ (Var Local src) (Const(n2w len)) _ len C (increment_eval s _ _ (n2w off) K) eq_refl ltac:(change(dimword 64)with 18446744073709551616;lia) ltac:(rewrite A;lia) E)as(L & W).
split;[exact L|intros a Away;apply W;rewrite A;lia]. }
destruct Piece as[->|[->| ->]];[|apply(Part _ 8 20 ltac:(lia) ltac:(lia) Run)|apply(Part _ 28 32 ltac:(lia) ltac:(lia) Run)].
assert(Fn:FLOOKUP guest_table(strlit "st_le64")=Some([(strlit "p",One);(strlit "v",One)],(function_body guestFn_st_le64,One)))by(vm_compute;reflexivity).
destruct(scalar_writer_range _ _ _ _ _ Fn ltac:(discriminate) st_le64_range F s t (loc "kb") _ buf C K ltac:(lia) Run)as(L & W).
split;[exact L|intros a Away;apply W;lia].
Qed.
End QVH.

Module Qatt.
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
Import QN QT QU Qcy Qfo QZ QaI QaU QaA Qau QaC QmI Qa9 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZJ Qcu QfP QaZ.
Import QYv Qac QkN QdV.
Import Qo9 Q5w Qaj QY Qi9 Qof QaG Qfq QQ Qae Qbx Qaa Qad QaC Qat.
Import Qba QWS Qey Qao QJ Qaf.
Import QcD QVH QaM Qdk Qbo QalI.
Definition index_record_dst off:exp 64:=match off with 0=>loc "rec"|_=>increment(strlit "rec")(n2w off) end.
Lemma index_record_address {F}(s:state 64 F) rec off:
has_word s(strlit "rec")rec ->eval s(index_record_dst off)=Some(ValWord(rec+n2w off)%w).
Proof. intros R;destruct off;[rewrite(proj1 WORD_ADD_0);exact R|apply increment_eval;exact R]. Qed.
Lemma index_record_store {F}(s t:state 64 F) rec width off value a:
mapped s ->has_word s(strlit "rec")rec ->off<width ->w2n rec+width<=dimword 64 ->w2n a+8<=w2n rec ->
evaluate(Store(index_record_dst off)value,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M R Off Fit Old Put.
eapply(store_above s t _ _ _ (w2n rec) M (index_record_address s rec off R));[rewrite frame_slot_offset by lia;lia|exact Put|lia].
Qed.
Lemma index_record_copy {F}(s t:state 64 F)rec src a:code s=guest_table ->has_word s(strlit "rec")rec ->
w2n rec+80<=dimword 64 ->w2n a+8<=w2n rec ->
evaluate(copy_call(increment(strlit "rec")(n2w 48))src(Const(n2w 32)),s)=(None,t) ->memory t a=memory s a.
Proof.
intros C R Fit Old E;assert(A:w2n(rec+n2w 48)%w=w2n rec+48)by(apply frame_slot_offset;lia).
destruct(Qfo.copy_call_range s t _ src (Const(n2w 32)) _ 32 C (increment_eval s _ _ (n2w 48) R) eq_refl ltac:(vm_compute;reflexivity) ltac:(rewrite A;lia) E)as(_ & W).
apply W;left;rewrite A;lia.
Qed.
Definition zero_index_record:prog 64:=Call(Some(None,None))(strlit "memzero")[loc "rec";Const(n2w 80)].
Lemma index_record_zero {F}(s t:state 64 F)rec a:code s=guest_table ->has_word s(strlit "rec")rec ->
w2n rec+80<=dimword 64 ->w2n a+8<=w2n rec ->evaluate(zero_index_record,s)=(None,t) ->memory t a=memory s a.
Proof.
intros C R Fit Old E.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & b & ls & rt & val & u & Args & Look & Run & _ & ->).
cbn [extra.OPT_MMAP eval loc]in Args;rewrite R in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,memzero_lookup_region in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof(memzero_separate_range entry rec 80 a eq_refl eq_refl ltac:(vm_compute;reflexivity) Fit (or_introl Old))as Sep.
exact(run_memory_cell (function_body guestFn_memzero) entry a C Sep (_,entry) (reached_root _ _) eq_refl _ _ Run).
Qed.
End Qatt.

Module QaBV.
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
Import QN QT QU Qcy Qfo QZ QaI QaU QaA Qau QaC QmI Qa9 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZJ Qcu QfP QaZ.
Import QYv Qac QkN QdV.
Import Qo9 Q5w Qaj QY Qi9 Qof QaG Qfq QQ Qae Qaa Qad QaC Qat.
Import Qba QWS Qey Qao QJ Qaf.
Import QcD QVH QaM Qdk Qbo QalI.
Import Qatt QG8 Qbx Qab.
Section Fill.
Context {F:Type}(root:prog 64)(start:state 64 F)(a buf rec:word 64)(width:N).
Hypothesis M:mapped start.
Hypothesis Key:w2n buf+64<=w2n a.
Hypothesis Old:w2n a+8<=w2n rec.
Hypothesis Fit:w2n rec+width<=dimword 64.
Hypothesis Setter:forall (vs:list(panSem.v 64)) body ls rt en u val,
lookup_code guest_table(strlit "htab_set")vs=Some(body,(ls,rt)) ->reached root start body en ->
evaluate(body,en)=(Some(panSem.Return val),u) ->memory u a=memory en a.
Definition index_norm p:=forall(s t:state 64 F),reached root start p s ->has_word s(strlit "kb")buf ->
has_word s(strlit "rec")rec ->evaluate(p,s)=(None,t) ->memory t a=memory s a.


Lemma index_norm_store off value:off<width ->index_norm(Store(index_record_dst off)value).
Proof. intros Off s t At K R E;exact(index_record_store s t rec width off value a (path_mapped _ _ _ _ M At) R Off Fit Old E). Qed.
Lemma index_norm_copy src:80<=width ->index_norm(copy_call(increment(strlit "rec")(n2w 48))src(Const(n2w 32))).
Proof. intros Size s t At K R E;apply(index_record_copy s t rec src a (path_code _ _ (proj1 M) _ _ At) R ltac:(lia) Old E). Qed.
Lemma index_norm_zero:80<=width ->index_norm zero_index_record.
Proof. intros Size s t At K R E;exact(index_record_zero s t rec a (path_code _ _ (proj1 M) _ _ At) R ltac:(lia) Old E). Qed.
Lemma index_norm_set args:index_norm(Call(Some(None,None))(strlit "htab_set")args).
Proof.
intros s t At K R E;destruct(returning_local_call s t None _ _ E)as(b & ls & rt & val & u & Entry & Run & End & Loc).
assert(Enter:reached root start b(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|eapply called_run;exact Entry]).
destruct Entry as(vs & A & Look & Tick);rewrite(path_code _ _ (proj1 M) _ _ At)in Look.
exact(eq_trans(f_equal(fun x=>memory x a)End)(Setter vs b ls rt _ u val Look Enter Run)).
Qed.
Lemma index_norm_seq p q:framed(strlit "kb")p=true ->framed(strlit "rec")p=true ->index_norm p ->index_norm q ->index_norm(Seq p q).
Proof.
intros Fk Fr P Q s t At K R E;destruct(seq_done _ _ _ _ E)as(u & A & B).
pose proof(P _ _ (reached_child _ _ _ _ _ _ At (seq_left_run _ _ _)) K R A)as First.
rewrite <-First;apply(Q _ _ (reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ A)));[unfold has_word;rewrite(framed_sound _ _ Fk _ _ _ A Logic.I)|unfold has_word;rewrite(framed_sound _ _ Fr _ _ _ A Logic.I)|];assumption.
Qed.
Lemma index_norm_if g p:index_norm p ->index_norm(If g p Skip).
Proof.
intros P s t At K R E;destruct(normal_branch_reach _ _ _ _ _ _ _ At E)as[(Sub & A)|(_ & SkipE)];[exact(P _ _ Sub K R A)|rewrite evaluate_eqn in SkipE;now injection SkipE as <-].
Qed.
Definition index_ret p:=forall(s t:state 64 F)rv,reached root start p s ->has_word s(strlit "kb")buf ->
has_word s(strlit "rec")rec ->evaluate(p,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Lemma index_ret_seq p q:falls_through p=true ->framed(strlit "kb")p=true ->framed(strlit "rec")p=true ->index_norm p ->index_ret q ->index_ret(Seq p q).
Proof.
intros Fall Fk Fr P Q s t rv At K R E;destruct(returning_sequence _ _ _ _ _ Fall E)as(u & A & B).
pose proof(P _ _ (reached_child _ _ _ _ _ _ At (seq_left_run _ _ _)) K R A)as First.
rewrite <-First;apply(Q _ _ rv (reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ A)));[unfold has_word;rewrite(framed_sound _ _ Fk _ _ _ A Logic.I)|unfold has_word;rewrite(framed_sound _ _ Fr _ _ _ A Logic.I)|];assumption.
Qed.
Lemma index_return e:index_ret(panLang.Return e).
Proof. intros s t rv At K R E;now rewrite(return_state _ _ _ _ E). Qed.
End Fill.
Definition allocated_index_fields (p:prog 64):=match p with
|Dec _ _ _ (Seq _ (Seq _ (DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ (DecCall _ _ _ _ q))))))=>q
|Dec _ _ _ (Seq _ (Seq _ (Seq _ (DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ (DecCall _ _ _ _ q)))))))=>q
|_=>Skip end.
Definition index_fields (storage:bool):=allocated_index_fields(function_body(if storage then guestFn_idx_start_storage else guestFn_idx_start_account)).
Definition index_width(storage:bool):N:=if storage then 32 else 80.
End QaBV.

Module Qd0.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qbb QbB QaV.
Import words.
Import Qch Qdz Qcd.
Import Qbi QbG Qbr QaV.
Import QfZ Qdv Qai QiO Qio Qamr Qay Qae QQ QcK Qck Qa5 Qax Qan QaY Qab Qbq QaO Qbc QiE QgY Qtf Qfq Qat QU Qad.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QLL QkD Qws Qcp QaC QY Qaj QaM QaB Qah Qba.
Import QB9 Qacf QaP QaG Qaa QaA QcD QZ QaI.
Local Opaque guestAst guest_table message_wrapper.
Import Qaqu QcZ Qag Qau QaB Qi9.
Import Qoo Qah Qda QcN Qcd QQ.


Definition builder_key:=strlit "bal_key_buf".
Definition after_builder_name:=fun f=>outside_block_callers f &&negb(bool_decide(f=strlit "bal_init")).


Example builder_key_checks:
forallb(Qah.entry_ok builder_key after_builder_name)(functions guestAst)=true /\
keeps_key builder_key after_builder_name (Seq Skip first_system_site)=true /\
output_tail_floor_check(Seq Skip first_system_site)=true /\
keeps_key builder_key after_builder_name message_wrapper=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QaJW Qbx Qaa QfH QaU Qda QcN.




Import QcA Qao.
End Qd0.

Module Qrx.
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
Import QN QT QU Qcy Qfo QZ QaI QaU QaA Qau QaC QmI Qa9 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZJ Qcu QfP QaZ.
Import QYv Qac QkN QdV.
Import Qo9 Q5w Qaj QY Qi9 Qof QaG Qfq QQ Qae Qaa Qad QaC Qat.
Import Qba QWS Qey Qao QJ Qaf.
Import QcD QVH QaM Qdk Qbo QalI.
Import Qatt QG8 Qbx Qab.
Import QaBV Qd0 Qdj QV4.
Definition index_pre_reader f:=List.In f [strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Definition index_record_alloc storage:=DecCall(strlit "rec")One(strlit "alloc")[Const(n2w(index_width storage))](index_fields storage).
Section Index.
Context {F:Type}(root:prog 64)(start:state 64 F)(a buf:word 64).
Hypothesis M:mapped start.
Hypothesis Low:w2n buf+64<=w2n a.
Hypothesis Writers:forall f (vs:list(panSem.v 64)) body ls rt en u val,
(index_pre_reader f \/f=strlit "htab_set") ->lookup_code guest_table f vs=Some(body,(ls,rt)) ->
reached root start body en ->evaluate(body,en)=(Some(panSem.Return val),u) ->memory u a=memory en a.
Hypothesis Floor:forall storage u,reached root start(index_record_alloc storage)u ->
exists hp,heap_ptr_at u hp /\w2n a+8<=w2n hp<=w2n heap_limit.
Definition pending_index p:=forall(s t:state 64 F)rv,reached root start p s ->has_word s(strlit "kb")buf ->
evaluate(p,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.










End Index.
End Qrx.

Module Qby.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO QEP QaB QY.
Import Q0X Qbp Qao.
Import QcX Qaj.
Import Qax.
Import Qid QSt.
Import Qanf QzK QbcW QbY Qbm Qg9 QU Qaa Qbc.
Import extra.
Import Qrx Qdj Qb6.
Definition builder_index_name(storage:bool):=if storage then strlit "bal_idx_stor" else strlit "bal_idx_accts".
Definition builder_fill_names:=Eval vm_compute in grow_preparation 18 [strlit "alloc";strlit "memzero";strlit "memcpy";strlit "st_le64";strlit "htab_set"].
Definition builder_fill_member f:=existsb(fun k=>bool_decide(f=k))builder_fill_names.
Definition builder_operand storage (args:list(exp 64)):=match args with Var Global k::_=>bool_decide(k=builder_index_name storage)|_=>false end.
Definition other_builder_operand storage(p:prog 64):=match p with panLang.Call _ f args|DecCall _ _ f args _=>named_setter f &&negb(builder_operand storage args)|_=>false end.
Example builder_fill_targets storage:
forallb(excluded_entry(other_builder_operand storage)builder_fill_member)(functions guestAst)=true /\
excludes_site(other_builder_operand storage)builder_fill_member(index_record_alloc storage)=true.
Proof. destruct storage;vm_compute;split;reflexivity. Qed.

Theorem builder_fill_setter_source {F}storage (s en:state 64 F):
code s=guest_table ->reached(index_record_alloc storage)s (function_body guestFn_htab_set)en ->
exists tab key value,FLOOKUP(globals en)(builder_index_name storage)=Some(ValWord tab) /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\has_word en(strlit "value")value.
Proof.
intros C At;destruct setter_incoming_checked as(Decl & Parent).
destruct(reached_incoming setter_header (fun _=>false) named_setter Decl Parent (index_record_alloc storage) s en (function_body guestFn_htab_set)
C ltac:(destruct storage;reflexivity) ltac:(destruct storage;reflexivity) At eq_refl)
as(site & caller & Site & _ & [Bad|(fn & args & ls & rt & Name & Here & (vals & Args & Look & Tick) & ->)]);[discriminate|].
unfold named_setter in Name;apply bool_decide_spec in Name;subst fn.
destruct(builder_fill_targets storage)as(Safe & Root).
pose proof(excluded_reach _ _ Safe _ _ _ _ C Root Site)as Ok.
assert(Arg:builder_operand storage args=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
cbn[other_builder_operand named_setter]in Ok;apply Bool.negb_false_iff;exact Ok. }
rewrite(path_code _ _ C _ _ Site)in Look.
destruct(setter_lookup_words _ _ _ Look)as(tab & key & value & -> & T & K & V).
exists tab,key,value;split;[|auto].
destruct args as[|e es];[discriminate Arg|];destruct e;try discriminate Arg;destruct v;try discriminate Arg.
cbn[builder_operand]in Arg;apply bool_decide_spec in Arg;subst.
cbn[extra.OPT_MMAP]in Args;destruct(eval caller _)eqn:E;[|discriminate Args];destruct(extra.OPT_MMAP _ _)in Args;[injection Args as -> _|discriminate Args];exact E.
Qed.
End Qby.

Module Qlp.
Import QRZ.
Import QxF.
Import Qaw.
Import Qdd QaR QbB.
Import QvX Qcb.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import QfB Qbp QHX QlX Qhp Qm0 Qm1 QDp Qbx.
Import Qq4 QqR Qsq Qb7 Qdi.
Import QZA QZu QfF Qtb.
Import QZ6 Qaez Qb4 Qd1 QcR Qc4 Qb0.
Import QeO Qet Qpb Qk0.

Import QQn QGO Qh7 Qa6 QFa Q3k.
Import QiQ.
Import QaR.
Import Qaav Qmn Qajd QSI Qcn Qjr Q2K QfA QVs QaD.
Import Qbz Qff Qaq Qlt QfD Qca QbM QeN Qbk Qah QaK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qjn Qee QbM Qff QaF QaN.
Import Qiv Qby.
Definition catalog_opcode_keys:=table_global_keys++[strlit "bal_accounts";builder_index_name false].
Definition catalog_leaf_keys:=handler_global_keys++catalog_opcode_keys.




Local Opaque dispatcher evaluate guest_table.


Lemma exception_catalog_footprint {F}(s t:state 64 F)ev rec err rv:
mapped s ->empty_word s ->active_child s ev ->frame_record ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->has_word s(strlit "err")err ->evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a<scratchStart ->memory t a=memory s a.
Proof.
intros M Empty Ev Fr Cur Low Gap Err Run;split.
- intros k Member;set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key k helpers _ (exception_fn,s)(proj1 M) _ _ _ Run);destruct Member as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
- intros a Bound;assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 M);apply(scalar_frame_access s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Away:handler_outside ev rec a).
{ destruct Fr as(Lo & Top & _);split.
- intros i In E;assert(I:i<=192)by(destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(proj1 Cells);lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(w2n_lt ev);lia);lia. }
exact(proj2(proj2(mapped_handler_cell s t ev rec err rv a (memory s a) M Empty (conj Ev(conj Cur eq_refl)) Gap Cells Away Err Run))).
Qed.
End Qlp.

Module Qxl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qld Qj6.
Import Qlp Qwz Qg1 Qct Qbo QdP ProtectedGlobal QbM.
Example checked_stack_catalog_keys:forallb(fun k=>forallb(preserves_key k 7)effect_helpers)catalog_leaf_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma catalog_push_older_words {F}(s t:state 64 F)ev r:
mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros M Fr Ev Stack Width Run Flow.
destruct Stack as(base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & High & Bottom & Floor & Ordered & Top).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros addr Small;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap Room (proj2 Limit) ltac:(pose proof(w2n_lt ev);lia) Width Run addr);[left;lia|apply scratch_frame_slot_disjoint;try exact Fr;lia].
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* exact(returning_grown_push_heap s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia) ltac:(lia) Width Run addr Small).
* destruct(full_stack_exit s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(_ & _ & Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma catalog_pop_older_words {F}(s t:state 64 F)ev r:
mapped s ->frame_record ev ->active_child s ev ->evaluate(function_body guestFn_stack_pop,s)=(r,t) ->finish_or_error r ->
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros M Fr Ev Run Flow;destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(active_frame_read s ev 16 M Fr Ev ltac:(lia) eq_refl)as(sp & Sp).
destruct(stack_pop_frame s t ev sp rv Ev Sp Run)as(_ & _ & Words).
intros a Low;apply Words;exact(scratch_frame_slot_disjoint ev 16 a Fr ltac:(lia) ltac:(lia)).
- pose proof(pop_exception_memory s t tag exn (proj1 M) Run)as Eq;intros;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma catalog_slot_older_words {F}(s t:state 64 F)f args p ls rt ev r:
member_name mark_slot_helpers f=true ->mapped s ->active_child s ev ->frame_record ev ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Name M Ev Fr Enter Run;set(en:=set_locals ls(dec_clock s))in *.
destruct mark_slot_programs as(Calls & Globals).
pose proof Enter as(vs & A & L & _);rewrite(proj1 M)in L.
pose proof(slot_calls_checked _ _ Calls f vs p ls rt Name L)as Check.
intros a Low;assert(Away:forall i,List.In i mark_safe_slots ->a<>(ev+n2w i)%w).
{ intros i [<-|[<-|[<-|[<-|[]]]]];apply scratch_frame_slot_disjoint;try exact Fr;lia. }
pose proof(frame_slots_separate p en ev _ _ a (proj1 M) Ev (slot_globals_checked _ _ Globals) (slot_calls_checked _ _ Calls) Check Away)as Safe.
exact(run_memory_cell p en a (proj1 M) Safe (p,en)(reached_root _ _) (Qbo.checked_callee _ _ _ _ _ _ (proj1 M) Enter) r t Run).
Qed.
Definition stack_catalog_observation {F}(origin:state 64 F)ev rec (s:state 64 F):=
startup_stack s ev rec /\(forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals s)k=FLOOKUP(globals origin)k) /\
forall a,w2n a+8<=scratchStart ->memory s a=memory origin a.
Lemma stack_call_catalog_observation {F} root (start origin:state 64 F) ev rec:
mapped start ->frame_record ev ->forall site f args,stack_effect f=true ->calls_here site f args ->
preserves_invocation root start (stack_catalog_observation origin ev rec) site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit ((Ex & Cur & Empty & St) & Kx & Wx) Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))checked_stack_catalog_keys k In)as Ks.
exact(preserves_key_sound k 7 f ((proj1(forallb_forall _ _))Ks f(effect_member f Check)) vs p ls rt L (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
assert(Khandler:forall k,List.In k handler_global_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k)by(intros k I;exact(KeysZ k(in_or_app _ _ _(or_introl I)))).
split.
{ split;[unfold active_child;rewrite Khandler by(cbn;auto);exact Ex|split;[rewrite Khandler by(cbn;auto);exact Cur|split]].
- destruct Empty as(w & W);exists w;rewrite Khandler by(cbn;auto);exact W.
- unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ exact(slot_helper_placed x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->.
exact(stack_pop_placed (set_locals ls(dec_clock x)) z ev o Mx Fr Ex St Body Good).
+ apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt (proj1 Mx) Enter)as(-> & Width);exact(stack_push_placed (set_locals ls(dec_clock x)) z ev o Mx Fr Ex St Width Body Good). }

split;[intros k I;exact(eq_trans(KeysZ k I)(Kx k I))|].
intros a Small;rewrite <-(Wx a Small).
unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- exact(catalog_slot_older_words x z f args p ls rt ev o Slot Mx Ex Fr Enter Body a Small).
- apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->.
exact(catalog_pop_older_words(set_locals ls(dec_clock x)) z ev o Mx Fr Ex Body Good a Small).
- apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt (proj1 Mx) Enter)as(-> & Width).
exact(catalog_push_older_words(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good a Small).
Qed.

Theorem stack_phrase_catalog_footprint {F} stmt(s t:state 64 F)ev rec fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->
startup_stack s ev rec ->evaluate(stmt,s)=(r,t) ->launch_flow r ->
startup_stack t ev rec /\(forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Static M Fr Live Run Flow.
set(P:=fun x:state 64 F=>startup_stack x ev rec /\(forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals x)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=scratchStart ->memory x a=memory s a).
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B (St & K & W);split;[exact(startup_stack_data x y ev rec Eq St)|split].
- intros key I;rewrite(f_equal snd Eq:globals y=globals x);exact(K key I).
- intros a L;rewrite(f_equal fst Eq:memory y=memory x);exact(W a L). }
refine(checked_effects_sound stmt s P Transport _ (checked_function_invocation stmt s P Transport stack_effect _ M fuel) M stmt Static s r t (reached_root _ _) (conj Live(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) Run Flow).
exact(stack_call_catalog_observation stmt s s ev rec M Fr).
Qed.
End Qxl.

Module QDb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qld.
Import QEc QEi QDC QFs Qnd Qc2 QFg Qa8 Qj6.
Import Qeg QBI QhC QgV QAS QdP QaI QaB Qa9.
Import asm.
Import lemmas.
Import Q76 Q4s QaU Qba Qc7 Qbz.
Import Qb2C QgM.
Import Qct.
Import Qlp Qxl.
 
Theorem swap_positions_memory {F}(s t:state 64 F) ev i j sp base (cap:word 64) rv:
mapped s ->frame_record ev ->active_child s ev ->has_word s(strlit "i")i ->has_word s(strlit "j")j ->
gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 8=panSem.Word base ->
w2n base+32*w2n cap<=w2n ev ->w2n sp<=w2n cap ->w2n i<w2n sp ->w2n j<w2n sp ->
evaluate(function_body guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->
globals t=globals s /\forall a,outside_interval(w2n base)(32*w2n cap)a ->memory t a=memory s a.
Proof.
intros M Fr Ev I J Height Ptr Gap Size Li Lj Run.
assert(Rd:forall k v,List.In k [8;16] ->gas_cell s ev k=panSem.Word v ->eval s(gas_load(strlit "ev")k)=Some(ValWord v)).
{ intros k v K Cell;apply(frame_slot_read s ev k v Ev);[apply(scalar_frame_access s ev k M Fr);destruct K as[<-|[<-|[]]];vm_compute;congruence|exact Cell]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & A1 & B1 & ->).
change(eval s(gas_load(strlit "ev")16)=Some v1)in A1;rewrite(Rd 16 sp ltac:(cbn;auto) Height)in A1;injection A1 as <-.
set(s1:=set_var(strlit "sp")(ValWord sp)s)in B1.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & A2 & B2 & ->).
change(eval s1(gas_load(strlit "ev")8)=Some v2)in A2.
assert(D:eval s1(gas_load(strlit "ev")8)=Some(ValWord base))by exact(Rd 8 base ltac:(cbn;auto) Ptr).
rewrite D in A2;injection A2 as <-;set(s2:=set_var(strlit "stk")(ValWord base)s1)in B2.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & A3 & B3 & ->).
change(eval s2(swap_address(strlit "i"))=Some v3)in A3.
assert(Sa:has_word s2(strlit "stk")base)by(apply bind_same).
assert(Sh:has_word s2(strlit "sp")sp)by(apply bind_other;[discriminate|apply bind_same]).
assert(Si:has_word s2(strlit "i")i)by(unfold s2,s1;repeat apply bind_other;try discriminate;exact I).
rewrite(swap_address_value s2 _ _ _ _ Sa Sh Si Li)in A3;injection A3 as <-.
set(pa:=swap_pointer base sp i);set(pb:=swap_pointer base sp j);set(s3:=set_var(strlit "pa")(ValWord pa)s2)in B3.
destruct(returned_decl _ _ _ _ _ _ _ B3)as(v4 & u4 & A4 & B4 & ->).
change(eval s3(swap_address(strlit "j"))=Some v4)in A4.
assert(Sj:has_word s3(strlit "j")j)by(unfold s3,s2,s1;repeat apply bind_other;try discriminate;exact J).
assert(Sa3:has_word s3(strlit "stk")base)by(apply bind_other;[discriminate|exact Sa]).
assert(Sh3:has_word s3(strlit "sp")sp)by(apply bind_other;[discriminate|exact Sh]).
rewrite(swap_address_value s3 _ _ _ _ Sa3 Sh3 Sj Lj)in A4;injection A4 as <-.
set(s4:=set_var(strlit "pb")(ValWord pb)s3)in B4.
destruct(returned_decl _ _ _ _ _ _ _ B4)as(va & u5 & ReadA & B5 & ->).
pose proof(quad_setup_width _ _ _ ReadA)as WidthA.
set(s5:=set_var(strlit "a")va s4)in B5.
destruct(returned_decl _ _ _ _ _ _ _ B5)as(vb & u6 & ReadB & B6 & ->).
pose proof(quad_setup_width _ _ _ ReadB)as WidthB.
set(s6:=set_var(strlit "b")vb s5)in B6.
destruct(return_after_store _ _ _ _ _ _ B6)as(u & WriteA & After);destruct(return_after_store _ _ _ _ _ _ After)as(z & WriteB & End).
assert(A:eval s6(Var Local(strlit "pa"))=Some(ValWord pa))by(unfold s6,s5,s4,s3;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VB:eval s6(Var Local(strlit "b"))=Some vb)by(unfold s6;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Band:forall k:word 64,w2n k<w2n sp ->
w2n base<=w2n(swap_pointer base sp k) /\w2n(swap_pointer base sp k)+32<=w2n base+32*w2n cap).
{ intros k K;unfold swap_pointer;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
destruct(Band i Li)as(LoA & HiA);destruct(Band j Lj)as(LoB & HiB);fold pa in LoA,HiA;fold pb in LoB,HiB.
destruct(bounded_store_effect _ _ s6 u None pa 32 A ltac:(pose proof(w2n_lt ev);lia)
ltac:(intros v H;rewrite VB in H;injection H as <-;lia) WriteA)as(Gu & Ku).
destruct(store_keeps_bindings _ _ _ _ WriteA)as(Loc & _).
assert(B:eval u(Var Local(strlit "pb"))=Some(ValWord pb))by(cbn[eval];rewrite Loc;unfold s6,s5,s4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VA:eval u(Var Local(strlit "a"))=Some va)by(cbn[eval];rewrite Loc;unfold s6,s5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(bounded_store_effect _ _ u z None pb 32 B ltac:(pose proof(w2n_lt ev);lia)
ltac:(intros v H;rewrite VA in H;injection H as <-;lia) WriteB)as(Gz & Kz).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
split;[exact(eq_trans Gz Gu)|intros a Out;change(memory z a=memory s a)].
rewrite Kz,Ku;[reflexivity|unfold outside_interval in *;lia..].
Qed.
End QDb.

Module QJ0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qld.
Import QEc QEi QDC QFs Qnd Qc2 QFg Qa8 Qj6.
Import Qeg QBI QhC QgV QAS QdP QaI QaB Qa9.
Import asm.
Import lemmas.
Import Q76 Q4s QaU Qba.
Import QjC Qnb QdZ QCm Qa1 Qc7 Qbz.
Import asm.
Import lemmas.
Import QLK Q9V Qct.
Import Qlp.
Section SwapInvariant.
Context {F:Type} (ev rec:word 64)(P:state 64 F->Prop).
Hypothesis data:forall s t,memory_globals t=memory_globals s ->P s ->P t.
Hypothesis stack:forall s,P s ->startup_stack s ev rec.
Hypothesis phrase:forall stmt s t fuel r,checked_effects(effect_function stack_effect fuel)stmt=true ->
mapped s ->frame_record ev ->P s ->evaluate(stmt,s)=(r,t) ->launch_flow r ->P t.
Hypothesis positions:forall s t i j sp rv,mapped s ->frame_record ev ->has_word s(strlit "i")i ->has_word s(strlit "j")j ->
gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->P s ->
evaluate(function_body guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->P t.
Lemma swap_call_invariant (s t:state 64 F) item sp r:
mapped s ->frame_record ev ->has_word s(strlit "item")item ->gas_cell s ev 16=panSem.Word sp ->w2n item<w2n sp ->
P s ->evaluate(swap_call,s)=(r,t) ->launch_flow r ->
P t.
Proof.
intros M Fr Item Height Fits Live E Flow;unfold swap_call in E;rewrite evaluate_eqn in E;cbn[evaluate_body swap_args extra.OPT_MMAP eval]in E;rewrite Item in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP guest_table(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(function_body guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(data u (set_locals (locals s) u) eq_refl);exact(positions en u (n2w 0) item sp _ M Fr eq_refl eq_refl Height ltac:(change(0<w2n sp);lia) Fits (data s en eq_refl Live) Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.
Theorem op_swap_invariant (s t:state 64 F) item r:
mapped s ->frame_record ev ->has_word s(strlit "item")item ->
P s ->evaluate(function_body guestFn_op_swap,s)=(r,t) ->finish_or_error r ->
P t.
Proof.
intros M Fr Item Live Run Flow;rewrite swap_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(phrase _ s x 1 _ (push_charge_checked _) M Fr Live Charge Flow).
- pose proof(phrase _ s x 1 _ (push_charge_checked _) M Fr Live Charge Logic.I)as Lx.
pose proof(mapped_preserved _ _ _ _ Charge M)as Mx.
pose proof(stack x Lx)as(V & _ & _ & (_base & sp & _cap & _fp & _top & _ & Height & _)).
assert(It:has_word x(strlit "item")item)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Charge);exact Item).
assert(H:eval x(gas_load(strlit "ev")16)=Some(ValWord sp))by(apply(frame_slot_read x ev _ _ V);[apply(scalar_frame_access x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Guard:eval x swap_guard=Some(@ValWord 64 (if w2n sp<=?w2n item then n2w 1 else n2w 0))).
{ unfold swap_guard;change(match FLOOKUP(locals x)(strlit "item") with Some(Val(panSem.Word a))=>match eval x(gas_load(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64 (if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64 (if w2n sp<=?w2n item then n2w 1 else n2w 0))).
rewrite It,H;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(w2n item<?w2n sp)eqn:L, (w2n sp<=?w2n item)eqn:R;try reflexivity;apply N.ltb_lt in L || apply N.ltb_ge in L;apply N.leb_le in R || apply N.leb_gt in R;lia. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<=?w2n item)eqn:Test;cbn[ValWord]in Run.
+ change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_ && _)%bool in Run|];injection Run as <- <-;first[exact Lx|exact(data x (empty_locals x) eq_refl Lx)].
+ change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.leb_gt in Test;destruct(evaluate(swap_call,x))as[[err|]u]eqn:Swap in Run.
* injection Run as <- <-;exact(swap_call_invariant x u item sp _ Mx Fr It Height Test Lx Swap Flow).
* pose proof(swap_call_invariant x u item sp _ Mx Fr It Height Test Lx Swap Logic.I)as Lu.
exact(phrase swap_end u t 1 r eq_refl (mapped_preserved _ _ _ _ Swap Mx) Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction)).
Qed.
Theorem swap_dispatch_invariant b (s t:state 64 F) r:
144<=b<=159 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->
P s ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
P t.
Proof.
intros Range O M Fr Live Run Good;pose proof(swap_byte_route b Range)as L.
unfold QLK.routed_leaf in L;destruct(dispatch_route _ _)as[[cost [leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(dispatch_route_sound _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(swap_locals(n2w(b-143)))(dec_clock s)).
assert(A:has_word en(strlit "item")(n2w(b-143)))by(unfold has_word,en,swap_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Exit:exists result u,evaluate(function_body guestFn_op_swap,en)=(result,u) /\finish_or_error result /\memory_globals t=memory_globals u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(swap_leaf_returns b s t v Range (proj1 M) O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(swap_leaf_exception b s t ex Range (proj1 M) O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
pose proof(op_swap_invariant en u _ result M Fr A (data s en eq_refl Live) Body G)as Lu.
exact(data u t End Lu).
Qed.
End SwapInvariant.
End QJ0.

Module QIY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import QvO.
Import QCm Qld.
Import QuD Qoz QsR.
Import Qr5 QbS QaC QfD Qcm Qlt Qct QwQ Qca Qbz.
Import QnF QDa Qfm QcY Qa8.
Import QIi Qwk QnS.
Import QiZ Qnw Qdm Qrb Qkd QbD QcQ Qjt Qfc QEV QFX.
Import QhB Qp7 Qh3 Qdv Qai Qeq Qb1 QG Qaf Qav QbA Qak QdF Qay QbF.
Import SourceSemantics.

Import QDb QJ0.
Lemma swap_positions_executing {F}(s t:state 64 F)ev rec i j sp rv:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->has_word s(strlit "i")i ->has_word s(strlit "j")j ->
gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->executing_stack_state s ev rec ->
evaluate(function_body guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->
executing_stack_state t ev rec /\observed_equal s t ev rec.
Proof.
intros M Fr Gap I J Height Li Lj ((Ev & R & Empty & Placed) & Bank & Record) Run.
destruct Placed as(b & h & c & fp & top & B & H & C & Size & Limit & Floor & Fit & Top & Fp & Lo & Order & End).
rewrite Height in H;injection H as <-.
destruct Bank as(base & cap & top' & B' & C' & T & Le & Side).
rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-;rewrite Top in T;injection T as <-.
destruct(swap_positions_memory s t ev i j sp b c rv M Fr Ev I J Height B Fit Size Li Lj Run)as(G & Keep).
assert(Flds:forall off,off<=232 ->gas_cell t ev off=gas_cell s ev off).
{ intros off Bound;apply Keep;right;rewrite frame_slot_offset by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Watch:forall a,record_observation ev rec a ->memory t a=memory s a).
{ intros a [(off & Bound & ->)|Hi];apply Keep;unfold outside_interval.
- rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
- lia. }
split;[|intros a (W & _);exact(Watch a W)].
split.
- unfold startup_stack,active_child,empty_word in *;rewrite G;split;[exact Ev|split;[exact R|split;[exact Empty|]]].
exists b,sp,c,fp,top;rewrite !Flds by lia;rewrite G;auto 12.
- split;[exists b,c,top;rewrite !Flds by lia;rewrite G;auto|].
destruct Record as(child & r & A & Cur & _ & Low & _ & Valid);unfold active_child in *;rewrite Ev in A;injection A as <-;rewrite R in Cur;injection Cur as <-.
exists ev,rec;unfold active_child;rewrite G;split;[exact Ev|split;[exact R|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
assert(Cell:forall off,off<64 ->gas_cell t rec off=gas_cell s rec off)by(intros;apply Watch;left;eauto).
destruct Valid as[Tag|Safe];[left;now rewrite Cell by lia|right].
change(saved_words_check(theWord(gas_cell t rec 48))(theWord(gas_cell t rec 56))=true);now rewrite !Cell by lia.
Qed.

Theorem swap_dispatch_executing {F} b(s t:state 64 F)ev rec r:
144<=b<=159 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
executing_stack_state t ev rec /\observed_equal s t ev rec.
Proof.
intros Range O M Fr Gap Live Run Flow.
set(P:=fun x:state 64 F=>executing_stack_state x ev rec /\observed_equal s x ev rec).
refine(swap_dispatch_invariant ev rec P _ _ _ _ b s t r Range O M Fr _ Run Flow).
- intros x y D (S & K);split;[exact(executing_stack_data x y ev rec D S)|].
intros a A;rewrite(f_equal fst D:memory y=memory x);exact(K a A).
- intros x (S & _);exact(proj1 S).
- intros stmt x y fuel rr Checked Mx Fx (S & Words) E Good.
destruct S as(St & Bk & R);split;[exact(executing_stack_phrase stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Good)|].
intros a A;rewrite(stack_phrase_cells stmt x y ev rec fuel rr Checked Mx Fx Gap (conj St(conj Bk R)) E Good a(proj1 A));exact(Words a A).
- intros x y i j sp rv Mx Fx I J H Li Lj (S & W) E.
destruct(swap_positions_executing x y ev rec i j sp rv Mx Fx Gap I J H Li Lj S E)as(Sy & K).
exact(conj Sy(fun a A=>eq_trans(K a A)(W a A))).
- exact(conj Live(fun _ _=>eq_refl)).
Qed.

Import QpN.
Theorem executing_swap_byte_frame {F}(s t:state 64 F) ev rec hp b:
swap_byte_check b=true ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
executing_stack_state s ev rec ->evaluate(frame_dispatch_call,s)=(None,t) ->
executing_stack_state t ev rec /\observed_equal s t ev rec.
Proof.
intros Check Fetch M Fr Low Gap Hp Hi Live Call;apply Bool.orb_true_iff in Check as[Swap|Other].
2:{ exact(executing_placed_byte_frame s t ev rec hp b Other Fetch M Fr Low Gap Hp Hi Live Call). }
apply Bool.andb_true_iff in Swap as(Lo & Up);apply N.leb_le in Lo,Up.
set(en:=dispatch_entry s(n2w b)).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->
executing_stack_state z ev rec /\observed_equal s z ev rec).
{ intros z r Run Good;exact(swap_dispatch_executing b en z ev rec r (conj Lo Up) eq_refl M Fr Gap Live Run Good). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w b) k (proj1 M) Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Keep);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;split.
+ exact(executing_stack_data u t ev rec(f_equal (@memory_globals _)End)(executing_stack_exception entry u ev rec err v Mz Fr Gap Lz Arg Body)).
+ intros a Watch;rewrite(f_equal (@memory 64 F) End:memory t=memory u).
exact(eq_trans(caught_observed entry u ev rec err v Mz Fr Gap (proj1 Lz) Arg Body a Watch)(Keep a Watch)).
Qed.
End QIY.

Module QbLQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qld.
Import QEc QEi QDC QFs Qnd Qc2 QFg Qa8 Qj6.
Import Qeg QBI QhC QgV QAS QdP QaI QaB Qa9.
Import asm.
Import lemmas.
Import Q76 Q4s QaU Qba.
Import QjC Qnb QdZ QCm Qa1 Qc7 Qbz.
Import asm.
Import lemmas.
Import Qmg Qcw1.
Lemma indexed_swap_positions_call {F}(s t:state 64 F)ev rec left_arg right_arg i j sp r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->launch_flow r ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP guest_table(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(function_body guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(indexed_stack_transfer u (set_locals (locals s) u) ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl);exact(stack_swap_indexed_return en u ev rec i j sp _ bs pl rows n bo arr tx log builder msg fence first M Fr eq_refl eq_refl Height FitsI FitsJ (indexed_stack_transfer s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.
End QbLQ.

Module Qaag.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qld.
Import QEc QEi QDC QFs Qnd Qc2 QFg Qa8 Qj6.
Import Qeg QBI QhC QgV QAS QdP QaI QaB Qa9.
Import asm.
Import lemmas.
Import Q76 Q4s QaU Qba.
Import QjC Qnb QdZ QCm Qa1 Qc7 Qbz.
Import asm.
Import lemmas.
Import QbLQ Qmg.
Definition swap_limit (key:mlstring):exp 64:=Op Add[Var Local key;panLang.Const(n2w 1)].
Definition extended_swap_guard key:=Cmp Lower (gas_load(strlit "ev")16)(swap_limit key).
Definition positioned_swap_call (a b:exp 64):prog 64:=panLang.Call(Some(None,None))(strlit "stack_swap_positions")[a;b].
Definition extended_swap_end:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "pc_add")[panLang.Const(n2w 2)])(panLang.Return(panLang.Const(n2w 0))).
Definition guarded_swap_suffix key a b:prog 64:=Seq(If(extended_swap_guard key)(Raise(strlit "EvmErr")(panLang.Const(n2w 2)))panLang.Skip)(Seq(positioned_swap_call a b)extended_swap_end).
Theorem indexed_guarded_swap {F}(x t:state 64 F)ev rec key a b i j mx r bs pl rows n bo arr tx log builder msg fence first:
mapped x ->frame_record ev ->has_word x key mx ->w2n mx+1<dimword 64 ->w2n i<=w2n mx ->w2n j<=w2n mx ->
eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->
indexed_stack_state x ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(guarded_swap_suffix key a b,x)=(r,t) ->finish_or_error r ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Mx Fr Max Fit I J A B Lx Run Flow.
pose proof Lx as((V & _ & _ & (_base & sp & _cap & _fp & _top & _ & Height & _)) & _).
assert(H:eval x(gas_load(strlit "ev")16)=Some(ValWord sp))by(apply(frame_slot_read x ev _ _ V);[apply(scalar_frame_access x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Lim:eval x(swap_limit key)=Some(ValWord(n2w(w2n mx+1)))).
{ cbn[swap_limit eval extra.OPT_MMAP];rewrite Max;change(Some(ValWord(mx+(n2w 1+n2w 0))%w)=Some(ValWord(n2w(w2n mx+1))));rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n mx)at 1;now rewrite word_add_n2w. }
assert(Guard:eval x(extended_swap_guard key)=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
{ unfold extended_swap_guard;change(match eval x(gas_load(strlit "ev")16)with Some(Val(panSem.Word h))=>match eval x(swap_limit key)with Some(Val(panSem.Word l))=>Some(@ValWord 64(if word_cmp Lower h l then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
rewrite H,Lim;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Fit;reflexivity. }
unfold guarded_swap_suffix in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<?w2n mx+1)eqn:Test;cbn[ValWord]in Run.
+ change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_ && _)%bool in Run|];injection Run as <- <-;first[exact Lx|exact(indexed_stack_transfer x (empty_locals x) ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lx)].
+ change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.ltb_ge in Test;destruct(evaluate(positioned_swap_call a b,x))as[[err|]u]eqn:Swap in Run.
* injection Run as <- <-;exact(indexed_swap_positions_call x u ev rec a b i j sp _ bs pl rows n bo arr tx log builder msg fence first Mx Fr A B Height ltac:(lia) ltac:(lia) Lx Swap Flow).
* pose proof(indexed_swap_positions_call x u ev rec a b i j sp _ bs pl rows n bo arr tx log builder msg fence first Mx Fr A B Height ltac:(lia) ltac:(lia) Lx Swap Logic.I)as Lu.
exact(indexed_stack_phrase_flow extended_swap_end u t ev rec 1 r bs pl rows n bo arr tx log builder msg fence first eq_refl (mapped_preserved _ _ _ _ Swap Mx) Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction)).
Qed.
End Qaag.

Module Qbv6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qld.
Import QEc QEi QDC QFs Qnd Qc2 QFg Qa8 Qj6.
Import Qeg QBI QhC QgV QAS QdP QaI QaB Qa9.
Import asm.
Import lemmas.
Import Q76 Q4s QaU Qba.
Import QjC Qnb QdZ QCm Qa1 Qc7 Qbz.
Import asm.
Import lemmas.
Definition decoded_slot:exp 64:=Op And[Op Add[Var Local(strlit "x");panLang.Const(n2w 145)];panLang.Const(n2w 255)].
Lemma decoded_slot_bound {F}(s:state 64 F)w:has_word s(strlit "x")w ->
exists n,eval s decoded_slot=Some(ValWord n) /\ w2n n<256.
Proof.
intro X;cbn[decoded_slot eval extra.OPT_MMAP];rewrite X.
exists(word_and(w+(n2w 145+n2w 0))%w(n2w 255));split;[reflexivity|].
unfold word_and;rewrite w2n_n2w;change(w2n(n2w 255:word 64))with(N.ones 8);rewrite N.land_ones.
assert(B:w2n(w+(n2w 145+n2w 0))%w mod 2^8<256)by(apply N.mod_lt;discriminate).
rewrite N.mod_small;[exact B|change(dimword 64)with 18446744073709551616;lia].
Qed.
Lemma decode_single_returns_byte {F}(s t:state 64 F)w v:has_word s(strlit "x")w ->
evaluate(function_body guestFn_decode_single,s)=(Some(panSem.Return v),t) ->
exists n,v=ValWord n /\w2n n<256.
Proof.
intros X Run;destruct(decoded_slot_bound s w X)as(n & Decoded & Bound).
cbn[function_body guestFn_decode_single body]in Run;fold decoded_slot in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
lazymatch type of Run with context[eval s ?guard]=>destruct(eval s guard)as[[[p]| | ]|]in Run end;try discriminate.
destruct(negb _)in Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Decoded in Run;injection Run as <- <-;exists n;auto.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Raise _ _))in Run;cbn[evaluate_body eval]in Run.
destruct(FLOOKUP _ _)in Run;[destruct(_ && _)%bool in Run|];discriminate.
Qed.
End Qbv6.

Module QbQV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qld.
Import QEc QEi QDC QFs Qnd Qc2 QFg Qa8 Qj6.
Import Qeg QBI QhC QgV QAS QdP QaI QaB Qa9.
Import asm.
Import lemmas.
Import Q76 Q4s QaU Qba.
Import QjC Qnb QdZ QCm Qa1 Qc7 Qbz.
Import asm.
Import lemmas.
Import QbLQ Qmg.
Import Qaag Qbv6 Qbl Qir.
Definition swapn_suffix:=guarded_swap_suffix(strlit "n")(panLang.Const(n2w 0))(Var Local(strlit "n")).
Definition swapn_decode:=DecCall(strlit "n") One (strlit "decode_single")[Var Local(strlit "imm")]swapn_suffix.
Theorem swapn_decode_indexed {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->has_word s(strlit "imm")imm ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(swapn_decode,s)=(r,t) ->finish_or_error r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Imm Live E Flow.
assert(Fn:FLOOKUP guest_table(strlit "decode_single")=Some([(strlit "x",One)],(function_body guestFn_decode_single,One)))by(vm_compute;reflexivity).
unfold swapn_decode in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite Imm in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_decode_single,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_decode_single,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Body M)).
assert(Eq:memory_globals u=memory_globals en).
{ apply(arithmetic_read_only_sound (arithmetic_reader 1)(arithmetic_reader_sound 1)(function_body guestFn_decode_single) ltac:(vm_compute;reflexivity) en u o (proj1 M) Body). }
assert(Lu:indexed_stack_state u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(indexed_stack_same_data s u ev rec bs pl rows n bo arr tx log builder msg fence first Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(decode_single_returns_byte en u imm v eq_refl Body)as(idx & -> & Small).
lazymatch type of E with context[evaluate(swapn_suffix,?st)]=>set(x:=st)in E end.
destruct(evaluate(swapn_suffix,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "n")idx)by(reflexivity).
match goal with |- indexed_stack_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(indexed_stack_transfer last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl)end.
exact(indexed_guarded_swap x last ev rec (strlit "n")(panLang.Const(n2w 0))(Var Local(strlit "n")) (n2w 0) idx idx res bs pl rows n bo arr tx log builder msg fence first Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) (N.le_0_l _) (N.le_refl _) eq_refl Nval (indexed_stack_transfer u x ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- indexed_stack_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(indexed_stack_transfer u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)end.
Qed.
End QbQV.

Module QbLR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qld.
Import QEc QEi QDC QFs Qnd Qc2 QFg Qa8 Qj6.
Import Qeg QBI QhC QgV QAS QdP QaI QaB Qa9.
Import asm.
Import lemmas.
Import Q76 Q4s QaU Qba.
Import QjC Qnb QdZ QCm Qa1 Qc7 Qbz.
Import asm.
Import lemmas.
Import QbLQ Qmg.
Import Qaag Qbv6 Qbl Qir.
Import QbQV Qbp.
Definition swapn_read:=DecCall(strlit "imm") One (strlit "code_imm")[]swapn_decode.
Theorem swapn_read_indexed {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(swapn_read,s)=(r,t) ->finish_or_error r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP guest_table(strlit "code_imm")=Some([],(function_body guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold swapn_read in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Body M)).
assert(Eq:memory_globals u=memory_globals en).
{ apply(arithmetic_read_only_sound (arithmetic_reader 1)(arithmetic_reader_sound 1)(function_body guestFn_code_imm) ltac:(vm_compute;reflexivity) en u o (proj1 M) Body). }
assert(Lu:indexed_stack_state u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(indexed_stack_same_data s u ev rec bs pl rows n bo arr tx log builder msg fence first Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Shapes in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Shapes as(S & T);apply bool_decide_spec in S,T.
destruct(shaped_one v ltac:(congruence))as[imm ->].
lazymatch type of E with context[evaluate(swapn_decode,?st)]=>set(x:=st)in E end.
destruct(evaluate(swapn_decode,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "imm")imm)by(reflexivity).
match goal with |- indexed_stack_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(indexed_stack_transfer last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl)end.
exact(swapn_decode_indexed x last ev rec imm res bs pl rows n bo arr tx log builder msg fence first Mu Fr Nval (indexed_stack_transfer u x ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- indexed_stack_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(indexed_stack_transfer u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)end.
Qed.

Theorem op_swapn_indexed {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_op_swapn,s)=(r,t) ->finish_or_error r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))swapn_read,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(indexed_stack_phrase_flow _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first (push_charge_checked _) M Fr Live Charge Flow).
- exact(swapn_read_indexed x t ev rec r bs pl rows n bo arr tx log builder msg fence first (mapped_preserved _ _ _ _ Charge M) Fr (indexed_stack_phrase_flow _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first (push_charge_checked _) M Fr Live Charge Logic.I) Run Flow).
Qed.
End QbLR.

Module QbHi.
Import Base Classical.
Import words.
Import panLang.
Import panSem.
Import Ast.
Import QT Qgg Qb9C QZ.
Open Scope N_scope.

Definition byte_return_expr (e:exp 64) :=
match e with panLang.LoadByte _ => true | panLang.Const w => w2n w <? 256 | _ => false end.
Lemma code_immediate_byte {F}(s t:state 64 F)v:
evaluate(function_body guestFn_code_imm,s)=(Some(panSem.Return v),t) ->
exists w,v=ValWord w /\ w2n w<256.
Proof.
apply (@all_returns_sound F byte_return_expr (fun v=>exists w,v=ValWord w /\w2n w<256));[|reflexivity].
intros e Test st val Read;destruct e;cbn[byte_return_expr]in Test;try discriminate Test.
- cbn[eval]in Read;injection Read as <-;eexists;split;[reflexivity|now apply N.ltb_lt].
- eapply loaded_value_small;exact Read.
Qed.

Definition exchange_positions (imm:word 64):word 64 * word 64 :=
let k:=word_xor imm (n2w 143) in
let q:=word_lsr k 4 in let r:=word_and k(n2w 15) in
if w2n q <? w2n r then ((q+n2w 1)%w,(r+n2w 1)%w)
else ((r+n2w 1)%w,(n2w 29-q)%w).
Definition exchange_position_check i :=
let '(a,b):=exchange_positions(n2w(N.of_nat i)) in
(w2n a<=?16) && (w2n b<=?29).
Example exchange_positions_checked:forallb exchange_position_check (seq 0 256)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma exchange_positions_bounded (imm:word 64):
w2n imm<256 ->let '(a,b):=exchange_positions imm in w2n a<=16 /\w2n b<=29.
Proof.
intro Byte;pose proof exchange_positions_checked as All.
apply forallb_forall with (x:=N.to_nat(w2n imm)) in All.
- unfold exchange_position_check in All;rewrite N2Nat.id,n2w_w2n in All.
destruct(exchange_positions imm);apply andb_true_iff in All as(A & B);split;now apply N.leb_le.
- apply in_seq;lia.
Qed.
End QbHi.

Module QbLS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qld.
Import QEc QEi QDC QFs Qnd Qc2 QFg Qa8 Qj6.
Import Qeg QBI QhC QgV QAS QdP QaI QaB Qa9.
Import asm.
Import lemmas.
Import Q76 Q4s QaU Qba.
Import QjC Qnb QdZ QCm Qa1 Qc7 Qbz.
Import asm.
Import lemmas.
Import QbLQ Qmg.
Import Qaag Qbv6 Qbl Qir.
Import Q0x.
Definition exchange_suffix:=guarded_swap_suffix(strlit "mx")(Var Local(strlit "n"))(Var Local(strlit "m")).
Definition exchange_max:=DecCall(strlit "mx") One (strlit "max")[Var Local(strlit "n");Var Local(strlit "m")]exchange_suffix.
Theorem exchange_max_indexed {F}(s t:state 64 F)ev rec i j r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->has_word s(strlit "n")i ->has_word s(strlit "m")j ->w2n i<=16 ->w2n j<=29 ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(exchange_max,s)=(r,t) ->finish_or_error r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I J Bi Bj Live E Flow.
assert(Fn:FLOOKUP guest_table(strlit "max")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_max,One)))by(vm_compute;reflexivity).
unfold exchange_max in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite I,J in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_max,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_max,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Body M)).
assert(Eq:memory_globals u=memory_globals en).
{ apply(arithmetic_read_only_sound (arithmetic_reader 1)(arithmetic_reader_sound 1)(function_body guestFn_max) ltac:(vm_compute;reflexivity) en u o (proj1 M) Body). }
assert(Lu:indexed_stack_state u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(indexed_stack_same_data s u ev rec bs pl rows n bo arr tx log builder msg fence first Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
pose proof(guest_select_body false en i j eq_refl eq_refl _ _ Body)as ->.
lazymatch type of E with context[evaluate(exchange_suffix,?st)]=>set(x:=st)in E end.
destruct(evaluate(exchange_suffix,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "mx")(select_word false i j))by(reflexivity).
assert(L:has_word x(strlit "n")i)by(unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(R:has_word x(strlit "m")j)by(unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact J).
pose proof(selected_nat false i j)as Bound;cbn iota in Bound.
match goal with |- indexed_stack_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(indexed_stack_transfer last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl)end.
exact(indexed_guarded_swap x last ev rec (strlit "mx")(Var Local(strlit "n"))(Var Local(strlit "m")) i j (select_word false i j) res bs pl rows n bo arr tx log builder msg fence first Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) ltac:(lia) ltac:(lia) L R (indexed_stack_transfer u x ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- indexed_stack_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(indexed_stack_transfer u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)end.
Qed.
End QbLS.

Module QbQW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qld.
Import QEc QEi QDC QFs Qnd Qc2 QFg Qa8 Qj6.
Import Qeg QBI QhC QgV QAS QdP QaI QaB Qa9.
Import asm.
Import lemmas.
Import Q76 Q4s QaU Qba.
Import QjC Qnb QdZ QCm Qa1 Qc7 Qbz.
Import asm.
Import lemmas.
Import QbLQ Qmg.
Import Qaag Qbv6 Qbl Qir.
Import Q0x.
Import QbHi QbLS.
Definition exlocal (k:mlstring):exp 64:=Var Local k.
Definition exinc (k:mlstring):exp 64:=Op Add[exlocal k;panLang.Const(n2w 1)].
Definition exsub:exp 64:=Op Sub[panLang.Const(n2w 29);exlocal(strlit "q")].
Definition exchange_assign (a b:exp 64):prog 64:=Seq(Assign Local(strlit "n")a)(Assign Local(strlit "m")b).
Definition exchange_branch:prog 64:=
If(Cmp Lower(exlocal(strlit "q"))(exlocal(strlit "r")))
(exchange_assign(exinc(strlit "q"))(exinc(strlit "r")))
(exchange_assign(exinc(strlit "r"))exsub).
Lemma assigned_pair {F}(s t:state 64 F)a b i j:
eval s a=Some(ValWord i) ->(forall u:state 64 F,locals u=locals s |+ (strlit "n",ValWord i) ->eval u b=Some(ValWord j)) ->
evaluate(exchange_assign a b,s)=(None,t) ->
state_frame t=state_frame s /\has_word t(strlit "n")i /\has_word t(strlit "m")j.
Proof.
intros A B Run;unfold exchange_assign in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(is_valid_value _ _ _ _)in Run;[|discriminate];rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite B in Run by reflexivity.
destruct(is_valid_value _ _ _ _)in Run;[|discriminate];injection Run as <-;repeat split;reflexivity.
Qed.
Lemma exinc_value {F}(s:state 64 F)k v:has_word s k v ->eval s(exinc k)=Some(ValWord(v+n2w 1)%w).
Proof. intro V;cbn[exinc exlocal eval extra.OPT_MMAP];rewrite V;change(Some(ValWord(v+(n2w 1+n2w 0))%w)=Some(ValWord(v+n2w 1)%w));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma exchange_branch_positions {F}(s t:state 64 F)q r:
has_word s(strlit "q")q ->has_word s(strlit "r")r ->evaluate(exchange_branch,s)=(None,t) ->
let '(i,j):=if w2n q<?w2n r then ((q+n2w 1)%w,(r+n2w 1)%w) else ((r+n2w 1)%w,(n2w 29-q)%w) in
state_frame t=state_frame s /\has_word t(strlit "n")i /\has_word t(strlit "m")j.
Proof.
intros Q R E;unfold exchange_branch in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval exlocal]in E;rewrite Q,R in E;cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E.
destruct(w2n q<?w2n r).
- change(evaluate(exchange_assign(exinc(strlit "q"))(exinc(strlit "r")),s)=(None,t))in E.
refine(assigned_pair s t _ _ _ _ (exinc_value s _ _ Q) _ E).
intros u Loc;apply exinc_value;unfold has_word;rewrite Loc,FLOOKUP_UPDATE;exact R.
- change(evaluate(exchange_assign(exinc(strlit "r"))exsub,s)=(None,t))in E.
refine(assigned_pair s t _ _ _ _ (exinc_value s _ _ R) _ E).
intros u Loc;cbn[exsub exlocal eval extra.OPT_MMAP];rewrite Loc,FLOOKUP_UPDATE;change(FLOOKUP(locals s)(strlit "q")=Some(ValWord q))in Q;rewrite Q;reflexivity.
Qed.
End QbQW.

Module QbWB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qld.
Import QEc QEi QDC QFs Qnd Qc2 QFg Qa8 Qj6.
Import Qeg QBI QhC QgV QAS QdP QaI QaB Qa9.
Import asm.
Import lemmas.
Import Q76 Q4s QaU Qba.
Import QjC Qnb QdZ QCm Qa1 Qc7 Qbz.
Import asm.
Import lemmas.
Import QbLQ Qmg.
Import Qaag Qbv6 Qbl Qir.
Import Q0x.
Import QbHi QbLS.
Import QbQW.
Definition exchange_selected:=Seq exchange_branch exchange_max.
Theorem exchange_selected_indexed {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->w2n imm<256 ->
let k:=word_xor imm(n2w 143) in has_word s(strlit "q")(word_lsr k 4) ->has_word s(strlit "r")(word_and k(n2w 15)) ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(exchange_selected,s)=(r,t) ->finish_or_error r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Small k Q R Live Run Flow;unfold exchange_selected in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(exchange_branch,s))as[[err|]x]eqn:Branch in Run.
- injection Run as <- <-;exact(indexed_stack_phrase_flow exchange_branch s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first eq_refl M Fr Live Branch Flow).
- pose proof(exchange_branch_positions s x _ _ Q R Branch)as Facts.
pose proof(exchange_positions_bounded imm Small)as Fit;unfold exchange_positions in Fit;fold k in Fit.
destruct(w2n(word_lsr k 4)<?w2n(word_and k(n2w 15)))eqn:Choose;cbn iota in Facts,Fit;
destruct Facts as(E & I & J);destruct Fit as(Bi & Bj);
exact(exchange_max_indexed x t ev rec _ _ r bs pl rows n bo arr tx log builder msg fence first (mapped_preserved _ _ _ _ Branch M) Fr I J Bi Bj (indexed_stack_transfer s x ev rec bs pl rows n bo arr tx log builder msg fence first E Live) Run Flow).
Qed.
End QbWB.

Module QbWC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qld.
Import QEc QEi QDC QFs Qnd Qc2 QFg Qa8 Qj6.
Import Qeg QBI QhC QgV QAS QdP QaI QaB Qa9.
Import asm.
Import lemmas.
Import Q76 Q4s QaU Qba.
Import QjC Qnb QdZ QCm Qa1 Qc7 Qbz.
Import asm.
Import lemmas.
Import QbLQ Qmg.
Import Qaag Qbv6 Qbl Qir.
Import Q0x.
Import QbHi QbLS.
Import QbQW.
Import QbWB.
Definition exk:exp 64:=Op Xor[exlocal(strlit "imm");panLang.Const(n2w 143)].
Definition exq:exp 64:=panLang.Shift ast.Lsr(exlocal(strlit "k"))(panLang.Const(n2w 4)).
Definition exr:exp 64:=Op And[exlocal(strlit "k");panLang.Const(n2w 15)].
Definition exchange_locals:prog 64:=Dec(strlit "k") One exk(Dec(strlit "q") One exq(Dec(strlit "r") One exr(Dec(strlit "n") One (panLang.Const(n2w 0))(Dec(strlit "m") One (panLang.Const(n2w 0))exchange_selected)))).
Lemma ex_word_declaration {F}(s t:state 64 F)key e p w r:
eval s e=Some(ValWord w) ->evaluate(Dec key One e p,s)=(r,t) ->
exists u,evaluate(p,set_var key (ValWord w)s)=(r,u) /\state_frame t=state_frame u.
Proof.
intros W E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite W in E.
assert(Shape:bool_decide(One=shape_of(ValWord w))=true)by(apply bool_decide_spec;reflexivity);rewrite Shape in E;cbn iota in E.
destruct(evaluate(p,set_var key (ValWord w)s))as[o u]eqn:H.
change(evaluate(p,set_locals(locals s |+ (key,ValWord w))s)=(o,u))in H;rewrite H in E;injection E as <- <-;exists u;auto.
Qed.
Theorem exchange_locals_indexed {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->has_word s(strlit "imm")imm ->w2n imm<256 ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(exchange_locals,s)=(r,t) ->finish_or_error r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Imm Small Live Run Flow.
set(k:=word_xor imm(n2w 143)).
assert(K:eval s exk=Some(ValWord k))by(cbn[exk exlocal eval extra.OPT_MMAP];rewrite Imm;reflexivity).
unfold exchange_locals in Run;destruct(ex_word_declaration _ _ _ _ _ _ _ K Run)as(t1 & E1 & F1).
lazymatch type of E1 with evaluate(_,?st)=_=>set(s1:=st)in E1 end.
assert(Q:eval s1 exq=Some(ValWord(word_lsr k 4)))by reflexivity.
destruct(ex_word_declaration _ _ _ _ _ _ _ Q E1)as(t2 & E2 & F2).
lazymatch type of E2 with evaluate(_,?st)=_=>set(s2:=st)in E2 end.
assert(R:eval s2 exr=Some(ValWord(word_and k(n2w 15))))by reflexivity.
destruct(ex_word_declaration _ _ _ _ _ _ _ R E2)as(t3 & E3 & F3).
destruct(ex_word_declaration _ _ _ (panLang.Const(n2w 0)) _ (n2w 0) _ eq_refl E3)as(t4 & E4 & F4).
destruct(ex_word_declaration _ _ _ (panLang.Const(n2w 0)) _ (n2w 0) _ eq_refl E4)as(t5 & E5 & F5).
lazymatch type of E5 with evaluate(_,?st)=_=>set(s5:=st)in E5 end.
apply(indexed_stack_transfer t5 t ev rec bs pl rows n bo arr tx log builder msg fence first ltac:(congruence)).
exact(exchange_selected_indexed s5 t5 ev rec imm r bs pl rows n bo arr tx log builder msg fence first M Fr Small eq_refl eq_refl (indexed_stack_transfer s s5 ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) E5 Flow).
Qed.
End QbWC.

Module QbLT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qld.
Import QEc QEi QDC QFs Qnd Qc2 QFg Qa8 Qj6.
Import Qeg QBI QhC QgV QAS QdP QaI QaB Qa9.
Import asm.
Import lemmas.
Import Q76 Q4s QaU Qba.
Import QjC Qnb QdZ QCm Qa1 Qc7 Qbz.
Import asm.
Import lemmas.
Import QbLQ Qmg.
Import Qaag Qbv6 Qbl Qir.
Import QbQV Qbp.
Import QbHi QbWC.
Definition exchange_guard:prog 64:=match function_body guestFn_op_exchange with Seq _ (DecCall _ _ _ _ (Seq g _))=>g|_=>panLang.Skip end.
Definition exchange_decode:=Seq exchange_guard exchange_locals.
Lemma exchange_decode_indexed {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->has_word s(strlit "imm")imm ->w2n imm<256 ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(exchange_decode,s)=(r,t) ->finish_or_error r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Imm Small Live E Good;unfold exchange_decode in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(exchange_guard,s))as[[err|]x]eqn:G in E.
- injection E as <- <-;exact(indexed_stack_phrase_flow exchange_guard s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first eq_refl M Fr Live G Good).
- assert(x=s)as ->.
{ rewrite evaluate_eqn in G;cbn[exchange_guard function_body guestFn_op_exchange body evaluate_body]in G.
lazymatch type of G with context[eval s ?e]=>destruct(eval s e)as[[[w]| | ]|]in G end;try discriminate.
destruct(negb _)in G;rewrite evaluate_eqn in G;cbn[evaluate_body eval]in G.
- destruct(FLOOKUP _ _)in G;[destruct(_ && _)%bool in G|];discriminate.
- now injection G. }
exact(exchange_locals_indexed s t ev rec imm r bs pl rows n bo arr tx log builder msg fence first M Fr Imm Small Live E Good).
Qed.
Definition exchange_read:=DecCall(strlit "imm") One (strlit "code_imm")[]exchange_decode.
Theorem exchange_read_indexed {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(exchange_read,s)=(r,t) ->finish_or_error r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP guest_table(strlit "code_imm")=Some([],(function_body guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold exchange_read in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Body M)).
assert(Eq:memory_globals u=memory_globals en).
{ apply(arithmetic_read_only_sound (arithmetic_reader 1)(arithmetic_reader_sound 1)(function_body guestFn_code_imm) ltac:(vm_compute;reflexivity) en u o (proj1 M) Body). }
assert(Lu:indexed_stack_state u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(indexed_stack_same_data s u ev rec bs pl rows n bo arr tx log builder msg fence first Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Shapes in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Shapes as(S & T);apply bool_decide_spec in S,T.
destruct(code_immediate_byte en u v Body)as(imm & -> & Small).
lazymatch type of E with context[evaluate(exchange_decode,?st)]=>set(x:=st)in E end.
destruct(evaluate(exchange_decode,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "imm")imm)by(reflexivity).
match goal with |- indexed_stack_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(indexed_stack_transfer last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl)end.
exact(exchange_decode_indexed x last ev rec imm res bs pl rows n bo arr tx log builder msg fence first Mu Fr Nval Small (indexed_stack_transfer u x ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- indexed_stack_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(indexed_stack_transfer u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)end.
Qed.

Theorem op_exchange_indexed {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_op_exchange,s)=(r,t) ->finish_or_error r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))exchange_read,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(indexed_stack_phrase_flow _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first (push_charge_checked _) M Fr Live Charge Flow).
- exact(exchange_read_indexed x t ev rec r bs pl rows n bo arr tx log builder msg fence first (mapped_preserved _ _ _ _ Charge M) Fr (indexed_stack_phrase_flow _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first (push_charge_checked _) M Fr Live Charge Logic.I) Run Flow).
Qed.
End QbLT.

Module QdfR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qld.
Import QEc QEi QDC QFs Qnd Qc2 Qa9 QFg Qa8 Qj6.
Import Qxl Qlp Qct.
Theorem immediate_suffix_catalog_footprint {F}(s t:state 64 F)ev rec nbytes hp r:
mapped s ->frame_record ev ->has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
startup_stack s ev rec ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(immediate_suffix,s)=(r,t) ->finish_or_error r ->
startup_stack t ev rec /\(forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Fr Arg Size (V & C & B & Stack) Hp Hi Run Good.
assert(Buf:exists (x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\has_word x(strlit "nbytes")nbytes /\
w2n hp+32<=w2n heap_limit /\evaluate(immediate_buffer,x)=(r,last) /\memory_globals t=memory_globals last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_allocated_order s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_alloc_exception_order s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Nbytes & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\unchanged_around_bytes x u(w2n hp)(w2n nbytes) /\evaluate(immediate_push_end,u)=(r,z) /\memory_globals last=memory_globals z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_return_order x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_buffer_exception_order x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->gas_cell u ev i=gas_cell s ev i).
{ intros i I;unfold gas_cell;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low & Top & _);change(w2n ev+280<=2965299200)in Top;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);change(w2n heap_limit)with scratchStart in Fit;lia. }
assert(Lu:startup_stack u ev rec).
{ split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts.
}
destruct(stack_phrase_catalog_footprint immediate_push_end u z ev rec 2 r immediate_tail_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction))as(St & Keys & Low).
pose proof(eq_trans End Last)as Exit;split;[exact(startup_stack_data z t ev rec Exit St)|split].
- intros k InK;rewrite(f_equal snd Exit:globals t=globals z),(Keys k InK),Gl;reflexivity.
- intros a Small;rewrite(f_equal fst Exit:memory t=memory z),(Low a ltac:(change(w2n heap_limit)with scratchStart in Hi;lia)).
rewrite Outside by(left;exact Small);now rewrite Mem.
Qed.
End QdfR.

Module QbkI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qld.
Import QEc QEi QDC QFs Qnd Qc2 Qa9 QFg Qa8 Qj6.
Import QdfR Qxl Qlp Qct Qa1 QhS QQF QSW QTi.
Definition push_charge n:=panLang.Call (Some(None,None)) (strlit "charge_gas") [Const (immediate_price n)].
Lemma push_charge_checked n:checked_effects(effect_function stack_effect 1)(push_charge n)=true.
Proof. reflexivity. Qed.
Lemma push_body_catalog {F}(s t:state 64 F)ev rec nbytes hp r:
mapped s ->frame_record ev ->has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
startup_stack s ev rec ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(function_body guestFn_op_push,s)=(r,t) ->finish_or_error r ->
startup_stack t ev rec /\(forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Fr Arg Size Live Hp Hi Run Good;rewrite(immediate_charge_selected s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)immediate_suffix,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as <- <-;destruct(stack_phrase_catalog_footprint _ s u ev rec 1 _ (push_charge_checked nbytes) M Fr Live E Good)as(S & K & W).
split;[exact S|split;[exact K|intros a Small;apply W;change(w2n heap_limit)with scratchStart in Hi;lia]].
- destruct(stack_phrase_catalog_footprint _ s u ev rec 1 _ (push_charge_checked nbytes) M Fr Live E Logic.I)as(S & K & W).
assert(A:has_word u(strlit "nbytes")nbytes)by(unfold has_word;rewrite(discard_call_locals s u _ _ E);exact Arg).
assert(H:heap_ptr_at u hp)by(unfold heap_ptr_at;rewrite K by(apply in_or_app;right;now left);exact Hp).
destruct(immediate_suffix_catalog_footprint u t ev rec nbytes hp r (mapped_preserved _ _ _ _ E M) Fr A Size S H Hi Run Good)as(T & J & Y).
split;[exact T|split;[intros k I;exact(eq_trans(J k I)(K k I))|intros a Fit;rewrite(Y a Fit);apply W;change(w2n heap_limit)with scratchStart in Hi;lia]].
Qed.
Theorem push_dispatch_catalog {F} b (s t:state 64 F)ev rec hp r:
95<=b<=127 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->
startup_stack s ev rec ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
startup_stack t ev rec /\(forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Range O M Fr Live Hp Hi Run Good;pose proof(push_byte_route b Range)as L.
unfold routed_leaf in L;destruct(dispatch_route _ _)as[[cost [leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(dispatch_route_sound _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:has_word en(strlit "nbytes")(n2w(b-95)))by(unfold has_word,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(function_body guestFn_op_push,en)=(result,u) /\finish_or_error result /\memory_globals t=memory_globals u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(push_leaf_returns b s t v Range (proj1 M) O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(push_leaf_exception b s t ex Range (proj1 M) O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
destruct(push_body_catalog en u ev rec _ hp result M Fr A Size Live Hp Hi Body G)as(S & K & W).
split;[exact(startup_stack_data u t ev rec End S)|split].
- intros k I;rewrite(f_equal(fun x=>FLOOKUP(snd x)k)End:FLOOKUP(globals t)k=FLOOKUP(globals u)k);exact(K k I).
- intros a Fit;rewrite(f_equal(fun x=>fst x a)End:memory t a=memory u a);exact(W a Fit).
Qed.
End QbkI.

Module QFY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import asm.
Import Qir QdP Qct Qac Qag QQ QG Qbl Qaf QT QN Qaq QZ QY QbM QaK Qeg QbC Qa4 Qea Qel QdZ QcY QU Qao QJ Qpx Qaag QbLR QbQV QbLT QbLS QbWC QbWB QbQW QbHi Qbv6 Q0x QDC QbO QeW QaT QCm Q76 Qc2 Qaj Qht QaB Qc7 Qan QAq.
Import Qbp QbkI Qbz.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Section ExtendedSwaps.
Context {F:Type}(ev rec:word 64)(P:state 64 F->Prop).
Hypothesis Stack:forall s,P s ->startup_stack s ev rec.
Hypothesis Data:forall s t,memory_globals t=memory_globals s ->P s ->P t.
Hypothesis Checked:forall stmt s t r,In stmt [extended_swap_end;exchange_branch;exchange_guard] ->
mapped s ->frame_record ev ->P s ->evaluate(stmt,s)=(r,t) ->launch_flow r ->P t.
Hypothesis Positions:forall x u a b i j sp r,mapped x ->frame_record ev ->
eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->gas_cell x ev 16=panSem.Word sp ->
w2n i<w2n sp ->w2n j<w2n sp ->P x ->evaluate(positioned_swap_call a b,x)=(r,u) ->launch_flow r ->P u.
Local Lemma Same(s t:state 64 F):state_frame t=state_frame s ->P s ->P t.
Proof. intros E;exact(Data s t(f_equal (@memory_globals F) E)). Qed.
Theorem guarded_swap_preserves (x t:state 64 F)key a b i j mx r:
mapped x ->frame_record ev ->has_word x key mx ->w2n mx+1<dimword 64 ->w2n i<=w2n mx ->w2n j<=w2n mx ->
eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->
P x ->evaluate(guarded_swap_suffix key a b,x)=(r,t) ->finish_or_error r ->
P t.
Proof.
intros Mx Fr Max Fit I J A B Lx Run Flow.
pose proof(Stack x Lx)as(V & _ & _ & (_base & sp & _cap & _fp & _top & _ & Height & _)).
assert(H:eval x(gas_load(strlit "ev")16)=Some(ValWord sp))by(apply(frame_slot_read x ev _ _ V);[apply(scalar_frame_access x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Lim:eval x(swap_limit key)=Some(ValWord(n2w(w2n mx+1)))).
{ cbn[swap_limit eval extra.OPT_MMAP];rewrite Max;change(Some(ValWord(mx+(n2w 1+n2w 0))%w)=Some(ValWord(n2w(w2n mx+1))));rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n mx)at 1;now rewrite word_add_n2w. }
assert(Guard:eval x(extended_swap_guard key)=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
{ unfold extended_swap_guard;change(match eval x(gas_load(strlit "ev")16)with Some(Val(panSem.Word h))=>match eval x(swap_limit key)with Some(Val(panSem.Word l))=>Some(@ValWord 64(if word_cmp Lower h l then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
rewrite H,Lim;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Fit;reflexivity. }
unfold guarded_swap_suffix in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<?w2n mx+1)eqn:Test;cbn[ValWord]in Run.
+ change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_ && _)%bool in Run|];injection Run as <- <-;first[exact Lx|exact(Same x (empty_locals x) eq_refl Lx)].
+ change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.ltb_ge in Test;destruct(evaluate(positioned_swap_call a b,x))as[[err|]u]eqn:Swap in Run.
* injection Run as <- <-;exact(Positions x u a b i j sp _ Mx Fr A B Height ltac:(lia) ltac:(lia) Lx Swap Flow).
* pose proof(Positions x u a b i j sp _ Mx Fr A B Height ltac:(lia) ltac:(lia) Lx Swap Logic.I)as Lu.
exact(Checked extended_swap_end u t r (or_introl eq_refl) (mapped_preserved _ _ _ _ Swap Mx) Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction)).
Qed.

Theorem swapn_decode_preserves (s t:state 64 F)imm r:
mapped s ->frame_record ev ->has_word s(strlit "imm")imm ->P s ->
evaluate(swapn_decode,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr Imm Live E Flow.
assert(Fn:FLOOKUP guest_table(strlit "decode_single")=Some([(strlit "x",One)],(function_body guestFn_decode_single,One)))by(vm_compute;reflexivity).
unfold swapn_decode in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite Imm in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_decode_single,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_decode_single,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Body M)).
assert(Eq:memory_globals u=memory_globals en).
{ apply(arithmetic_read_only_sound (arithmetic_reader 1)(arithmetic_reader_sound 1)(function_body guestFn_decode_single) ltac:(vm_compute;reflexivity) en u o (proj1 M) Body). }
assert(Lu:P u).
{ exact(Data s u Eq Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(decode_single_returns_byte en u imm v eq_refl Body)as(idx & -> & Small).
lazymatch type of E with context[evaluate(swapn_suffix,?st)]=>set(x:=st)in E end.
destruct(evaluate(swapn_suffix,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "n")idx)by(reflexivity).
match goal with |- P ?dst=>apply(Same last dst eq_refl)end.
exact(guarded_swap_preserves x last (strlit "n")(panLang.Const(n2w 0))(Var Local(strlit "n")) (n2w 0) idx idx res Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) (N.le_0_l _) (N.le_refl _) eq_refl Nval (Same u x eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- P ?dst=>exact(Same u dst eq_refl Lu)end.
Qed.

Theorem swapn_read_preserves (s t:state 64 F)r:
mapped s ->frame_record ev ->P s ->
evaluate(swapn_read,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP guest_table(strlit "code_imm")=Some([],(function_body guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold swapn_read in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Body M)).
assert(Eq:memory_globals u=memory_globals en).
{ apply(arithmetic_read_only_sound (arithmetic_reader 1)(arithmetic_reader_sound 1)(function_body guestFn_code_imm) ltac:(vm_compute;reflexivity) en u o (proj1 M) Body). }
assert(Lu:P u).
{ exact(Data s u Eq Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Shapes in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Shapes as(S & T);apply bool_decide_spec in S,T.
destruct(shaped_one v ltac:(congruence))as[imm ->].
lazymatch type of E with context[evaluate(swapn_decode,?st)]=>set(x:=st)in E end.
destruct(evaluate(swapn_decode,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "imm")imm)by(reflexivity).
match goal with |- P ?dst=>apply(Same last dst eq_refl)end.
exact(swapn_decode_preserves x last imm res Mu Fr Nval (Same u x eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- P ?dst=>exact(Same u dst eq_refl Lu)end.
Qed.



Theorem exchange_max_preserves (s t:state 64 F)i j r:
mapped s ->frame_record ev ->has_word s(strlit "n")i ->has_word s(strlit "m")j ->w2n i<=16 ->w2n j<=29 ->P s ->
evaluate(exchange_max,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr I J Bi Bj Live E Flow.
assert(Fn:FLOOKUP guest_table(strlit "max")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_max,One)))by(vm_compute;reflexivity).
unfold exchange_max in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite I,J in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_max,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_max,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Body M)).
assert(Eq:memory_globals u=memory_globals en).
{ apply(arithmetic_read_only_sound (arithmetic_reader 1)(arithmetic_reader_sound 1)(function_body guestFn_max) ltac:(vm_compute;reflexivity) en u o (proj1 M) Body). }
assert(Lu:P u).
{ exact(Data s u Eq Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
pose proof(guest_select_body false en i j eq_refl eq_refl _ _ Body)as ->.
lazymatch type of E with context[evaluate(exchange_suffix,?st)]=>set(x:=st)in E end.
destruct(evaluate(exchange_suffix,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "mx")(select_word false i j))by(reflexivity).
assert(L:has_word x(strlit "n")i)by(unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(R:has_word x(strlit "m")j)by(unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact J).
pose proof(selected_nat false i j)as Bound;cbn iota in Bound.
match goal with |- P ?dst=>apply(Same last dst eq_refl)end.
exact(guarded_swap_preserves x last (strlit "mx")(Var Local(strlit "n"))(Var Local(strlit "m")) i j (select_word false i j) res Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) ltac:(lia) ltac:(lia) L R (Same u x eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- P ?dst=>exact(Same u dst eq_refl Lu)end.
Qed.

Theorem exchange_selected_preserves (s t:state 64 F)imm r:
mapped s ->frame_record ev ->w2n imm<256 ->
let k:=word_xor imm(n2w 143) in has_word s(strlit "q")(word_lsr k 4) ->has_word s(strlit "r")(word_and k(n2w 15)) ->
P s ->
evaluate(exchange_selected,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr Small k Q R Live Run Flow;unfold exchange_selected in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(exchange_branch,s))as[[err|]x]eqn:Branch in Run.
- injection Run as <- <-;exact(Checked exchange_branch s x _ (or_intror(or_introl eq_refl)) M Fr Live Branch Flow).
- pose proof(exchange_branch_positions s x _ _ Q R Branch)as Facts.
pose proof(exchange_positions_bounded imm Small)as Fit;unfold exchange_positions in Fit;fold k in Fit.
destruct(w2n(word_lsr k 4)<?w2n(word_and k(n2w 15)))eqn:Choose;cbn iota in Facts,Fit;
destruct Facts as(E & I & J);destruct Fit as(Bi & Bj);
exact(exchange_max_preserves x t _ _ r (mapped_preserved _ _ _ _ Branch M) Fr I J Bi Bj (Same s x E Live) Run Flow).
Qed.

Theorem exchange_locals_preserves (s t:state 64 F)imm r:
mapped s ->frame_record ev ->has_word s(strlit "imm")imm ->w2n imm<256 ->P s ->
evaluate(exchange_locals,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr Imm Small Live Run Flow.
set(k:=word_xor imm(n2w 143)).
assert(K:eval s exk=Some(ValWord k))by(cbn[exk exlocal eval extra.OPT_MMAP];rewrite Imm;reflexivity).
unfold exchange_locals in Run;destruct(ex_word_declaration _ _ _ _ _ _ _ K Run)as(t1 & E1 & F1).
lazymatch type of E1 with evaluate(_,?st)=_=>set(s1:=st)in E1 end.
assert(Q:eval s1 exq=Some(ValWord(word_lsr k 4)))by reflexivity.
destruct(ex_word_declaration _ _ _ _ _ _ _ Q E1)as(t2 & E2 & F2).
lazymatch type of E2 with evaluate(_,?st)=_=>set(s2:=st)in E2 end.
assert(R:eval s2 exr=Some(ValWord(word_and k(n2w 15))))by reflexivity.
destruct(ex_word_declaration _ _ _ _ _ _ _ R E2)as(t3 & E3 & F3).
destruct(ex_word_declaration _ _ _ (panLang.Const(n2w 0)) _ (n2w 0) _ eq_refl E3)as(t4 & E4 & F4).
destruct(ex_word_declaration _ _ _ (panLang.Const(n2w 0)) _ (n2w 0) _ eq_refl E4)as(t5 & E5 & F5).
lazymatch type of E5 with evaluate(_,?st)=_=>set(s5:=st)in E5 end.
apply(Same t5 t ltac:(congruence)).
exact(exchange_selected_preserves s5 t5 imm r M Fr Small eq_refl eq_refl (Same s s5 eq_refl Live) E5 Flow).
Qed.

Lemma exchange_decode_preserves (s t:state 64 F)imm r:
mapped s ->frame_record ev ->has_word s(strlit "imm")imm ->w2n imm<256 ->P s ->
evaluate(exchange_decode,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr Imm Small Live E Good;unfold exchange_decode in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(exchange_guard,s))as[[err|]x]eqn:G in E.
- injection E as <- <-;exact(Checked exchange_guard s x _ (or_intror(or_intror(or_introl eq_refl))) M Fr Live G Good).
- assert(x=s)as ->.
{ rewrite evaluate_eqn in G;cbn[exchange_guard function_body guestFn_op_exchange body evaluate_body]in G.
lazymatch type of G with context[eval s ?e]=>destruct(eval s e)as[[[w]| | ]|]in G end;try discriminate.
destruct(negb _)in G;rewrite evaluate_eqn in G;cbn[evaluate_body eval]in G.
- destruct(FLOOKUP _ _)in G;[destruct(_ && _)%bool in G|];discriminate.
- now injection G. }
exact(exchange_locals_preserves s t imm r M Fr Imm Small Live E Good).
Qed.

Theorem exchange_read_preserves (s t:state 64 F)r:
mapped s ->frame_record ev ->P s ->
evaluate(exchange_read,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP guest_table(strlit "code_imm")=Some([],(function_body guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold exchange_read in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Body M)).
assert(Eq:memory_globals u=memory_globals en).
{ apply(arithmetic_read_only_sound (arithmetic_reader 1)(arithmetic_reader_sound 1)(function_body guestFn_code_imm) ltac:(vm_compute;reflexivity) en u o (proj1 M) Body). }
assert(Lu:P u).
{ exact(Data s u Eq Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Shapes in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Shapes as(S & T);apply bool_decide_spec in S,T.
destruct(code_immediate_byte en u v Body)as(imm & -> & Small).
lazymatch type of E with context[evaluate(exchange_decode,?st)]=>set(x:=st)in E end.
destruct(evaluate(exchange_decode,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "imm")imm)by(reflexivity).
match goal with |- P ?dst=>apply(Same last dst eq_refl)end.
exact(exchange_decode_preserves x last imm res Mu Fr Nval Small (Same u x eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- P ?dst=>exact(Same u dst eq_refl Lu)end.
Qed.


End ExtendedSwaps.

Section ChargedExtendedSwaps.
Context {F:Type}(ev rec:word 64)(P:state 64 F->Prop).
Hypothesis Stack:forall s,P s ->startup_stack s ev rec.
Hypothesis Data:forall s t,memory_globals t=memory_globals s ->P s ->P t.
Hypothesis Checked:forall stmt s t fuel r,checked_effects(effect_function stack_effect fuel)stmt=true ->
mapped s ->frame_record ev ->P s ->evaluate(stmt,s)=(r,t) ->launch_flow r ->P t.
Hypothesis Positions:forall x u a b i j sp r,mapped x ->frame_record ev ->
eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->gas_cell x ev 16=panSem.Word sp ->
w2n i<w2n sp ->w2n j<w2n sp ->P x ->evaluate(positioned_swap_call a b,x)=(r,u) ->launch_flow r ->P u.
Local Lemma checked_swap_tail stmt s t r:In stmt [extended_swap_end;exchange_branch;exchange_guard] ->
mapped s ->frame_record ev ->P s ->evaluate(stmt,s)=(r,t) ->launch_flow r ->P t.
Proof. intros [<-|[<-|[<-|[]]]];apply(Checked _ s t 1 r);reflexivity. Qed.
Theorem op_swapn_preserves (s t:state 64 F)r:
mapped s ->frame_record ev ->P s ->
evaluate(function_body guestFn_op_swapn,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))swapn_read,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(Checked _ s x 1 _ (push_charge_checked _) M Fr Live Charge Flow).
- exact(swapn_read_preserves ev rec P Stack Data checked_swap_tail Positions x t r (mapped_preserved _ _ _ _ Charge M) Fr (Checked _ s x 1 _ (push_charge_checked _) M Fr Live Charge Logic.I) Run Flow).
Qed.
Theorem op_exchange_preserves (s t:state 64 F)r:
mapped s ->frame_record ev ->P s ->
evaluate(function_body guestFn_op_exchange,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))exchange_read,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(Checked _ s x 1 _ (push_charge_checked _) M Fr Live Charge Flow).
- exact(exchange_read_preserves ev rec P Stack Data checked_swap_tail Positions x t r (mapped_preserved _ _ _ _ Charge M) Fr (Checked _ s x 1 _ (push_charge_checked _) M Fr Live Charge Logic.I) Run Flow).
Qed.
End ChargedExtendedSwaps.
End QFY.

Module QOz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qld.
Import QEc QEi QDC QFs Qnd Qc2 QFg Qa8 Qj6.
Import Qeg QBI QhC QgV QAS QdP QaI QaB Qa9.
Import asm.
Import lemmas.
Import Q76 Q4s QaU Qba Qc7 Qbz.
Import Qb2C QgM.
Import Qct.
Import Qlp Qxl.
Definition swap_catalog_state {F}(origin s:state 64 F)ev rec:=
startup_stack s ev rec /\
(forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals s)k=FLOOKUP(globals origin)k) /\
forall a,w2n a+8<=scratchStart ->memory s a=memory origin a.
Lemma swap_catalog_data {F}(origin s t:state 64 F)ev rec:
memory_globals t=memory_globals s ->swap_catalog_state origin s ev rec ->swap_catalog_state origin t ev rec.
Proof.
intros E (S & K & W);split;[exact(startup_stack_data s t ev rec E S)|split].
- intros k In;rewrite(f_equal snd E:globals t=globals s);exact(K k In).
- intros a B;rewrite(f_equal fst E:memory t=memory s);exact(W a B).
Qed.


Import QDb.
Lemma swap_positions_catalog_return {F}(origin s t:state 64 F)ev rec i j sp rv:
mapped s ->frame_record ev ->has_word s(strlit "i")i ->has_word s(strlit "j")j ->
gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
swap_catalog_state origin s ev rec ->
evaluate(function_body guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->
swap_catalog_state origin t ev rec.
Proof.
intros M Fr I J Height Li Lj ((Ev & R & Empty & St) & Keys & Words) Run.
destruct St as(base & h & cap & fp & top & Ptr & Ht & Cap & Size & Limit & Floor & Gap & Rest).
rewrite Height in Ht;injection Ht as <-.
destruct(swap_positions_memory s t ev i j sp base cap rv M Fr Ev I J Height Ptr Gap Size Li Lj Run)as(G & Keep).
assert(Fields:forall off,off<=232 ->gas_cell t ev off=gas_cell s ev off).
{ intros off Bound;apply Keep;right;rewrite frame_slot_offset by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split;[unfold active_child in *;now rewrite G|split;[now rewrite G|split;[unfold empty_word in *;now rewrite G|]]].
exists base,sp,cap,fp,top;rewrite !Fields by lia;rewrite G;auto 9.
- split;[intros k In;rewrite G;exact(Keys k In)|].
intros a A;rewrite Keep;[exact(Words a A)|left;lia].
Qed.
End QOz.

Module Qaox.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qld.
Import QEc QEi QDC QFs Qnd Qc2 QFg Qa8 Qj6.
Import Qeg QBI QhC QgV QAS QdP QaI QaB Qa9.
Import asm.
Import lemmas.
Import Q76 Q4s QaU Qba.
Import QjC Qnb QdZ QCm Qa1 Qc7 Qbz.
Import asm.
Import lemmas.
Import QLK Q9V Qct.
Import Qxl QOz Qlp.
Lemma swap_catalog_phrase {F}(origin:state 64 F)stmt (s t:state 64 F)ev rec fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->
swap_catalog_state origin s ev rec ->evaluate(stmt,s)=(r,t) ->launch_flow r ->
swap_catalog_state origin t ev rec.
Proof.
intros Static M Fr (St & K & W) Run Flow.
destruct(stack_phrase_catalog_footprint stmt s t ev rec fuel r Static M Fr St Run Flow)as(St' & K' & W').
exact(conj St'(conj(fun k H=>eq_trans(K' k H)(K k H))(fun a H=>eq_trans(W' a H)(W a H)))).
Qed.
Import QJ0.




Theorem swap_dispatch_catalog {F} b (origin s t:state 64 F)ev rec r:
144<=b<=159 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->
swap_catalog_state origin s ev rec ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
swap_catalog_state origin t ev rec.
Proof. exact(swap_dispatch_invariant ev rec (fun x=>swap_catalog_state origin x ev rec)
(fun x y=>swap_catalog_data origin x y ev rec)(fun _ H=>proj1 H)
(fun stmt x y=>swap_catalog_phrase origin stmt x y ev rec)
(fun x y=>swap_positions_catalog_return origin x y ev rec) b s t r). Qed.
End Qaox.

Module QHu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import QvO.
Import Qct Qlp.
Import QOz Qaox QLK.
Definition catalog_interval {F}(origin s:state 64 F)ev rec lo:=
startup_stack s ev rec /\(forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals s)k=FLOOKUP(globals origin)k) /\
forall a,lo<=w2n a ->w2n a+8<=scratchStart ->memory s a=memory origin a.
Lemma catalog_interval_data {F}(origin s t:state 64 F)ev rec lo:
memory_globals t=memory_globals s ->catalog_interval origin s ev rec lo ->catalog_interval origin t ev rec lo.
Proof.
intros D (St & K & W);split;[exact(startup_stack_data s t ev rec D St)|split].
- intros k In;rewrite(f_equal snd D:globals t=globals s);exact(K k In).
- intros a Above Below;rewrite(f_equal fst D:memory t=memory s);exact(W a Above Below).
Qed.
Theorem dispatch_frame_interval {F}(s t:state 64 F)ev rec op lo:
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->
catalog_interval s z ev rec lo) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,lo<=w2n a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Transfer Call;set(en:=dispatch_entry s op)in *.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as(S & K & Words);split;[exact(startup_stack_data z _ ev rec eq_refl S)|split;[intros key I;exact(K key(in_or_app _ _ _(or_intror I)))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez & Cz & Bz & Sz) & Keys & Words).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(exception_stack_placement entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku & Wu).
split;[apply(startup_stack_data u t ev rec(f_equal (@memory_globals F) End));exact Su|split].
+ intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key I)(Keys key(in_or_app _ _ _(or_intror I)))).
+ intros a Above Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Above Small)).
Qed.
Theorem dispatch_frame_from_catalog {F}(s t:state 64 F)ev rec op:
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->
swap_catalog_state s z ev rec) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Pass Run.
destruct(dispatch_frame_interval s t ev rec op 0 Fetch M Fr Low Gap St
(fun z r E G=>let h:=Pass z r E G in conj(proj1 h)(conj(proj1(proj2 h))(fun a _=>proj2(proj2 h)a))) Run)
as(Seen & Keys & W).
exact(conj Seen(conj Keys(fun a=>W a(N.le_0_l _)))).
Qed.

Theorem swap_byte_catalog {F}(s t:state 64 F)ev rec b:
144<=b<=159 ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Range Fetch M Fr Low Gap St.
apply(dispatch_frame_from_catalog s t ev rec (n2w b) Fetch M Fr Low Gap St).
intros z r Run Good;exact(swap_dispatch_catalog b s (dispatch_entry s(n2w b)) z ev rec r Range
eq_refl M Fr (conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) Run Good).
Qed.
End QHu.

Module QcaV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qld.
Import QEc QEi QDC QFs Qnd Qc2 QFg Qa8 Qj6.
Import Qeg QBI QhC QgV QAS QdP QaI QaB Qa9.
Import asm.
Import lemmas.
Import QgM Qef Q76.
Import Qaok QaoH Qaol QeR QLm Qbq Qax Qame Qb5.
Import QYZ QOz Qaox Qxl Qct Qlp.
Lemma catalog_pc_store {F}(origin s t:state 64 F)ev rec a e r:
frame_record ev ->eval s a=Some(ValWord(ev+n2w 0)%w) ->(forall v,eval s e=Some v ->exists w,v=ValWord w) ->
swap_catalog_state origin s ev rec ->evaluate(panLang.Store a e,s)=(r,t) ->
swap_catalog_state origin t ev rec.
Proof.
intros Fr A Width ((V & C & B & Stack) & Keys & Words) E;pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct(bounded_store_effect a e s t r (ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia) ltac:(intros v Read;destruct(Width v Read)as(w & ->);cbn;lia) E)as(Gl & Keep).
split.
{ split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Fields);exists base,h,cap,fp,top;unfold gas_cell in *;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite !Off by lia;lia. }
split;[intros k In;rewrite Gl;exact(Keys k In)|].
intros a0 Below;rewrite Keep;[exact(Words a0 Below)|left;rewrite Off by lia;lia].
Qed.
Import QRS Qbl.
Section Regions.
Context {F:Type}(root:prog 64)(start origin:state 64 F)(ev rec:word 64).
Local Abbreviation P:=(fun x=>swap_catalog_state origin x ev rec).
Lemma checked_catalog_regions (leaf:prog 64->bool) fuel:
mapped start ->frame_record ev ->
(forall p,leaf p=true ->preserves_phrase root start P p) ->
forall p,invariant_check (fun q=>leaf q ||checked_effects(effect_function stack_effect fuel)q)
(writes_or_reads(effect_function stack_effect fuel)) p=true ->preserves_phrase root start P p.
Proof.
intros M Fr Special p Check.
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y E _ _;exact(swap_catalog_data origin x y ev rec E)).
refine(framed_invariant_check root start P T _ _ _ _ M p Check).
- intros q H;apply orb_true_iff in H as[Chosen|Old];[exact(Special q Chosen)|].
intros x r t At L Run Flow;exact(swap_catalog_phrase origin q x t ev rec fuel r Old (path_mapped _ _ _ _ M At) Fr L Run Flow).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+ intros x body ls rt r z At L Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & A & Look & _);rewrite(proj1 Mx)in Look;pose proof(arithmetic_reader_sound 5 f Read vs body ls rt Look (set_locals ls(dec_clock x)) z r (proj1 Mx) E)as Eq.
exact(T x z Eq (proj1(evaluate_invariants _ _ _ _ E))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))) L).
+ exact(checked_function_invocation root start P T stack_effect (stack_call_catalog_observation root start origin ev rec M Fr) M fuel site f args Write Here).
Qed.
End Regions.
Theorem jump_body_catalog {F} conditional(origin s t:state 64 F)ev rec r:
mapped s ->frame_record ev ->swap_catalog_state origin s ev rec ->
evaluate(jump_body conditional,s)=(r,t) ->launch_flow r ->swap_catalog_state origin t ev rec.
Proof.
intros M Fr L Run Flow.
refine(checked_catalog_regions _ s origin ev rec jump_dest_write 2 M Fr _ _ (jump_checked_dest conditional) s r t(reached_root _ _) L Run Flow).
intros q Ch x res y At Live E Good;pose proof(jump_mark_shape q Ch)as ->.
pose proof(proj1(proj1 Live))as Ev.
refine(catalog_pc_store origin x y ev rec _ _ res Fr (gas_address_eval x _ ev 0 Ev) _ Live E).
exact(scoped_projection_stores jump_dest_write jump_dest_helpers jump_helpers_exclude_dest (jump_body conditional) FEMPTY (jump_scoped_dest conditional) s x _ _ (proj1 M) ltac:(intros k sh Bad;discriminate Bad) At Ch).
Qed.
End QcaV.

Module Qqn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import extra.
Import QQ QG Qa4 Qag.
Import QcaV QYZ QOz QHu Qct Qlp QhS.
Lemma nullary_catalog_dispatch {F}(s t:state 64 F)op f p (P:state 64 F->Prop) r:
(exists cost,dispatch_route op dispatcher=Some(cost,Some(nullary_leaf f))) ->
lookup_code guest_table f (@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->
has_word s(strlit "op")op ->mapped s ->
(forall x y,memory_globals y=memory_globals x ->P x ->P y) ->
(forall z out,evaluate(p,set_locals FEMPTY(dec_clock s))=(out,z) ->finish_or_error out ->P z) ->
evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros(cost & Route) Look Op M Move Body Run Flow.
destruct(dispatch_route_sound _ _ _ Route s Op)as(_ & Eq & _);rewrite Eq in Run.
unfold nullary_leaf in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(proj1 M),Look in Run;destruct(clock s=?0);[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals FEMPTY(dec_clock s)))as[[o|]u]eqn:Inner.
2:{ injection Run as <- <-;contradiction. }
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction].
eapply(Move u);[reflexivity|exact(Body u _ eq_refl Logic.I)].
- injection Run as <- <-;eapply(Move u);[reflexivity|exact(Body u _ eq_refl Flow)].
Qed.

Local Transparent dispatcher guest_table.
Definition jump_byte (conditional:bool):N:=if conditional then 87 else 86.
Definition jump_name (conditional:bool):=if conditional then strlit "op_jumpi" else strlit "op_jump".
Lemma jump_route_entry conditional:
(exists cost,dispatch_route (n2w(jump_byte conditional)) dispatcher=Some(cost,Some(nullary_leaf(jump_name conditional)))) /\
lookup_code guest_table (jump_name conditional) (@nil(panSem.v 64))=Some(jump_body conditional,(FEMPTY,One)).
Proof.
destruct conditional;split;try solve[vm_compute;eexists;reflexivity];
unfold lookup_code;match goal with |-context[FLOOKUP guest_table ?f]=>match goal with |-_=Some(?p,_) =>
assert(H:FLOOKUP guest_table f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end;
match goal with |-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem jump_frame_catalog {F} conditional(s t:state 64 F)ev rec:
eval s frame_opcode_fetch=Some(ValWord(n2w(jump_byte conditional))) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St.
apply(dispatch_frame_from_catalog s t ev rec _ Fetch M Fr Low Gap St).
intros z r Run Good;set(en:=dispatch_entry s(n2w(jump_byte conditional)))in *.
destruct(jump_route_entry conditional)as(Route & Look).
apply(nullary_catalog_dispatch en z _ _ _ (fun x=>swap_catalog_state s x ev rec) r Route Look eq_refl M
(fun x y=>swap_catalog_data s x y ev rec));[|exact Run|exact Good].
intros t' out Body Flow;apply(jump_body_catalog conditional s (set_locals FEMPTY(dec_clock en)) t' ev rec out
M Fr (conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) Body).
destruct out as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
Qed.
End Qqn.

Module Qb22.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import QvO.
Import Qef QafW QgM Qct.
Import QhS QYC Qpx QCa.
Import Qmg.
Lemma nullary_indexed_dispatch {F}(s t:state 64 F)op f p ev rec r bs pl rows n bo arr tx log builder msg fence first:
(exists cost,dispatch_route op dispatcher=Some(cost,Some(nullary_leaf f))) ->lookup_code guest_table f (@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->
has_word s(strlit "op")op ->mapped s ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
(forall z out,evaluate(p,set_locals FEMPTY(dec_clock s))=(out,z) ->finish_or_error out ->
indexed_stack_state z ev rec bs pl rows n bo arr tx log builder msg fence first) ->
evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(cost & Route) Look Op M Live Body Run Flow.
destruct(dispatch_route_sound _ _ _ Route s Op)as(_ & Eq & _);rewrite Eq in Run.
unfold nullary_leaf in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(proj1 M),Look in Run;destruct(clock s=?0);[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals FEMPTY(dec_clock s)))as[[o|]u]eqn:Inner.
2:{ injection Run as <- <-;contradiction. }
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction].
eapply(indexed_stack_transfer u);[reflexivity|exact(Body u _ eq_refl Logic.I)].
- injection Run as <- <-;eapply(indexed_stack_transfer u);[reflexivity|exact(Body u _ eq_refl Flow)].
Qed.
End Qb22.

Module QEW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import QvO.
Import Qef QafW QgM Qct.
Import QhS QYC Qpx QCa.
Lemma nullary_dispatch_frame {F}(s t:state 64 F)op f p r(P:state 64 F->Prop):
(forall x y,state_frame y=state_frame x ->P x ->P y) ->
(exists cost,dispatch_route op dispatcher=Some(cost,Some(nullary_leaf f))) ->lookup_code guest_table f (@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->
has_word s(strlit "op")op ->mapped s ->
(forall z out,clock s<>0 ->evaluate(p,set_locals FEMPTY(dec_clock s))=(out,z) ->finish_or_error out ->P z) ->
evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros Frame (cost & Route) Look Op M Body Run Flow.
destruct(dispatch_route_sound _ _ _ Route s Op)as(_ & Eq & _);rewrite Eq in Run.
unfold nullary_leaf in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(proj1 M),Look in Run;destruct(clock s=?0)eqn:Tick;[injection Run as <- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals FEMPTY(dec_clock s)))as[[o|]u]eqn:Inner.
2:{ injection Run as <- <-;contradiction. }
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction].
eapply(Frame u);[reflexivity|exact(Body u _ Tick eq_refl Logic.I)].
- injection Run as <- <-;eapply(Frame u);[reflexivity|exact(Body u _ Tick eq_refl Flow)].
Qed.
End QEW.

Module Qx9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import asm.
Import Parameters.
Import QFY Qaag QHu Qaox QOz Qqn Qlp Qah QbO QaT Qac QbC Qct Qaf QQ QY QT QN Qaq QZ QjC Qnb Qa4 QG Qpx Qbf QU QaK QaB Qaj QdZ Qb22 QEW.
Import QhS.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher.
Lemma positioned_catalog_call {F}(origin s t:state 64 F)ev rec left_arg right_arg i j sp r:
mapped s ->frame_record ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
swap_catalog_state origin s ev rec ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->launch_flow r ->
swap_catalog_state origin t ev rec.
Proof.
intros M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP guest_table(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(function_body guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(swap_catalog_data origin u (set_locals (locals s) u) ev rec eq_refl);exact(swap_positions_catalog_return origin en u ev rec i j sp _ M Fr eq_refl eq_refl Height FitsI FitsJ (swap_catalog_data origin s en ev rec eq_refl Live) Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.

Local Transparent dispatcher guest_table.
Definition extended_swap_byte (exchange:bool):N:=if exchange then 232 else 231.
Definition extended_swap_name (exchange:bool):=if exchange then strlit "op_exchange" else strlit "op_swapn".
Definition extended_swap_body (exchange:bool):=if exchange then function_body guestFn_op_exchange else function_body guestFn_op_swapn.
Lemma extended_swap_route exchange:
(exists cost,dispatch_route (n2w(extended_swap_byte exchange)) dispatcher=Some(cost,Some(nullary_leaf(extended_swap_name exchange)))) /\
lookup_code guest_table (extended_swap_name exchange) (@nil(panSem.v 64))=Some(extended_swap_body exchange,(FEMPTY,One)).
Proof.
destruct exchange;split;try solve[vm_compute;eexists;reflexivity];
unfold lookup_code;match goal with |-context[FLOOKUP guest_table ?f]=>match goal with |-_=Some(?p,_) =>
assert(H:FLOOKUP guest_table f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end;
match goal with |-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem extended_swap_frame {F} exchange(s t:state 64 F)ev rec:
eval s frame_opcode_fetch=Some(ValWord(n2w(extended_swap_byte exchange))) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St.
apply(dispatch_frame_from_catalog s t ev rec _ Fetch M Fr Low Gap St).
intros z r Run Good;set(en:=dispatch_entry s(n2w(extended_swap_byte exchange)))in *.
destruct(extended_swap_route exchange)as(Route & Look).
apply(nullary_catalog_dispatch en z _ _ _ (fun x=>swap_catalog_state s x ev rec) r Route Look eq_refl M
(fun x y=>swap_catalog_data s x y ev rec));[|exact Run|exact Good].
intros u out Body Flow.
set(entry:=set_locals FEMPTY(dec_clock en))in *.
assert(Live:swap_catalog_state s entry ev rec)by(exact(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))).
destruct exchange;
[refine(op_exchange_preserves ev rec (fun x=>swap_catalog_state s x ev rec) _ _ _ _ entry u out M Fr Live Body Flow)|
refine(op_swapn_preserves ev rec (fun x=>swap_catalog_state s x ev rec) _ _ _ _ entry u out M Fr Live Body Flow)];
first [exact(fun x (h:swap_catalog_state s x ev rec)=>proj1 h)
|exact(fun x y=>swap_catalog_data s x y ev rec)
|exact(fun stmt x y=>swap_catalog_phrase s stmt x y ev rec)
|exact(fun x y=>positioned_catalog_call s x y ev rec)].
Qed.
End Qx9.

Module QiD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import QvO.
Import QCm Qld.
Import QuD Qoz QsR.
Import Qr5 QbS QaC QfD Qcm Qlt Qct QwQ Qca Qbz.
Import QnF QDa Qfm QcY Qa8.
Import QIi Qwk QnS.
Import QiZ Qnw Qdm Qrb Qkd QbD QcQ Qjt Qfc QEV QFX.
Import QhB Qp7 Qh3 Qdv Qai Qeq Qb1 QG Qaf Qav QbA Qak QdF Qay QbF.
Import SourceSemantics.

Import QDb QJ0.
Import QIY Qx9 QFY Qqn QjC Qnb QEW QpN.
Definition bank_words {F}(origin x:state 64 F) ev rec:=executing_stack_state x ev rec /\observed_equal origin x ev rec.
Lemma bank_words_data {F}(origin x y:state 64 F)ev rec:
memory_globals y=memory_globals x ->bank_words origin x ev rec ->bank_words origin y ev rec.
Proof.
intros D (S & K);split;[exact(executing_stack_data x y ev rec D S)|].
intros a A;rewrite(f_equal fst D:memory y=memory x);exact(K a A).
Qed.
Lemma executing_positioned_call {F}(origin s t:state 64 F)ev rec left_arg right_arg i j sp r:
w2n rec+104<=w2n ev ->mapped s ->frame_record ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
bank_words origin s ev rec ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->launch_flow r ->
bank_words origin t ev rec.
Proof.
intros Gap M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP guest_table(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(function_body guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(bank_words_data origin u (set_locals(locals s)u) ev rec eq_refl).
destruct Live as(L & W).
destruct(swap_positions_executing en u ev rec i j sp v M Fr Gap eq_refl eq_refl Height FitsI FitsJ L Body)as(N & K).
exact(conj N(fun a A=>eq_trans(K a A)(W a A))).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.


Theorem executing_extended_swap {F} exchange(s t:state 64 F) ev rec:
eval s frame_opcode_fetch=Some(ValWord(n2w(extended_swap_byte exchange))) ->mapped s ->frame_record ev ->
w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->evaluate(frame_dispatch_call,s)=(None,t) ->
executing_stack_state t ev rec /\observed_equal s t ev rec.
Proof.
intros Fetch M Fr Gap Live Call.
set(en:=dispatch_entry s(n2w(extended_swap_byte exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->bank_words s z ev rec).
{ intros z r Run Good;destruct(extended_swap_route exchange)as(Route & Look).
apply(nullary_catalog_dispatch en z _ _ _ (fun x=>bank_words s x ev rec) r Route Look eq_refl M
(fun x y=>bank_words_data s x y ev rec));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in *.
assert(S:bank_words s entry ev rec)by(exact(conj Live(fun _ _=>eq_refl))).
destruct exchange;
[refine(op_exchange_preserves ev rec (fun x=>bank_words s x ev rec) _ _ _ _ entry u out M Fr S Body Flow)|
refine(op_swapn_preserves ev rec (fun x=>bank_words s x ev rec) _ _ _ _ entry u out M Fr S Body Flow)];
first [exact(fun x (w:bank_words s x ev rec)=>proj1(proj1 w))
|exact(fun x y=>bank_words_data s x y ev rec)
|exact(fun x y a b i j sp r=>executing_positioned_call s x y ev rec a b i j sp r Gap)|idtac].
all:intros stmt x y fuel rr Checked Mx Fx ((St & Bk & R) & W) E Fw;split;
[exact(executing_stack_phrase stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Fw)|].
all:intros a A;rewrite(stack_phrase_cells stmt x y ev rec fuel rr Checked Mx Fx Gap (conj St(conj Bk R)) E Fw a(proj1 A));exact(W a A). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w(extended_swap_byte exchange)) k (proj1 M) Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Keep);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;split.
+ exact(executing_stack_data u t ev rec(f_equal (@memory_globals _)End)(executing_stack_exception entry u ev rec err v Mz Fr Gap Lz Arg Body)).
+ intros a Watch;rewrite(f_equal (@memory 64 F) End:memory t=memory u).
exact(eq_trans(caught_observed entry u ev rec err v Mz Fr Gap (proj1 Lz) Arg Body a Watch)(Keep a Watch)).
Qed.

Definition extended_bank_byte b:=(b=?231)||(b=?232)||swap_byte_check b.
Theorem extended_bank_byte_frame {F}(s t:state 64 F) ev rec hp b:
extended_bank_byte b=true ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
executing_stack_state s ev rec ->evaluate(frame_dispatch_call,s)=(None,t) ->
executing_stack_state t ev rec /\observed_equal s t ev rec.
Proof.
intros Check Fetch M Fr Low Gap Hp Hi Live Run;apply orb_true_iff in Check as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;subst b.
+ exact(executing_extended_swap false s t ev rec Fetch M Fr Gap Live Run).
+ exact(executing_extended_swap true s t ev rec Fetch M Fr Gap Live Run).
- exact(executing_swap_byte_frame s t ev rec hp b Old Fetch M Fr Low Gap Hp Hi Live Run).
Qed.
End QiD.

Module QaiO.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import QN QT QU Qg3 Q4t QZ QY Qaq QQ QU2 Qlk Qcq QdP QdR QbE QhV Qay Qct QbM QaU Qa8 QhH QaC QaK.
Open Scope N_scope.

Import QiD QhB QiZ Qnw QnS Qdm QnF Qfc.
Import QgD Qa9 QbD.
Theorem continuation_frame_bank {F}(origin s t:state 64 F)ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->globals t=globals s ->
(forall a,w2n rec<=w2n a ->memory t a=memory s a) ->
bank_words origin s ev rec ->bank_words origin t ev rec.
Proof.
intros Fr Gap G Keep (((V & Cur & Empty & Stack) & Bank & Rc) & Old).
destruct Rc as(ev' & rec' & E0 & C0 & _ & Low & _ & Tag);unfold active_child in *;rewrite V in E0;injection E0 as <-;rewrite Cur in C0;injection C0 as <-.
assert(Fields:forall i,i<=232 ->gas_cell t ev i=gas_cell s ev i).
{ intros i Small;apply Keep;rewrite frame_slot_offset;[lia|].
destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
assert(R:forall i,i<64 ->gas_cell t rec i=gas_cell s rec i)by(intros;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia).
split;[split;[|split]|].
- unfold startup_stack,active_child,empty_word in *;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Fields by lia;now rewrite G.
- destruct Bank as(base & cap & top & Facts);exists base,cap,top;rewrite !Fields by lia;now rewrite G.
- exists ev,rec;unfold active_child;rewrite G;split;[exact V|split;[exact Cur|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
destruct Tag as[Root|Safe];[left;now rewrite R by lia|right].
change(saved_words_check(theWord(gas_cell t rec 48))(theWord(gas_cell t rec 56))=true);now rewrite !R by lia.
- intros a W;rewrite Keep;[exact(Old a W)|];destruct W as[[(i & I & ->)|Hi] _];[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|];lia.
Qed.

Lemma byte_below_record_frames {F}(origin s t:state 64 F) ev rec (dst:word 64) addr rhs:
frame_record ev ->w2n rec+104<=w2n ev ->bank_words origin s ev rec ->placed_frame_buffer s ev ->
eval s addr=Some(ValWord dst) ->
w2n dst<w2n rec ->
evaluate(StoreByte addr rhs,s)=(None,t) ->
bank_words origin t ev rec /\placed_frame_buffer t ev /\ spendable t ev=spendable s ev.
Proof.
intros Fr Gap Live Buf At Below Run.
destruct(byte_write_range addr rhs s t dst (w2n dst) 1 At ltac:(lia) Run)as(_ & G & W).
assert(High:forall a,w2n rec<=w2n a ->memory t a=memory s a)by(intros;apply W;right;lia).
assert(Field:forall i,i<=232 ->gas_cell t ev i=gas_cell s ev i).
{ intros;apply High;rewrite frame_slot_offset;[lia|];destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
split;[exact(continuation_frame_bank origin s t ev rec Fr Gap G High Live)|split].
- apply(buffer_fields_transfer s t ev);[now rewrite G|intros i I;apply Field;unfold buffer_offset in I;lia|exact Buf].
- unfold spendable,QbD.cell_nat;rewrite !Field by lia;reflexivity.
Qed.
Lemma wrapped_base_below_record {F}(origin s:state 64 F) ev rec off:
bank_words origin s ev rec ->placed_frame_buffer s ev ->
dimword 64<=w2n(load_table(memory s)ev 24)+w2n off ->
w2n(load_table(memory s)ev 24+off)%w<w2n rec.
Proof.
intros Live (fp & Fp & Floor & Length & Fit) High.
destruct Live as(((_ & _ & _ & base & height & capacity & other & top & _ & _ & _ & _ & _ & _ & _ & Sp & Fp' & _ & Ord & _) & (unused & cap & top' & _ & _ & Sp' & Side & _) & _) & _).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in Sp';injection Sp' as <-.
set(mem:=load_table(memory s)ev 24)in *;pose proof(w2n_lt mem);pose proof(w2n_lt off).
unfold word_add;rewrite w2n_n2w.
replace(w2n mem+w2n off)with((w2n mem+w2n off-dimword 64)+1*dimword 64)at 1 by lia.
rewrite N.mod_add by discriminate;rewrite N.mod_small by lia;lia.
Qed.




Lemma buffer_byte_frames {F}(origin s t:state 64 F) ev rec offset addr rhs:
frame_record ev ->w2n rec+104<=w2n ev ->bank_words origin s ev rec ->placed_frame_buffer s ev ->
eval s addr=Some(ValWord(load_table(memory s)ev 24+offset)%w) ->
w2n offset<w2n(load_table(memory s)ev 32) ->
evaluate(StoreByte addr rhs,s)=(None,t) ->
bank_words origin t ev rec /\placed_frame_buffer t ev /\ spendable t ev=spendable s ev.
Proof.
intros Fr Gap Live Buf At Off Run.
pose proof Buf as(fp & Fp & Floor & Length & Fit).
pose proof Live as(((_ & _ & _ & base & height & capacity & other & top & _ & _ & _ & _ & _ & _ & _ & Sp & Fp' & _ & Ord & _) & (unused & cap & top' & _ & _ & Sp' & Side & _) & _) & _).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in Sp';injection Sp' as <-.
set(mem:=load_table(memory s)ev 24)in *;set(len:=load_table(memory s)ev 32)in *.
assert(Sum:w2n(mem+offset)%w=w2n mem+w2n offset)by(rewrite <-(n2w_w2n offset) at 1;apply frame_slot_offset;pose proof(w2n_lt top);lia).
eapply(byte_below_record_frames origin s t ev rec (mem+offset)%w addr rhs Fr Gap Live Buf At);[rewrite Sum;lia|exact Run].
Qed.
End QaiO.

Module Qclf.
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
Import QaF QaN QT QN Qqs Qg1 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau QJ Qfn QrT.
Import Qlm Qqg QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import alignment.
Import Qu5 QvR Qv1 Qaf Qab Qaa Qay QbE QdR Qfv Qak QZ Qhe Qjl QbM Qqg QG QbS QJ.
Import SourceSemantics Parameters.
Import Qvn Qti.
Import QtV Qxo Qwt QvN Qad Qca.
Import QaW Qc6 Qqu Qkl Qct Qbh Qbg QqM QvD Qwq Qgh Qc5 Qi7 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import QyI Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.
Import Qac Qag.
Import QzW QmN Qjf.
Import QuH Qp6 QaL Qbu QpV.
Import Qrd Qan Qbt.
Import QbK Q77 Q5u Qxs Q3u Qbo Qb5 Qaj.
Import QxK Qaad Qbl QmK.
Import Q3V Q9k Qcg.
Import QwA QW1.
Import QRm QEK.
Import Qbx Qgc Q2n Q2b Qba Qa8.
Import QaK Qls QbW QPG QbP Qbk.
Import Q4t QgM Qef QdP.
Theorem linked_expansion_memory {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:
frame_record ev ->guest_arenas t ->
(forall k,List.In k expansion_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->expansion_memory s t ev ->
linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Fr (h & fp & top & (Hp & Fp & Top) & _ & _ & Start & Order & Roof & _) Keys D Byte (Heap & High) ((Ev & Cur & Empty & Stack) & G).
assert(Field:forall off,List.In off [8;16;168;176;232] ->gas_cell t ev off=gas_cell s ev off).
{ intros off I;unfold gas_cell;apply High;[destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia| |];intro E;apply Qa8.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;cbn in I;intuition lia. }
split.
- split;[unfold active_child;rewrite Keys by(cbn;auto 9);exact Ev|split;[rewrite Keys by(cbn;auto 9);exact Cur|split;[destruct Empty as(v & Ve);exists v;rewrite Keys by(cbn;auto 9);exact Ve|]]].
destruct Stack as(base & height & cap & old & sp & B & S & C & Le & Cap & Place & Bound & OldTop & _ & _ & _ & Upper).
rewrite Keys in Top by(cbn;auto 9);rewrite OldTop in Top;injection Top as <-.
exists base,height,cap,fp,sp;rewrite !Field by(cbn;auto 6);split;[exact B|split;[exact S|split;[exact C|]]].
repeat first[assumption|split|rewrite Keys by(cbn;auto 9)].
- apply(linked_driver_heap_words s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G);try assumption.
+ intros k In;apply Keys;cbn in In|-*;tauto.
+ intros off I;apply Field;cbn;intuition congruence.
Qed.
End Qclf.

Module Qa70.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q4t Qls Qrd QQ QaI Q3u QaC Qaj Qaq Qay QaF Qag QG Qbt QaA Qb5 Qxs.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import QbcM QU QT QaU Qba QY Qbz Qc7 QhI QdR Qi3 QaMp Qig Qct QN.
Local Opaque evaluate.
Import QYj Q4t Qclf QaK QZ.
Lemma clear_tail_memory {F}(s t:state 64 F) dst len base size newlen rv ev:
mapped s ->frame_record ev ->active_child s ev ->
eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w size)) ->
scratchStart<=w2n base ->w2n base+size<=w2n ev ->has_word s(strlit "nlen")newlen ->
evaluate(expansion_tail dst len,s)=(Some(panSem.Return rv),t) ->expansion_memory s t ev.
Proof.
intros M Fr Ev D N Low High New Run.
destruct(returning_sequence (dynamic_clear dst len) _ _ _ _ eq_refl Run)as(u & Clear & Rest).
destruct(returning_sequence (panLang.Store (gas_addr(strlit "ev")32) (Var Local(strlit "nlen"))) _ _ _ _ eq_refl Rest)as(v & Store & End).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(dynamic_clear_range s u dst len base size (proj1 M) D N ltac:(change(size+32<18446744073709551616);lia) ltac:(pose proof(w2n_lt ev);lia) Clear)as(Loc & G & W).
assert(V:eval u(Var Local(strlit "nlen"))=Some(ValWord newlen))by(change(has_word u(strlit "nlen")newlen);unfold has_word in *;now rewrite Loc).
assert(Eu:active_child u ev)by(unfold active_child;now rewrite G).
destruct(stored_word u v _ _ _ _ (gas_address_eval u _ ev 32 Eu) V Store)as(_ & _ & Keep).
assert(Final:memory t=memory v)by(rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity).
split.
- intros x X;rewrite Final,Keep;[apply W;left;lia|intro Eq;subst x;rewrite frame_slot_offset in X by(change(dimword 64)with 18446744073709551616;lia);pose proof(proj1 Fr);lia].
- intros x X N32 N40;rewrite Final,Keep by exact N32;apply W;right;lia.
Qed.
Theorem within_expansion_memory {F}(s t:state 64 F) ev
(base len cap size:N) rv:
mapped s ->frame_record ev ->active_child s ev ->
gas_cell s ev 24=Word(n2w base) ->gas_cell s ev 32=Word(n2w len) ->gas_cell s ev 40=Word(n2w cap) ->
has_word s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->
scratchStart<=base ->len+size<=cap ->base+cap<=w2n ev ->
evaluate(expand_body,s)=(Some(panSem.Return rv),t) ->
expansion_memory s t ev.
Proof.
intros M Fr Ev Base Len Cap Size NZ Floor Enough Limit Run.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64) then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,seq_from_skip in Run by(rewrite if_zero by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & R1 & B1 & ->).
rewrite(frame_slot_read s ev 32 _ Ev (scalar_frame_access s ev 32 M Fr ltac:(lia) eq_refl) Len)in R1;injection R1 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & R2 & B2 & ->).
change(eval s(frame_slot 40)=Some v2)in R2.
rewrite(frame_slot_read s ev 40 _ Ev (scalar_frame_access s ev 40 M Fr ltac:(lia) eq_refl) Cap)in R2;injection R2 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & R3 & B3 & ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:has_word cstate(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_same]).
assert(CS:has_word cstate(strlit "expand_by")(n2w size))by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact Size]]).
change(eval cstate(add_locals "len" "expand_by")=Some v3)in R3.
rewrite(add_locals_eval _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as <-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:has_word entry(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]).
assert(C:has_word entry(strlit "cap")(n2w cap))by(apply bind_other;[discriminate|apply bind_same]).
assert(New:has_word entry(strlit "nlen")(n2w(len+size)))by apply bind_same.
assert(Sz:has_word entry(strlit "expand_by")(n2w size))by(repeat(apply bind_other;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 0))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if ((n2w cap:word 64) <+ n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));rewrite (@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_ <? _)eqn:H;[apply N.ltb_lt in H;lia|reflexivity]. }
unfold capacity_body in B3;rewrite seq_from_skip in B3 by(rewrite if_zero by exact Test;rewrite evaluate_eqn;reflexivity).
assert(A:eval entry clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(frame_slot_read entry ev 24 _ Ev (scalar_frame_access s ev 24 M Fr ltac:(lia) eq_refl) Base)as Slot.
remember(frame_slot 24)as expr in Slot |-;unfold clear_address;fold expr || idtac;rewrite <-Heqexpr;cbn[eval extra.OPT_MMAP];rewrite Slot,L.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
pose proof(clear_tail_memory entry u3 clear_address expand_quantity (n2w(base+len)) size (n2w(len+size)) rv ev M Fr Ev A Sz
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) New B3)as Pu.
exact Pu.
Qed.
End Qa70.

Module Qa5s.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q4t Qls Qrd QQ QaI Q3u QaC Qaj Qaq Qay QaF Qag QG Qbt QaA Qb5 Qxs.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import QbcM QU QT QaU Qba QY Qbz Qc7 QhI QdR Qi3 QaMp Qig Qct QN.
Local Opaque evaluate.
Import Qbzn QYj QaZ Qls Qgc QalI QIF.
Import QbG6 QbLN Qa70 QaK QZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q4t Qls Qrd QQ QaI Q3u QaC Qaj Qaq Qay QaF Qag QG Qbt QaA Qb5 Qxs.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import QbcM QU QT QaU Qba QY Qbz Qc7 QhI QdR Qi3 QaMp Qig Qct QN.
Import Qbzn QYj QaZ Qls Qgc QZ QalI QIF.
Import QbG6 QaB.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q4t Qls Qrd QQ QaI Q3u QaC Qaj Qaq Qay QaF Qag QG Qbt QaA Qb5 Qxs.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import QbcM QU QT QaU Qba QY Qbz Qc7 QhI QdR Qi3 QaMp Qig Qct QN.
Import QYj QbLN QaK.
Lemma reserve_and_clear_memory {F}(s t:state 64 F) ev
(fp sp base cap nc:word 64):
mapped s ->frame_record ev ->active_child s ev ->guest_arenas s ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n nc ->
gas_cell s ev 24=Word base ->has_word s(strlit "cap")cap ->has_word s(strlit "ncap")nc ->
evaluate(reserve_and_clear,s)=(None,t) ->
expansion_memory s t ev /\active_child t ev /\locals t=locals s /\gas_cell t ev 24=Word base /\w2n base+w2n nc<=w2n ev.
Proof.
intros M Fr Active Arena Fp Sp Ord Below Floor Covered Grow Base Cap New Run.
destruct(seq_done _ _ _ _ Run)as(u & Alloc & Rest);destruct(seq_done _ _ _ _ Rest)as(v & Clear & Store).
destruct(reserve_frame_effect s u _ fp sp (nc-cap)%w (proj1 M)Arena Fp Sp Ord
(eval_capacity_delta s cap nc Cap New) Alloc)as(Room & Au & Lu & Mu & ptr & Gu).
pose proof(w2n_lt ev)as Fit;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite word_sub_w2n in Room by(apply WORD_LS;exact Grow).
assert(Keys:forall k,List.In k expansion_global_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k I;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;cbn in I;intuition discriminate|reflexivity]. }
assert(Ev:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;auto 9);exact Active).
assert(Cu:has_word u(strlit "cap")cap)by(unfold has_word;now rewrite Lu).
assert(Nu:has_word u(strlit "ncap")nc)by(unfold has_word;now rewrite Lu).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Mapped.
assert(D:eval u slack_start=Some(ValWord(base+cap)%w)).
{ assert(Slot:eval u(frame_slot 24)=Some(ValWord base)).
{ apply(frame_slot_read u ev);[exact Ev|apply(scalar_frame_access u ev 24 Mapped Fr ltac:(lia) eq_refl)|unfold gas_cell;rewrite Mu;exact Base]. }
unfold slack_start;remember(frame_slot 24)as expr in Slot |- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Cu.
change(Some(ValWord(base+(cap+n2w 0))%w)=Some(ValWord(base+cap)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
set(amount:=w2n(nc-cap)%w).
assert(Count:eval u capacity_delta=Some(ValWord(n2w amount)))by(unfold amount;rewrite n2w_w2n;exact(eval_capacity_delta u cap nc Cu Nu)).
assert(Bytes:amount=w2n nc-w2n cap)by(unfold amount;rewrite word_sub_w2n by(apply WORD_LS;exact Grow);reflexivity).
assert(Start:w2n(base+cap)%w=w2n base+w2n cap)by(unfold word_add;rewrite w2n_n2w,N.mod_small by lia;reflexivity).
destruct(dynamic_clear_range u v slack_start capacity_delta (base+cap)%w amount (proj1 Mapped) D Count
ltac:(change(amount+32<18446744073709551616);lia) ltac:(lia) Clear)as(Lv & Gv & W).
pose proof(proj1(store_keeps_bindings _ _ _ _ Store))as Lt;pose proof(proj2(store_keeps_bindings _ _ _ _ Store))as Gt.
assert(Addr:eval v(gas_addr(strlit "ev")40)=Some(ValWord(ev+n2w 40)%w))by(apply gas_address_eval;now rewrite Gv).
assert(Nv:eval v(Var Local(strlit "ncap"))=Some(ValWord nc))by(change(has_word v(strlit "ncap")nc);unfold has_word;now rewrite Lv).
pose proof(proj2(proj2(stored_word _ _ _ _ _ _ Addr Nv Store)))as Wt.
assert(At:guest_arenas t).
{ destruct Au as(h & f & top & Ptr & Good);exists h,f,top;split;[unfold arena_pointers;rewrite Gt,Gv;exact Ptr|exact Good]. }
assert(High:forall a,w2n ev<=w2n a ->a<>(ev+n2w 40)%w ->memory t a=memory s a).
{ intros a H Diff;rewrite Wt by exact Diff;rewrite W by(right;lia);now rewrite Mu. }
split;[split|split;[unfold active_child;now rewrite Gt,Gv|split;[congruence|split;[|lia]]]].
- intros a H;rewrite Wt by(apply scratch_frame_slot_disjoint;try exact Fr;lia);rewrite W by(left;lia);now rewrite Mu.
- intros a H _ Dif;exact(High a H Dif).
- unfold gas_cell;rewrite High;[exact Base|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(proj1(Qa8.offset_equal ev 24 40 eq_refl eq_refl))in E;discriminate E].
Qed.
Theorem growth_arm_memory {F}(s t:state 64 F) ev
(fp sp base cap newlen:word 64):
mapped s ->frame_record ev ->active_child s ev ->guest_arenas s ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->
w2n cap<=w2n newlen ->w2n newlen+1024<dimword 64 ->
gas_cell s ev 24=Word base ->has_word s(strlit "cap")cap ->has_word s(strlit "nlen")newlen ->
evaluate(growth_arm,s)=(None,t) ->
expansion_memory s t ev /\active_child t ev /\gas_cell t ev 24=Word base /\w2n base+w2n newlen<=w2n ev /\
(forall k w,k<>cap_name ->has_word s k w ->has_word t k w).
Proof.
intros M Fr Active Arena Fp Sp Ord Below Floor Covered Increase Safe Base Cap New Run.
change(evaluate(Dec cap_name One initial_capacity(Seq growth_choice reserve_and_clear),s)=(None,t))in Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(v & u & Calc & Body & ->).
rewrite(doubled_capacity s cap Cap)in Calc;injection Calc as <-.
set(d:=(cap*n2w 2)%w);set(en:=set_var cap_name(ValWord d)s).
change(evaluate(Seq growth_choice reserve_and_clear,en)=(None,u))in Body.
destruct(seq_done _ _ _ _ Body)as(mid & Choose & Rest).
assert(L:has_word en(strlit "nlen")newlen)by(apply bind_other;[discriminate|exact New]).
pose proof(capacity_choice_run en mid d newlen (bind_same _ _ _) L Choose)as Eq;subst mid.
set(after:=choice_state en d newlen)in *;set(nc:=proposed_capacity d newlen).
assert(Cover:w2n newlen<=w2n nc)by apply(proposed_room _ _ Safe).
assert(Keep:forall k w,k<>cap_name ->has_word s k w ->has_word after k w).
{ intros k w Dif H;unfold after,choice_state;destruct(_ <? _);repeat(apply bind_other;[congruence|]);exact H. }
assert(Nc:has_word after cap_name nc)by(unfold after,choice_state,nc,proposed_capacity;destruct(_ <? _);apply bind_same).
assert(Ca:has_word after(strlit "cap")cap)by(apply Keep;[discriminate|exact Cap]).
assert(Same:memory_globals after=memory_globals s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Dom:memaddrs after=memaddrs s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Endian:be after=be s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Ma:mapped after)by(unfold after,choice_state;destruct(_ <? _);exact M).
assert(Aa:guest_arenas after)by(unfold after,choice_state;destruct(_ <? _);exact Arena).
assert(Gl:globals after=globals s)by exact(f_equal snd Same).
assert(Ba:gas_cell after ev 24=Word base)by(unfold gas_cell;rewrite(f_equal fst Same:memory after=memory s);exact Base).
destruct(reserve_and_clear_memory after u ev fp sp base cap nc
Ma Fr ltac:(unfold active_child;rewrite Gl;exact Active) Aa ltac:(now rewrite Gl) ltac:(now rewrite Gl) Ord Below Floor Covered ltac:(lia) Ba Ca Nc Rest)as(Pu & ActiveU & Lu & Bu & Room).
split;[|split;[exact ActiveU|]].
{ change(expansion_memory s u ev);unfold expansion_memory in *;rewrite <-(f_equal fst Same:memory after=memory s);exact Pu. }
split;[exact Bu|split;[lia|]].
intros k w Dif H;apply leave_word;[congruence|unfold has_word;rewrite Lu;apply Keep;assumption].
Qed.
Theorem growing_expansion_memory {F}(s t:state 64 F) ev
(base len cap size:N)(fp sp:word 64) rv:
mapped s ->frame_record ev ->active_child s ev ->guest_arenas s ->
gas_cell s ev 24=Word(n2w base) ->gas_cell s ev 32=Word(n2w len) ->gas_cell s ev 40=Word(n2w cap) ->
has_word s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=base ->base+cap<=w2n fp ->
cap<len+size ->len+size+1024<dimword 64 ->
evaluate(expand_body,s)=(Some(panSem.Return rv),t) ->
expansion_memory s t ev.
Proof.
intros M Fr Ev Arena Base Len Cap Size NZ Fp Sp Ord Below Floor Limit Growing Safe Run.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64) then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,seq_from_skip in Run by(rewrite if_zero by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & R1 & B1 & ->).
rewrite(frame_slot_read s ev 32 _ Ev (scalar_frame_access s ev 32 M Fr ltac:(lia) eq_refl) Len)in R1;injection R1 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & R2 & B2 & ->).
change(eval s(frame_slot 40)=Some v2)in R2.
rewrite(frame_slot_read s ev 40 _ Ev (scalar_frame_access s ev 40 M Fr ltac:(lia) eq_refl) Cap)in R2;injection R2 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & R3 & B3 & ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:has_word cstate(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_same]).
assert(CS:has_word cstate(strlit "expand_by")(n2w size))by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact Size]]).
change(eval cstate(add_locals "len" "expand_by")=Some v3)in R3.
rewrite(add_locals_eval _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as <-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:has_word entry(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]).
assert(C:has_word entry(strlit "cap")(n2w cap))by(apply bind_other;[discriminate|apply bind_same]).
assert(New:has_word entry(strlit "nlen")(n2w(len+size)))by apply bind_same.
assert(Sz:has_word entry(strlit "expand_by")(n2w size))by(repeat(apply bind_other;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 1))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if ((n2w cap:word 64) <+ n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 1:word 64)));rewrite (@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_ <? _)eqn:H;[reflexivity|apply N.ltb_ge in H;lia]. }
unfold capacity_body in B3.
destruct(returning_sequence (If expansion_cond growth_arm panLang.Skip) _ _ _ _ eq_refl B3)as(mid & Branch & Tail).
rewrite(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite Test in Branch.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Branch;cbn iota in Branch.

destruct(growth_arm_memory entry mid ev fp sp (n2w base)(n2w cap)(n2w(len+size)) M Fr Ev Arena Fp Sp Ord Below
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)
ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia) ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) Base C New Branch)as(Pm & ActiveM & Bm & Room & Keep).
rewrite !w2n_n2w,!N.mod_small in Room by lia.
assert(Mm:mapped mid)by exact(mapped_preserved _ _ _ _ Branch (M:mapped entry)).
assert(Lm:has_word mid(strlit "len")(n2w len))by(apply Keep;[discriminate|exact L]).
assert(A:eval mid clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(frame_slot_read mid ev 24 _ ActiveM (scalar_frame_access mid ev 24 Mm Fr ltac:(lia) eq_refl) Bm)as Slot.
unfold clear_address;remember(frame_slot 24)as expr in Slot |- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Lm.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
pose proof(clear_tail_memory mid u3 clear_address expand_quantity (n2w(base+len)) size (n2w(len+size)) rv ev Mm Fr ActiveM A (Keep (strlit "expand_by")(n2w size) ltac:(discriminate) Sz)
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) (Keep (strlit "nlen")(n2w(len+size)) ltac:(discriminate) New) Tail)as Pu.
change(expansion_memory entry u3 ev);destruct Pm as(Lo & Hi),Pu as(Lo' & Hi');split.
- intros x X;rewrite Lo' by exact X;exact(Lo x X).
- intros x X N32 N40;rewrite Hi' by assumption;exact(Hi x X N32 N40).
Qed.
End Qa5s.

Module QcPF.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q4t Qls Qrd QQ QaI Q3u QaC Qaj Qaq Qay QaF Qag QG Qbt QaA Qb5 Qxs.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import QbcM QU QT QaU Qba Qbz Qc7 QhI QdR Qi3 QaMp Qig Qct QN.
Import Qbzn QaZ Qls Qgc QZ QalI QIF.
Import QckD Qae.
Import QbG6 QaB.

Import QbE QY.
Import QYj QbLN.
Import Qcax Qcq.
Import QbWk Qcay QckE QckF QaK Qa5s.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Lemma reserve_buffer_capacity {F}(s t:state 64 F) ev
(fp sp base cap nc:word 64):
mapped s ->frame_record ev ->active_child s ev ->guest_arenas s ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n nc ->
gas_cell s ev 24=Word base ->has_word s(strlit "cap")cap ->has_word s(strlit "ncap")nc ->
evaluate(reserve_and_clear,s)=(None,t) ->
reserved_capacity t ev base nc.
Proof.
intros M Fr Ev0 Arena Fp Sp Ord Below Floor Covered Grow Base Cap New Run.
pose proof(reserve_and_clear_memory s t ev fp sp base cap nc M Fr Ev0 Arena Fp Sp Ord Below Floor Covered Grow Base Cap New Run)as(_ & _ & _ & Bt & _).
destruct(seq_done _ _ _ _ Run)as(u & Alloc & Rest);destruct(seq_done _ _ _ _ Rest)as(v & Clear & Store).
destruct(reserve_frame_effect s u _ fp sp (nc-cap)%w (proj1 M)Arena Fp Sp Ord
(eval_capacity_delta s cap nc Cap New) Alloc)as(Room & Au & Lu & Mu & ptr & Gu).
pose proof(w2n_lt ev)as Fit;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite word_sub_w2n in Room by(apply WORD_LS;exact Grow).
assert(Keys:forall k,List.In k expansion_global_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k I;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;cbn in I;intuition discriminate|reflexivity]. }
assert(Ev:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;auto 9);exact Ev0).
assert(Cu:has_word u(strlit "cap")cap)by(unfold has_word;now rewrite Lu).
assert(Nu:has_word u(strlit "ncap")nc)by(unfold has_word;now rewrite Lu).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Mapped.
assert(D:eval u slack_start=Some(ValWord(base+cap)%w)).
{ assert(Slot:eval u(frame_slot 24)=Some(ValWord base)).
{ apply(frame_slot_read u ev);[exact Ev|apply(scalar_frame_access u ev 24 Mapped Fr ltac:(lia) eq_refl)|unfold gas_cell;rewrite Mu;exact Base]. }
unfold slack_start;remember(frame_slot 24)as expr in Slot |- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Cu.
change(Some(ValWord(base+(cap+n2w 0))%w)=Some(ValWord(base+cap)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
set(amount:=w2n(nc-cap)%w).
assert(Count:eval u capacity_delta=Some(ValWord(n2w amount)))by(unfold amount;rewrite n2w_w2n;exact(eval_capacity_delta u cap nc Cu Nu)).
assert(Bytes:amount=w2n nc-w2n cap)by(unfold amount;rewrite word_sub_w2n by(apply WORD_LS;exact Grow);reflexivity).
assert(Start:w2n(base+cap)%w=w2n base+w2n cap)by(unfold word_add;rewrite w2n_n2w,N.mod_small by lia;reflexivity).
destruct(dynamic_clear_range u v slack_start capacity_delta (base+cap)%w amount (proj1 Mapped) D Count
ltac:(change(amount+32<18446744073709551616);lia) ltac:(lia) Clear)as(Lv & Gv & W).
pose proof(proj1(store_keeps_bindings _ _ _ _ Store))as Lt;pose proof(proj2(store_keeps_bindings _ _ _ _ Store))as Gt.
assert(Addr:eval v(gas_addr(strlit "ev")40)=Some(ValWord(ev+n2w 40)%w))by(apply gas_address_eval;now rewrite Gv).
assert(Nv:eval v(Var Local(strlit "ncap"))=Some(ValWord nc))by(change(has_word v(strlit "ncap")nc);unfold has_word;now rewrite Lv).
assert(SP:w2n sp<=scratchEnd)by(change scratchEnd with 2965299200;lia).
destruct(reserve_frame_end s u _ fp sp (nc-cap)%w (proj1 M) SP Fp Sp Ord (eval_capacity_delta s cap nc Cap New) Alloc)as(Gp & FitQ).
exists nc,(heap_next fp(nc-cap)%w);split;[exact Bt|split;[exact(proj1(proj2(stored_word _ _ _ _ _ _ Addr Nv Store)))|]].
split;[rewrite Gt,Gv,Gp,FLOOKUP_UPDATE;reflexivity|];rewrite word_sub_w2n in FitQ by(apply WORD_LS;exact Grow);repeat split;lia.
Qed.

Theorem chosen_buffer_capacity {F}(s t:state 64 F) ev
(fp sp base cap newlen:word 64):
mapped s ->frame_record ev ->active_child s ev ->guest_arenas s ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->
w2n cap<=w2n newlen ->w2n newlen+1024<dimword 64 ->
gas_cell s ev 24=Word base ->has_word s(strlit "cap")cap ->has_word s(strlit "nlen")newlen ->
evaluate(growth_arm,s)=(None,t) ->
reserved_capacity t ev base newlen.
Proof.
intros M Fr Ev0 Arena Fp Sp Ord Below Floor Covered Increase Safe Base Cap New Run.
change(evaluate(Dec cap_name One initial_capacity(Seq growth_choice reserve_and_clear),s)=(None,t))in Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(v & u & Calc & Body & ->).
rewrite(doubled_capacity s cap Cap)in Calc;injection Calc as <-.
set(d:=(cap*n2w 2)%w);set(en:=set_var cap_name(ValWord d)s).
change(evaluate(Seq growth_choice reserve_and_clear,en)=(None,u))in Body.
destruct(seq_done _ _ _ _ Body)as(mid & Choose & Rest).
assert(L:has_word en(strlit "nlen")newlen)by(apply bind_other;[discriminate|exact New]).
pose proof(capacity_choice_run en mid d newlen (bind_same _ _ _) L Choose)as Eq;subst mid.
set(after:=choice_state en d newlen)in *;set(nc:=proposed_capacity d newlen).
assert(Cover:w2n newlen<=w2n nc)by apply(proposed_room _ _ Safe).
assert(Keep:forall k w,k<>cap_name ->has_word s k w ->has_word after k w).
{ intros k w Dif H;unfold after,choice_state;destruct(_ <? _);repeat(apply bind_other;[congruence|]);exact H. }
assert(Nc:has_word after cap_name nc)by(unfold after,choice_state,nc,proposed_capacity;destruct(_ <? _);apply bind_same).
assert(Ca:has_word after(strlit "cap")cap)by(apply Keep;[discriminate|exact Cap]).
assert(Same:memory_globals after=memory_globals s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Dom:memaddrs after=memaddrs s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Endian:be after=be s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Ma:mapped after)by(unfold after,choice_state;destruct(_ <? _);exact M).
assert(Aa:guest_arenas after)by(unfold after,choice_state;destruct(_ <? _);exact Arena).
assert(Gl:globals after=globals s)by exact(f_equal snd Same).
assert(Ba:gas_cell after ev 24=Word base)by(unfold gas_cell;rewrite(f_equal fst Same:memory after=memory s);exact Base).
destruct(reserve_buffer_capacity after u ev fp sp base cap nc
Ma Fr ltac:(unfold active_child;rewrite Gl;exact Ev0) Aa ltac:(now rewrite Gl) ltac:(now rewrite Gl) Ord Below Floor Covered ltac:(lia) Ba Ca Nc Rest)as(c & f & Bc & Cc & PtrFinal & Low & Le & Fits).
exists c,f;repeat split;try assumption;lia.
Qed.

Theorem within_buffer_placement {F}(s t:state 64 F) ev
(base len cap size:N) rv:
mapped s ->frame_record ev ->active_child s ev ->guest_arenas s ->
gas_cell s ev 24=Word(n2w base) ->gas_cell s ev 32=Word(n2w len) ->gas_cell s ev 40=Word(n2w cap) ->
has_word s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->
scratchStart<=base ->len+size<=cap ->base+cap<=w2n ev ->
evaluate(expand_body,s)=(Some(panSem.Return rv),t) ->
placed_frame_buffer s ev ->placed_frame_buffer t ev.
Proof.
intros M Fr Ev0 Arena Base Len Cap Size NZ Floor Enough Limit Run Buf.
pose proof Ev0 as Ev.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64) then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,seq_from_skip in Run by(rewrite if_zero by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & R1 & B1 & ->).
rewrite(frame_slot_read s ev 32 _ Ev (scalar_frame_access s ev 32 M Fr ltac:(lia) eq_refl) Len)in R1;injection R1 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & R2 & B2 & ->).
change(eval s(frame_slot 40)=Some v2)in R2.
rewrite(frame_slot_read s ev 40 _ Ev (scalar_frame_access s ev 40 M Fr ltac:(lia) eq_refl) Cap)in R2;injection R2 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & R3 & B3 & ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:has_word cstate(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_same]).
assert(CS:has_word cstate(strlit "expand_by")(n2w size))by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact Size]]).
change(eval cstate(add_locals "len" "expand_by")=Some v3)in R3.
rewrite(add_locals_eval _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as <-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:has_word entry(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]).
assert(C:has_word entry(strlit "cap")(n2w cap))by(apply bind_other;[discriminate|apply bind_same]).
assert(New:has_word entry(strlit "nlen")(n2w(len+size)))by apply bind_same.
assert(Sz:has_word entry(strlit "expand_by")(n2w size))by(repeat(apply bind_other;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 0))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if ((n2w cap:word 64) <+ n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));rewrite (@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_ <? _)eqn:H;[apply N.ltb_lt in H;lia|reflexivity]. }
unfold capacity_body in B3;rewrite seq_from_skip in B3 by(rewrite if_zero by exact Test;rewrite evaluate_eqn;reflexivity).
assert(A:eval entry clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(frame_slot_read entry ev 24 _ Ev (scalar_frame_access s ev 24 M Fr ltac:(lia) eq_refl) Base)as Slot.
remember(frame_slot 24)as expr in Slot |-;unfold clear_address;fold expr || idtac;rewrite <-Heqexpr;cbn[eval extra.OPT_MMAP];rewrite Slot,L.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }

assert(R:reserved_capacity entry ev (n2w base) (n2w(len+size))).
{ destruct Buf as(f & Fp & _ & _ & EndCap);exists(n2w cap),f;split;[exact Base|split;[exact Cap|split;[exact Fp|]]].
unfold load_table in EndCap;unfold gas_cell in Base,Cap;rewrite Base,Cap in EndCap;cbn[theWord]in EndCap;rewrite !w2n_n2w,!N.mod_small in EndCap |- * by lia;repeat split;try assumption;repeat rewrite w2n_n2w,N.mod_small by lia;lia. }
change(placed_frame_buffer u3 ev);exact(expansion_tail_buffer entry u3 clear_address expand_quantity (n2w(base+len)) size (n2w base)(n2w(len+size)) rv ev M Fr Ev A Sz ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) New R B3).
Qed.

Theorem growing_buffer_placement {F}(s t:state 64 F) ev
(base len cap size:N)(fp sp:word 64) rv:
mapped s ->frame_record ev ->active_child s ev ->guest_arenas s ->
gas_cell s ev 24=Word(n2w base) ->gas_cell s ev 32=Word(n2w len) ->gas_cell s ev 40=Word(n2w cap) ->
has_word s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=base ->base+cap<=w2n fp ->
cap<len+size ->len+size+1024<dimword 64 ->
evaluate(expand_body,s)=(Some(panSem.Return rv),t) ->
placed_frame_buffer s ev ->placed_frame_buffer t ev.
Proof.
intros M Fr Ev0 Arena Base Len Cap Size NZ Fp Sp Ord Below Floor Limit Growing Safe Run Buf.
pose proof Ev0 as Ev.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64) then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,seq_from_skip in Run by(rewrite if_zero by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & R1 & B1 & ->).
rewrite(frame_slot_read s ev 32 _ Ev (scalar_frame_access s ev 32 M Fr ltac:(lia) eq_refl) Len)in R1;injection R1 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & R2 & B2 & ->).
change(eval s(frame_slot 40)=Some v2)in R2.
rewrite(frame_slot_read s ev 40 _ Ev (scalar_frame_access s ev 40 M Fr ltac:(lia) eq_refl) Cap)in R2;injection R2 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & R3 & B3 & ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:has_word cstate(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_same]).
assert(CS:has_word cstate(strlit "expand_by")(n2w size))by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact Size]]).
change(eval cstate(add_locals "len" "expand_by")=Some v3)in R3.
rewrite(add_locals_eval _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as <-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:has_word entry(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]).
assert(C:has_word entry(strlit "cap")(n2w cap))by(apply bind_other;[discriminate|apply bind_same]).
assert(New:has_word entry(strlit "nlen")(n2w(len+size)))by apply bind_same.
assert(Sz:has_word entry(strlit "expand_by")(n2w size))by(repeat(apply bind_other;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 1))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if ((n2w cap:word 64) <+ n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 1:word 64)));rewrite (@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_ <? _)eqn:H;[reflexivity|apply N.ltb_ge in H;lia]. }
unfold capacity_body in B3.
destruct(returning_sequence (If expansion_cond growth_arm panLang.Skip) _ _ _ _ eq_refl B3)as(mid & Branch & Tail).
rewrite(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite Test in Branch.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Branch;cbn iota in Branch.

destruct(growth_arm_memory entry mid ev fp sp (n2w base)(n2w cap)(n2w(len+size)) M Fr Ev0 Arena Fp Sp Ord Below
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)
ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia) ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) Base C New Branch)as(_ & ActiveM & Bm & Room & Keep).
rewrite !w2n_n2w,!N.mod_small in Room by lia.
assert(Mm:mapped mid)by exact(mapped_preserved _ _ _ _ Branch (M:mapped entry)).
assert(Lm:has_word mid(strlit "len")(n2w len))by(apply Keep;[discriminate|exact L]).
assert(A:eval mid clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(frame_slot_read mid ev 24 _ ActiveM (scalar_frame_access mid ev 24 Mm Fr ltac:(lia) eq_refl) Bm)as Slot.
unfold clear_address;remember(frame_slot 24)as expr in Slot |- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Lm.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
pose proof(chosen_buffer_capacity entry mid ev fp sp (n2w base)(n2w cap)(n2w(len+size)) M Fr Ev0 Arena Fp Sp Ord Below
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)
ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia) ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) Base C New Branch)as Reservation.
change(placed_frame_buffer u3 ev).
exact(expansion_tail_buffer mid u3 clear_address expand_quantity (n2w(base+len)) size (n2w base) (n2w(len+size)) rv ev Mm Fr ActiveM A (Keep (strlit "expand_by")(n2w size) ltac:(discriminate) Sz)
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) (Keep (strlit "nlen")(n2w(len+size)) ltac:(discriminate) New) Reservation Tail).
Qed.
End QcPF.

Module Qa9j.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import QQ QZ Qaq QaK Qay Qcq QN QT QaU QU QgD QcPF Qig QY QdR QbE Qag Qac QhH.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma zero_expansion_layout {F}(s t:state 64 F)r:
has_word s(strlit "expand_by")(n2w 0) ->evaluate(function_body guestFn_extend_memory,s)=(r,t) ->
state_frame t=state_frame s.
Proof.
intros Zero Run;rewrite evaluate_eqn in Run;cbn[function_body guestFn_extend_memory body evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run.
unfold has_word in Zero;rewrite Zero in Run;change(word_cmp Equal (n2w 0)(n2w 0:word 64))with true in Run;cbn[ValWord]in Run.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Run;cbn iota in Run.
rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;reflexivity.
Qed.
Theorem bounded_expansion_buffer {F}(v out:state 64 F) ev amount rv fp sp:
mapped v ->frame_record ev ->active_child v ev ->guest_arenas v ->
FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->placed_frame_buffer v ev ->
has_word v(strlit "expand_by")amount ->w2n amount<274877906944 ->
evaluate(expand_body,v)=(Some(panSem.Return rv),out) ->placed_frame_buffer out ev.
Proof.
intros Mv Ev Active Arena Fp Sp Ord Below Buf Sz Small Expand.
destruct(classic(amount=n2w 0))as[->|Nonzero].
- apply(buffer_data_transfer v out ev);[|exact Buf].
pose proof(zero_expansion_layout v out _ Sz Expand)as E;change(memory_globals(state_frame out)=memory_globals(state_frame v));now rewrite E.
- pose proof Buf as(f & Fp' & Floor & Length & Cap);rewrite Fp in Fp';injection Fp' as <-.
pose proof(proj1(proj2 Ev))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Safe:w2n(load_table(memory v)ev 32)+w2n amount+1024<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
set(base:=load_table(memory v)ev 24)in *;set(len:=load_table(memory v)ev 32)in *;set(cap:=load_table(memory v)ev 40)in *.
assert(B:gas_cell v ev 24=Word(n2w(w2n base)))by(rewrite n2w_w2n;apply load_cell_word).
assert(L:gas_cell v ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply load_cell_word).
assert(C:gas_cell v ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;apply load_cell_word).
assert(Sz':has_word v(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ:n2w(w2n amount)<>(n2w 0:word 64))by(now rewrite n2w_w2n).
destruct(N.le_gt_cases (w2n len+w2n amount)(w2n cap))as[Within|Grow].
+ exact(within_buffer_placement v out ev
(w2n base)(w2n len)(w2n cap)(w2n amount) rv Mv Ev Active Arena B L C Sz' NZ Floor Within ltac:(lia) Expand Buf).
+ exact(growing_buffer_placement v out ev
(w2n base)(w2n len)(w2n cap)(w2n amount)fp sp rv Mv Ev Active Arena B L C Sz' NZ Fp Sp Ord ltac:(lia) Floor Cap Grow Safe Expand Buf).
Qed.
End Qa9j.

Module Qclg.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q4t Qls Qrd QQ QaI Q3u QaC Qaj Qaq Qay QaF Qag QG Qbt QaA Qb5 Qxs.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import QbcM QU QT QaU Qba Qbz Qc7 QhI QdR Qi3 QaMp Qig Qct QN.
Import Qbzn QaZ Qls Qgc QZ QalI QIF.
Import QckD Qae.
Import QbG6 QaB.

Import QbE QY.
Import QYj QbLN.
Import Qcax Qcq.
Import QbWk Qcay QckE QckF QaK Qa5s.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qa9j Qab QJ Qaa Qac QaW Qah QaM.
Lemma expansion_result_length {F}(s t:state 64 F)ev (len size:N) rv:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 32=Word(n2w len) ->
has_word s(strlit "expand_by")(n2w size) ->evaluate(expand_body,s)=(Some(panSem.Return rv),t) ->
gas_cell t ev 32=Word(n2w(len+size)).
Proof.
intros M Fr Ev Len Size Run.
destruct(classic(n2w size=(n2w 0:word 64)))as[Zero|NZ].
{ rewrite Zero in Size;pose proof(zero_expansion_layout s t _ Size Run)as Eq.
change(gas_cell(state_frame t)ev 32=Word(n2w(len+size)));rewrite Eq,<-word_add_n2w,Zero,(proj1 WORD_ADD_0);exact Len. }
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64) then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,seq_from_skip in Run by(rewrite if_zero by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & R1 & B1 & ->).
rewrite(frame_slot_read s ev 32 _ Ev (scalar_frame_access s ev 32 M Fr ltac:(lia) eq_refl) Len)in R1;injection R1 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & R2 & B2 & ->).
change(eval s(frame_slot 40)=Some v2)in R2.

destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & R3 & B3 & ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:has_word cstate(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_same]).
assert(CS:has_word cstate(strlit "expand_by")(n2w size))by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact Size]]).
change(eval cstate(add_locals "len" "expand_by")=Some v3)in R3.
rewrite(add_locals_eval _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as <-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:has_word entry(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]).
assert(New:has_word entry(strlit "nlen")(n2w(len+size)))by apply bind_same.
unfold capacity_body in B3.
destruct(returning_sequence (If expansion_cond growth_arm panLang.Skip) _ _ _ _ eq_refl B3)as(mid & Grow & Tail).
destruct(returning_sequence (dynamic_clear clear_address expand_quantity) _ _ _ _ eq_refl Tail)as(u & Clear & Rest).
destruct(returning_sequence (panLang.Store(gas_addr(strlit "ev")32)(Var Local(strlit "nlen"))) _ _ _ _ eq_refl Rest)as(v & Store & End).
assert(Em:active_child mid ev).
{ assert(K:FLOOKUP(globals mid)(strlit "ev")=FLOOKUP(globals entry)(strlit "ev")).
{ refine(full_globals_sound (strlit "ev") _ (preserves_key_sound _ 5) (If expansion_cond growth_arm panLang.Skip) _ entry mid None (proj1 M) Grow);vm_compute;reflexivity. }
unfold active_child;rewrite K;exact Ev. }
assert(Mm:mapped mid)by exact(mapped_preserved _ entry _ _ Grow M).
assert(Eu:active_child u ev).
{ assert(K:FLOOKUP(globals u)(strlit "ev")=FLOOKUP(globals mid)(strlit "ev")).
{ refine(full_globals_sound (strlit "ev") _ (preserves_key_sound _ 5) (dynamic_clear clear_address expand_quantity) _ mid u None (proj1 Mm) Clear);vm_compute;reflexivity. }
unfold active_child;rewrite K;exact Em. }
assert(Lm:has_word mid(strlit "nlen")(n2w(len+size))).
{ unfold has_word;rewrite(framed_sound (strlit "nlen") (If expansion_cond growth_arm panLang.Skip) eq_refl entry mid None Grow Logic.I);exact New. }
assert(Lu:has_word u(strlit "nlen")(n2w(len+size))).
{ unfold has_word;rewrite(framed_sound (strlit "nlen") (dynamic_clear clear_address expand_quantity) eq_refl mid u None Clear Logic.I);exact Lm. }
destruct(QaC.stored_word u v _ (Var Local(strlit "nlen")) _ _ (gas_address_eval u _ ev 32 Eu) Lu Store)as(_ & Val & _).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-.
all: exact Val.
Qed.
End Qclg.

Module QcPG.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QdQ Qg3 QQ Qhv QqU QtF QdV Qlj.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qkv QSD QaB.
Import Qgr Qrv.

Import string.
Import mlstring.
Import QN QT Qje.
Import Ast.

Import QsG Qa1 Qsx Qk2 QmS QSE Qg3.
Import QaM QuA Qgz.
Import Qu4 QaZ QaB.
Import QTz QaU.
Import Qazq.
Import backend_common.
Import QaLV Qdf Qat Qba.
Import Qn1 Qko.
Import QnP Q8A.
Local Opaque guest_table evaluate.
Import QaXs.
Import Qol.
 
Lemma ceil32_bounds {F}(s t:state 64 F)x z:
code s=guest_table ->has_word s(strlit "v")x ->evaluate(function_body guestFn_ceil32,s)=(Some(panSem.Return(ValWord z)),t) ->
z<>gas_ceiling_word ->w2n x<=w2n z /\w2n z mod 32=0 /\(w2n x mod 32=0 ->z=x).
Proof.
intros C X Run Fin;destruct(returned_decl _ _ _ _ _ _ _ Run)as(rem & u & Read & Tail & _).
cbn[eval extra.OPT_MMAP]in Read;rewrite X in Read.
change(Some(ValWord(n2w(N.land(w2n x)(N.ones 5))))=Some rem)in Read;rewrite N.land_ones in Read;change(2^5)with 32 in Read;injection Read as <-.
lazymatch type of Tail with evaluate(_,?en)=_=>set(st:=en)in Tail end.
set(r:=w2n x mod 32);assert(R:r<32)by(apply N.mod_lt;discriminate).
assert(V:has_word st(strlit "v")x)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Rem:has_word st(strlit "r")(n2w r))by reflexivity.
lazymatch type of Tail with evaluate(Seq(If ?g _ _) _,_)=_=>assert(G:eval st g=Some(ValWord(if bool_decide(n2w r=n2w 0:>word 64)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Rem;reflexivity) end.
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Path;destruct(bool_decide _)eqn:Z.
- change(FLOOKUP(locals st)(strlit "v")=Some(ValWord z))in Path;rewrite V in Path;injection Path as <-.
apply bool_decide_spec in Z;apply(f_equal w2n)in Z;rewrite w2n_n2w,N.mod_small in Z by(change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[exact Z|reflexivity]].
- destruct(returned_bind_state _ _ _ _ _ _ _ _ Path)as(vs & pc & ls & sh & val & mid & last & Args & L & Body & End & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite V,Rem in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code st)with(code s)in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply returned_expression in End;cbn[eval set_var set_locals locals]in End;rewrite FLOOKUP_UPDATE in End;injection End as ->.
lazymatch type of Body with evaluate(_,?en)=_=>destruct(nonsaturated_add_extent en mid x ((n2w 32)-(n2w r))%w (ValWord z) eq_refl eq_refl Body ltac:(intro Eq;injection Eq as Eq;contradiction))as(w & Eq & Exact)end.
injection Eq as <-;assert(Rw:w2n(n2w r:word 64)=r)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
rewrite word_sub_w2n in Exact by(apply WORD_LS;rewrite Rw;change(r<=32);lia).
rewrite Rw in Exact;change(w2n(n2w 32:word 64))with 32 in Exact.
pose proof(N.div_mod (w2n x) 32 ltac:(discriminate))as Parts;fold r in Parts.
assert(Rnz:r<>0).
{ intro R0;assert(T:bool_decide((n2w r:word 64)=n2w 0)=true)by(apply bool_decide_spec;rewrite R0;reflexivity);congruence. }
split;[lia|split;[replace(w2n z)with((w2n x/32+1)*32)by lia;apply N.mod_mul;discriminate|intro Al;unfold r in Rnz;contradiction]].
Qed.
End QcPG.

Module QdfS.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QdQ Qg3 QQ Qhv QqU QtF QdV Qlj.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qkv QSD QaB.
Import Qgr Qrv.

Import string.
Import mlstring.
Import QN QT Qje.
Import Ast.

Import QsG Qa1 Qsx Qk2 QmS QSE Qg3.
Import QaM QuA Qgz.
Import Qu4 QaZ QaB.
Import QTz QaU.
Import Qazq.
Import backend_common.
Import QaLV Qdf Qat Qba.
Import Qn1 Qko.
Import QnP Q8A.
Local Opaque guest_table evaluate.
Import QaXs.
Import Qol.
Import QcPG.
Lemma ceil32_small_upper {F}(s t:state 64 F)x z:
code s=guest_table ->has_word s(strlit "v")x ->evaluate(function_body guestFn_ceil32,s)=(Some(panSem.Return(ValWord z)),t) ->
w2n x<=68719476736 -> w2n z<=w2n x+32.
Proof.
intros C X Run Small;destruct(returned_decl _ _ _ _ _ _ _ Run)as(rem & u & Read & Tail & _).
cbn[eval extra.OPT_MMAP]in Read;rewrite X in Read.
change(Some(ValWord(n2w(N.land(w2n x)(N.ones 5))))=Some rem)in Read;rewrite N.land_ones in Read;change(2^5)with 32 in Read;injection Read as <-.
lazymatch type of Tail with evaluate(_,?en)=_=>set(st:=en)in Tail end.
set(r:=w2n x mod 32);assert(R:r<32)by(apply N.mod_lt;discriminate).
assert(V:has_word st(strlit "v")x)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Rem:has_word st(strlit "r")(n2w r))by reflexivity.
lazymatch type of Tail with evaluate(Seq(If ?g _ _) _,_)=_=>assert(G:eval st g=Some(ValWord(if bool_decide(n2w r=n2w 0:>word 64)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Rem;reflexivity) end.
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Path;destruct(bool_decide _)eqn:Z.
- change(FLOOKUP(locals st)(strlit "v")=Some(ValWord z))in Path;rewrite V in Path;injection Path as <-.
lia.
- destruct(returned_bind_state _ _ _ _ _ _ _ _ Path)as(vs & pc & ls & sh & val & mid & last & Args & L & Body & End & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite V,Rem in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code st)with(code s)in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply returned_expression in End;cbn[eval set_var set_locals locals]in End;rewrite FLOOKUP_UPDATE in End;injection End as ->.
assert(Rw:w2n(n2w r:word 64)=r)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
assert(Sub:w2n((n2w 32)-(n2w r):word 64)%w=32-r).
{ rewrite word_sub_w2n by(apply WORD_LS;rewrite Rw;change(r<=32);lia);now rewrite Rw. }
assert(Fit:w2n x+w2n((n2w 32)-(n2w r):word 64)%w<dimword 64)by(rewrite Sub;change(dimword 64)with 18446744073709551616;lia).
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(add_sat_no_overflow en mid x ((n2w 32)-(n2w r))%w (ValWord z) eq_refl eq_refl Fit Body)as Eq end.
injection Eq as ->;unfold word_add;rewrite w2n_n2w,N.mod_small by exact Fit;rewrite Sub;lia.
Qed.
End QdfS.

Module QdfT.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QdQ Qg3 QQ Qhv QqU QtF QdV Qlj.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qkv QSD QaB.
Import Qgr Qrv.

Import string.
Import mlstring.
Import QN QT Qje.
Import Ast.

Import QsG Qa1 Qsx Qk2 QmS QSE Qg3.
Import QaM QuA Qgz.
Import Qu4 QaZ QaB.
Import QTz QaU.
Import Qazq.
Import backend_common.
Import QaLV Qdf Qat Qba.
Import Qn1 Qko.
Import QnP Q8A.
Local Opaque guest_table evaluate.
Import QaXs Qa6N.
Import Qckn Qb2E.
Lemma small_memory_price_finite {F}(s t:state 64 F) x v:
code s=guest_table ->has_word s(strlit "size")x ->w2n x mod 32=0 ->w2n x/32<4294967296 ->
evaluate(function_body guestFn_memory_gas_cost,s)=(Some(panSem.Return v),t) ->v<>ValWord gas_ceiling_word.
Proof.
intros C X Al Small Run ->.
destruct(nonsaturated_memory_price s t x gas_ceiling_word C X Run (or_intror(conj Al Small)))
as(n & _ & Price & N);rewrite(N Al)in Price.
assert(B:w2n x/32<=4294967295)by lia;pose proof(memory_words_monotone _ _ B)as Cap.
change(memory_price_words 4294967295)with 36028809887088637 in Cap.
change(w2n gas_ceiling_word)with 18446744073709551615 in Price;lia.
Qed.
Lemma small_rounded_coverage {F}(s t:state 64 F) before after fee delta:
code s=guest_table ->has_word s(strlit "before")before ->has_word s(strlit "after")after ->
w2n after mod 32=0 ->w2n after/32<4294967296 ->
evaluate(rounding_decision,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
w2n after<=w2n before+w2n delta.
Proof.
intros C B A Al Small Run;destruct(N.lt_ge_cases(w2n before)(w2n after))as[Grow|Bound];[|lia].
unfold rounding_decision,function_body in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
assert(G:eval s(Cmp NotLower(Var Local(strlit "before"))(Var Local(strlit "after")))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite B,A;cbn[ValWord word_cmp];rewrite word_lo_w2n;assert(T:(w2n before <? w2n after)=true)by(now apply N.ltb_lt);rewrite T;reflexivity. }
pose proof(guard_return _ _ _ _ _ _ _ G Run)as Tail.
destruct(memory_cost_binding _ _ _ _ _ _ _ C A Tail)as(post & sz & cv & u & zz & Cpost & Apost & After & Cu & Lu & More).
assert(Bu:has_word u(strlit "before")before)by(unfold has_word;rewrite Lu,FLOOKUP_UPDATE;exact B).
destruct(memory_cost_binding _ _ _ _ _ _ _ Cu Bu More)as(pre & pz & bv & v & endp & Cpre & Bpre & Before & Cv & Lv & Guard).
pose proof(small_memory_price_finite post sz after cv Cpost Apost Al Small After)as Fin.
destruct(guarded_returns _ _ _ (panLang.Return _) _ _ eq_refl Guard)as(w & Test & Branch).
cbn[eval]in Test;rewrite Lv,FLOOKUP_UPDATE in Test;cbn in Test;rewrite Lu,FLOOKUP_UPDATE in Test.
destruct cv as[[ca]| |];try discriminate Test.
assert(NotMax:bool_decide(ca=gas_ceiling_word)=false)by(destruct(bool_decide(ca=gas_ceiling_word))eqn:H;[apply bool_decide_spec in H;exfalso;apply Fin;rewrite H;reflexivity|reflexivity]).
change(Some(ValWord(if bool_decide(ca=gas_ceiling_word)then n2w 1 else n2w 0))=Some(ValWord w))in Test.
rewrite NotMax in Test;injection Test as <-.
cbn iota in Branch.
apply returned_expression in Branch;cbn[eval extra.OPT_MMAP]in Branch;rewrite Lv,!FLOOKUP_UPDATE in Branch;cbn in Branch;rewrite Lu,!FLOOKUP_UPDATE in Branch.
unfold has_word in A,B;rewrite A,B in Branch.
destruct bv as[[cb]| |];try discriminate Branch;injection Branch as _ <-.
rewrite word_sub_w2n by(apply WORD_LS;lia);lia.
Qed.
End QdfT.

Module QdfU.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QdQ Qg3 QQ Qhv QqU QtF QdV Qlj.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qkv QSD QaB.
Import Qgr Qrv.

Import string.
Import mlstring.
Import QN QT Qje.
Import Ast.

Import QsG Qa1 Qsx Qk2 QmS QSE Qg3.
Import QaM QuA Qgz.
Import Qu4 QaZ QaB.
Import QTz QaU.
Import Qazq.
Import backend_common.
Import QaLV Qdf Qat Qba.
Import Qn1 Qko.
Import QnP Q8A.
Local Opaque guest_table evaluate.
Import QaXs.
Import Qa5o QdfS QdfT QcPG.
Lemma bound_small_ceil {F}(s t:state 64 F) key x name q rv:
w2n x<=68719476736 -> code s=guest_table ->has_word s name x ->evaluate(DecCall key One(strlit "ceil32")[Var Local name]q,s)=(Some(panSem.Return rv),t) ->
exists z (u last:state 64 F),code u=guest_table /\locals u=locals s |+ (key,ValWord z) /\w2n x<=w2n z /\
(w2n z mod 32=0 /\ w2n z<=w2n x+32) /\evaluate(q,u)=(Some(panSem.Return rv),last).
Proof.
intros Small C X Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & out & mid & last & Args & L & Body & Tail & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "ceil32")=Some([(strlit "v",One)],(function_body guestFn_ceil32,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>destruct(ceil32_lower en mid x out C eq_refl Body)as(z & -> & Le);
pose proof(ceil32_small_upper en mid x z C eq_refl Body Small)as Upper;
assert(Fin:z<>gas_ceiling_word)by(intro H;rewrite H in Upper;change(w2n gas_ceiling_word)with 18446744073709551615 in Upper;lia);
destruct(ceil32_bounds en mid x z C eq_refl Body Fin)as(_ & Al & _)end.
lazymatch type of Tail with evaluate(_,?st)=_=>exists z,st,last end;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)|auto 8].
Qed.
Theorem small_quoted_endpoint_extent {F}(s t:state 64 F)cur endpoint fee delta:
code s=guest_table ->has_word s(strlit "cur")cur ->has_word s(strlit "endp")endpoint ->w2n cur mod 32=0 ->
evaluate(rounding_calls,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
w2n endpoint<=68719476736 ->w2n endpoint<=w2n cur+w2n delta.
Proof.
intros C Cur Ep Al Run Small.
destruct(bound_ceil_local _ _ _ _ _ _ _ C Cur Run)as(before & u & last & Cu & Lu & _ & Same & Tail);specialize(Same Al);subst before.
assert(E:has_word u(strlit "endp")endpoint)by(unfold has_word;rewrite Lu,FLOOKUP_UPDATE;exact Ep).
destruct(bound_small_ceil _ _ _ _ _ _ _ Small Cu E Tail)as(after & v & z & Cv & Lv & Le & (Aligned & Upper) & Decision).
assert(B:has_word v(strlit "before")cur)by(unfold has_word;rewrite Lv,FLOOKUP_UPDATE;cbn;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
assert(A:has_word v(strlit "after")after)by(unfold has_word;rewrite Lv,FLOOKUP_UPDATE;reflexivity).
assert(W:w2n after/32<4294967296)by lia.
pose proof(small_rounded_coverage v z cur after fee delta Cv B A Aligned W Decision);lia.
Qed.
End QdfU.

Module QdfV.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QdQ Qg3 QQ Qhv QqU QtF QdV Qlj.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qkv QSD QaB.
Import Qgr Qrv.

Import string.
Import mlstring.
Import QN QT Qje.
Import Ast.

Import QsG Qa1 Qsx Qk2 QmS QSE Qg3.
Import QaM QuA Qgz.
Import Qu4 QaZ QaB.
Import QTz QaU.
Import Qazq.
Import backend_common.
Import QaLV Qdf Qat Qba.
Import Qn1 Qko.
Import QnP Q8A.
Local Opaque guest_table evaluate.
Import Qol Qa5o QaXs Qag QY QaK Qaq Qc7 Qbz QaC QhI.
Import Qa1x QdfU.
Theorem small_priced_range_fits {F}(s t:state 64 F)ev cur off size fee delta:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 32=panSem.Word cur ->
w2n cur mod 32=0 ->has_word s(strlit "s")off ->has_word s(strlit "n")size ->
evaluate(endpoint_pricing,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
w2n off+w2n size<=68719476736 ->w2n off+w2n size<=w2n cur+w2n delta.
Proof.
intros M Fr Ev Len Al Off Size Run Small.
unfold endpoint_pricing,function_body in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & out & mid & last & Args & L & Body & Tail & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Off,Size in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
assert(Fit:w2n off+w2n size<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
pose proof(add_sat_no_overflow entry mid off size out eq_refl eq_refl Fit Body)as ->.
set(endpoint:=(off+size)%w)in *.
assert(Exact:w2n endpoint=w2n off+w2n size)by(unfold endpoint,word_add;rewrite w2n_n2w,N.mod_small by exact Fit;reflexivity).
pose proof(@read_only_sound F (fun _=>false) ltac:(intros f Bad;discriminate Bad)(function_body guestFn_add_sat) eq_refl entry mid _ (proj1 M) Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
assert(Ep:has_word u(strlit "endp")endpoint)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(G:eval u(Cmp Equal(Var Local(strlit "endp"))(panLang.Const gas_ceiling_word))=Some(ValWord(if bool_decide(endpoint=gas_ceiling_word)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Ep;reflexivity).
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Branch;destruct(bool_decide(endpoint=gas_ceiling_word))eqn:Z.
{ apply bool_decide_spec in Z;rewrite Z in Exact;change(w2n gas_ceiling_word)with 18446744073709551615 in Exact;lia. }
destruct(returned_decl _ _ _ _ _ _ _ Branch)as(value & z & Read & More & _).
assert(Mu:mapped u)by(exact(mapped_preserved _ entry mid _ Body M)).
assert(Eu:active_child u ev)by(unfold active_child;rewrite(f_equal snd Data:globals u=globals s);exact Ev).
assert(Cu:gas_cell u ev 32=panSem.Word cur)by(unfold gas_cell;rewrite(f_equal fst Data:memory u=memory s);exact Len).
change(eval u(frame_slot 32)=Some value)in Read;rewrite(frame_slot_read u ev 32 cur Eu (scalar_frame_access u ev 32 Mu Fr ltac:(lia)eq_refl) Cu)in Read;injection Read as <-.
lazymatch type of More with evaluate(_,?st)=_=>set(v:=st)in More end.
assert(Cv:has_word v(strlit "cur")cur)by(unfold v,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ev':has_word v(strlit "endp")endpoint)by(unfold v,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ep).
pose proof(small_quoted_endpoint_extent v z cur endpoint fee delta (proj1 Mu) Cv Ev' Al More ltac:(lia));lia.
Qed.

Import Qpe Qmb Qlk Qe5 QU2.
Local Opaque endpoint_pricing.
Theorem small_single_range_fits {F}(s t:state 64 F)ev cur a b c d h i j k fee delta:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 32=panSem.Word cur ->w2n cur mod 32=0 ->
FLOOKUP(locals s)(strlit "start")=Some(call_value a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(call_value h i j k) ->
evaluate(function_body guestFn_extend_memory_cost1,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k)<=68719476736 ->saturated_operand h i j k=n2w 0 \/
w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k)<=w2n cur+w2n delta.
Proof.
intros M Fr Ev Len Al Start Size E Fin.
destruct(decide(call_value h i j k=zero_value))as[Z|NZ].
{ injection Z as -> -> -> ->;left;reflexivity. }
right;unfold function_body in E;cbn[guestFn_extend_memory_cost1 body]in E.
lazymatch type of E with evaluate(DecCall _ _ _ _ ?q,_)=_=>destruct(quote_quad_binding s t (strlit "z")(strlit "size")(strlit "u256_is_zero")(strlit "a")(function_body guestFn_u256_is_zero)q (call_value h i j k)(n2w 0)_ M Size ltac:(vm_compute;reflexivity) eq_refl ltac:(intros en mid out A;exact(nonzero_test en mid h i j k out A NZ)) E)as(u & z & Mu & Du & Lu & Guard) end.
assert(Z:has_word u(strlit "z")(n2w 0))by(unfold has_word;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Guard with evaluate(Seq(If ?g _ _) _,_)=_=>assert(G:eval u g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Z;reflexivity) end.
pose proof(guard_return _ _ _ _ _ _ _ G Guard)as Calls.
assert(St:FLOOKUP(locals u)(strlit "start")=Some(call_value a b c d))by(rewrite Lu,FLOOKUP_UPDATE;exact Start).
destruct(saturated_local _ _ _ _ _ _ _ _ _ _ Mu St Calls)as(v & last & Mv & Dv & Lv & Next).
assert(Sz:FLOOKUP(locals v)(strlit "size")=Some(call_value h i j k))by(rewrite Lv,FLOOKUP_UPDATE;cbn;rewrite Lu,FLOOKUP_UPDATE;exact Size).
destruct(saturated_local _ _ _ _ _ _ _ _ _ _ Mv Sz Next)as(w & final & Mw & Dw & Lw & Run).
pose proof(eq_trans Dw(eq_trans Dv Du))as Data.
apply(small_priced_range_fits w final ev cur _ _ fee delta Mw Fr);try assumption.
+ unfold active_child;rewrite(f_equal snd Data:globals w=globals s);exact Ev.
+ unfold gas_cell;rewrite(f_equal fst Data:memory w=memory s);exact Len.
+ unfold has_word;rewrite Lw,FLOOKUP_UPDATE;cbn;rewrite Lv,FLOOKUP_UPDATE;reflexivity.
+ unfold has_word;rewrite Lw,FLOOKUP_UPDATE;reflexivity.
Qed.
End QdfV.

Module QdfW.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QdQ Qg3 QQ Qhv QqU QtF QdV Qlj.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qkv QSD QaB.
Import Qgr Qrv.

Import string.
Import mlstring.
Import QN QT Qje.
Import Ast.

Import QsG Qa1 Qsx Qk2 QmS QSE Qg3.
Import QaM QuA Qgz.
Import Qu4 QaZ QaB.
Import QTz QaU.
Import Qazq.
Import backend_common.
Import QaLV Qdf Qat Qba.
Import Qn1 Qko.
Import QnP Q8A.
Local Opaque guest_table evaluate.
Import Qol Qa5o QaXs Qag QY QaK Qaq Qc7 Qbz QaC QhI.
Import Qa1x Qmb Qlk Qe5 QU2.
Local Opaque endpoint_pricing.
Import Qpe Qbkr Qbl.
Import Qph QdfV QbWd.
Lemma bounded_or_payable_quote {F}(s t:state 64 F) q rv a b c d h i j k:
mapped s ->FLOOKUP(locals s)(strlit "start")=Some(call_value a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(call_value h i j k) ->
evaluate(DecCall(strlit "x")(Comb[One;One])(strlit "extend_memory_cost1")[Var Local(strlit "start");Var Local(strlit "size")]q,s)=(Some(panSem.Return rv),t) ->
exists f dl(mid last:state 64 F),mapped mid /\memory_globals mid=memory_globals s /\
locals mid=locals s |+ (strlit "x",panSem.RStruct[ValWord f;ValWord dl]) /\evaluate(q,mid)=(Some(panSem.Return rv),last) /\memory t=memory last /\globals t=globals last /\
w2n dl<137438953472 /\w2n dl mod 32=0 /\
forall ev cur,frame_record ev ->active_child s ev ->gas_cell s ev 32=panSem.Word cur ->w2n cur mod 32=0 ->
(f<>gas_ceiling_word \/ w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k)<=68719476736) ->saturated_operand h i j k=n2w 0 \/
w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k)<=w2n cur+w2n dl.
Proof.
intros M Sa Sz Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & u & Args & Look & Body & Tail & Et).
cbn[extra.OPT_MMAP eval]in Args;rewrite Sa,Sz in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost1")=Some([(strlit "start",quad_shape);(strlit "size",quad_shape)],(function_body guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:Well in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
destruct(quote_one_size entry z val (proj1 M) Body)as(f & dl & -> & Bound).
destruct(aligned_single_expansion entry z _ (proj1 M) Body)as(f' & d' & Eq & Al);injection Eq as <- <-.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) _ single_quote_read_only entry z _ (proj1 M) Body)as Data.
lazymatch type of Tail with evaluate(_,?mid)=_=>exists f,dl,mid,u end.
split;[exact(mapped_preserved _ entry z _ Body M)|split;[exact Data|split;[reflexivity|split;[exact Tail|split;[rewrite Et;reflexivity|split;[rewrite Et;reflexivity|split;[exact Bound|split;[exact Al|]]]]]]]].
intros ev cur Fr Ev Cell A [Fin|Small].
- eapply(single_range_fits entry z ev cur);[exact M|exact Fr|exact Ev|exact Cell|exact A|reflexivity|reflexivity|exact Body|exact Fin].
- eapply(small_single_range_fits entry z ev cur);[exact M|exact Fr|exact Ev|exact Cell|exact A|reflexivity|reflexivity|exact Body|exact Small].
Qed.
End QdfW.

Module QcxA.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QdQ Qg3 QQ Qhv QqU QtF QdV Qlj.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qkv QSD QaB.
Import Qgr Qrv.

Import string.
Import mlstring.
Import QN QT Qje.
Import Ast.

Import QsG Qa1 Qsx Qk2 QmS QSE Qg3.
Import QaM QuA Qgz.
Import Qu4 QaZ QaB.
Import QTz QaU.
Import Qazq.
Import backend_common.
Import QaLV Qdf Qat Qba.
Import Qn1 Qko.
Import QnP Q8A.
Local Opaque guest_table evaluate.
Import Qol Qa5o QaXs Qag QY QaK Qaq Qc7 Qbz QaC QhI.
Import Qa1x Qmb Qlk Qe5 QU2.
Local Opaque endpoint_pricing.
Import Qpe Qbkr Qbl.
Import Qph Qclg Qo1 QoZ Qgf Qon QhH Qaj Qol Qdk Qjq Qc7 Qbz QhI Qig QZ.
Local Opaque guest_table evaluate.
Import QdfW.
Theorem bounded_or_existing_charge_covers {F}(s t:state 64 F) rv ev(cur gas base:word 64) a b c d h i j k:
mapped s ->frame_record ev ->active_child s ev ->
FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->
FLOOKUP(locals s)(strlit "start")=Some(call_value a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(call_value h i j k) ->
gas_cell s ev 32=panSem.Word cur ->gas_cell s ev 64=panSem.Word gas ->
(w2n gas<18446744073709551615 \/
w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k)<=w2n cur \/ w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k)<=68719476736) ->w2n cur mod 32=0 ->
w2n cur<=scratchEnd ->
evaluate(function_body guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->
saturated_operand h i j k=n2w 0 \/
exists len,gas_cell t ev 32=panSem.Word len /\w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k)<=w2n len /\w2n len mod 32=0.
Proof.
intros M Fr Ev Bs Sa Sz M32 M64 Gb Al Limit Run.
destruct(frame_record_room ev Fr)as(Hi & _);change scratchEnd with 2965299200 in Hi.
unfold function_body in Run;cbn[guestFn_charge_with_memory body]in Run.
destruct(bounded_or_payable_quote s t _ rv a b c d h i j k M Sa Sz Run)as(f & dl & mid & last & Mm & MG & Lmid & Tail & Mtl & Gtl & Bd & Ald & Cov).
specialize(Cov ev cur Fr Ev M32 Al).
pose proof(f_equal fst MG:memory mid=memory s)as Mmid;pose proof(f_equal snd MG:globals mid=globals s)as Gmid.
 
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(vs & pc & ls & rt & val & z & u & Args & Look & Add & Tail2 & Elast).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lmid in Args;rewrite !FLOOKUP_UPDATE in Args;cbn in Args;rewrite Bs in Args;cbn in Args;injection Args as <-.
assert(FnA:FLOOKUP guest_table(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),FnA in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Add with evaluate(_,?en)=_=>set(aen:=en)in Add end.
assert(Ha:has_word aen(strlit "a")base)by(unfold aen,has_word;cbn;reflexivity).
assert(Hb:has_word aen(strlit "b")f)by(unfold aen,has_word;cbn;reflexivity).
pose proof(evaluate_code_invariant _ _ _ _ Add)as Cz.
 
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(w:=st)in Tail2 end.
destruct(call_then_return _ _ _ _ _ _ Tail2)as(vs2 & pc2 & ls2 & sh2 & v2 & z2 & Ar2 & Lr2 & Cr2 & Tail3).
cbn[extra.OPT_MMAP eval]in Ar2;unfold w in Ar2;cbn[set_var set_locals locals]in Ar2;rewrite FLOOKUP_UPDATE in Ar2;cbn in Ar2.
assert(Vw:exists tot,val=ValWord tot).
{ destruct(decide(val=ValWord gas_ceiling_word))as[->|NE];[eexists;reflexivity|].
destruct(nonsaturated_add_extent aen z base f val Ha Hb Add NE)as(sum & -> & _);eexists;reflexivity. }
destruct Vw as(tot & ->);injection Ar2 as <-.
assert(FnG:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
assert(Cw:code w=guest_table)by(unfold w;cbn[set_var set_locals code];rewrite Cz;exact(proj1 Mm)).
unfold lookup_code in Lr2;rewrite Cw,FnG in Lr2;destruct(_ && _)%bool in Lr2;[injection Lr2 as <- <- <-|discriminate Lr2].
lazymatch type of Cr2 with evaluate(_,?en)=_=>set(gen:=en)in Cr2 end.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) _ add_read_only aen z _ ltac:(exact(proj1 Mm)) Add)as DataA.
pose proof(f_equal fst DataA:memory z=memory aen)as Mz;pose proof(f_equal snd DataA:globals z=globals aen)as Gz.
assert(Mgen:memory gen=memory s)by(unfold gen,w;cbn[memory set_var set_locals dec_clock set_clock];rewrite Mz;exact Mmid).
assert(Ggen:globals gen=globals s)by(unfold gen,w;cbn[globals set_var set_locals dec_clock set_clock];rewrite Gz;exact Gmid).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(rewrite Ggen;exact Ev).
assert(Amt:has_word gen(strlit "amount")tot)by(unfold gen,has_word;cbn;reflexivity).
assert(Ld:eval gen(gas_load(strlit "ev")64)=Some(ValWord gas)).
{ assert(Mz':mapped z)by exact(mapped_preserved _ aen z _ Add Mm).
assert(Mgn:mapped gen)by exact Mz'.
apply(frame_slot_read gen ev 64 gas EvG);[exact(scalar_frame_access gen ev 64 Mgn Fr ltac:(lia) eq_refl)|unfold gas_cell;transitivity(memory s(ev+n2w 64)%w);[rewrite <-Mgen;reflexivity|exact M64]]. }
destruct(charge_gas_debit gen z2 ev gas tot v2 EvG Amt Ld Cr2)as(after & _ & Debit).
assert(Span:saturated_operand h i j k=n2w 0 \/
w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k)<=w2n cur+w2n dl).
{ destruct Gb as[Gb|[Within|Small]];[apply Cov;left|right;lia|apply Cov;now right].
intro Ff;subst f;destruct(decide(ValWord tot=ValWord gas_ceiling_word))as[Eq|NE].
- injection Eq as ->;change(w2n gas_ceiling_word)with 18446744073709551615 in Debit;lia.
- destruct(nonsaturated_add_extent aen z base gas_ceiling_word(ValWord tot)Ha Hb Add NE)as(sum & Es & Ex);injection Es as <-.
change(w2n gas_ceiling_word)with 18446744073709551615 in Ex;pose proof(w2n_lt tot);change(dimword 64)with 18446744073709551616 in *;lia. }
destruct Span as[Zero|Cover];[left;exact Zero|right].
destruct(charge_gas_frame gen z2 ev v2 EvG Cr2)as(Gz2 & Mz2).
 
destruct(call_then_return _ _ _ _ _ _ Tail3)as(vs3 & pc3 & ls3 & sh3 & v3 & z3 & Ar3 & Lr3 & Cr3 & Tail4).
cbn[extra.OPT_MMAP eval set_locals locals]in Ar3;unfold w in Ar3;cbn[set_var set_locals locals]in Ar3;rewrite FLOOKUP_UPDATE in Ar3;cbn in Ar3.
rewrite Lmid,FLOOKUP_UPDATE in Ar3;cbn in Ar3;injection Ar3 as <-.
assert(FnE:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(function_body guestFn_extend_memory,One)))by(vm_compute;reflexivity).
assert(Cz2:code z2=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Cr2);exact Cw).
unfold lookup_code in Lr3;cbn[code set_locals]in Lr3;rewrite Cz2,FnE in Lr3;destruct(_ && _)%bool in Lr3;[injection Lr3 as <- <- <-|discriminate Lr3].
lazymatch type of Cr3 with evaluate(_,?en)=_=>set(een:=en)in Cr3 end.
change(evaluate(expand_body,een)=(Some(panSem.Return v3),z3))in Cr3.
assert(Ne:forall o,o=24 \/o=32 \/o=40 ->memory een(ev+n2w o)%w=memory s(ev+n2w o)%w).
{ intros o Ko;change(memory z2(ev+n2w o)%w=memory s(ev+n2w o)%w);rewrite Mz2;[rewrite <-Mgen;reflexivity| |];
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Ge:globals een=globals s)by(change(globals z2=globals s);rewrite Gz2;exact Ggen).
assert(Me:mapped een)by exact(mapped_preserved _ gen z2 _ Cr2 (mapped_preserved _ aen z _ Add Mm)).
assert(Active:active_child een ev)by(unfold active_child;now rewrite Ge).
assert(L:gas_cell een ev 32=Word(n2w(w2n cur)))by(unfold gas_cell;rewrite Ne by auto;now rewrite n2w_w2n).
assert(SzE:has_word een(strlit "expand_by")(n2w(w2n dl)))by(rewrite n2w_w2n;unfold een,has_word;cbn;reflexivity).
pose proof(expansion_result_length een z3 ev (w2n cur) (w2n dl) v3 Me Fr Active L SzE Cr3)as L32.
rewrite <-word_add_n2w,!n2w_w2n in L32.
change(w2n cur<=2965299200)in Limit.
destruct(ret_state _ _ _ _ Tail4)as(Mt & _).
exists(cur+dl)%w;split;[unfold gas_cell;rewrite Mtl,Elast;transitivity(memory u(ev+n2w 32)%w);[reflexivity|rewrite Mt;exact L32]|].
rewrite wadd by(change(dimword 64)with 18446744073709551616;lia).
split;[lia|rewrite N.Div0.add_mod,Al,Ald;reflexivity].
Qed.












 
Definition first_store_offset_fits {F}(s:state 64 F)(cur:word 64)(width:N):Prop:=
forall z a b c d,
evaluate(function_body guestFn_stack_pop,set_locals FEMPTY(dec_clock s))=
(Some(panSem.Return(call_value a b c d)),z) ->
w2n(saturated_operand a b c d)+width<=w2n cur.
End QcxA.

Module QZg.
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
Import QaF QaN QT QN Qqs Qg1 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau QJ Qfn QrT.
Import Qlm Qqg QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import alignment.
Import Qu5 QvR Qv1 Qaf Qab Qaa Qay QbE QdR Qfv Qak QZ Qhe Qjl QbM Qqg QG QbS QJ.
Import SourceSemantics Parameters.
Import Qvn Qti.
Import QtV Qxo Qwt QvN Qad Qca.
Import QaW Qc6 Qqu Qkl Qct Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qi7 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.
Import Qac Qag.
Import QzW QmN Qjf.
Import QuH Qp6 QmK QaL Qbu QpV.
Import QxK Qb5 Qrd Qxs Qan Qbt.
Import QwA QEK.
Import QJt QG2.
Import QIF Qig.
Import QYj.

Import Qbq Qid Qax Qko Qbc.
Import Qpn QaKx QW1.
Import QJM QnP.
Import alist.
Import Qne QkI Qnp QlW Qjq QJ QbK QZ QlQ.
Import QoE QtT Qw1 Qbo Qbkq Qv3 Qxi QkE.
Import Qph Q20 Qmb QeK Qbc Qlk Qbl Qax Qah QcO Qgf Qc7 Qbz QaK.
Import Qba QhF Qe5 QXc QcxA.
Import QbLI.
Local Opaque evaluate guest_table guestAst.
Theorem bounded_byte_offset {F}(P:word 64->Prop)(e u:state 64 F) tg(ev cur gas:word 64):
mapped e ->frame_record ev ->active_child e ev ->
gas_cell e ev 32=panSem.Word cur ->gas_cell e ev 64=panSem.Word gas ->(w2n gas<18446744073709551615 \/(forall z a b c d,evaluate(function_body guestFn_stack_pop,set_locals FEMPTY(dec_clock e))=(Some(panSem.Return(call_value a b c d)),z) ->w2n(saturated_operand a b c d)+1<=w2n cur \/w2n(saturated_operand a b c d)+1<=68719476736 \/P(saturated_operand a b c d))) ->w2n cur mod 32=0 ->
w2n cur<=scratchEnd ->reached ms_body e tg u ->mem_ptr_mark tg=true ->
tg=ms_store /\exists len offset,gas_cell u ev 32=panSem.Word len /\has_word u(strlit "s")offset /\(w2n offset<w2n len \/P offset).
Proof.
intros M Fr Ev M32 M64 Gb Al Limit R Mq;destruct(gas_cell e ev 16)as[sp0]eqn:S16.
pose proof(proj1 M)as C;destruct(frame_record_room ev Fr)as(Hi & _);change scratchEnd with 2965299200 in Hi.
destruct ms_shape as(B0 & B1 & B2 & Bc & B3 & B4 & Bs & B5).
destruct mr_callees as(Mp & Mc & Msw & Mpc & _).
assert(Off:forall o o',o<280 ->o'<280 ->o<>o' ->(ev+n2w o)%w<>(ev+n2w o')%w).
{ intros o o' H1 H2 Ne Eq;apply(f_equal(@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(FSP:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,quad_shape)))by(vm_compute;reflexivity).
 
rewrite B0 in R.
destruct(ms_decall e _ _ _ _ _ _ u C Mp Mq R)as(v1 & z1 & b1 & ls1 & rt1 & E1 & Run1 & Sh1 & R1).
rewrite(entry_body e _ _ _ _ _ _ _ _ C E1 FSP)in Run1.
assert(M1:mapped(set_locals ls1(dec_clock e)))by exact M.
destruct(stack_pop_frame(set_locals ls1(dec_clock e))z1 ev sp0 v1 Ev
(frame_slot_read _ ev 16 sp0 Ev(scalar_frame_access _ ev 16 M1 Fr ltac:(lia) eq_refl)S16)Run1)as(G1 & C16 & Mem1).
set(e1:=set_var(strlit "start")v1(set_locals(locals e)z1))in R1.
assert(Me1:mapped e1)by exact(mapped_preserved _ _ _ _ Run1 M1).
assert(Ge1:globals e1=globals e)by exact G1.
assert(Ke1:forall o,o<280 ->o<>16 ->memory e1(ev+n2w o)%w=memory e(ev+n2w o)%w).
{ intros o Ho N;exact(Mem1 _(Off o 16 Ho ltac:(lia) N)). }
 
rewrite B1 in R1.
assert(C1:code e1=guest_table)by exact(proj1 Me1).
destruct(ms_decall e1 _ _ _ _ _ _ u C1 Mp Mq R1)as(v2 & z2 & b2 & ls2 & rt2 & E2 & Run2 & Sh2 & R2).
rewrite(entry_body e1 _ _ _ _ _ _ _ _ C1 E2 FSP)in Run2.
assert(Ev1:FLOOKUP(globals e1)(strlit "ev")=Some(ValWord ev))by(rewrite Ge1;exact Ev).
assert(M2:mapped(set_locals ls2(dec_clock e1)))by exact Me1.
destruct(stack_pop_frame(set_locals ls2(dec_clock e1))z2 ev(sp0-n2w 1)%w v2 Ev1
(frame_slot_read _ ev 16 _ Ev1(scalar_frame_access _ ev 16 M2 Fr ltac:(lia) eq_refl)C16)Run2)as(G2 & _ & Mem2).
set(e2:=set_var(strlit "value")v2(set_locals(locals e1)z2))in R2.
assert(Me2:mapped e2)by exact(mapped_preserved _ _ _ _ Run2 M2).
assert(Ge2:globals e2=globals e)by(transitivity(globals e1);[exact G2|exact Ge1]).
assert(Ke2:forall o,o<280 ->o<>16 ->memory e2(ev+n2w o)%w=memory e(ev+n2w o)%w).
{ intros o Ho N;transitivity(memory e1(ev+n2w o)%w);[exact(Mem2 _(Off o 16 Ho ltac:(lia) N))|exact(Ke1 o Ho N)]. }
assert(Ls2:FLOOKUP(locals e2)(strlit "start")=Some v1).
{ unfold e2,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
 
rewrite B2,Bc in R2.
assert(C2:code e2=guest_table)by exact(proj1 Me2).
destruct(ms_seqcall e2 _ _ _ _ u C2 Mc Mq R2)as(e3 & Call3 & R3).
destruct(call_none _ _ _ _ Call3)as(b & ls & rt & vr & z & Entry & Run & ->).
assert(FCW:FLOOKUP guest_table(strlit "charge_with_memory")=Some([(strlit "base",One);(strlit "start",quad_shape);(strlit "size",quad_shape)],(function_body guestFn_charge_with_memory,One)))by(vm_compute;reflexivity).
rewrite(entry_body e2 _ _ _ _ _ _ _ _ C2 Entry FCW)in Run.
destruct(shape_is_quad v1 Sh1)as(a1 & b1' & c1 & d1 & ->).
assert(Locs:FLOOKUP ls(strlit "base")=Some(ValWord(n2w 3)) /\FLOOKUP ls(strlit "start")=Some(call_value a1 b1' c1 d1) /\ FLOOKUP ls(strlit "size")=Some(call_value(n2w 1)(n2w 0)(n2w 0)(n2w 0))).
{ destruct Entry as(vs & Args & Look & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ls2 in Args;cbn in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C2,FCW in Look;destruct(_ && _)%bool in Look;[injection Look as _ <- _|discriminate Look].
cbn;repeat split;reflexivity. }
destruct Locs as(Lb & Lst & Lsz).
set(en:=set_locals ls(dec_clock e2))in Run.
assert(Men:mapped en)by exact Me2.
assert(Evn:active_child en ev)by(unfold active_child;change(FLOOKUP(globals e2)(strlit "ev")=Some(ValWord ev));rewrite Ge2;exact Ev).
assert(Kn:forall o,o<280 ->o<>16 ->gas_cell en ev o=gas_cell e ev o).
{ intros o Ho N;unfold gas_cell;exact(Ke2 o Ho N). }
assert(Safe:w2n gas<18446744073709551615 \/
(w2n(saturated_operand a1 b1' c1 d1)+1<=w2n cur \/w2n(saturated_operand a1 b1' c1 d1)+1<=68719476736 \/P(saturated_operand a1 b1' c1 d1))).
{ destruct Gb as[Low|Fits];[now left|right].
destruct E1 as(vs & [= <-] & Look & _).
pose proof(proj1(proj2(mapped_call_signature e (strlit "stack_pop") [] [] (function_body guestFn_stack_pop) quad_shape b1 ls1 rt1 C FSP Look)))as Empty.
change(ls1=FEMPTY)in Empty;rewrite Empty in Run1.
exact(Fits z1 a1 b1' c1 d1 Run1). }
set(off:=saturated_operand a1 b1' c1 d1)in *.
assert(Class:exists len,gas_cell z ev 32=panSem.Word len /\(w2n off<w2n len \/ P off)).
{ destruct(classic(P off))as[Hp|Hn].
- destruct(gas_cell z ev 32)as[len];exists len;auto.
- assert(Bound:w2n gas<18446744073709551615 \/ w2n off+1<=w2n cur \/ w2n off+1<=68719476736)by tauto.
destruct(bounded_or_existing_charge_covers en z vr ev cur gas(n2w 3)a1 b1' c1 d1(n2w 1)(n2w 0)(n2w 0)(n2w 0)
Men Fr Evn Lb Lst Lsz ltac:(rewrite Kn by lia;exact M32) ltac:(rewrite Kn by lia;exact M64) Bound Al Limit Run)as[Zero|(len & Z32 & Cov & _)].
{ vm_compute in Zero;discriminate Zero. }
change(w2n(saturated_operand(n2w 1)(n2w 0)(n2w 0)(n2w 0)))with 1 in Cov.
exists len;split;[exact Z32|left;unfold off;lia]. }
destruct Class as(len & Z32 & Cov);unfold off in Cov.
set(e3:=set_locals(locals e2)z)in R3.
assert(Me3:mapped e3)by exact(mapped_preserved _ _ _ _ Run Men).
assert(C3:code e3=guest_table)by exact(proj1 Me3).
 
rewrite B3 in R3.
destruct(ms_decall e3 _ _ _ _ _ _ u C3 Msw Mq R3)as(v4 & z4 & b4 & ls4 & rt4 & E4 & Run4 & Sh4 & R4).
assert(FSW:FLOOKUP guest_table(strlit "sat_word")=Some([(strlit "v",quad_shape)],(function_body guestFn_sat_word,One)))by(vm_compute;reflexivity).
rewrite(entry_body e3 _ _ _ _ _ _ _ _ C3 E4 FSW)in Run4.
assert(Lv:FLOOKUP ls4(strlit "v")=Some(call_value a1 b1' c1 d1)).
{ destruct E4 as(vs & Args & Look & _).
cbn[extra.OPT_MMAP eval]in Args;unfold e3 in Args;cbn[set_locals locals]in Args;rewrite Ls2 in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C3,FSW in Look;destruct(_ && _)%bool in Look;[injection Look as _ <- _|discriminate Look].
cbn;reflexivity. }
pose proof(sat_word_result(set_locals ls4(dec_clock e3))z4 a1 b1' c1 d1 v4 Lv Run4)as ->.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) _ sat_read_only(set_locals ls4(dec_clock e3))z4 _ C3 Run4)as Data4.
pose proof(f_equal fst Data4:memory z4=memory e3)as Mz4;pose proof(f_equal snd Data4:globals z4=globals e3)as Gz4.
set(e4:=set_var(strlit "s")(ValWord(saturated_operand a1 b1' c1 d1))(set_locals(locals e3)z4))in R4.
 
assert(C4:code e4=guest_table)by(unfold e4;cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ Run4);exact C3).
rewrite B4 in R4.
assert(Ue:tg=ms_store /\u=e4).
{ destruct(reach_first _ _ _ _ R4)as[(Eq & _)|(p & st & Step & More)];[rewrite <-Eq in Mq;discriminate Mq|].
inversion Step;subst.
- destruct(reach_first _ _ _ _ More)as[(<- & <-)|(p' & st' & Step' & _)];[split;reflexivity|rewrite Bs in Step';inversion Step'].
- exfalso;rewrite B5 in More.
assert(Cst:code st=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ H4);exact C4).
destruct(ms_seqcall st _ _ _ _ u Cst Mpc Mq More)as(t' & _ & Rr).
destruct(reach_first _ _ _ _ Rr)as[(Eq & _)|(p' & st' & Step' & _)];[rewrite <-Eq in Mq;discriminate Mq|inversion Step']. }
destruct Ue as(-> & ->).
split;[reflexivity|exists len,(saturated_operand a1 b1' c1 d1);split].
- unfold gas_cell;change(memory z4(ev+n2w 32)%w=panSem.Word len);rewrite Mz4;exact Z32.
- split;[apply bind_same|exact Cov].
Qed.
Theorem classified_byte_offset {F}(P:word 64->Prop)(e u:state 64 F) tg(ev cur gas:word 64):
mapped e ->frame_record ev ->active_child e ev ->
gas_cell e ev 32=panSem.Word cur ->gas_cell e ev 64=panSem.Word gas ->(w2n gas<18446744073709551615 \/(forall z a b c d,evaluate(function_body guestFn_stack_pop,set_locals FEMPTY(dec_clock e))=(Some(panSem.Return(call_value a b c d)),z) ->w2n(saturated_operand a b c d)+1<=w2n cur \/P(saturated_operand a b c d))) ->w2n cur mod 32=0 ->
w2n cur<=scratchEnd ->reached ms_body e tg u ->mem_ptr_mark tg=true ->
tg=ms_store /\exists len offset,gas_cell u ev 32=panSem.Word len /\has_word u(strlit "s")offset /\(w2n offset<w2n len \/P offset).
Proof.
intros M Fr Ev L G [Low|Fits] Al Roof At Mark.
- exact(bounded_byte_offset P e u tg ev cur gas M Fr Ev L G (or_introl Low) Al Roof At Mark).
- apply(bounded_byte_offset P e u tg ev cur gas M Fr Ev L G);try assumption.
right;intros z a b c d R;destruct(Fits z a b c d R);tauto.
Qed.
Lemma mapped_byte_offset {F}(e u:state 64 F) tg(ev cur gas:word 64):
mapped e ->frame_record ev ->active_child e ev ->
gas_cell e ev 32=panSem.Word cur ->gas_cell e ev 64=panSem.Word gas ->w2n cur mod 32=0 ->
w2n cur<=scratchEnd ->reached ms_body e tg u ->mem_ptr_mark tg=true ->
tg=ms_store /\exists len offset,gas_cell u ev 32=panSem.Word len /\has_word u(strlit "s")offset /\(w2n offset<w2n len \/heapEnd<=w2n offset).
Proof.
intros M Fr Ev L G Al Roof At Mark;apply(bounded_byte_offset (fun off=>heapEnd<=w2n off) e u tg ev cur gas M Fr Ev L G);try assumption.
right;intros z a b c d Run;change heapEnd with 33806089704;lia.
Qed.


Theorem existing_or_nonsaturated_byte_offset {F}(e u:state 64 F) tg(ev cur gas:word 64):
mapped e ->frame_record ev ->active_child e ev ->
gas_cell e ev 32=panSem.Word cur ->gas_cell e ev 64=panSem.Word gas ->(w2n gas<18446744073709551615 \/first_store_offset_fits e cur 1) ->w2n cur mod 32=0 ->
w2n cur<=scratchEnd ->reached ms_body e tg u ->mem_ptr_mark tg=true ->
tg=ms_store /\exists len offset,gas_cell u ev 32=panSem.Word len /\has_word u(strlit "s")offset /\w2n offset<w2n len.
Proof.
intros M Fr Ev Len Gas Funds Al Limit At Mark.
assert(Class:w2n gas<18446744073709551615 \/(forall z a b c d,evaluate(function_body guestFn_stack_pop,set_locals FEMPTY(dec_clock e))=(Some(panSem.Return(call_value a b c d)),z) ->w2n(saturated_operand a b c d)+1<=w2n cur \/False)).
{ destruct Funds as[Low|Fits];[auto|right;intros;left;eapply Fits;eassumption]. }
destruct(classified_byte_offset (fun _=>False)e u tg ev cur gas M Fr Ev Len Gas Class Al Limit At Mark)
as(-> & len & off & L & O & [Fit|Bad]);[split;[reflexivity|exists len,off;auto]|contradiction].
Qed.

Theorem nonsaturated_byte_offset {F}(e u:state 64 F) tg(ev cur gas:word 64):
mapped e ->frame_record ev ->active_child e ev ->
gas_cell e ev 32=panSem.Word cur ->gas_cell e ev 64=panSem.Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->
w2n cur<=scratchEnd ->reached ms_body e tg u ->mem_ptr_mark tg=true ->
tg=ms_store /\exists len offset,gas_cell u ev 32=panSem.Word len /\has_word u(strlit "s")offset /\w2n offset<w2n len.
Proof. intros; eapply (existing_or_nonsaturated_byte_offset e u tg ev cur gas); eauto. Qed.
End QZg.

Module QcPH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbpP QoN QZS Qasq QbD Qi2 QbF Qb1 QdF Qbf QN QJ Qac Qaa QG QQ Qab QaR QaK Qdl Qn7 QbA QY QaT QbE QZ QeV QcY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Lemma active_gas_below_weight {F}(s:state 64 F) ev n:
active_child s ev ->gas_potential s n ->cell_nat s ev 64<n.
Proof.
intros Active (child & rec & chain & E & C & Spill & ->);unfold active_child in Active;rewrite Active in E;injection E as <-.
assert(Shape:exists tail,chain=(ev,rec)::tail)by(inversion Spill;subst;eauto).
destruct Shape as(tail & ->);change(cell_nat s ev 64<cell_nat s ev 64+cell_nat s ev 192+1+runnable_bit s ev rec+chain_weight s tail);lia.
Qed.
End QcPH.

Module QtI.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import QN QT QU Qg3 Q4t QZ QY Qaq QQ QU2 Qlk Qcq QdP QdR QbE QhV Qay Qct QbM QaU Qa8 QhH QaC QaK.
Open Scope N_scope.

Import QiD QhB QiZ Qnw QnS Qdm QnF Qfc.
Import QgD Qa9 QbD.
Import asm.
Import extra.
Import QaiO QXc QZg Q20 QJ Qaf Qab QdR QaI Qbz QhI Qc7.
Import QFP Qvd QcPH QbD Qct Qkp.
Import Parameters.
Definition store_range_check (mem:repair_memory) (ev:word 64):bool:=
(w2n(load_table mem ev 32) mod 32 =? 0) && (w2n(load_table mem ev 64) <? 18446744073709551615).
Lemma funded_store_range {F}(s:state 64 F) ev:
len_aligned s ev ->w2n(load_table(memory s)ev 64)<=200000000 ->store_range_check(memory s)ev=true.
Proof.
intros(cur & L & A) Gas;unfold store_range_check;apply andb_true_iff;split;[apply N.eqb_eq|apply N.ltb_lt;lia].
unfold gas_cell in L;unfold load_table;rewrite L;exact A.
Qed.
Lemma store_range_from_potential {F}(s:state 64 F) ev d n:
active_child s ev ->len_aligned s ev ->reflected_potential d s=Some n ->n<=200000001 ->
store_range_check(memory s)ev=true.
Proof.
intros Ev Len Check Limit;apply(funded_store_range s ev Len).
assert(P:gas_potential s n)by(apply reflected_potential_exact;exists d;exact Check).
pose proof(active_gas_below_weight s ev n Ev P)as Below;rewrite measured_cell;lia.
Qed.
Lemma checked_store_fields {F}(s:state 64 F) ev rec:
frame_record ev ->startup_stack s ev rec ->placed_frame_buffer s ev ->store_range_check(memory s)ev=true ->
exists cur gas,gas_cell s ev 32=Word cur /\gas_cell s ev 64=Word gas /\w2n gas<18446744073709551615 /\
w2n cur mod 32=0 /\w2n cur<=scratchEnd.
Proof.
intros Fr (_ & _ & _ & b & h & c & f & top & _ & _ & _ & _ & _ & _ & _ & _ & Fp & _ & Ord & Below)
(fp & Fp' & Floor & Count & Fit) Test;rewrite Fp in Fp';injection Fp' as <-.
apply andb_true_iff in Test as(Al & Cap);apply N.eqb_eq in Al;apply N.ltb_lt in Cap.
exists(load_table(memory s)ev 32),(load_table(memory s)ev 64).
split;[apply load_cell_word|split;[apply load_cell_word|split;[exact Cap|split;[exact Al|]]]].
pose proof(proj1(proj2 Fr))as Bound;change(w2n ev+280<=scratchEnd)in Bound;lia.
Qed.
End QtI.

Module Qafc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbpP QoN QZS Qasq QbD Qi2 QbF Qb1 QdF Qbf QN QJ Qac Qaa QG QQ Qab QaR QaK Qdl Qn7 QbA QY QaT QbE QZ QeV QcY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qeq Qvd QBJ QtP QtI Qkp Qaf QeP Qdg Qdv Qai.
Definition bounded_spill_transitions {F} root(start:state 64 F) credit:=
forall s t n,reached root start frame_loop s ->mapped s ->driver_active s ->clock s<>0 ->
gas_potential s n ->n<=credit ->evaluate(frame_iteration,dec_clock s)=(None,t) ->driver_active t ->
exists m,gas_potential t m /\m<n.
Lemma bounded_prefix_potential {F} root(start head pre:state 64 F) credit:
mapped start ->reached root start driver head ->(exists n,gas_potential head n /\n<=credit) ->
bounded_spill_transitions root start credit ->Qb1.driver_prefix head pre ->driver_active pre ->
exists n,gas_potential pre n /\n<=credit.
Proof.
intros M H (n & Seed & Initial) Next Prefix;induction Prefix as[|x y Past IH On Step].
- intros _;exists n;split;[exact(potential_memory head (initial_frames head)n eq_refl eq_refl Seed)|exact Initial].
- intro Active;destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
destruct(IH(ex_intro _ w(conj G Pos)))as(m & P & Bound).
pose proof(reached_trans _ _ _ _ _ _ H (buffer_prefix_reached head x Past))as At.
destruct(Next x y m At (path_mapped _ _ _ _ M At)(ex_intro _ w(conj G Pos)) Tick P Bound Step Active)
as(last & End & Less);exists last;split;[exact End|lia].
Qed.
Theorem credit_bounded_driver {F}(start:state 64 F) credit:
mapped start ->timed_credit_bound start credit ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
bounded_spill_transitions QG.entry_call start credit ->
(forall s,reached QG.entry_call start frame_loop s ->driver_active s ->
exists n,gas_potential s n /\n<=credit) /\spill_transitions QG.entry_call start.
Proof.
intros M Roots U P Next.
assert(Heads:forall s,reached QG.entry_call start frame_loop s ->driver_active s ->exists n,gas_potential s n /\n<=credit).
{ intros s At Active;destruct(reached_frame_prefix start s (proj1 M) At)as(head & Driver & Path).
destruct(Roots 0 U P head (N.le_0_l _) Driver)as(n & Read & Limit).
refine(bounded_prefix_potential _ start head s credit M Driver _ Next Path Active).
exists n;split;[apply reflected_potential_exact;exists 1%nat;exact Read|exact Limit]. }
split;[exact Heads|].
intros s t n At Ms Active Tick Pot Run End;destruct(Heads s At Active)as(m & Init & Bound).
rewrite(potential_determined s m n Init Pot)in Bound;exact(Next s t n At Ms Active Tick Pot Bound Run End).
Qed.
End Qafc.

Module Qa36.
Import Base Classical.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QG Qoc Qn5 Qly QhK QmZ QNJ QV6 Q93 Qpc Q1k.
Open Scope N_scope.
Import QbS QJ.
Import QavI.
Import QT QN QaRr QQ Q0h QBX QAO Qak Qav QeP Qdg Qdv Qay QbF QaN3 Qmw QmW QaTr Qzi QzG QaTq QZ5.
Import QSX Qvk.
Import QRC QuP.

Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qba2 Qa2L Qbih Qa0d QG QJ Qan Qa7 QT QN QU Qac QQ Qav Qak QeP Qdg Qai.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QaWj QaDJ Qbgh Qvh Qbii.
Import Q5e QaMv Qa6O.
Import Base.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import Q0h QT Qn5 Qav Qak QoN Qdg QQ Qoc QJ Qly QCk QBX QN Qvk QV6 QG Qpc QZ5 QAO.

Open Scope N_scope.

Import Qbij.
Import Qa2L.
Import Qbng Qbgi.
Import Q3H Qa7U QbcP QaTy QaUC.

Import Qbkz QaMv Qmh Qx0.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qoc Qn5 Qly QhK QmZ QNJ QV6 Q93 Qpc Q1k.
Open Scope N_scope.

Import QavI.
Import QaRr Qav QeP Qdv Qay QbF QaN3 Qmw QmW QaTr Qzi QzG QaTq.

Import QY5 QaVr QoS Qvd QxL Qai Qaa QaR QbS.
Import QuI Qdl Qec QbD.
Import QQ QG QT QN QJ Qak Qn5 Qoc Qly Qdg QoN QV6 Q3H Q5e Qvk QCk Q1k Q0h Qpc QBX QZ5 QAO.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Q6c Qoq Qyw QgO Qb0.

Local Opaque capped_header_block_score baselineSubmission with_budget.
Import QBJ QnS Qu2.
Import Qafc Qn7 QaTy.
Import QbcP Qa7U QaUC.
 
Definition array_slots_at_builders {F}(start:state 64 F):=
checked_live_saved_pairs start ->execution_array_values start.


Theorem slot_descriptor_memory_prices input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->witness_setters_owned start ->
array_slots_at_builders start ->withdrawal_prefix_frame start ->
state_root_disjoint_pools start ->separated_rollback_entry_rows start ->
let root:=QG.entry_call in
reached_budget root start(function_body guestFn_mpt_set)running_set_price /\
reached_budget root start(function_body guestFn_mpt_root)unit_root_price /\
reached_budget root start(function_body guestFn_htab_truncate)(8+truncate_cost(2^64)) /\
(forall u,reached root start(function_body guestFn_decode_witness_to_mpt)u ->mapped u ->guest_arenas u).
Proof.
intros Initial start Sites Witness Arrays Withdrawals Pools Repair root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Initial)(declaration_domain guestAst _ s0 Initial)).
pose proof(declaration_base _ _ _ Initial)as B;change(base_addr start=n2w sourceBase)in B.
destruct(checked_pair_order start M B(live_saved_pairs_sound _ (proj1 M) Sites))as(P & S).
assert(Entries:execution_index_entries start).
{ apply(execution_entries_from_prefix input ctxt s0 k Initial Sites (Arrays Sites)).
exact Withdrawals. }
pose proof(initialized_setter_publication input ctxt s0 k Initial Sites Entries Witness)as Trees.
pose proof(published_trees_supply_rows start M B Sites Trees)as Rows.
pose proof(running_set_from_descent start M (produced_descent_layout start M B Sites (live_rows_supply_descent start M B Rows)))as U.
pose proof(measured_walk_unit_root start M B Sites(measured_walk_from_mixed_roots input ctxt s0 k Initial Sites (initialized_execution_index_rows input ctxt s0 k Initial)Entries Pools))as R.
pose proof(active_rollback_budget start(proj1 M)(separated_entry_rows_supply_rollback start M Repair))as Truncate.
refine(conj U(conj R(conj Truncate _))).
intros u At _;exact(consumer_arenas start u(function_body guestFn_decode_witness_to_mpt)0 M B P S eq_refl At (N.le_0_l _)).
Qed.
End Qa36.

Module QbLU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import alist.
Import extra.
Import QT QN QJ.
Lemma retdata_arguments {F}(s:state 64 F) args b ls rt:code s=guest_table ->entry_call s(strlit "set_retdata")args b ls rt ->
exists p n,extra.OPT_MMAP(eval s)args=Some[ValWord p;ValWord n] /\b=function_body guestFn_set_retdata /\
FLOOKUP ls(strlit "n")=Some(ValWord n).
Proof.
intros C En.
assert(Ds:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One)))by(vm_compute;reflexivity).
pose proof En as(vs & Av & L & _).
unfold lookup_code in L;rewrite C,Ds in L;destruct(_ && _)%bool eqn:Good in L;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in Good as(_ & Shapes);apply bool_decide_spec in Shapes.
repeat match goal with Hs:list.LIST_REL _ (_::_) _ |- _=>inversion Hs;clear Hs;subst end.
match goal with Hs:list.LIST_REL _ [] _ |- _=>inversion Hs;clear Hs;subst end.
repeat match goal with Hs:snd _=shape_of ?v |- _=>cbn[snd]in Hs;destruct v as[[?w]|?fs|?nm ?fs];try discriminate Hs;clear Hs end.
do 2 eexists;split;[exact Av|split;[reflexivity|cbn[ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity]].
Qed.
End QbLU.

Module QBQ.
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
Import QT QU Qba QaG QaE Quy QoG QaL QJ Qac QN QaU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition delete_fields:list(N*exp 64):=[(0,Var Local(strlit "t"));(8,Var Local(strlit "kc"));(16,Const(n2w 1));(24,RField 1(Var Local(strlit "old")))].
Definition publish_delete:prog 64:=Seq(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]))
(Seq(Call(Some(None,None))(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")])(panLang.Return(Const(n2w 0)))).
Definition delete_record:=Dec(strlit "r")One journal_slot_exp(journal_store_list delete_fields publish_delete).
Theorem deleted_record_before_publish {F} root(start s t:state 64 F)log n table copy x y ret:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->
reached root start delete_record s ->evaluate(delete_record,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start publish_delete z /\evaluate(publish_delete,z)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\clock t=clock fin /\globals z=globals s /\memaddrs z=memaddrs s /\be z=be s /\
locals z=locals s |+(strlit "r",ValWord(journal_slot log n)) /\
writes_within(fun a=>w2n log<=w2n a<w2n log+journal_bytes)(memory s)(memory z).
Proof.
intros J N Room Fit T K O At Run;pose proof(journal_slot_eval s log n J N)as Addr.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(slot & last & Read & Shape & In & Ev);rewrite Addr in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & fin & E & Body & ->);rewrite Addr in E;injection E as <-;rewrite Ev in Body;injection Body as <-.
set(en:=set_var(strlit "r")(ValWord(journal_slot log n))s)in *.
destruct(journal_slot_range log n Room Fit)as(Pos & End).
assert(Sizes:forall off e,List.In(off,e)delete_fields ->off+8<=32)by(intros off e [Q|[Q|[Q|[Q|[]]]]];injection Q as <- <-;lia).
assert(Types:forall(u:state 64 F) off e,locals u=locals en ->List.In(off,e)delete_fields ->exists v,eval u e=Some(Val v)).
{ intros u off e L [Q|[Q|[Q|[Q|[]]]]];injection Q as <- <-;cbn [eval];try rewrite L;unfold en;cbn [set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;first[exists table;exact T|exists copy;exact K|exists(Word(n2w 1));reflexivity|rewrite O;exists y;reflexivity]. }
destruct(returning_journal_stores root start en last delete_fields publish_delete (journal_slot log n) ret Sizes ltac:(lia)
ltac:(apply bind_same) Types In Ev)as(z & Next & Final & L & G & D & B & W).
exists z,last;split;[exact Next|split;[exact Final|split;[reflexivity|split;[reflexivity|split;[exact G|split;[exact D|split;[exact B|split;[exact L|]]]]]]]].
intros a Away;apply(W a);unfold journal_record_cells;intro Inside;apply Away;lia.
Qed.
End QBQ.

Module QaC0.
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
Import QQ Qaj QaD Qcg QQ9 Qaf QaU Qat QZ Qag Qbl Qf8 QT QN QCE Qba QU QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QJ QG Qaa Qsh QcM Qbt Qac QaM Qau QaY.
Import Qauj Qbx Qcu QFa QaL QcA Qao QaA QaU Qa0.
Import Qoi QaE QaG QZ Qae QaI.
Import Quy QBQ QoG.
Definition journal_payload {F}(s:state 64 F)slot table copy flag old:=
gas_cell s slot 0=table /\gas_cell s slot 8=copy /\gas_cell s slot 16=flag /\gas_cell s slot 24=old.
Definition record_fields(deleting:bool):=if deleting then delete_fields else journal_fields.
Definition record_flag(deleting:bool)(oldFlag:word_lab 64):=if deleting then Word(n2w 1) else oldFlag.
Lemma journal_append_payload {F} root(start s t:state 64 F)(deleting:bool)tail slot table copy flag old ret:
w2n slot+32<=dimword 64 ->has_word s(strlit "r")slot ->
FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->
reached root start(journal_store_list (record_fields deleting) tail)s ->evaluate(journal_store_list (record_fields deleting) tail,s)=(Some(panSem.Return ret),t) ->
exists z,reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),t) /\globals z=globals s /\journal_payload z slot table copy (record_flag deleting flag) old /\
writes_within(journal_record_cells slot)(memory s)(memory z).
Proof.
intros Room R T K O At Run.
set(fe:=if deleting then Const(n2w 1):exp 64 else RField 0(Var Local(strlit "old"))).
assert(Fields:record_fields deleting=[(0,Var Local(strlit "t"));(8,Var Local(strlit "kc"));(16,fe);(24,RField 1(Var Local(strlit "old")))])by(destruct deleting;reflexivity).
assert(Fe:forall st:state 64 F,locals st=locals s ->eval st fe=Some(Val(record_flag deleting flag))).
{ intros st L;unfold fe;destruct deleting;cbn[record_flag eval];[reflexivity|rewrite L,O;reflexivity]. }
rewrite Fields in At,Run;cbn[journal_store_list fold_right]in Run,At.
let step:=ltac:(fun st off exp val Run At =>
let u:=fresh "next" in let Write:=fresh "Write" in let Tail:=fresh "Tail" in
destruct(returning_sequence (Store(journal_address off)exp) _ st t ret eq_refl Run)as(u & Write & Tail);
let Next:=fresh "Visit" in pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Write))as Next;
let A:=fresh "Address" in assert(A:eval st(journal_address off)=Some(ValWord(slot+n2w off)%w))by
(apply journal_address_eval;unfold has_word in *;repeat match goal with Eq:locals ?q=locals ?p |- context[locals ?q]=>rewrite Eq end;exact R);
let V:=fresh "Value" in assert(V:eval st exp=Some(Val val))by(cbn[eval];repeat match goal with Eq:locals ?q=locals ?p |- context[locals ?q]=>rewrite Eq end;first[exact T|exact K|rewrite O;reflexivity|apply Fe;repeat match goal with Eq:locals ?q=locals ?p |- context[locals ?q]=>rewrite Eq end;reflexivity]);
let Hit:=fresh "Hit" in let Miss:=fresh "Miss" in destruct(stored_scalar _ _ _ _ _ _ A V Write)as(_ & Hit & Miss);
let Global:=fresh "G" in pose proof(proj2(store_keeps_bindings _ _ _ _ Write))as Global;let Eq:=fresh "Loc" in pose proof(proj1(store_keeps_bindings _ _ _ _ Write))as Eq;clear Run At Write A V)
in repeat lazymatch goal with Run:evaluate(Seq(Store(journal_address ?off)?e)?q,?st)=_, At:reached ?root ?start (Seq(Store(journal_address ?off)?e)?q)?st |- _ =>
lazymatch off with 0=>step st off e table Run At|8=>step st off e copy Run At|16=>step st off e (record_flag deleting flag) Run At|24=>step st off e old Run At end end.
lazymatch goal with At:reached root start tail ?z, Ev:evaluate(tail,?z)=_ |- _=>exists z;refine(conj At(conj Ev(conj _ (conj _ _))))end.
all:try solve[congruence].
all:try solve[unfold journal_payload,gas_cell;repeat split;repeat first[assumption|match goal with H:forall a,a<>?written ->memory ?v a=memory ?u a |- memory ?v ?addr=_ =>
rewrite H by(intro E;apply(f_equal (@w2n 64))in E;rewrite !frame_slot_offset in E by lia;lia) end]].
all:intros a Outside;unfold journal_record_cells in Outside;
repeat first[reflexivity|match goal with H:forall a,a<>?written ->memory ?v a=memory ?u a |- memory ?v ?addr=_ =>
rewrite H by(intros ->;apply Outside;rewrite frame_slot_offset by lia;lia) end].
Qed.


Definition journal_append_record deleting tail:=Dec(strlit "r")One journal_slot_exp(journal_store_list(record_fields deleting)tail).
Theorem published_journal_payload {F} root(start s t:state 64 F)deleting tail log n table copy flag old ret:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->
reached root start(journal_append_record deleting tail)s ->evaluate(journal_append_record deleting tail,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\
globals z=globals s /\journal_payload z(journal_slot log n)table copy(record_flag deleting flag)old /\
forall i off,w2n i<w2n n ->off+8<=32 ->gas_cell z(journal_slot log i)off=gas_cell s(journal_slot log i)off.
Proof.
intros J N Room Fit T K O At Run;pose proof(journal_slot_eval s log n J N)as Addr.
unfold journal_append_record in At,Run.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(slot & last & Read & Sh & In & Ev);rewrite Addr in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & fin & E & Body & ->);rewrite Addr in E;injection E as <-;rewrite Ev in Body;injection Body as <-.
set(en:=set_var(strlit "r")(ValWord(journal_slot log n))s)in *.
destruct(journal_slot_range log n Room Fit)as(Pos & End).
destruct(journal_append_payload root start en last deleting tail (journal_slot log n)table copy flag old ret ltac:(lia)
ltac:(apply bind_same) ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)
ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K)
ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O)In Ev)
as(z & Next & Final & Names & Payload & Away).
exists z,last;refine(conj Next(conj Final(conj eq_refl(conj Names(conj Payload _))))).
intros i off Earlier Size;destruct(journal_slot_range log i ltac:(lia)Fit)as(I & Ei).
unfold gas_cell;apply Away;unfold journal_record_cells;rewrite frame_slot_offset by lia;lia.
Qed.
End QaC0.

Module QKI.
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
Import QN QT QU Qaj QY QaU QaC QaI Qi9 Qa8 QhC.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qof QDD Qat QQ Qad Qae Qfo Qa9 QlJ QZ Qau QaB.
Import QH4 QaA.
Import QMh.
Import QMs QaG Qfq.
Import Qo9 Qtf.
Theorem new_builder_list_layout {F}(s t:state 64 F)l width cap frame rv:
code s=guest_table ->heap_ptr_at s l ->w2n l<=w2n heap_limit ->
has_word s(strlit "esz")(n2w width) ->has_word s(strlit "cap")(n2w cap) ->
0<width ->0<cap ->width*cap<dimword 64 ->
(forall a,cells frame a ->w2n a+8<=w2n l) ->
evaluate(function_body guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->
exists data hp,rv=ValWord l /\w2n l+24<=w2n data /\heap_ptr_at t hp /\w2n data+cap*width<=w2n hp<=w2n heap_limit /\
builder_list_layout t l data hp 0 cap width frame.
Proof.
intros C Hp Limit Width Cap Wpos Cpos Fit Older Run.
destruct(heap_list_vector_storage s t l rv C Hp Limit Run)as(w & k & A & B & Stop & Room & -> & Header & Words).
unfold has_word in Width,Cap,A,B;rewrite Width in A;rewrite Cap in B;injection A as <-;injection B as <-.
set(data:=heap_next l(n2w 24)) in *;set(hp:=heap_next data((n2w width*n2w cap)%w))in *.
rewrite word_mul_n2w,w2n_n2w,N.mod_small in Room by exact Fit.
exists data,hp;split;[reflexivity|split;[exact(proj1 Header)|split;[exact Stop|split;[rewrite N.mul_comm;exact Room|]]]].
split;[exact Words|split;[lia|split;[exact Cpos|split;[exact Wpos|split;[nia|]]]]].
intros a A;specialize(Older a A);split;[lia|split;[left;lia|]].
intros off In Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq;destruct In as[<-|[<-|[<-|[]]]];pose proof(w2n_lt data);lia.
Qed.
End QKI.

Module Qzj.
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
Import QN QT QU Qaj QY QaU QaC QaI Qi9 Qa8 QhC.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qof QDD Qat QQ Qad Qae Qfo Qa9 QlJ QZ Qau QaB.
Import QH4 QaA.
Import QMh.
Import QMs QaG Qfq.
Import Qo9 Qtf.
Import QKI Qo4 Qf3.
Definition separated_builder_list {F}(s:state 64 F)out l data used slots width:=
vector_words s l data used slots /\used<=slots /\0<slots /\0<width /\w2n l+24<=w2n data /\
separate_from_output out l 24 /\separate_from_output out data (slots*width).





Theorem builder_list_birth {F}(s t:state 64 F)l width cap rv:
code s=guest_table ->heap_ptr_at s l ->w2n l<=w2n heap_limit ->
has_word s(strlit "esz")(n2w width) ->has_word s(strlit "cap")(n2w cap) ->
0<width ->0<cap ->width*cap<dimword 64 ->
evaluate(function_body guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->
exists data stop,rv=ValWord l /\heap_ptr_at t stop /\w2n l+24<=w2n data /\w2n data+cap*width<=w2n stop<=w2n heap_limit /\
forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->separated_builder_list t out l data 0 cap width.
Proof.
intros C Hp Limit Width Cap Wpos Cpos Fit Run.
destruct(heap_list_vector_storage s t l rv C Hp Limit Run)as(w & k & A & B & Stop & Room & -> & Header & Words).
unfold has_word in Width,Cap,A,B;rewrite Width in A;rewrite Cap in B;injection A as <-;injection B as <-.
set(data:=heap_next l(n2w 24)) in *;set(stop:=heap_next data((n2w width*n2w cap)%w))in *.
rewrite word_mul_n2w,w2n_n2w,N.mod_small in Room by exact Fit.
exists data,stop;split;[reflexivity|split;[exact Stop|split;[exact(proj1 Header)|split;[rewrite N.mul_comm;exact Room|]]]].
intros out Order;split;[exact Words|split;[lia|split;[exact Cpos|split;[exact Wpos|split;[exact(proj1 Header)|]]]]].
unfold separate_from_output;rewrite N.mul_comm;intuition lia.
Qed.
End Qzj.

Module QJi.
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
Import QN QT QU Qaj QY QaU QaC QaI Qi9 Qa8 QhC.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qof QDD Qat QQ Qad Qae Qfo Qa9 QlJ QZ Qau QaB.
Import QH4 QaA.
Import QMh.
Import QMs QaG Qfq.
Import Qo9 Qtf.
Import QKI Qo4 Qf3.
Import Qzj QaC Qaj QY.
Definition builder_header(l data:word 64)(count cap:N):heap_assertion.
Proof.
refine {|cells:=fun a=>exists off,List.In off [0;8;16] /\a=(l+n2w off)%w;
holds:=fun m=>m(l+n2w 0)%w=panSem.Word data /\m(l+n2w 8)%w=panSem.Word(n2w count) /\m(l+n2w 16)%w=panSem.Word(n2w cap)|}.
intros m m' Same (D & Nn & K);split;[rewrite Same;[exact D|exists 0;cbn;auto]|split;rewrite Same;[exact Nn|exists 8;cbn;auto|exact K|exists 16;cbn;auto]].
Defined.
Definition published_builder_list(ad:word 64)off l data count cap:=
separating_conjunction(word_points_to(ad+n2w off)%w(panSem.Word l))(builder_header l data count cap).
Theorem publish_builder_list {F}(s t:state 64 F)out ad off l data count cap width:
has_word s(strlit "ad")ad ->has_word s(strlit "l")l ->off+8<=40 ->w2n ad+40<=w2n l ->
separated_builder_list s out l data count cap width ->
evaluate(Store(increment(strlit "ad")(n2w off))(Var Local(strlit "l")),s)=(None,t) ->
holds(published_builder_list ad off l data count cap)(memory t) /\separated_builder_list t out l data count cap width.
Proof.
intros A L Small Before Layout Put;pose proof Layout as(Words & Rest).
destruct(stored_word s t _ (Var Local(strlit "l")) _ l (increment_eval s _ _ (n2w off) A) L Put)as(_ & Field & Other).
assert(Away:forall i,List.In i[0;8;16] ->(l+n2w i)%w<>(ad+n2w off)%w).
{ intros i Member Eq;apply(f_equal w2n)in Eq;destruct Layout as(_ & _ & _ & _ & Below & _);
destruct Member as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt data);lia);lia. }
assert(Post:vector_words t l data count cap).
{ destruct Words as(D & Nn & K);unfold vector_words,gas_cell;rewrite !Other;auto;apply Away;cbn;auto. }
split;[|exact(conj Post Rest)].
split;[|exact(conj Field Post)].
intros x -> (i & Member & Eq);exact(Away i Member(eq_sym Eq)).
Qed.
Theorem carried_builder_list {F}(s t:state 64 F)out ad off l data count cap width:
holds(published_builder_list ad off l data count cap)(memory s) ->separated_builder_list s out l data count cap width ->
(forall a,cells(published_builder_list ad off l data count cap)a ->memory t a=memory s a) ->
gas_cell t ad off=panSem.Word l /\separated_builder_list t out l data count cap width.
Proof.
intros Owned (_ & Rest) Frame;destruct(holds_local _ _ _ Frame Owned)as(_ & Field & Words);exact(conj Field(conj Words Rest)).
Qed.
End QJi.

Module QLP.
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
Import QN QT QU Qaj QY QaU QaC QaI Qi9 Qa8 QhC.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qof QDD Qat QQ Qad Qae Qfo Qa9 QlJ QZ Qau QaB.
Import QH4 QaA.
Import QMh.
Import QMs QaG Qfq.
Import Qo9 Qtf.
Import QKI Qo4 Qf3.
Import Qzj QaC Qaj QY.
Import Qqw QJi QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qga QaJ Qbw Qb9 QaD Qfo QZ.
Definition builder_table_store off:=Store(increment(strlit "ad")(n2w off))(Var Local(strlit "t")).
Lemma local_builder_table_store {F}(s t:state 64 F)ad tab stop off:
has_word s(strlit "ad")ad -> has_word s(strlit "t")tab ->off+8<=40 ->w2n ad+40<=w2n tab ->created_table s tab stop 32 32 ->
evaluate(builder_table_store off,s)=(None,t) ->
stored_record_table t ad tab stop(Build_record_table off 32 32 4) /\globals t=globals s /\locals t=locals s /\
forall a,a<>(ad+n2w off)%w ->memory t a=memory s a.
Proof.
intros A T Small Below (Hp & Al & Bounds & Layout) Run.
destruct(stored_word s t _ (Var Local(strlit "t")) _ tab (increment_eval s _ _ (n2w off) A) T Run)as(D & Field & Other).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom;pose proof(store_keeps_bindings _ _ _ _ Run)as Bind.
split;[split;[split;[rewrite Dom;exact D|exact Field]|split;[exact(proj1 Bounds)|]]|tauto].
apply(empty_header_transport s t stop stop tab 32 32 no_segments Layout (N.le_refl _) Dom).
intros i I;unfold gas_cell;apply Other;intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt stop);lia);lia.
Qed.
Definition builder_table_args:list(exp 64):=constructor_operands 32 4.
Lemma builder_table_call {F}(s t:state 64 F)tab b ls sh rv:
mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab ->w2n tab<=w2n heap_limit ->aligned 3 tab ->
QJ.entry_call s(strlit "htab_new")builder_table_args b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),t) ->
rv=ValWord tab /\exists stop,created_table t tab stop 32 32 /\forall a,w2n a+8<=w2n tab ->memory t a=memory s a.
Proof.
intros M H Low High Al (vs & A & Look & Tick) Run.
cbn [builder_table_args constructor_operands extra.OPT_MMAP eval]in A;injection A as <-.
assert(Decl:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(returned_record_constructor entry t tab 32 32 4 rv M H Low High Al ltac:(vm_compute;reflexivity) eq_refl eq_refl Run)as(-> & stop & New).
split;[reflexivity|exists stop;split;[exact New|intros a Bound;exact(fresh_table_keeps_cell entry t tab _ a M H High Bound Run)]].
Qed.
End QLP.

Module QLj.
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
Import QN QT QU Qaj QY QaU QaC QaI Qi9 Qa8 QhC.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qof QDD Qat QQ Qad Qae Qfo Qa9 QlJ QZ Qau QaB.
Import QH4 QaA.
Import QMh.
Import QMs QaG Qfq.
Import Qo9 Qtf.
Import QKI Qo4 Qf3.
Import Qzj QaC Qaj QY.
Import Qqw QJi QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qga QaJ Qbw Qb9 QaD Qfo QZ.
Import QLP QcN Qey.
Definition builder_table_stage {F}(s t:state 64 F)off ad tab stop:=
mapped t /\heap_ptr_at t stop /\aligned 3 stop /\has_word t(strlit "ad")ad /\w2n tab+88<=w2n stop<=w2n heap_limit /\
stored_record_table t ad tab stop(Build_record_table off 32 32 4) /\forall a,w2n a+8<=w2n tab ->a<>(ad+n2w off)%w ->memory t a=memory s a.
Lemma stored_builder_table_stage {F}(s writer t:state 64 F)off ad tab stop:
mapped writer ->has_word writer(strlit "ad")ad ->has_word writer(strlit "t")tab ->off+8<=40 ->w2n ad+40<=w2n tab ->
created_table writer tab stop 32 32 ->(forall a,w2n a+8<=w2n tab ->memory writer a=memory s a) ->
evaluate(builder_table_store off,writer)=(None,t) ->builder_table_stage s t off ad tab stop.
Proof.
intros M A T Small Old New Prior Put;pose proof New as(H & Al & Size & _).
destruct(local_builder_table_store writer t ad tab stop off A T Small Old New Put)as(Owned & G & L & Keep).
split;[exact(mapped_preserved _ writer _ _ Put M)|split;[unfold heap_ptr_at;rewrite G;exact H|split;[exact Al|split;[unfold has_word;rewrite L;exact A|split;[exact Size|split;[exact Owned|]]]]]].
intros a Low Away;rewrite Keep by exact Away;exact(Prior a Low).
Qed.
Definition bound_table_then off p:prog 64:=DecCall(strlit "t")One(strlit "htab_new")builder_table_args(Seq(builder_table_store off)p).
Definition assigned_table_then off p:prog 64:=Seq(local_table_constructor 32 4)(Seq(builder_table_store off)p).
Lemma table_stage_frame_tail {F}(s t:state 64 F)off p ad tab ret:
mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab ->w2n tab<=w2n heap_limit ->aligned 3 tab ->has_word s(strlit "ad")ad ->
off+8<=40 ->w2n ad+40<=w2n tab ->evaluate(bound_table_then off p,s)=(Some(panSem.Return ret),t) ->
exists u fin stop,reached(bound_table_then off p)s p u /\builder_table_stage s u off ad tab stop /\evaluate(p,u)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros M H Low High Al A Small Old Run;pose proof(returning_binding_consumes_clock _ _ _ _ _ s t ret Run)as Tick.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root (bound_table_then off p)s) Run)as(vs & b & ls & rt & val & z & fin & Args & Look & Enter & Get & At & Body & EndMem & _).
assert(Entry:QJ.entry_call s(strlit "htab_new")builder_table_args b ls rt)by(exists vs;repeat split;try assumption;lia).
destruct(builder_table_call s z tab b ls rt val M H Low High Al Entry Get)as(-> & stop & New & Prior).
destruct(returning_sequence (builder_table_store off)p _ _ _ eq_refl Body)as(u & Put & Tail).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(Aw:has_word writer(strlit "ad")ad)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
assert(T:has_word writer(strlit "t")tab)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
exists u,fin,stop;split;[exact(reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ Put))|split;[exact(stored_builder_table_stage s writer u off ad tab stop (mapped_preserved _ _ _ _ Get M) Aw T Small Old New Prior Put)|split;[exact Tail|exact EndMem]]].
Qed.


Lemma assigned_table_stage_tail {F}(s t:state 64 F)off p ad tab ret:
mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab ->w2n tab<=w2n heap_limit ->aligned 3 tab ->has_word s(strlit "ad")ad ->
off+8<=40 ->w2n ad+40<=w2n tab ->evaluate(assigned_table_then off p,s)=(Some(panSem.Return ret),t) ->
exists u stop,reached(assigned_table_then off p)s p u /\builder_table_stage s u off ad tab stop /\evaluate(p,u)=(Some(panSem.Return ret),t).
Proof.
intros M H Low High Al A Small Old Run.
destruct(returning_sequence (local_table_constructor 32 4)_ _ _ _ eq_refl Run)as(mid & Call & Rest).
destruct(returning_sequence (builder_table_store off)p _ _ _ eq_refl Rest)as(u & Put & Tail).
destruct(record_constructor_call s mid tab 32 32 4 M H Low High Al ltac:(vm_compute;reflexivity) Call)as(T & (stop & New) & Prior).
destruct(returning_local_call s mid (Some(strlit "t")) _ _ Call)as(b & ls & sh & v & fin & Entry & E & Frame & Loc).
assert(Am:has_word mid(strlit "ad")ad)by(unfold has_word;rewrite Loc;cbn [restored_bindings];rewrite FLOOKUP_UPDATE;exact A).
exists u,stop;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Call)]|exact(seq_right_run _ _ _ _ Put)]|split;[exact(stored_builder_table_stage s mid u off ad tab stop (mapped_preserved _ _ _ _ Call M) Am T Small Old New Prior Put)|exact Tail]].
Qed.
End QLj.

Module QaeA.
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
Import QN QT QU Qaj QY QaU QaC QaI Qi9 Qa8 QhC.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qof QDD Qat QQ Qad Qae Qfo Qa9 QlJ QZ Qau QaB.
Import QH4 QaA.
Import QMh.
Import QMs QaG Qfq.
Import Qo9 Qtf.
Import QKI Qo4 Qf3.
Import Qzj QaC Qaj QY.
Import Qqw QJi QJ Qbx Qac.
Definition builder_list_args width cap:list(exp 64):=[Const(n2w width);Const(n2w cap)].
Lemma builder_list_call {F}(s t:state 64 F)width cap b ls sh l rv:
mapped s ->heap_ptr_at s l ->w2n l<=w2n heap_limit ->0<width ->0<cap ->width*cap<dimword 64 ->
QJ.entry_call s(strlit "lst_new")(builder_list_args width cap)b ls sh ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),t) ->
exists data stop,rv=ValWord l /\heap_ptr_at t stop /\w2n l+24<=w2n data /\w2n data+cap*width<=w2n stop<=w2n heap_limit /\
(forall a,w2n a+8<=w2n l ->memory t a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->separated_builder_list t out l data 0 cap width.
Proof.
intros M Hp Limit W K Fit (vs & A & Look & Tick) Run;pose proof(proj1 M)as C.
cbn [builder_list_args extra.OPT_MMAP eval]in A;injection A as <-.
assert(Decl:FLOOKUP guest_table(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(builder_list_birth entry t l width cap rv C Hp Limit eq_refl eq_refl W K Fit Run)as(data & stop & -> & End & Below & Span & New).
exists data,stop;split;[reflexivity|split;[exact End|split;[exact Below|split;[exact Span|split;[|exact New]]]]].
intros a Low;exact(fresh_list_keeps_cell entry t l _ a M Hp Limit Low Run).
Qed.
Definition builder_field_store off:=Store(increment(strlit "ad")(n2w off))(Var Local(strlit "l")).
Theorem assigned_builder_field {F}(s u t:state 64 F)width cap off l ad:
mapped s ->heap_ptr_at s l ->w2n l<=w2n heap_limit ->has_word s(strlit "ad")ad ->w2n ad+40<=w2n l ->
off+8<=40 ->0<width ->0<cap ->width*cap<dimword 64 ->
evaluate(Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")(builder_list_args width cap),s)=(None,u) ->
evaluate(builder_field_store off,u)=(None,t) ->
exists data stop,heap_ptr_at t stop /\has_word t(strlit "ad")ad /\w2n l+24<=w2n data /\w2n data+cap*width<=w2n stop<=w2n heap_limit /\
(forall a,w2n a+8<=w2n l ->a<>(ad+n2w off)%w ->memory t a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->
holds(published_builder_list ad off l data 0 cap)(memory t) /\separated_builder_list t out l data 0 cap width.
Proof.
intros C Hp Limit Ad Before Small W K Fit Make Put.
destruct(returning_local_call s u (Some(strlit "l")) _ _ Make)as(b & ls & sh & rv & z & Entry & Run & Same & Loc).
destruct(builder_list_call s z width cap b ls sh l rv C Hp Limit W K Fit Entry Run)as(data & stop & -> & End & Below & Span & Old & New).
assert(L:has_word u(strlit "l")l)by(unfold has_word;rewrite Loc;cbn [restored_bindings];rewrite FLOOKUP_UPDATE;reflexivity).
assert(A:has_word u(strlit "ad")ad)by(unfold has_word;rewrite Loc;cbn [restored_bindings];rewrite FLOOKUP_UPDATE;exact Ad).
destruct(store_keeps_bindings _ _ _ _ Put)as(LocT & GT).
assert(Ht:heap_ptr_at t stop).
{ unfold heap_ptr_at;rewrite GT;change(heap_ptr_at(state_frame u)stop);rewrite Same;exact End. }
assert(At:has_word t(strlit "ad")ad)by(unfold has_word;rewrite LocT;exact A).
exists data,stop;split;[exact Ht|split;[exact At|split;[exact Below|split;[exact Span|split]]]].
- intros a Low Away;destruct(stored_word u t _ (Var Local(strlit "l")) _ l (increment_eval u _ _ (n2w off) A) L Put)as(_ & _ & Cells).
rewrite Cells by exact Away;rewrite(f_equal(fun x=>memory x a)Same:memory u a=memory z a);exact(Old a Low).
- intros out Order.
refine(publish_builder_list u t out ad off l data 0 cap width A L Small Before _ Put).
change(separated_builder_list(state_frame u)out l data 0 cap width);rewrite Same;exact(New out Order).
Qed.
End QaeA.

Module QalY.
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
Import QN QT QU Qaj QY QaU QaC QaI Qi9 Qa8 QhC.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qof QDD Qat QQ Qad Qae Qfo Qa9 QlJ QZ Qau QaB.
Import QH4 QaA.
Import QMh.
Import QMs QaG Qfq.
Import Qo9 Qtf.
Import QKI Qo4 Qf3.
Import Qzj QaC Qaj QY.
Import Qqw QJi QJ Qbx Qac.
Import QaeA QcN Qey.
Definition builder_field_result {F}(s t:state 64 F)width cap off l ad data stop:=
mapped t /\heap_ptr_at t stop /\has_word t(strlit "ad")ad /\w2n l+24<=w2n data /\w2n data+cap*width<=w2n stop<=w2n heap_limit /\
(forall a,w2n a+8<=w2n l ->a<>(ad+n2w off)%w ->memory t a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->
holds(published_builder_list ad off l data 0 cap)(memory t) /\separated_builder_list t out l data 0 cap width.
Definition assigned_field_then width cap off p:prog 64:=Seq(Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")(builder_list_args width cap))(Seq(builder_field_store off)p).
Definition bound_field_then width cap off p:prog 64:=DecCall(strlit "l")One(strlit "lst_new")(builder_list_args width cap)(Seq(builder_field_store off)p).
Lemma assigned_field_tail {F}(s t:state 64 F)width cap off p l ad ret:
mapped s ->heap_ptr_at s l ->w2n l<=w2n heap_limit ->has_word s(strlit "ad")ad ->w2n ad+40<=w2n l ->
off+8<=40 ->0<width ->0<cap ->width*cap<dimword 64 ->
evaluate(assigned_field_then width cap off p,s)=(Some(panSem.Return ret),t) ->
exists u data stop,reached(assigned_field_then width cap off p)s p u /\builder_field_result s u width cap off l ad data stop /\evaluate(p,u)=(Some(panSem.Return ret),t).
Proof.
intros M H High A Old Small W K Fit Run.
destruct(returning_sequence (Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")(builder_list_args width cap)) _ _ _ _ eq_refl Run)as(mid & Call & Rest).
destruct(returning_sequence (builder_field_store off) p _ _ _ eq_refl Rest)as(u & Put & Tail).
destruct(assigned_builder_field s mid u width cap off l ad M H High A Old Small W K Fit Call Put)as(data & stop & Post).
exists u,data,stop;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Call)]|exact(seq_right_run _ _ _ _ Put)]|split;[split;[exact(mapped_preserved _ mid _ _ Put (mapped_preserved _ s _ _ Call M))|exact Post]|exact Tail]].
Qed.
Lemma fields_frame_tail {F}(s t:state 64 F)width cap off p l ad ret:
mapped s ->heap_ptr_at s l ->w2n l<=w2n heap_limit ->has_word s(strlit "ad")ad ->w2n ad+40<=w2n l ->
off+8<=40 ->0<width ->0<cap ->width*cap<dimword 64 ->
evaluate(bound_field_then width cap off p,s)=(Some(panSem.Return ret),t) ->
exists u fin data stop,reached(bound_field_then width cap off p)s p u /\builder_field_result s u width cap off l ad data stop /\evaluate(p,u)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros M H High A Old Small W K Fit Run.
pose proof(returning_binding_consumes_clock _ _ _ _ _ s t ret Run)as Tick.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root (bound_field_then width cap off p)s) Run)as(vs & b & ls & rt & val & z & fin & Args & Look & Enter & Get & At & Body & EndMem & _).
assert(Entry:QJ.entry_call s(strlit "lst_new")(builder_list_args width cap)b ls rt)by(exists vs;repeat split;try assumption;lia).
destruct(builder_list_call s z width cap b ls rt l val M H High W K Fit Entry Get)as(data & stop & -> & End & Below & Span & Older & New).
destruct(returning_sequence (builder_field_store off)p _ _ _ eq_refl Body)as(u & Put & Tail).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(Aw:has_word writer(strlit "ad")ad)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
assert(L:has_word writer(strlit "l")l)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(store_keeps_bindings _ _ _ _ Put)as(Loc & G).
assert(Hp:heap_ptr_at u stop)by(unfold heap_ptr_at;rewrite G;exact End).
assert(Au:has_word u(strlit "ad")ad)by(unfold has_word;rewrite Loc;exact Aw).
exists u,fin,data,stop;split;[exact(reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ Put))|split;[|split;[exact Tail|exact EndMem]]].
split;[exact(mapped_preserved _ writer _ _ Put (mapped_preserved _ _ _ _ Get M))|].
split;[exact Hp|split;[exact Au|split;[exact Below|split;[exact Span|split]]]].
- intros a Low Away;destruct(stored_word writer u _ (Var Local(strlit "l")) _ l (increment_eval writer _ _ (n2w off) Aw) L Put)as(_ & _ & Cells).
rewrite Cells by exact Away;exact(Older a Low).
- intros out Order;exact(publish_builder_list writer u out ad off l data 0 cap width Aw L Small Old (New out Order) Put).
Qed.
End QalY.

Module QJA.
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
Import QN QT QU Qaj QY QaU QaC QaI Qi9 Qa8 QhC.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qof QDD Qat QQ Qad Qae Qfo Qa9 QlJ QZ Qau QaB.
Import QH4 QaA.
Import QMh.
Import QMs QaG Qfq.
Import Qo9 Qtf.
Import QKI Qo4 Qf3.
Import Qzj QaC Qaj QY.
Import Qqw QJi QJ Qbx Qac.
Import QaeA QaY.
Import Qaa Qaf QalY Qcp.
Definition ensure_publish:prog 64:=Seq(Call(Some(None,None))(strlit "htab_set")[Var Global(strlit "bal_accounts");Var Local(strlit "addr");Var Local(strlit "ad")])(panLang.Return(Var Local(strlit "ad"))).
Definition ensure_new_lists:=bound_field_then 40 4 16 (assigned_field_then 16 4 24 (assigned_field_then 24 2 32 ensure_publish)).


Definition installed_builder_list {F}(s:state 64 F)out ad off l data cap width:=
holds(published_builder_list ad off l data 0 cap)(memory s) /\separated_builder_list s out l data 0 cap width.
Lemma keep_previous_builder_field {F}(s t:state 64 F)w k off l ad data stop oldoff oldlist olddata cap width out:
builder_field_result s t w k off l ad data stop ->off+8<=40 ->oldoff+8<=40 ->oldoff<>off ->
w2n ad+40<=w2n oldlist ->w2n oldlist+24<=w2n l ->
installed_builder_list s out ad oldoff oldlist olddata cap width ->installed_builder_list t out ad oldoff oldlist olddata cap width.
Proof.
intros(_ & _ & _ & Below & Span & Older & _) NewOff OldOff Diff Order Low (Owned & Layout).
assert(Frame:forall a,cells(published_builder_list ad oldoff oldlist olddata 0 cap)a ->memory t a=memory s a).
{ intros a [->|(j & In & ->)];apply Older.
- rewrite frame_slot_offset by(pose proof(w2n_lt l);lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt l);lia);lia.
- destruct In as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by(pose proof(w2n_lt l);lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;destruct In as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt l);lia);lia. }
split;[exact(holds_local _ _ _ Frame Owned)|exact(proj2(carried_builder_list s t out ad oldoff oldlist olddata 0 cap width Owned Layout Frame))].
Qed.
Theorem ensure_list_frame_publication {F}(s t:state 64 F)ad l ret:
mapped s ->heap_ptr_at s l ->w2n l<=w2n heap_limit ->has_word s(strlit "ad")ad ->w2n ad+40<=w2n l ->
evaluate(ensure_new_lists,s)=(Some(panSem.Return ret),t) ->
exists (caller fin:state 64 F) nonce code balance_data nonce_data code_data stop,
reached ensure_new_lists s ensure_publish caller /\evaluate(ensure_publish,caller)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\mapped caller /\has_word caller(strlit "ad")ad /\heap_ptr_at caller stop /\
w2n l+24<=w2n balance_data /\w2n balance_data+160<=w2n nonce /\
w2n nonce+24<=w2n nonce_data /\w2n nonce_data+64<=w2n code /\
w2n code+24<=w2n code_data /\w2n code_data+48<=w2n stop<=w2n heap_limit /\
(forall a,w2n a+8<=w2n l ->(forall off,List.In off[16;24;32] ->a<>(ad+n2w off)%w) ->memory caller a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->
installed_builder_list caller out ad 16 l balance_data 4 40 /\
installed_builder_list caller out ad 24 nonce nonce_data 4 16 /\installed_builder_list caller out ad 32 code code_data 2 24.
Proof.
intros M H High A Old Run.
destruct(fields_frame_tail s t 40 4 16 _ l ad ret M H High A Old ltac:(lia) ltac:(lia) ltac:(lia) ltac:(change(dimword 64)with 18446744073709551616;lia) Run)as(u & fin & bd & nonce & P1 & First & Rest & Mem).
pose proof First as(Mu & Hu & Au & Hd1 & Span1 & _);change(w2n bd+160<=w2n nonce<=w2n heap_limit)in Span1.
destruct(assigned_field_tail u fin 16 4 24 _ nonce ad ret Mu Hu (proj2 Span1) Au ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(change(dimword 64)with 18446744073709551616;lia) Rest)as(v & nd & code & P2 & Second & More).
pose proof Second as(Mv & Hv & Av & Hd2 & Span2 & _);change(w2n nd+64<=w2n code<=w2n heap_limit)in Span2.
destruct(assigned_field_tail v fin 24 2 32 ensure_publish code ad ret Mv Hv (proj2 Span2) Av ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(change(dimword 64)with 18446744073709551616;lia) More)as(caller & cd & stop & P3 & Third & Last).
pose proof Third as(Mc & Hc & Ac & Hd3 & Span3 & _);change(w2n cd+48<=w2n stop<=w2n heap_limit)in Span3.
exists caller,fin,nonce,code,bd,nd,cd,stop;split;[exact(reached_trans _ _ _ _ _ _ P1 (reached_trans _ _ _ _ _ _ P2 P3))|].
split;[exact Last|split;[exact Mem|split;[exact Mc|split;[exact Ac|split;[exact Hc|]]]]].
split;[exact Hd1|split;[exact(proj1 Span1)|split;[exact Hd2|split;[exact(proj1 Span2)|split;[exact Hd3|split;[exact Span3|]]]]]].
split.
{ intros a Low Away;destruct First as(_ & _ & _ & _ & _ & F1 & _);destruct Second as(_ & _ & _ & _ & _ & F2 & _);destruct Third as(_ & _ & _ & _ & _ & F3 & _).
rewrite F3,F2,F1;try reflexivity;first[lia|apply Away;cbn;auto]. }
intros out Order;pose proof First as(_ & _ & _ & _ & _ & _ & B);pose proof Second as(_ & _ & _ & _ & _ & _ & Nn);pose proof Third as(_ & _ & _ & _ & _ & _ & C).
pose proof(B out ltac:(intuition lia))as LB;pose proof(Nn out ltac:(intuition lia))as LN;pose proof(C out ltac:(intuition lia))as LC.
assert(Bv:installed_builder_list v out ad 16 l bd 4 40)by(eapply keep_previous_builder_field;[exact Second|lia|lia|discriminate|exact Old|lia|exact LB]).
split;[eapply keep_previous_builder_field;[exact Third|lia|lia|discriminate|exact Old|lia|exact Bv]|split;[|exact LC]].
eapply keep_previous_builder_field;[exact Third|lia|lia|discriminate|lia|lia|exact LN].
Qed.
End QJA.

Module QNa.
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
Import QN QT QU Qcy Qfo QZ QaI QaU QaA Qau QaC QmI Qa9 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZJ Qcu QfP QaZ.
Import QYv QaM Qac QkN QdV.
Import Qo9 Q5w Qaj QY Qi9 Qof QaG Qfq QQ Qae Qba Qad QaC Qat.
Import QWS Qey Qao QJ Qaf.
Import Qbx Qaa Qcz Q92.
Definition record_factory f:=f=strlit "htab_new" \/f=strlit "lst_new".
Definition builder_record_function f:=record_factory f \/f=strlit "htab_set".


Definition first_record_value (p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition ensure_allocate:=match first_record_value(function_body guestFn_bal_ensure_account)with Seq _ p=>p|_=>Skip end.
Definition ensure_fields:=first_record_value ensure_allocate.
Section Fields.
Context {F:Type} (root:prog 64)(start:state 64 F)(ad a:word 64).
Hypothesis Code:code start=guest_table.
Hypothesis Low:w2n a+8<=w2n ad.
Hypothesis Cap:w2n ad+40<=dimword 64.
Hypothesis Writers:forall f (vs:list(panSem.v 64)) b ls rt en u val,builder_record_function f ->lookup_code guest_table f vs=Some(b,(ls,rt)) ->
reached root start b en ->evaluate(b,en)=(Some(panSem.Return val),u) ->memory u a=memory en a.














End Fields.
End QNa.

Module Q5x.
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
Import QN QT QU Qaj QY QaU QaC QaI Qi9 Qa8 QhC.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qof QDD Qat QQ Qad Qae Qfo Qa9 QlJ QZ Qau QaB.
Import QH4 QaA.
Import QMh.
Import QMs QaG Qfq.
Import Qo9 Qtf.
Import QKI Qo4 Qf3.
Import Qzj QaC Qaj QY.
Import Qqw QJi QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qga QaJ Qbw QaD Qfo QZ.
Import QLP QcN.
Import QLj QJA QNa.

Import QcU Qb9 Qe8 Qjb Qg7 Qam Qe9 QQ.
Definition builder_table_layout {F}(s:state 64 F)tab bound size stride:=empty_owned_table s bound tab size stride no_segments \/
owned_heap_table s bound tab size stride (fun _ _ _ _=>True).
End Q5x.

Module QOA.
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
Import QN QT QU Qaj QY QaU QaC QaI Qi9 Qa8 QhC.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qof QDD Qat QQ Qad Qae Qfo Qa9 QlJ QZ Qau QaB.
Import QH4 QaA.
Import QMh.
Import QMs QaG Qfq.
Import Qo9 Qtf.
Import QKI Qo4 Qf3.
Import Qzj QaC Qaj QY.
Import Qqw QJi QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qga QaJ Qbw Qb9 QaD Qfo QZ.
Import QLP QcN.
Import Qaa QLj QJA QNa.
Lemma carry_empty_builder_table {F}(s t:state 64 F)ad tab stop next off (writes:list N):
mapped s ->mapped t ->stored_record_table s ad tab stop(Build_record_table off 32 32 4) ->
off+8<=40 ->w2n ad+40<=w2n tab ->w2n stop<=w2n next ->~List.In off writes ->
(forall j,List.In j writes ->j+8<=40) ->
(forall a,w2n a+8<=w2n stop ->(forall j,List.In j writes ->a<>(ad+n2w j)%w) ->memory t a=memory s a) ->
stored_record_table t ad tab next(Build_record_table off 32 32 4).
Proof.
intros Ms Mt ((Domain & Field) & Bounds & Table) Small Above Grow Diff Which Stable.
assert(Dom:memaddrs t=memaddrs s)by(rewrite(proj2 Ms);exact(proj2 Mt)).
split;[split;[rewrite Dom;exact Domain|]|split;[lia|]].
- unfold gas_cell;cbn [record_offset];rewrite Stable;[exact Field|rewrite frame_slot_offset by(pose proof(w2n_lt tab);lia);lia|].
intros j J Eq;pose proof(Which j J)as Size;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt tab);lia).
assert(j=off)by lia;subst;contradiction.
- apply(empty_header_transport s t stop next tab 32 32 no_segments Table Grow Dom).
intros i I;unfold gas_cell;rewrite Stable;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt stop);lia);lia|].
intros j J Eq;pose proof(Which j J)as Size;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt stop);lia);lia.
Qed.
Example ensure_fields_schedule:ensure_fields=bound_table_then 0(assigned_table_then 8 ensure_new_lists).
Proof. reflexivity. Qed.
Definition fresh_builder_account {F}(s:state 64 F)out ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop:=
stored_record_table s ad tab1 stop(Build_record_table 0 32 32 4) /\stored_record_table s ad tab2 stop(Build_record_table 8 32 32 4) /\
installed_builder_list s out ad 16 l1 d1 4 40 /\installed_builder_list s out ad 24 l2 d2 4 16 /\installed_builder_list s out ad 32 l3 d3 2 24.
Theorem ensure_account_publish_frame {F}(s t:state 64 F)ad tab1 ret:
mapped s ->heap_ptr_at s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n heap_limit ->aligned 3 tab1 ->has_word s(strlit "ad")ad ->
w2n ad+40<=w2n tab1 ->evaluate(ensure_fields,s)=(Some(panSem.Return ret),t) ->
exists (caller fin:state 64 F) tab2 l1 l2 l3 d1 d2 d3 stop,reached ensure_fields s ensure_publish caller /\evaluate(ensure_publish,caller)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\mapped caller /\has_word caller(strlit "ad")ad /\heap_ptr_at caller stop /\w2n tab1+88<=w2n tab2 /\w2n tab2+88<=w2n l1 /\
w2n l1+24<=w2n d1 /\w2n d1+160<=w2n l2 /\w2n l2+24<=w2n d2 /\w2n d2+64<=w2n l3 /\w2n l3+24<=w2n d3 /\w2n d3+48<=w2n stop<=w2n heap_limit /\
(forall a,w2n a+8<=w2n ad ->memory caller a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l1 ->fresh_builder_account caller out ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop.
Proof.
intros M H Low High Al A Old Run;rewrite ensure_fields_schedule in Run.
destruct(table_stage_frame_tail s t 0 _ ad tab1 ret M H Low High Al A ltac:(lia) Old Run)as(u & fin1 & tab2 & P1 & (Mu & Hu & Au & AdU & Space1 & T1 & Keep1) & Tail1 & Mem).
destruct(assigned_table_stage_tail u fin1 8 _ ad tab2 ret Mu Hu ltac:(lia) (proj2 Space1) Au AdU ltac:(lia) ltac:(lia) Tail1)
as(v & l1 & P2 & (Mv & Hv & Av & AdV & Space2 & T2 & Keep2) & Tail2).
destruct(ensure_list_frame_publication v fin1 ad l1 ret Mv Hv (proj2 Space2) AdV ltac:(lia) Tail2)
as(caller & fin & l2 & l3 & d1 & d2 & d3 & stop & P3 & Publish & Exit & Mc & AdC & Hc & L1 & S1 & L2 & S2 & L3 & S3 & Keep3 & Lists).
assert(T1v:stored_record_table v ad tab1 l1(Build_record_table 0 32 32 4)).
{ apply(carry_empty_builder_table u v ad tab1 tab2 l1 0 [8] Mu Mv T1);try lia;try solve[cbn;intuition lia].
intros a Bound Off;apply Keep2;[exact Bound|apply Off;cbn;auto]. }
assert(Carry:forall off tab,(off=0 \/off=8) ->w2n ad+40<=w2n tab ->stored_record_table v ad tab l1(Build_record_table off 32 32 4) ->
stored_record_table caller ad tab stop(Build_record_table off 32 32 4)).
{ intros off tab Id Below T;apply(carry_empty_builder_table v caller ad tab l1 stop off [16;24;32] Mv Mc T);try lia;try solve[cbn;intuition lia];exact Keep3. }
exists caller,fin,tab2,l1,l2,l3,d1,d2,d3,stop;split;[rewrite ensure_fields_schedule;exact(reached_trans _ _ _ _ _ _ P1 (reached_trans _ _ _ _ _ _ P2 P3))|].
split;[exact Publish|split;[exact(eq_trans Mem Exit)|split;[exact Mc|split;[exact AdC|split;[exact Hc|]]]]].
split;[lia|split;[lia|split;[exact L1|split;[exact S1|split;[exact L2|split;[exact S2|split;[exact L3|split;[exact S3|]]]]]]]].
split.
{ intros a LowA;assert(Away:forall i,i<=32 ->a<>(ad+n2w i)%w).
{ intros i Bound Eq;rewrite Eq in LowA;rewrite frame_slot_offset in LowA by(pose proof(w2n_lt tab1);lia);lia. }
rewrite Keep3,Keep2,Keep1;try reflexivity;try lia;try(apply Away;lia).
intros i [<-|[<-|[<-|[]]]];apply Away;lia. }
intros out Order;split;[apply Carry;[now left|exact Old|exact T1v]|split;[apply Carry;[now right|lia|exact T2]|exact(Lists out Order)]].
Qed.
End QOA.

Module Qqo.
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
Import QN QT QU Qaj QY QaU QaC QaI Qi9 Qa8 QhC.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qof QDD Qat QQ Qad Qae Qfo Qa9 QlJ QZ Qau QaB.
Import QH4 QaA.
Import QMh.
Import QMs QaG Qfq.
Import Qo9 Qtf.
Import QKI Qo4 Qf3.
Import Qzj QaC Qaj QY.
Import Qqw QJi QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qga QaJ Qbw QaD Qfo QZ.
Import QLP QcN.
Import QLj QJA QNa.

Import QcU Qb9 Qe8 Qjb Qg7 Qam Qe9 QQ.
Definition builder_accounts_layout {F}(s:state 64 F)tab bound:=empty_owned_table s bound tab 20 24 no_segments \/
owned_heap_table s bound tab 20 24 (fun _ _ _ _=>True).


Lemma reached_byte_order {F} root(s:state 64 F)p t:reached root s p t ->be t=be s.
Proof.
intros R;induction R as[|q u b v Visit IH Edge];[reflexivity|rewrite <-IH].
destruct Edge;try reflexivity;
match goal with Run:evaluate(_,_)=_ |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))) end.
Qed.
End Qqo.

Module QRs.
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
Import QN QT QU Qaj QY QaU QaC QaI Qi9 Qa8 QhC.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qof QDD Qat QQ Qad Qae Qfo Qa9 QlJ QZ Qau QaB.
Import QH4 QaA.
Import QMh.
Import QMs QaG Qfq.
Import Qo9 Qtf.
Import QKI Qo4 Qf3.
Import Qzj QaC Qaj QY.
Import Qqw QJi QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qga QaJ Qbw Qb9 QaD Qfo QZ.
Import QLP QcN.
Import QLj QJA QNa.

Import QOA.


Lemma published_list_region {F}(s t:state 64 F)out ad off l data cap width (stop:word 64):
installed_builder_list s out ad off l data cap width ->off+8<=40 ->w2n ad+40<=w2n l ->w2n l+24<=w2n stop ->
(forall a,w2n ad<=w2n a ->w2n a+8<=w2n stop ->memory t a=memory s a) ->installed_builder_list t out ad off l data cap width.
Proof.
intros(Owned & Layout) Small Before End Frame.
assert(Keep:forall a,cells(published_builder_list ad off l data 0 cap)a ->memory t a=memory s a).
{ intros a [->|(j & In & ->)];[apply Frame;rewrite frame_slot_offset by(pose proof(w2n_lt l);lia);lia|].
destruct In as[<-|[<-|[<-|[]]]];apply Frame;rewrite frame_slot_offset by(pose proof(w2n_lt stop);lia);lia. }
split;[exact(holds_local _ _ _ Keep Owned)|exact(proj2(carried_builder_list s t out ad off l data 0 cap width Owned Layout Keep))].
Qed.
End QRs.

Module Qtw.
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
Import QN QT QU Qaj QY QaU QaC QaI Qi9 Qa8 QhC.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qof QDD Qat QQ Qad Qae Qfo Qa9 QlJ QZ Qau QaB.
Import QH4 QaA.
Import QMh.
Import QMs QaG Qfq.
Import Qo9 Qtf.
Import QKI Qo4 Qf3.
Import Qzj QaC Qaj QY.
Import Qqw QJi QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qga QaJ Qbw QaD Qfo QZ.
Import QLP QcN.
Import QLj.

Import QcU Qb9 Qe8 Qjb Qg7 Qam Qe9 QQ.
Import Qab Qaa Qaf QOA QJA Qqo QRs QNa Qd0 Qah.
Import list.
Lemma publish_table_key {F}(s t:state 64 F)rv:
code s=guest_table ->evaluate(ensure_publish,s)=(Some(panSem.Return rv),t) ->
exists tab key,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\has_word s(strlit "addr")key.
Proof.
intros C Run;destruct(returning_sequence (Call(Some(None,None))_ _) _ _ _ _ eq_refl Run)as(mid & Call & Back).
destruct(returning_local_call s mid None _ _ Call)as(b & ls & sh & v & z & (vs & Args & Look & Tick) & E & Frame & Loc).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr");Var Local(strlit "ad")]=Some vs)in Args.
cbn [extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(globals s)(strlit "bal_accounts"))as[tab|]eqn:T in Args;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Args;[|discriminate Args];destruct(FLOOKUP(locals s)(strlit "ad"))as[ad|]in Args;[injection Args as <-|discriminate Args].
assert(Decl:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_ && _)%bool eqn:Shape in Look;[|discriminate Look].
apply Bool.andb_true_iff in Shape as(_ & Sh);apply bool_decide_spec in Sh;
inversion Sh as[|? ? ? ? Ty Rest];subst;inversion Rest as[|? ? ? ? Ky Rest2];subst.
destruct tab as[[w]| |];try discriminate Ty;destruct key as[[q]| |];try discriminate Ky;exists w,q;auto.
Qed.
Example accounts_key_preserved:forallb(Qah.entry_ok(strlit "bal_accounts")after_builder_name)(functions guestAst)=true /\keeps_key(strlit "bal_accounts")after_builder_name ensure_fields=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qtw.

Module Qt3.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.

Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV Qad.
Import QjG Qg9 Qie Qac.
Import QcH Qft QhO QaP.
Import Qg5 Qe9 QeQ.
Import alignment.
Import Qj9 Qg4 QdT.
Import QjO.
Import Qkg Qeb Qgi.

Import QiN QjN.

Import Qki Qkj.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjQ Qei Qam Qe8 QbI.
Import QsI.
Import QZt QajW Qb9 QaD Qq5.
Import QmP QQG Qj4 QkQ.
Import Qln QJi.
Definition builder_segments_agree {F}(s t:state 64 F)(segments:word 64->N->Prop):=
forall b len a,segments b len ->contained_word b len a ->memory t a=memory s a.
Definition framed_builder_value {F}(s:state 64 F) segments (owns:state 64 F->word 64->Prop) value:=
forall t,builder_segments_agree s t segments ->owns t value.
Definition builder_index {F}(s:state 64 F) heap tab size stride segments owns:=
empty_owned_table s heap tab size stride segments \/
(owned_heap_table s heap tab size stride (separated_segments segments tab stride) /\
owned_terminal_table s tab (n2w size*n2w 8)%w (framed_builder_value s segments owns)).
Theorem publish_builder_index {F}(s t:state 64 F) tab heap key value ret size stride lanes segments owns:
builder_index s heap tab size stride segments owns ->framed_builder_value s segments owns value ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n heap) ->
(forall a,query_words key size a ->exists b len,segments b len /\contained_word b len a) ->
w2n key+size<=dimword 64 ->heap_ptr_at s heap ->aligned 3 heap ->w2n heap<=w2n heap_limit ->
sourceBase<=w2n tab ->table_key_width size ->stride=8*lanes ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n heap<=w2n stop<=w2n heap_limit /\
builder_index t stop tab size stride segments owns /\outer_values t tab (owns t).
Proof.
intros In New Bounds Query Fit Hp A Limit Base Width Str M T K V Run.
assert(Write:exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n heap<=w2n stop<=w2n heap_limit /\
owned_heap_table t stop tab size stride (separated_segments segments tab stride) /\
forall b len a,segments b len ->contained_word b len a ->memory t a=memory s a).
{ destruct In as[Empty|(Live & _)].
- destruct(first_owned_table_insert s t tab heap size stride segments key value ret Empty Bounds Hp Limit M T K V Run) as(H & Live & Frame).
exists heap;split;[exact H|split;[exact A|split;[lia|auto]]].
- destruct(insert_around_segments s t tab heap key value ret size stride lanes segments Live Bounds Query Fit Hp A Limit Base Width Str M T K V Run)
as((stop & Ptr & Al & End & Post) & Frame);exists stop;auto 7. }
destruct Write as(stop & Ptr & Al & End & Post & Frame).
assert(Move:forall v,framed_builder_value s segments owns v ->framed_builder_value t segments owns v).
{ intros v Old u Next;apply Old;intros b len a Segment Within;rewrite(Next b len a Segment Within);exact(Frame b len a Segment Within). }
assert(Rows:owned_terminal_table t tab (n2w size*n2w 8)%w (framed_builder_value t segments owns)).
{ apply(publish_terminal_pointer s t tab heap size stride segments key value ret _);try assumption;[|apply Move;exact New].
destruct In as[Empty|(Table & Old)];[now left|right;split;[exact Table|exact(terminal_table_mono s tab _ _ _ Move Old)]]. }
exists stop;split;[exact Ptr|split;[exact Al|split;[exact End|split;[right;auto|]]]].
apply(live_outer_values t tab stop size stride _ _ Post).
exact(terminal_table_mono t tab _ _ _ (fun v Known=>Known t (fun _ _ _ _ _=>eq_refl)) Rows).
Qed.
End Qt3.

Module Qva.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.

Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV Qad.
Import QjG Qg9 Qie Qac.
Import QcH Qft QhO QaP.
Import Qg5 Qe9 QeQ.
Import alignment.
Import Qj9 Qg4 QdT.
Import QjO.
Import Qkg Qeb Qgi.

Import QiN QjN.

Import Qki Qkj.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjQ Qei Qam Qe8.
Import QcT Qdt QaD QbI.
Import QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP QY.
Import Qg7 Qb9 Qln QmP QkQ Qj4.
Lemma table_segments_fit {F}(s:state 64 F) tab ks ns ord pos size stride cap (heap:word 64):
insertion_table_layout s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->
forall b len,table_segment tab ks ns ord cap stride b len ->w2n b+len<=w2n heap.
Proof.
intros ((Nfloor & Nodes & _) & KeyFloor & Keys & _) End b len Cases;
destruct Cases as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.

Import Qjb Qt3 QaJ.
Definition with_builder_region (segments:word 64->N->Prop) (base stop b:word 64) len:=segments b len \/(b=base /\len=w2n stop-w2n base).
Theorem extend_builder_index_above {F}(s t:state 64 F) heap stop tab size stride lanes segments owns floor:
builder_index s heap tab size stride segments owns ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->stride=8*lanes ->table_key_width size ->
floor<=w2n tab ->(forall b len,segments b len ->floor<=w2n b /\w2n b+len<=w2n heap) ->
(forall a,floor<=w2n a ->w2n a+8<=w2n heap ->memory t a=memory s a) ->
builder_index t stop tab size stride (with_builder_region segments heap stop) owns.
Proof.
intros In Grows Dom Endian Step Width TabFloor Bounds Same.
set(more:=with_builder_region segments heap stop).
assert(Widen:forall ks ns ord pos cap,insertion_table_layout s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->
separated_segments segments tab stride ks ns ord cap ->separated_segments more tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Sep b len [Old|(-> & ->)];[exact(Sep b len Old)|].
destruct Layout as((LowN & NR & OR) & LowK & KR & _);unfold table_outside_segment;repeat split;right;lia. }
assert(Move:forall v,framed_builder_value s segments owns v ->framed_builder_value t more owns v).
{ intros v Owned future Next;apply Owned;intros b len a Old InCell.
rewrite(Next b len a (or_introl Old) InCell);apply Same;destruct InCell;specialize(Bounds b len Old);lia. }
destruct In as[Empty|(Pop & Rows)].
- left;apply(empty_header_transport s t heap stop tab size stride more);[|exact Grows|exact Dom|].
destruct Empty as(ks & ns & ord & half & Layout & Head & Root & Min & Ak & An & Ao & End & Sep).
exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|exact(Widen _ _ _ _ _ Layout End Sep)]]]].
intros off O;unfold gas_cell;apply Same;destruct Empty as(ks & ns & ord & half & ((Nf & Nr & _) & Kf & Kr & _) & _ & _ & _ & _ & _ & _ & End & _);rewrite frame_slot_offset by(pose proof(w2n_lt ns);lia);lia.
- right.
destruct Pop as(ks & ns & ord & half & pos & next & Sep & Ready & Nx & Twice & Min & Ak & An & Ao & End).
pose proof Ready as((Layout & H) & _).
pose proof Layout as((Floor & NR & OR) & _ & _ & _ & _ & _ & _ & _ & Nodes & _).
assert(Ready2:ready_routed_table t tab ks ns ord size stride (2*half) pos next).
{ apply(frame_routed_table s t tab ks ns ord size stride lanes (2*half) pos next Ready ltac:(lia) Ak Step Width Dom Endian).
intros b len a Seg [In1 In2];pose proof(table_segments_fit s _ _ _ _ _ _ _ _ heap Layout End b len Seg)as Bound.
pose proof Layout as((Tn & No & _) & Tk & Kn & _);destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];apply Same;lia. }
split.
+ exists ks,ns,ord,half,pos,next;split;[exact(Widen _ _ _ _ _ Layout End Sep)|split;[exact Ready2|]];repeat split;try assumption;lia.
+ pose proof Ready2 as(((_ & _ & _ & _ & _ & _ & _ & _ & N2 & _) & H2) & _).
exists ns,next;split;[exact N2|split;[apply H2;right;left;reflexivity|]].
pose proof(owned_table_records s tab ns next _ _ Nodes (H 64 next (or_intror(or_introl eq_refl))) Rows) as Records.
intros i v I Tag Val;apply Move.
assert(C:forall k,k<32 ->memory t(node_field_word ns i(n2w k))=memory s(node_field_word ns i(n2w k))).
{ intros k B;assert(O:w2n(n2w k:word 64)=k) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]).
apply Same;rewrite(bounded_node_field ns i (n2w k) (2*half) ltac:(pose proof(w2n_lt ord);lia) ltac:(lia) ltac:(lia)),O;lia. }
apply(Records i v I);unfold node_link in Tag,Val |- *;[rewrite <-(C 24 ltac:(lia));exact Tag|rewrite <-(C 8 ltac:(lia));exact Val].
Qed.

Theorem extend_builder_index {F}(s t:state 64 F) heap stop tab size stride lanes segments owns:
builder_index s heap tab size stride segments owns ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->stride=8*lanes ->table_key_width size ->
(forall b len,segments b len ->w2n b+len<=w2n heap) ->
(forall a,w2n a+8<=w2n heap ->memory t a=memory s a) ->
builder_index t stop tab size stride (with_builder_region segments heap stop) owns.
Proof.
intros In Grow Dom Byte Step Width Bounds Same.
apply(extend_builder_index_above s t heap stop tab size stride lanes segments owns 0 In Grow Dom Byte Step Width (N.le_0_l _)).
- intros b len Seg;exact(conj(N.le_0_l _)(Bounds b len Seg)).
- intros a _;apply Same.
Qed.
End Qva.

Module QUa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import QN QT QJ Qbo QbK QaG Qax Qid QmA Qaf Qdj Qh2 QeX QqD.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QYv QU QY Qh9 QaEM QQm QkN Qac.
Definition removal_calls:=listed_builder_call (map strlit["htab_get";"bal_list_remove_idx";"htab_del"]).
Definition removal_helper p:=p=function_body guestFn_bal_remove_change \/p=function_body guestFn_remove_storage_write.
Lemma removal_helpers_checked p:removal_helper p ->cell_body(fun _ _=>false)removal_calls p=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Definition removal_list_layout {F}(s:state 64 F)(frame:heap_assertion):=exists l data n width,
has_word s(strlit "l")l /\has_word s(strlit "esz")(n2w width) /\gas_cell s l 0=panSem.Word data /\gas_cell s l 8=panSem.Word(n2w n) /\
0<width /\width+32<dimword 64 /\w2n data+n*width<=dimword 64 /\
forall a,cells frame a ->a<>(l+n2w 8)%w /\(w2n a+8<=w2n data \/w2n data+n*width<=w2n a).
Definition removal_table_layout {F}(en:state 64 F)(frame:heap_assertion):=exists tab nodes order root bytes current cap live tag,
has_word en(strlit "t")tab /\indexed_rollback_table en tab nodes order root bytes current cap live tag /\0<w2n current /\
disjoint_cells(cells frame)(journal_cell tab nodes order cap).
Theorem builder_removal_frames {F} root(s t:state 64 F) frame ret:
removal_helper root ->code s=guest_table ->
(forall u,reached root s(function_body guestFn_bal_list_remove_idx)u ->removal_list_layout u frame) ->
(forall u v,reached root s(function_body guestFn_htab_del)u ->
evaluate(function_body guestFn_htab_del,u)=(Some(panSem.Return(ValWord(n2w 1))),v) ->removal_table_layout u frame) ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros Helper C Rows Deletes Run a Owned.
refine(checked_normal_effect_body root s a C (fun _=>false)(fun _ _=>false) removal_calls _
ltac:(intros;discriminate) ltac:(intros;discriminate) _ (removal_helpers_checked root Helper) _ _ _ (reached_root _ _) Run I).
intros f vs body ls rt Allowed Lookup u v rv At E.
apply existsb_exists in Allowed as(g & Member & Eq);apply bool_decide_spec in Eq;subst f.
change(List.In g [strlit "htab_get";strlit "bal_list_remove_idx";strlit "htab_del"])in Member.
pose proof(path_code _ _ C _ _ At)as Cu.
destruct Member as[<-|[<-|[<-|[]]]].
- lookup_merge_table_body Lookup (function_body guestFn_htab_get).
exact(read_table_keeps_cell (function_body guestFn_htab_get) u v _ a Cu ltac:(vm_compute;reflexivity) (f_equal snd table_reader_effects) E).
- lookup_merge_table_body Lookup (function_body guestFn_bal_list_remove_idx).
destruct(Rows u At)as(l & data & n & width & L & W & D & Nn & Pos & Small & Fit & Apart).
destruct(Apart a Owned)as(H & A);exact(builder_remove_list_frame u v l data n width rv Cu L W D Nn Pos Small Fit E a H A).
- lookup_merge_table_body Lookup (function_body guestFn_htab_del).
destruct(classical_dec(rv=ValWord(n2w 1)))as[->|Miss].
+ destruct(Deletes u v At E)as(tab & ns & ord & root' & bytes & current & cap & live & tag & T & Index & Pos & Sep).
change(holds(word_points_to a(memory u a))(memory v)).
apply(indexed_guest_delete_frame u v tab ns ord root' bytes current cap live tag _ Index Pos Cu T E);[|reflexivity].
intros x -> Hit;exact(Sep a Owned Hit).
+ pose proof(unsuccessful_deletion_preserves_frame u v rv Cu E Miss)as Same;rewrite(f_equal (@memory 64 F)Same:memory v=memory u);reflexivity.
Qed.
End QUa.

Module QaGT.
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
Import QN QT QU Qcy Qfo QZ QaI QaU QaA Qau QaC QmI Qa9 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZJ Qcu QfP QaZ.
Import QYv QaM Qac QkN QdV.
Import Qo9 Q5w Qaj QY Qi9 Qof QaG Qfq QQ Qae Qbx Qaa Qad QaC Qat.
Import Qba QWS Qey Qao QJ Qaf.
Definition code_entry_fields:prog 64:=Seq(Store(increment(strlit "e")(n2w 8))(loc "code"))
(Seq(Store(increment(strlit "e")(n2w 16))(loc "code_len"))(panLang.Return(Const(n2w 0)))).
Lemma write_code_entry {F}(s t:state 64 F)ptr codeval len ret:
has_word s(strlit "e")ptr ->has_word s(strlit "code")codeval ->has_word s(strlit "code_len")len ->
w2n ptr+24<=w2n heap_limit ->evaluate(code_entry_fields,s)=(Some(panSem.Return ret),t) ->
forall a,outside_bytes a ptr 24 ->memory t a=memory s a.
Proof.
intros P C L Fit E a Away.
destruct(returning_sequence (Store(increment(strlit "e")(n2w 8))(loc "code")) _ _ _ _ eq_refl E)as(u & Put & Tail).
destruct(return_after_store _ _ _ _ _ _ Tail)as(v & SetLen & End).
pose proof(return_state _ _ _ _ End)as ->.
destruct(stored_word s u _ (loc "code") _ _ (increment_eval s _ _ (n2w 8) P) C Put)as(_ & _ & W).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as Loc.
assert(Pu:has_word u(strlit "e")ptr)by(unfold has_word;rewrite Loc;exact P).
assert(Lu:has_word u(strlit "code_len")len)by(unfold has_word;rewrite Loc;exact L).
destruct(stored_word u v _ (loc "code_len") _ _ (increment_eval u _ _ (n2w 16) Pu) Lu SetLen)as(_ & _ & V).
change(memory v a=memory s a);rewrite V,W;try reflexivity;
intros Eq;subst a;unfold outside_bytes in Away;rewrite frame_slot_offset in Away by(pose proof(w2n_lt heap_limit);lia);lia.
Qed.
Definition upsert_cell_result {F}(s t:state 64 F) width (frame:heap_assertion) rv:=
exists ptr,rv=ValWord ptr /\w2n ptr+width<=w2n heap_limit /\forall a,cells frame a ->outside_bytes a ptr width /\memory t a=memory s a.
Definition indexed_record_change width listarg tail:=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"]
(DecCall(strlit "e")One(strlit "lst_upsert_idx")[listarg;Const(n2w width);loc "idx"]tail).
Theorem builder_change_record {F} root(start s t:state 64 F) frame width listarg tail ret:
code start=guest_table ->reached root start(indexed_record_change width listarg tail)s ->
(forall u v rv,reached root start(function_body guestFn_bal_ensure_account)u ->evaluate(function_body guestFn_bal_ensure_account,u)=(Some(panSem.Return rv),v) ->
forall a,cells frame a ->memory v a=memory u a) ->
(forall u v rv l idx,reached root start(function_body guestFn_lst_upsert_idx)u ->has_word u(strlit "l")l ->has_word u(strlit "idx")idx ->has_word u(strlit "esz")(n2w width) ->
evaluate(function_body guestFn_lst_upsert_idx,u)=(Some(panSem.Return rv),v) ->upsert_cell_result u v width frame rv) ->
(forall (writer fin:state 64 F) ptr,has_word writer(strlit "e")ptr ->
(forall k,k<>strlit "e" ->k<>strlit "ad" ->FLOOKUP(locals writer)k=FLOOKUP(locals s)k) ->
w2n ptr+width<=w2n heap_limit ->evaluate(tail,writer)=(Some(panSem.Return ret),fin) ->
forall a,outside_bytes a ptr width ->memory fin a=memory writer a) ->
evaluate(indexed_record_change width listarg tail,s)=(Some(panSem.Return ret),t) ->
forall a,cells frame a ->memory t a=memory s a.
Proof.
intros C At Ensure Upsert WriteRow Run a Own.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & ad & mid & last & A & Look & Enter & Get & Post & Tail & Exit & _).
assert(Fn:FLOOKUP guest_table(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(function_body guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ C _ _ At) Fn Look)as ->.
pose proof(Ensure _ _ ad Enter Get a Own)as Before.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Post Tail)as(vs2 & body2 & ls2 & rt2 & slot & z & fin & Args & Look2 & Enter2 & Push & Post2 & Write & End & _).
assert(Decl:FLOOKUP guest_table(strlit "lst_upsert_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(function_body guestFn_lst_upsert_idx,One)))by(vm_compute;reflexivity).
lazymatch type of Args with extra.OPT_MMAP(eval ?st)[?e;?w;?k]=_=>set(caller:=st)in *;change(extra.OPT_MMAP(eval caller)[listarg;Const(n2w width);loc "idx"]=Some vs2)in Args end.
cbn [extra.OPT_MMAP]in Args;destruct(eval caller listarg)as[listval|]in Args;[|discriminate Args];destruct(eval caller(loc "idx"))as[idx|]in Args;[|discriminate Args];injection Args as <-.
unfold lookup_code in Look2;rewrite(path_code _ _ C _ _ Post),Decl in Look2;destruct(_ && _)%bool eqn:Shape in Look2;[injection Look2 as <- <- <-|discriminate Look2].
apply Bool.andb_true_iff in Shape as(_ & Sh);apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Tl R1];subst;inversion R1 as[|? ? ? ? Tw R2];subst;inversion R2 as[|? ? ? ? Ti R3];subst.
destruct listval as[[l]| |];try discriminate Tl;destruct idx as[[iw]| |];try discriminate Ti.
destruct(Upsert _ _ _ l iw Enter2 eq_refl eq_refl eq_refl Push)as(ptr & -> & Fit & Keeps).
lazymatch type of Write with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(Same:forall k,k<>strlit "e" ->k<>strlit "ad" ->FLOOKUP(locals writer)k=FLOOKUP(locals s)k).
{ intros k Ekey Akey;unfold writer,caller;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
destruct(Keeps a Own)as(Away & Prior).
pose proof(WriteRow writer fin ptr (bind_same _ _ _) Same Fit Write a Away)as Last.
exact(eq_trans(f_equal(fun x=>memory x a)Exit)(eq_trans(f_equal(fun x=>memory x a)End)(eq_trans Last(eq_trans Prior Before)))).
Qed.
Theorem builder_change_code {F} root(start s t:state 64 F) frame codeval len ret:
code start=guest_table ->reached root start(function_body guestFn_add_code_change)s ->
has_word s(strlit "code")codeval ->has_word s(strlit "code_len")len ->
(forall u v rv,reached root start(function_body guestFn_bal_ensure_account)u ->evaluate(function_body guestFn_bal_ensure_account,u)=(Some(panSem.Return rv),v) ->
forall a,cells frame a ->memory v a=memory u a) ->
(forall u v rv l idx,reached root start(function_body guestFn_lst_upsert_idx)u ->has_word u(strlit "l")l ->has_word u(strlit "idx")idx ->has_word u(strlit "esz")(n2w 24) ->
evaluate(function_body guestFn_lst_upsert_idx,u)=(Some(panSem.Return rv),v) ->upsert_cell_result u v 24 frame rv) ->
evaluate(function_body guestFn_add_code_change,s)=(Some(panSem.Return ret),t) ->
forall a,cells frame a ->memory t a=memory s a.
Proof.
intros C At Value Len Ensure Upsert Run.
refine(builder_change_record root start s t frame 24 _ code_entry_fields ret C At Ensure Upsert _ Run).
intros writer fin ptr Slot Bind Fit Write;apply(write_code_entry writer fin ptr codeval len ret Slot);try assumption;
unfold has_word;rewrite Bind by discriminate;assumption.
Qed.
End QaGT.

Module QaHW.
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
Import QN QT QU Qcy Qfo QZ QaI QaU QaA Qau QaC QmI Qa9 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZJ Qcu QfP QaZ.
Import QYv QaM Qac QkN QdV.
Import Qo9 Q5w Qaj QY Qi9 Qof QaG Qfq QQ Qae Qbx Qaa Qad QaC Qat.
Import QWS Qey Qao QJ Qaf.
Import list.
Import QaGT Qeg Q06.
Definition balance_entry_fields:prog 64:=Seq(Store(increment(strlit "e")(n2w 8))(loc "post_balance"))(panLang.Return(Const(n2w 0))).
Lemma store_u256_entry {F}(s t:state 64 F)ptr key payload ret:
has_word s(strlit "e")ptr ->FLOOKUP(locals s)key=Some payload ->shape_of payload=Comb[One;One;One;One] ->
w2n ptr+40<=w2n heap_limit ->evaluate(Seq(Store(increment(strlit "e")(n2w 8))(Var Local key))(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t) ->
forall a,outside_bytes a ptr 40 ->memory t a=memory s a.
Proof.
intros P Value Shape Fit Run a Away.
destruct(return_after_store _ _ _ _ _ _ Run)as(u & Put & Exit);pose proof(return_state _ _ _ _ Exit)as ->.
assert(Width:forall v,eval s(Var Local key)=Some v ->8*N.of_nat(List.length(flatten v))<=32).
{ intros v E;change(FLOOKUP(locals s)key=Some v)in E;rewrite Value in E;injection E as <-.
pose proof(length_flatten_eq_size_of_shape payload ltac:(rewrite Shape;reflexivity))as Size.
assert(Len:forall(xs:list(word_lab 64)),N.of_nat(List.length xs)=list.LENGTH xs)by(induction xs;[reflexivity|cbn[List.length list.LENGTH];rewrite Nat2N.inj_succ,IHxs;reflexivity]).
rewrite Len,Size,Shape;reflexivity. }
assert(Off:w2n(ptr+n2w 8)%w=w2n ptr+8)by(apply frame_slot_offset;pose proof(w2n_lt heap_limit);lia).
destruct(bounded_store_effect _ (Var Local key) s u None _ 32 (increment_eval s _ _ (n2w 8) P) ltac:(rewrite Off;pose proof(w2n_lt heap_limit);lia) Width Put)as(_ & Writes).
apply Writes;unfold outside_interval,outside_bytes in *;rewrite Off;lia.
Qed.
Theorem builder_change_balance {F} root(start s t:state 64 F) frame payload ret:
code start=guest_table ->reached root start(function_body guestFn_add_balance_change)s ->
FLOOKUP(locals s)(strlit "post_balance")=Some payload ->shape_of payload=Comb[One;One;One;One] ->
(forall u v rv,reached root start(function_body guestFn_bal_ensure_account)u ->evaluate(function_body guestFn_bal_ensure_account,u)=(Some(panSem.Return rv),v) ->
forall a,cells frame a ->memory v a=memory u a) ->
(forall u v rv l idx,reached root start(function_body guestFn_lst_upsert_idx)u ->has_word u(strlit "l")l ->has_word u(strlit "idx")idx ->has_word u(strlit "esz")(n2w 40) ->
evaluate(function_body guestFn_lst_upsert_idx,u)=(Some(panSem.Return rv),v) ->upsert_cell_result u v 40 frame rv) ->
evaluate(function_body guestFn_add_balance_change,s)=(Some(panSem.Return ret),t) ->
forall a,cells frame a ->memory t a=memory s a.
Proof.
intros C At Value Shape Ensure Upsert Run.
refine(builder_change_record root start s t frame 40 _ balance_entry_fields ret C At Ensure Upsert _ Run).
intros writer fin ptr Slot Bind Fit Write;apply(store_u256_entry writer fin ptr (strlit "post_balance") payload ret Slot);try assumption.
rewrite Bind by discriminate;exact Value.
Qed.
End QaHW.

Module Qb23.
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
Import QN QT QU Qcy Qfo QZ QaI QaU QaA Qau QaC QmI Qa9 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZJ Qcu QfP QaZ.
Import QYv Qo9.
Definition nonce_index:=Panop Mul[loc "i";Const(n2w 16)].
Definition nonce_field:=Op Add[loc "p";nonce_index;Const(n2w 8)].
Definition nonce_raise:=Cmp Lower(panLang.Load One nonce_field)(loc "new_nonce").
Definition nonce_put:=If nonce_raise(Store nonce_field(loc "new_nonce")) Skip.
Definition nonce_match:=Seq nonce_put(panLang.Return(Const(n2w 0))).
Definition nonce_matches:=Cmp Equal(panLang.Load One(Op Add[loc "p";nonce_index]))(loc "idx").
Definition nonce_step:=Seq(If nonce_matches nonce_match Skip)(Assign Local(strlit "i")(increment(strlit "i")(n2w 1))).
Lemma nonce_match_exit {F}(s t:state 64 F)r:evaluate(nonce_match,s)=(r,t) ->
match r with None|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
unfold nonce_match;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(nonce_put,s))as[[z|]u]eqn:A.
- intros [= <- <-];pose proof(falls_through_sound nonce_put eq_refl _ _ _ A)as E;destruct z;simpl in *;auto.
- rewrite evaluate_eqn;cbn [evaluate_body];intros[= <- <-];exact I.
Qed.
Lemma nonce_match_frame {F}(s t:state 64 F)data i n val ret:
has_word s(strlit "p")data ->has_word s(strlit "i")(n2w i) ->has_word s(strlit "new_nonce")val ->
i<n ->w2n data+n*16<=dimword 64 ->evaluate(nonce_match,s)=(Some(panSem.Return ret),t) ->
forall a,outside_bytes a data(n*16) ->memory t a=memory s a.
Proof.
intros P Id V Lt Fit Run a Away.
destruct(returning_sequence nonce_put _ s t ret eq_refl Run)as(u & Put & Exit).
pose proof(return_state _ _ _ _ Exit)as ->.
unfold nonce_put in Put;rewrite evaluate_eqn in Put;cbn [evaluate_body]in Put.
destruct(eval s nonce_raise)as[[[test]| | ]|]in Put;try discriminate Put.
destruct(negb _)in Put;[|rewrite(evaluate_eqn Skip)in Put;now injection Put as <-].
assert(Addr:eval s nonce_field=Some(ValWord(data+n2w(i*16+8))%w)).
{ unfold nonce_field,nonce_index;cbn [eval extra.OPT_MMAP loc];rewrite P,Id.
change(Some(ValWord(data+((n2w i*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord(data+n2w(i*16+8))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
destruct(stored_word s u _ (loc "new_nonce") _ _ Addr V Put)as(_ & _ & Cells).
apply Cells;intro Eq;subst a;unfold outside_bytes in Away;rewrite frame_slot_offset in Away by nia;lia.
Qed.
Lemma nonce_step_cases {F}(s t:state 64 F)i r:has_word s(strlit "i")(n2w i) ->evaluate(nonce_step,s)=(r,t) ->
match r with None=>t=set_var(strlit "i")(ValWord(n2w(i+1)))s
|Some(panSem.Return rv)=>evaluate(nonce_match,s)=(Some(panSem.Return rv),t)
|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
intros Id E;unfold nonce_step in E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn [evaluate_body]in E.
destruct(eval s nonce_matches)as[[[w]| | ]|]in E;try solve[injection E as <- <-;exact I].
destruct(negb _)in E.
- destruct(evaluate(nonce_match,s))as[[res|]u]eqn:R in E;[|contradiction(nonce_match_exit _ _ _ R)].
injection E as <- <-;pose proof(nonce_match_exit _ _ _ R)as X;destruct res;cbn in *;auto.
- rewrite(evaluate_eqn Skip)in E;cbn in E.
rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite(increment_eval _ _ _ _ Id)in E.
destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;[rewrite word_add_n2w;reflexivity|exact I].
Qed.

Theorem nonce_loop_frame {F}(data:word 64)n val a:
w2n data+n*16<=dimword 64 ->outside_bytes a data(n*16) ->
forall i(s t:state 64 F)r,i<=n ->has_word s(strlit "p")data ->has_word s(strlit "i")(n2w i) ->
has_word s(strlit "n")(n2w n) ->has_word s(strlit "new_nonce")val ->
evaluate(While remove_guard nonce_step,s)=(r,t) ->(r=None \/ exists rv,r=Some(panSem.Return rv)) ->memory t a=memory s a.
Proof.
intros Fit Away i s;remember(clock s)as fuel;revert i s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros i s -> t r Le P Id Nn V E G.
rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s remove_guard)as[[[test]| | ]|]eqn:Guard in E;try solve[injection E as <- <-;destruct G as[H|[rv H]];discriminate H].
destruct(negb _)eqn:On in E;[|injection E as <- <-;reflexivity].
assert(Lt:i<n).
{ destruct(N.eq_dec i n)as[->|Ne];[|lia];cbn [remove_guard loc eval]in Guard;rewrite Id,Nn in Guard.
cbn [ValWord word_cmp]in Guard;rewrite word_lt_Zs,Z.ltb_irrefl in Guard;injection Guard as <-;discriminate On. }
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;destruct G as[H|[rv H]];discriminate H|apply N.eqb_neq in Tick].
destruct(evaluate(nonce_step,dec_clock s))as[[res|]u]eqn:Row in E;
pose proof(nonce_step_cases (dec_clock s)u i _ Id Row)as Case.
- destruct res;try contradiction;try solve[injection E as <- <-;destruct G as[H|[rv H]];discriminate H].
injection E as <- <-;eapply(nonce_match_frame (dec_clock s)u data i n val);eassumption.
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s)) in Case.
specialize(IH (clock u) ltac:(lia) (i+1) u eq_refl t r ltac:(lia));rewrite Case in IH,E;apply IH;try exact E;try exact G;
unfold has_word in *;cbn [set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.
Import Qac.
Lemma nonce_miss_frame {F} i(s t:state 64 F):
has_word s(strlit "i")(n2w i) ->evaluate(While remove_guard nonce_step,s)=(None,t) ->state_frame t=state_frame s.
Proof.
remember(clock s)as fuel;revert i s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros i s -> Id E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s remove_guard)as[[[test]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[|now injection E as <-].
destruct(clock s=?0)eqn:Tick in E;[discriminate E|apply N.eqb_neq in Tick].
destruct(evaluate(nonce_step,dec_clock s))as[[res|]u]eqn:Row in E;
pose proof(nonce_step_cases (dec_clock s)u i _ Id Row)as Case.
- destruct res;try contradiction;discriminate E.
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s))in Case.
specialize(IH (clock u) ltac:(lia) (i+1) u eq_refl);rewrite Case in IH,E;apply IH;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact E].
Qed.
End Qb23.

Module QbQX.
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
Import QN QT QU Qcy Qfo QZ QaI QaU QaA Qau QaC QmI Qa9 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZJ Qcu QfP QaZ.
Import QYv QaM Qac QkN QdV.
Import Qo9 Q5w Qaj QY Qi9 Qof QaG Qfq QQ Qae Qbx Qaa Qad QaC Qat.
Import QWS Qey Qao QJ Qaf.
Import list.
Import QaGT Qeg Q06.
Import QaHW.
Import Qba.
Definition nonce_append:=DecCall(strlit "e")One(strlit "lst_push")[loc "l";Const(n2w 16)]
(Seq(Store(loc "e")(loc "idx"))(Seq(Store(increment(strlit "e")(n2w 8))(loc "new_nonce"))(panLang.Return(Const(n2w 0))))).
Lemma nonce_append_frame {F}(s t:state 64 F)l data hp count cap frame idx val ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->
builder_list_layout s l data hp count cap 16 frame ->has_word s(strlit "idx")idx ->has_word s(strlit "new_nonce")val ->
evaluate(nonce_append,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros M H High L Layout Id Value Run a O.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root nonce_append s) Run)as(vs & b & ls & rt & slot & z & last & Args & Look & Enter & Get & Post & Tail & End & _).
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
cbn [extra.OPT_MMAP loc eval]in Args;rewrite L in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(pushed_builder_slot entry z l data hp count cap 16 frame slot M H High eq_refl eq_refl Layout Get)as(ptr & -> & Fit & Keeps).
destruct(returning_sequence (Store(loc "e")(loc "idx")) _ _ _ _ eq_refl Tail)as(u & Put & Next).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(S:has_word writer(strlit "e")ptr)by(apply bind_same).
assert(Ix:has_word writer(strlit "idx")idx)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Id).
assert(Nv:has_word writer(strlit "new_nonce")val)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Value).
destruct(stored_word writer u (loc "e")(loc "idx") ptr idx S Ix Put)as(_ & _ & Cells).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as LU.
assert(Su:has_word u(strlit "e")ptr)by(unfold has_word;rewrite LU;exact S).
assert(Vu:has_word u(strlit "new_nonce")val)by(unfold has_word;rewrite LU;exact Nv).
destruct(return_after_store _ _ _ _ _ _ Next)as(v & PutN & Exit);pose proof(return_state _ _ _ _ Exit)as ->.
destruct(stored_word u v _ (loc "new_nonce") _ _ (increment_eval u _ _ (n2w 8) Su) Vu PutN)as(_ & _ & CellsN).
destruct(Keeps a O)as(Away & Before).
rewrite(f_equal(fun x=>memory x a)End:memory t a=memory v a),CellsN,Cells;[exact Before| |];
intro Eq;subst a;unfold outside_bytes in Away;try rewrite frame_slot_offset in Away by(pose proof(w2n_lt heap_limit);lia);lia.
Qed.
End QbQX.

Module Q1T.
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
Import QN QT QU Qcy Qfo QZ QaI QaU QaA Qau QaC QmI Qa9 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZJ Qcu QfP QaZ.
Import QYv QaM Qac QkN QdV.
Import Qo9 Q5w Qaj QY Qi9 Qof QaG Qfq QQ Qae Qbx Qaa Qad QaC Qat.
Import QWS Qey Qao QJ Qaf.
Import list.
Import QaGT Qeg Q06.
Import QaHW.
Import Qba.
Import Qb23 QbQX Qab QV4 Qaj QY QJD Qci Qdb QaM Qac.
Definition nonce_count_entry:=Dec(strlit "n")One(header_load(strlit "l")8)
(Dec(strlit "p")One(header_load(strlit "l")0)
(Dec(strlit "i")One(Const(n2w 0))(Seq(While remove_guard nonce_step)nonce_append))).
Definition nonce_scan_layout {F}(s:state 64 F)l hp frame:=exists data n cap,builder_list_layout s l data hp n cap 16 frame.
Ltac nonce_bind := unfold has_word in *;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;assumption.
Theorem builder_change_nonce {F} root(start s t:state 64 F)frame idx val ret:
mapped start ->reached root start(function_body guestFn_add_nonce_change)s ->
has_word s(strlit "idx")idx ->has_word s(strlit "new_nonce")val ->
(forall u v rv,reached root start(function_body guestFn_bal_ensure_account)u ->evaluate(function_body guestFn_bal_ensure_account,u)=(Some(panSem.Return rv),v) ->forall a,cells frame a ->memory v a=memory u a) ->
(forall u l,reached root start nonce_count_entry u ->has_word u(strlit "l")l ->exists hp,heap_ptr_at u hp /\w2n hp<=w2n heap_limit /\nonce_scan_layout u l hp frame) ->
evaluate(function_body guestFn_add_nonce_change,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros M At Id Value Ensure Layout Run a O;pose proof(proj1 M)as C.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & ad & mid & last & Args & Look & Enter & Get & Post & Tail & End & _).
assert(Fn:FLOOKUP guest_table(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(function_body guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ C _ _ At) Fn Look)as ->.
pose proof(Ensure _ _ _ Enter Get a O)as Account.
destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ Post Tail)as(x & u & Read & Here & After & Mem).
destruct(scalar_load_word _ _ _ Read)as(l & ->).

destruct(Layout _ l Here (bind_same _ _ _))as(hp & H & High & data & n & cap & Lay).
pose proof Lay as ((D & Nn & K) & Size & Pos & Width & Span & Apart).
assert(Fit:w2n data+n*16<=dimword 64)by(pose proof(w2n_lt heap_limit);lia).
destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ Here After)as(count & u2 & ReadN & Here2 & Tail2 & Mem2).
pose proof(returning_list_field _ l 8 (n2w n) count (bind_same _ _ _) Nn ReadN)as ->.
destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ Here2 Tail2)as(base & u3 & ReadP & Here3 & Tail3 & Mem3).
lazymatch type of ReadP with eval ?st _=_=>set(count_st:=st)in * end.
pose proof(returning_list_field count_st l 0 data base ltac:(unfold count_st,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity) D ReadP)as ->.
destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ Here3 Tail3)as(i & fin & ReadI & Here4 & Final & Mem4);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(scan:=st)in * end.
change(evaluate(Seq(While remove_guard nonce_step)nonce_append,scan)=(Some(panSem.Return ret),fin))in Final.
assert(Ps:has_word scan(strlit "p")data)by(unfold scan,count_st;nonce_bind).
assert(Is:has_word scan(strlit "i")(n2w 0))by(apply bind_same).
assert(Ns:has_word scan(strlit "n")(n2w n))by(unfold scan,count_st;nonce_bind).
assert(Vs:has_word scan(strlit "new_nonce")val)by(unfold scan,count_st;nonce_bind).
assert(Xs:has_word scan(strlit "idx")idx)by(unfold scan,count_st;nonce_bind).
rewrite(f_equal(fun x=>memory x a)End:memory t a=memory last a),Mem,Mem2,Mem3,Mem4.
transitivity(memory scan a);[|exact Account].
rewrite evaluate_eqn in Final;cbn [evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard nonce_step,scan))as[[res|]q]eqn:R in Final.
- injection Final as -> ->;exact(nonce_loop_frame data n val a Fit ltac:(destruct(Apart a O)as(_ & Away & _);unfold outside_bytes in *;lia) 0 scan fin _ ltac:(lia) Ps Is Ns Vs R (or_intror(ex_intro _ ret eq_refl))).
- pose proof(nonce_miss_frame 0 scan q Is R)as Same.
assert(Lq:has_word q(strlit "l")l).
{ unfold has_word;rewrite(framed_sound (strlit "l") (While remove_guard nonce_step) eq_refl _ _ _ R Logic.I);unfold scan,count_st;nonce_bind. }
assert(Mq:mapped q)by exact(path_mapped _ _ _ _ M (reached_child _ _ _ _ _ _ Here4 (seq_right_run _ _ _ _ R))).
assert(Hq:heap_ptr_at q hp)by(change(heap_ptr_at(state_frame q)hp);rewrite Same;exact H).
assert(Layq:builder_list_layout q l data hp n cap 16 frame)by(change(builder_list_layout(state_frame q)l data hp n cap 16 frame);rewrite Same;exact Lay).
rewrite <-(f_equal(fun st=>memory st a)Same:memory q a=memory scan a).
refine(nonce_append_frame q fin l data hp n cap frame idx val ret Mq Hq High Lq Layq _ _ Final a O).
all:unfold has_word;lazymatch goal with |- FLOOKUP _ ?key=_=>rewrite(framed_sound key (While remove_guard nonce_step) eq_refl _ _ _ R Logic.I);assumption end.
Qed.
End Q1T.

Module QkV.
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
Import QN QT QU Qaj QY QaU QaC QaI Qi9 Qa8 QhC.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qof QDD Qat QQ Qad Qae Qfo Qa9 QlJ QZ Qau QaB.
Import QH4 QaA.
Import QMh.
Import QMs QaG Qfq.
Import Qo9 Qtf.
Import QKI Qo4 Qf3.
Import Qzj QaC Qaj QY.
Import Qqw QJi QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qga QaJ Qbw Qb9 QaD Qfo QZ.
Import QLP QcN.
Import QLj QJA QNa.

Import Q5x Qq5.
Import Qjb Qtw QOA Qaa Qqo Qd0 Qah.
Local Opaque guestAst.
Import Qt3 QJA QJi Qam.
Import Qva QRs.
Import Qln QUa Q1T.
Definition covers_list_region (regions:word 64->N->Prop)(b:word 64)(len:N):=
exists base size,regions base size /\w2n base<=w2n b /\w2n b+len<=w2n base+size.
Definition resident_account_list {F}(s:state 64 F)regions ad off width:=
exists l data n cap,gas_cell s ad off=Word l /\vector_words s l data n cap /\n<=cap /\0<cap /\0<width /\
w2n ad+40<=w2n l /\w2n l+24<=w2n data /\w2n data+cap*width<=w2n heap_limit /\covers_list_region regions l 24 /\covers_list_region regions data(cap*width).
Definition resident_account_lists {F}(s:state 64 F)regions ad:=
resident_account_list s regions ad 16 40 /\resident_account_list s regions ad 24 16 /\resident_account_list s regions ad 32 24.
Lemma resident_list_at_use {F}(s:state 64 F)regions ad off width l hp frame:
resident_account_list s regions ad off width ->gas_cell s ad off=Word l ->owned_below frame hp ->
(forall x,cells frame x ->forall base size,regions base size ->Qo9.outside_bytes x base size) ->
exists data n cap,w2n l+24<=w2n data /\builder_list_layout s l data hp n cap width frame.
Proof.
intros(l' & data & n & cap & Slot & Words & Used & Cap & Width & Order & Before & Span & (h & k & Head & Hl & Hh) & (b & len & Buf & Bl & Bh)) Local Bound Away.
rewrite Local in Slot;injection Slot as <-.
exists data,n,cap;split;[exact Before|split;[exact Words|split;[exact Used|split;[exact Cap|split;[exact Width|split;[exact Span|]]]]]].
intros x Own;split;[exact(Bound x Own)|split].
- destruct(Away x Own b len Buf);unfold Qo9.outside_bytes;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset in Eq by(pose proof(w2n_lt data);lia);
destruct(Away x Own h k Head);lia.
Qed.
Lemma newly_resident_field {F}(s:state 64 F)out regions ad off l data cap width:
w2n ad+40<=w2n l ->installed_builder_list s out ad off l data cap width ->covers_list_region regions l 24 ->
covers_list_region regions data(cap*width) ->resident_account_list s regions ad off width.
Proof.
intros Order ((_ & Field & Header) & Words & Used & Cap & Width & Before & SepH & SepD) H D.
exists l,data,0,cap;exact(conj Field(conj Words(conj Used(conj Cap(conj Width(conj Order(conj Before(conj(proj2 SepD)(conj H D))))))))).
Qed.
Theorem account_region_owns_resident_lists {F}(s:state 64 F)out ad t1 t2 l1 l2 l3 d1 d2 d3 stop segments residents:
fresh_builder_account s out ad t1 t2 l1 l2 l3 d1 d2 d3 stop ->
w2n ad+40<=w2n l1 ->w2n l1+24<=w2n d1 ->w2n d1+160<=w2n l2 ->w2n l2+24<=w2n d2 ->
w2n d2+64<=w2n l3 ->w2n l3+24<=w2n d3 ->w2n d3+48<=w2n stop ->
framed_builder_value s (with_builder_region segments ad stop)(fun u=>resident_account_lists u(with_builder_region residents ad stop))ad.
Proof.
intros(_ & _ & Bal & Nonce & Code) Before L1 D1 L2 D2 L3 D3 u Same.
assert(Frame:forall a,w2n ad<=w2n a ->w2n a+8<=w2n stop ->memory u a=memory s a).
{ intros a Low High;apply(Same ad (w2n stop-w2n ad) a (or_intror(conj eq_refl eq_refl)));unfold contained_word;lia. }
assert(Cover:forall b len,w2n ad<=w2n b ->w2n b+len<=w2n stop ->covers_list_region(with_builder_region residents ad stop)b len).
{ intros;exists ad,(w2n stop-w2n ad);split;[right;auto|lia]. }
split;[|split].
- apply(newly_resident_field u out _ ad 16 l1 d1 4 40);[lia|exact(published_list_region s u out ad 16 l1 d1 4 40 stop Bal ltac:(lia) Before ltac:(lia) Frame)|apply Cover;lia|apply Cover;lia].
- apply(newly_resident_field u out _ ad 24 l2 d2 4 16);[lia|exact(published_list_region s u out ad 24 l2 d2 4 16 stop Nonce ltac:(lia) ltac:(lia) ltac:(lia) Frame)|apply Cover;lia|apply Cover;lia].
- apply(newly_resident_field u out _ ad 32 l3 d3 2 24);[lia|exact(published_list_region s u out ad 32 l3 d3 2 24 stop Code ltac:(lia) ltac:(lia) ltac:(lia) Frame)|apply Cover;lia|apply Cover;lia].
Qed.

Lemma resident_lists_extend {F}(s:state 64 F)regions ad lo hi:
resident_account_lists s regions ad ->resident_account_lists s(with_builder_region regions lo hi)ad.
Proof.
intros(B & N & C);assert(Extend:forall off width,resident_account_list s regions ad off width ->
resident_account_list s(with_builder_region regions lo hi)ad off width).
{ intros off width(l & d & n & cap & Slot & W & Used & Cap & Width & Order & Before & Span & (b & k & Head & L & R) & (b' & k' & Buf & L' & R')).
exists l,d,n,cap;split;[exact Slot|split;[exact W|split;[exact Used|split;[exact Cap|split;[exact Width|split;[exact Order|split;[exact Before|split;[exact Span|split]]]]]]]].
- exists b,k;split;[left;exact Head|auto].
- exists b',k';split;[left;exact Buf|auto]. }
split;[apply Extend;exact B|split;apply Extend;assumption].
Qed.
Lemma resident_builder_index_extend {F}(s:state 64 F)hp tab segments regions lo hi:
builder_index s hp tab 20 24 segments(fun u=>resident_account_lists u regions) ->
builder_index s hp tab 20 24 segments(fun u=>resident_account_lists u(with_builder_region regions lo hi)).
Proof.
intros[Empty|(Layout & Values)];[left;exact Empty|right;split;[exact Layout|]].
refine(terminal_table_mono s tab _ _ _ _ Values).
intros ptr Known u Same;apply resident_lists_extend;exact(Known u Same).
Qed.
End QkV.

Module Qtj.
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
Import QN QT QU Qaj QY QaU QaC QaI Qi9 Qa8 QhC.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qof QDD Qat QQ Qad Qae Qfo Qa9 QlJ QZ Qau QaB.
Import QH4 QaA.
Import QMh.
Import QMs QaG Qfq.
Import Qo9 Qtf.
Import QKI Qo4 Qf3.
Import Qzj QaC Qaj QY.
Import Qqw QJi QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qga QaJ Qbw Qb9 QaD Qfo QZ.
Import QLP QcN.
Import QLj QJA QNa.

Import Q5x Qq5.
Import Qjb Qtw QOA Qaa Qqo Qd0 Qah.
Local Opaque guestAst.
Import Qt3 QJA QJi Qam.
Import Qva QRs.
Import Qln QUa Q1T.
Import QkV.
Inductive account_list_kind := BalanceList | NonceList | CodeList.
Definition account_list_offset kind:N:=match kind with BalanceList=>16|NonceList=>24|CodeList=>32 end.
Definition account_list_width kind:N:=match kind with BalanceList=>40|NonceList=>16|CodeList=>24 end.
Definition account_list_segments (l data:word 64) bytes (b:word 64) len:=
(b=l /\len=24) \/(b=data /\len=bytes).
Definition initial_list_segments (l1 l2 l3 d1 d2 d3:word 64) kind:=match kind with
|BalanceList=>account_list_segments l1 d1 160|NonceList=>account_list_segments l2 d2 64|CodeList=>account_list_segments l3 d3 48 end.
Theorem installed_private_list {F}(s:state 64 F)out ad off l data cap width:
w2n ad+40<=w2n l ->installed_builder_list s out ad off l data cap width ->
resident_account_list s(account_list_segments l data(cap*width))ad off width.
Proof.
intros O L;apply(newly_resident_field s out _ ad off l data cap width O L).
- exists l,24;split;[left;auto|lia].
- exists data,(cap*width);split;[right;auto|lia].
Qed.
Theorem fresh_private_account_lists {F}(s:state 64 F)out ad t1 t2 l1 l2 l3 d1 d2 d3 stop:
fresh_builder_account s out ad t1 t2 l1 l2 l3 d1 d2 d3 stop ->
w2n ad+40<=w2n l1 ->w2n l1+24<=w2n d1 ->w2n d1+160<=w2n l2 ->w2n l2+24<=w2n d2 ->
w2n d2+64<=w2n l3 ->w2n l3+24<=w2n d3 ->w2n d3+48<=w2n stop ->
let regions:=initial_list_segments l1 l2 l3 d1 d2 d3 in
(forall k,resident_account_list s(regions k)ad(account_list_offset k)(account_list_width k)) /\
(forall k b len,regions k b len ->w2n ad+40<=w2n b /\w2n b+len<=w2n stop) /\
forall k j,k<>j ->forall b len q size,regions k b len ->regions j q size ->segment_apart b len q size.
Proof.
intros(_ & _ & Bal & Nonce & Code) Before L1 D1 L2 D2 L3 End regions;split.
- intros [];[apply(installed_private_list s out ad 16 l1 d1 4 40)|apply(installed_private_list s out ad 24 l2 d2 4 16)|apply(installed_private_list s out ad 32 l3 d3 2 24)];try lia;assumption.
- split.
+ intros [] b len [(-> & ->)|(-> & ->)];lia.
+ intros [] [] Distinct b len q size [(-> & ->)|(-> & ->)] [(-> & ->)|(-> & ->)];try contradiction;unfold segment_apart;lia.
Qed.
End Qtj.

Module QabJ.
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
Import QN QT QU Qaj QY QaU QaC QaI Qi9 Qa8 QhC.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qof QDD Qat QQ Qad Qae Qfo Qa9 QlJ QZ Qau QaB.
Import QH4 QaA.
Import QMh.
Import QMs QaG Qfq.
Import Qo9 Qtf.
Import QKI Qo4 Qf3.
Import Qzj QaC Qaj QY.
Import Qqw QJi QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qga QaJ Qbw Qb9 QaD Qfo QZ.
Import QLP QcN.
Import QLj QJA QNa.

Import Q5x Qq5.
Import Qjb Qtw QOA Qaa Qqo Qd0 Qah.
Local Opaque guestAst.
Import Qt3 QJA QJi Qam.
Import Qva QRs.
Import Qln QUa Q1T.
Import QkV Qtj.
Definition account_list_reads (ad:word 64) k (zones:word 64->N->Prop) (a:word 64):=
a=(ad+n2w(account_list_offset k))%w \/ exists b len,zones b len /\contained_word b len a.
Lemma resident_list_reads_frame {F}(s t:state 64 F)zones ad k:
resident_account_list s zones ad(account_list_offset k)(account_list_width k) ->
(forall a,account_list_reads ad k zones a ->memory t a=memory s a) ->
resident_account_list t zones ad(account_list_offset k)(account_list_width k).
Proof.
intros(l & data & n & cap & Field & Words & Used & Cap & Width & Order & Before & Span & Head & Buf) Same.
assert(Pub:holds(published_builder_list ad(account_list_offset k)l data n cap)(memory s)).
{ split;[|exact(conj Field Words)].
intros x Own (i & Off & Eq);change(x=(ad+n2w(account_list_offset k))%w)in Own;subst x;apply(f_equal w2n)in Eq.
assert(Small:account_list_offset k<=32)by(destruct k;cbn;lia).
assert(B:i<=16)by(destruct Off as[<-|[<-|[<-|[]]]];lia).
rewrite(frame_slot_offset ad (account_list_offset k)),(frame_slot_offset l i) in Eq by(pose proof(w2n_lt data);lia);lia. }
assert(Post:holds(published_builder_list ad(account_list_offset k)l data n cap)(memory t)).
{ apply(holds_local _ (memory s)(memory t));[|exact Pub].
intros x [F0|(i & Off & ->)];apply Same;[left;exact F0|right].
destruct Head as(b & len & R & Low & High);exists b,len;split;[exact R|unfold contained_word].
assert(B:i<=16)by(destruct Off as[<-|[<-|[<-|[]]]];lia).
rewrite frame_slot_offset by(pose proof(w2n_lt data);lia);lia. }
destruct Post as(_ & Fld & Hdr);exists l,data,n,cap;exact(conj Fld(conj Hdr(conj Used(conj Cap(conj Width(conj Order(conj Before(conj Span(conj Head Buf))))))))).
Qed.
End QabJ.

Module Qk1.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import Qas.
Import Qbd QbU QiX Qdi QaX Qb8.
Import alignment.
Import QAe.
Import QE6 QbN.
Import QdE Qd3.
Import Qam.
Definition buffer_block_regions bs pl rows n log bo arr (buf:word 64):=
withdrawal_block_regions bs pl rows n log bo arr buf (buf+n2w 64)%w.
Lemma buffer_region_contained bs pl rows n log bo arr builder hp buf:
w2n (builder:word 64)<=w2n buf ->w2n buf+64<=w2n hp ->
forall b len,buffer_block_regions bs pl rows n log bo arr buf b len ->
(exists base size,withdrawal_block_regions bs pl rows n log bo arr builder hp base size /\
w2n base<=w2n b /\ w2n b+len<=w2n base+size /\ 24<=len) \/
withdrawal_block_regions bs pl rows n log bo arr builder hp b len.
Proof.
intros Low End b len [B|[P|[R|[J|[(-> & ->)|Cell]]]]];try solve[right;unfold withdrawal_block_regions;tauto].
left;exists builder,(w2n hp-w2n builder);split;[unfold withdrawal_block_regions;cbn[builder_base builder_end];tauto|].
cbn[builder_base builder_end];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma compact_block_group {F}(s:state 64 F)bs pl rows n log bo arr builder hp buf members:
w2n builder<=w2n buf ->w2n buf+64<=w2n hp ->
instance_group s hp(withdrawal_block_regions bs pl rows n log bo arr builder hp)members ->
instance_group s hp(buffer_block_regions bs pl rows n log bo arr buf)members.
Proof.
intros Low End (Live & Peers);split;[|exact Peers].
intros r In;destruct(Live r In)as(Ready & Frame);split;[exact Ready|].
intros b len c k Own Seg;destruct(buffer_region_contained bs pl rows n log bo arr builder hp buf Low End b len Own)
as[(base & size & Cover & L & R & _)|Same];[|exact(Frame b len c k Same Seg)].
pose proof(Frame base size c k Cover Seg)as Away;unfold segment_apart in *;lia.
Qed.
End Qk1.

Module QazT.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Qar QaX QWQ QcT Qbj Qam QZ.
Open Scope N_scope.

Lemma group_member_source_view {F}(s:state 64 F)hp r:
instance_ready s hp r ->source_view (table_address r)(table_bytes r)(instance_segments r)s.
Proof.
intros R.
assert(Head:instance_segments r(table_address r)88)by(left;auto).
pose proof(proj2(instance_span s hp r _ _ R Head))as Room.
destruct R as(Base & Width & Wide & Min & Al & An & Ao & End & [E|P]).
- destruct E as(Layout & Header & Empty).
destruct Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Count & _).
apply(empty_source_view s (table_address r)(table_bytes r)(instance_segments r));[pose proof(w2n_lt hp);lia|exact Count|].
exists(table_address r),88;split;[exact Head|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- destruct P as(pos & next & Live & Range & Twice).
eapply(allocated_source_view s (table_address r) _ _ _ (table_bytes r) (table_stride r) (table_lanes r) _ pos next _ Live (proj2 Range) Al eq_refl).
intros b len a Seg In;exists b,len;exact(conj Seg In).
Qed.
End QazT.

Module QuJ.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QazT Qar QeS QcT QjQ QiN QaX Qam QQ QG QJ Qaf Qaa Qac Qab QU Qae Qad QT QN.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Section Union.
Context {F:Type}(initial start:state 64 F)(hp:word 64)(owns:word 64->N->Prop)(pre:list table_instance)
(dst:table_instance)(post:list table_instance)(src:table_instance).
Hypothesis M:mapped initial.
Hypothesis Root:reached QG.entry_call initial union_body start.
Hypothesis Src:has_word start(strlit "src")(table_address src).
Hypothesis Dst:has_word start(strlit "dst")(table_address dst).
Hypothesis Peer:List.In src(pre++post).
Hypothesis Width:table_bytes src=table_bytes dst.
Hypothesis Unique:List.NoDup(map table_address(pre++dst::post)).
Hypothesis Bounds:forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp.

Definition group_union_state (s:state 64 F):=exists h a,
heap_ptr_at s h /\aligned 3 h /\w2n hp<=w2n h<=w2n heap_limit /\
instance_group s h owns(pre++replace_arrays dst a::post) /\
forall b n x,other_segments owns(pre++post)b n ->contained_word b n x ->memory s x=memory start x.
Lemma group_union_setter s t rv:reached union_body start setter s ->
evaluate(setter,s)=(Some(panSem.Return rv),t) ->group_union_state(state_frame s) ->group_union_state(state_frame t).
Proof.
intros At Run (h & a & H & A & (Low & Hi) & Group & Same).
change(instance_group s h owns(pre++replace_arrays dst a::post))in Group.
assert(Inside:List.In src(pre++replace_arrays dst a::post)).
{ apply in_app_or in Peer as[L|R];apply in_or_app;[left;exact L|right;right;exact R]. }
pose proof(proj1(proj1 Group src Inside))as Ready.
pose proof(group_member_source_view s h src Ready s eq_refl ltac:(reflexivity))as Rows.
destruct(classified_union_operands initial start s (table_address src)(table_address dst) _ (proj1 M) Root Src Dst At Rows)
as(key & value & T & K & V & Fit & Query).
assert(ND:List.NoDup(map table_address(pre++replace_arrays dst a::post)))by(rewrite map_app in Unique|-*;exact Unique).
destruct(set_group_member s t h owns pre (replace_arrays dst a)post key value rv Group ND
ltac:(intros b n O;specialize(Bounds b n O);lia)
ltac:(change(table_bytes(replace_arrays dst a))with(table_bytes dst);rewrite <-Width;
intros x Q;destruct(Query x Q)as(b & n & Seg & Cell);exists b,n;split;[right;exists src;auto|exact Cell])
ltac:(change(table_bytes(replace_arrays dst a))with(table_bytes dst);rewrite <-Width;exact Fit)
H A Hi (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root At)) T K V Run)as(stop & new & P & Al & Span & Kept & Keep).
exists stop,new;split;[exact P|split;[exact Al|split;[lia|split;[exact Kept|]]]].
intros b n x O In;change(memory t x=memory start x);rewrite(Keep b n x O In);exact(Same b n x O In).
Qed.
Theorem group_union_returns t rv:
heap_ptr_at start hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->instance_group start hp owns(pre++dst::post) ->
evaluate(union_body,start)=(Some(panSem.Return rv),t) ->group_union_state t.
Proof.
intros H A Hi G Run;apply(union_iteration_return start group_union_state (path_code _ _ (proj1 M) _ _ Root) group_union_setter t rv Run).
exists hp,(table_arrays_at dst);split;[exact H|split;[exact A|split;[lia|split;[destruct dst;exact G|intros;reflexivity]]]].
Qed.
End Union.
End QuJ.

Module QarG.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QuJ QeS Qar Qbj QaX Qam QaD Qad QZ QbU Qbd QaS Qa2 Qb8 Qbe QaJ Qa3 Qrj QbN QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcO Qnm.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import QfF Qcr.
Definition active_record_cells (bs tx:word 64)(members:list table_instance)(x:word 64):=
contained_word bs 80 x \/contained_word tx 72 x \/exists r b len,List.In r members /\instance_segments r b len /\contained_word b len x.
Lemma active_sparse_frame {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next:
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->heap_ptr_at en hp ->
heap_ptr_at last next ->aligned 3 next ->w2n hp<=w2n next<=w2n heap_limit ->
FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->
FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs last=memaddrs en ->be last=be en ->
(forall old fresh,List.Forall2(represents_block_row en bs) (block_rows++[account_index_table]) old -> List.Forall2(represents_block_row en tx) tx_rows fresh ->
instance_group en hp (plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
forall x,active_record_cells bs tx (old++fresh)x ->memory last x=memory en x) ->
active_block_transaction_tables last bs pl rows n bo arr tx log builder.
Proof.
intros (h & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds) Hp H Align Span G T Dom Byte Old.
unfold heap_ptr_at in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
specialize(Old old fresh Block Tx Gr).
exists next,old,fresh;split;[exact H|split;[exact Align|split;[lia|split;[exact BsFit|split;[lia|]]]]].
split;[rewrite G;exact Bs|split;[rewrite T;exact Ts|]].
split.
- apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x In;apply Old;left;exact In]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x In;apply Old;right;left;exact In]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split;[exact Unique|split;[|intros b len O;specialize(Bounds b len O);lia]].
apply(group_data_frame en last hp next _ _ Gr (proj1 Span) Dom Byte).
intros r b len a R Sg Cell;apply Old;right;right;exists r,b,len;auto.
Qed.
End QarG.

Module QGi.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qie Qid Qcy QN QT QJ Qaf Qax QzK QU Qaa QY Qbc.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_merge_tx_into_block).
Import asm.
Import QbcW QO1 QaD Qyg Qaj Qbq.
Definition withdrawal_empty_outer {F}(s:state 64 F):=exists ts tab,FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) /\
leaf_table_slot s ts 32 tab /\gas_cell s tab 24=Word(n2w 0).


Definition field_load name off:exp 64:=panLang.Load One(panLang.Op asm.Add[Var Global(strlit name);panLang.Const(n2w off)]).
Lemma field_load_value {F}(s:state 64 F)name base off tab:
FLOOKUP(globals s)(strlit name)=Some(ValWord base) ->leaf_table_slot s base off tab ->eval s(field_load name off)=Some(ValWord tab).
Proof. intros G(D & V);cbn[field_load eval extra.OPT_MMAP];rewrite G;change(mem_load One (base+(n2w off+n2w 0))%w (memaddrs s)(memory s)(structs s)=Some(ValWord tab));rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f];destruct(classical_dec _)as[Yes|No];[unfold gas_cell in V;now rewrite V|contradiction]. Qed.
Definition outer_stage:=Dec(strlit "outer")One(field_load "ts" 32)
(Dec(strlit "bouter")One(field_load "bs" 32) after_outer).
Definition outer_lookup_site(p:prog 64):=match p with
|DecCall _ _ f [Var Local k;_] _=>bool_decide(f=strlit "htab_get" /\k=strlit "bouter")
|panLang.Call _ f [Var Local k;_]=>bool_decide(f=strlit "htab_union_into" /\k=strlit "binner")
|_=>false end.


Section Selected.
Variable site:prog 64.
Hypothesis selected:outer_lookup_site site=true.






End Selected.
End QGi.

Module QbkJ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qie Qid Qcy QN QT QJ Qaf Qax QzK QU Qaa QY Qbc.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_merge_tx_into_block).
Import asm.
Import QbcW QO1 QaD Qyg Qaj Qbq.
Import QGi Qbs Qah Qbb.
Definition storage_declaration(p:prog 64):=match p with
|Dec k _ (panLang.Load _ (panLang.Op asm.Add[Var Global g;panLang.Const off])) _=>bool_decide(k=strlit "outer" /\g=strlit "ts" /\off=n2w 32)
|_=>false end.
Example storage_decl_checks:
forallb(excluded_entry storage_declaration merge_helper)(functions guestAst)=true /\
excludes_site storage_declaration merge_helper (Dec(strlit "bouter") One(field_load "bs" 32) after_outer)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma reached_outer_prefix {F}(s dest:state 64 F)p q:reached(Seq p q)s outer_stage dest ->
code s=guest_table ->excludes_site storage_declaration merge_helper p=true ->exists t,
evaluate(p,s)=(None,t) /\reached(Seq p q)s q t /\reached q t outer_stage dest.
Proof.
intros R C Closed;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(part & t & E & Rest)];[discriminate Bad|].
inversion E;subst.
- pose proof(excluded_reach _ _ (proj1 storage_decl_checks) _ _ _ _ C Closed Rest)as Bad;discriminate Bad.
- exists t;split;[assumption|split;[eapply reached_child;[apply reached_root|exact E]|exact Rest]].
Qed.
End QbkJ.

Module QR5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qie Qid Qcy QN QT QJ Qaf Qax QzK QU Qaa QY Qbc.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_merge_tx_into_block).
Import asm.
Import QbcW QO1 QaD Qyg Qaj Qbq.
Import QbkJ QGi QeX Qdj Qau Qbl QcA.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation setter:=(function_body guestFn_htab_set).




Import QaU QaA QZ Qac.
Lemma empty_outer_tail_frame {F}(s t:state 64 F)rv:withdrawal_empty_outer s ->evaluate(outer_stage,s)=(Some(panSem.Return rv),t) ->state_frame t=state_frame s.
Proof.
intros(ts & tab & Ts & Slot & Count) Run;unfold outer_stage in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & A & ->);rewrite(field_load_value _ "ts" ts 32 tab Ts Slot)in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ A)as(b & u1 & _ & B & ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(cap & u2 & LoadedValue & D & ->).
lazymatch type of LoadedValue with eval ?st _=_=>assert(Outer:has_word st(strlit "outer")tab)by(unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)end.
cbn[eval extra.OPT_MMAP]in LoadedValue;rewrite Outer in LoadedValue.
lazymatch type of Outer with has_word ?st _ _=>change(mem_load One (tab+(n2w 24+n2w 0))%w (memaddrs st)(memory st)(structs st)=Some cap)in LoadedValue end.
rewrite(proj1 WORD_ADD_0)in LoadedValue;cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue].
unfold gas_cell in Count;cbn[set_var set_locals memory]in LoadedValue;rewrite Count in LoadedValue;injection LoadedValue as <-.
destruct(returned_decl _ _ _ _ _ _ _ D)as(ix & last & [= <-] & Loop & ->).
rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite fix_clock_evaluate in Loop.
rewrite(evaluate_eqn(While _ _))in Loop;cbn[evaluate_body eval set_var set_locals locals]in Loop;rewrite !FLOOKUP_UPDATE in Loop.
cbn [negb] in Loop;rewrite evaluate_eqn in Loop;injection Loop as _ <-;reflexivity.
Qed.
End QR5.

Module Qb24.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qax5 Qfl Qyg Qbj QT QU QQ QG Qad Qae Qcr Qar Qam QaG QaJ.
Open Scope N_scope.
Theorem withdrawal_set_frames_owned {F}(s t:state 64 F)bo arr idx w dest key val ret hp a d e (owns:word 64->N->Prop):
mapped s ->withdrawal_tables s bo arr idx w ->heap_ptr_at s hp ->
instance_group s hp owns(withdrawal_table_list w a d e) ->
(forall b n,withdrawal_owned w bo arr b n ->owns b n) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop a' d' e',heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
instance_group t stop owns(withdrawal_table_list w a' d' e') /\
(forall b n cell,owns b n ->contained_word b n cell ->memory t cell=memory s cell).
Proof.
intros M State Hp Group RowIncluded Bounds Select Low Before T K V Run.
destruct State as(old & aa & dd & ee & P & Al & Fit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bgap & Bt & Lr & Lw & Ls & _).
unfold heap_ptr_at in P;rewrite Hp in P;injection P as <-.
pose proof(withdrawal_key_segment w bo arr key Low Before)as Query.
assert(Span:w2n key+20<=dimword 64)by(pose proof(w2n_lt(w_bs w));lia).
assert(Work:forall target others,target=address_table dest a \/target=address_table dest d \/target=address_table dest e ->
(forall q,List.In q others ->table_address target<>table_address q) ->
(forall q,List.In q(target::others) ->List.In q(withdrawal_table_list w a d e)) ->
exists stop new,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
instance_group t stop owns(replace_arrays target new::others) /\(forall b n cell,owns b n ->contained_word b n cell ->memory t cell=memory s cell)).
{ intros target others Which Diff Included.
assert(Group':instance_group s hp owns(target::others))by(exact(same_table_members _ _ _ _ _ Included Group)).
assert(Addr:table_address target=dest)by(destruct Which as[->|[->| ->]];reflexivity).
assert(Bytes:table_bytes target=20)by(destruct Which as[->|[->| ->]];reflexivity).
destruct(insert_in_table_group s t hp owns target others key val ret Group' Diff Bounds
ltac:(rewrite Bytes;intros cell Read;destruct(Query cell Read)as(b & n & O & C);exists b,n;split;[left;exact(RowIncluded _ _ O)|exact C])
ltac:(rewrite Bytes;exact Span) Hp Al Fit M ltac:(rewrite Addr;exact T) K V Run)
as(stop & new & H & A & R & Gr & Frame);exists stop,new;split;[exact H|split;[exact A|split;[exact R|split;[exact Gr|]]]].
intros b n cell Owned C;apply(Frame b n cell);[left;exact Owned|exact C]. }
Ltac withdrawal_suffix_diff:=intros q [<-|[<-|[]]] Eq;apply(f_equal w2n)in Eq;cbn[address_table table_address]in Eq;lia.
Ltac suffix_members:=intros q;cbn[withdrawal_table_list List.In];tauto.
destruct Select as[->|[->| ->]].
- destruct(Work (address_table(w_bt w)a)[address_table(w_rd w)d;address_table(w_wr w)e](or_introl eq_refl)ltac:(withdrawal_suffix_diff)ltac:(suffix_members))as(stop & new & H & A & Span' & G & W).
exists stop,new,d,e;auto 8.
- destruct(Work (address_table(w_rd w)d)[address_table(w_bt w)a;address_table(w_wr w)e](or_intror(or_introl eq_refl))ltac:(withdrawal_suffix_diff)ltac:(suffix_members))as(stop & new & H & A & Span' & G & W).
exists stop,a,new,e;split;[exact H|split;[exact A|split;[exact Span'|split;[|exact W]]]];eapply same_table_members;[|exact G];suffix_members.
- destruct(Work (address_table(w_wr w)e)[address_table(w_bt w)a;address_table(w_rd w)d](or_intror(or_intror eq_refl))ltac:(withdrawal_suffix_diff)ltac:(suffix_members))as(stop & new & H & A & Span' & G & W).
exists stop,a,d,new;split;[exact H|split;[exact A|split;[exact Span'|split;[|exact W]]]];eapply same_table_members;[|exact G];suffix_members.
Qed.
End Qb24.

Module QafY.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import QaH Qar QaX Qeh QcF QcV QaD QY QZ.
Open Scope N_scope.

Lemma contents_identify_arrays {F}(s:state 64 F) h1 h2 tab key1 key2 stride1 stride2 a1 a2:
reusable_table_contents s h1 tab key1 stride1 a1 ->reusable_table_contents s h2 tab key2 stride2 a2 ->a1=a2.
Proof.
destruct a1 as[k1 n1 o1 half1],a2 as[k2 n2 o2 half2].
intros(_ & _ & _ & _ & E1 & pos1 & next1 & live1 & slots1 & L1 & H1 & _)
(_ & _ & _ & _ & E2 & pos2 & next2 & live2 & slots2 & L2 & H2 & _).
cbn[array_capacity array_keys array_nodes array_order array_half] in *.
destruct L1 as(_ & _ & _ & _ & _ & _ & _ & (_ & K1) & (_ & N1) & _ & (_ & O1)).
destruct L2 as(_ & _ & _ & _ & _ & _ & _ & (_ & K2) & (_ & N2) & _ & (_ & O2)).
pose proof(proj2(H1 80 _ (or_intror(or_intror(or_introl eq_refl)))))as C1.
pose proof(proj2(H2 80 _ (or_intror(or_intror(or_introl eq_refl)))))as C2.
rewrite C1 in C2;injection C2 as Eq.
change ((2*half1) mod dimword 64=(2*half2) mod dimword 64)in Eq.
change(w2n o1+(2*half1+1)*8<=w2n h1)in E1;change(w2n o2+(2*half2+1)*8<=w2n h2)in E2.
rewrite !N.mod_small in Eq by(first [pose proof(w2n_lt h1);lia|pose proof(w2n_lt h2);lia]).
assert(half1=half2)by lia;congruence.
Qed.
End QafY.

Module QcPI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QawT Qi1 Qb4 QaE Qe3 QSP QaJ QaS Qdi Qbj Qdn QWk QaD QY QaX Qar Qeh QaH QafY Qae QaG Qap.
Open Scope N_scope.
Lemma initial_withdrawal_suffix_group {F}(s:state 64 F)buf log bs bt bo arr ts hp:
owned_block_read_layout s ts bs bt(journal_output_regions buf log bo arr) ->
w2n buf+64<=w2n log ->w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n ts ->
w2n(heap_next ts(n2w 72))=w2n ts+72 ->records_in_order s ts(heap_next ts(n2w 72))hp tx_rows ->
exists rd wr storage a d e,leaf_table_slot s ts 8 rd /\leaf_table_slot s ts 16 wr /\leaf_table_slot s ts 32 storage /\
w2n ts+72<=w2n rd /\w2n rd+88<=w2n wr /\w2n wr+88<=w2n storage /\w2n storage+88<=w2n hp /\
exists suffix, w2n wr+88<=w2n suffix /\w2n suffix<=w2n storage /\
(forall row,List.In row(List.tl(List.tl tx_rows)) ->exists tab,leaf_table_slot s ts(record_offset row)tab /\w2n suffix<=w2n tab /\w2n tab+88<=w2n hp /\gas_cell s tab 24=Word(n2w 0)) /\
instance_group s hp(fun b n=>withdrawal_regions buf log bs bo arr ts storage b n \/ (b=suffix /\n=w2n hp-w2n suffix))[address_table bt a;address_table rd d;address_table wr e].
Proof.
intros Block Key Log Out Buf Step Rows.
destruct(initial_withdrawal_group s buf log bs bt bo arr ts hp Block Key Log Out Buf Step Rows)as(rd & wr & storage & a & d & e & Read & Write & Slot & Lr & Lw & Ls & End & (Items & Pairs)).
pose proof Block as(_ & _ & Floor & OldGap & OldEnd & _).
change(w2n sponge_frontier)with 2701132496 in Floor.
destruct Rows as(rd' & endr & Rlo & (Rslot & Rsize & Rt) & Rtop & wr' & endw & Wlo & (Wslot & Wsize & Wt) & Wtop & More).
destruct Read as(Rdom & Rword);destruct Write as(Wdom & Wword).
destruct Rslot as(_ & RA);destruct Wslot as(_ & WA).
change(gas_cell s ts 8=Word rd')in RA;change(gas_cell s ts 16=Word wr')in WA.
rewrite Rword in RA;injection RA as <-;rewrite Wword in WA;injection WA as <-.
assert(Span:forall tab h rr aa aa',instance_ready s h(address_table tab aa') ->instance_ready s hp(address_table tab aa) ->instance_segments(address_table tab aa)rr=instance_segments(address_table tab aa')rr).
{ intros tab h rr aa aa' (B1 & W1 & L1 & C1)(B2 & W2 & L2 & C2).
assert(Eq:aa=aa')by(eapply contents_identify_arrays;[apply fresh_contents_reusable;exact C2|apply fresh_contents_reusable;exact C1]).
now subst. }
destruct(block_address_instance _ _ _ _ _ Block)as(ab & BR & _).
destruct(initial_address_instance _ _ _ _ Rt ltac:(unfold sourceBase;lia))as(ar & RR & _).
destruct(initial_address_instance _ _ _ _ Wt ltac:(unfold sourceBase;lia))as(aw & WR & _).
assert(Later:forall row,List.In row(List.tl(List.tl tx_rows)) ->exists tab,leaf_table_slot s ts(record_offset row)tab /\w2n endw<=w2n tab /\w2n tab+88<=w2n hp /\gas_cell s tab 24=Word(n2w 0)).
{ intros row In;destruct(ordered_row_member _ _ _ _ _ row In More)as(tab & end_ & Lo & (Place & Size & ks & ns & ord & half & Layout & _) & Hi).
destruct Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Count) & _);exists tab;split;[exact Place|split;[exact Lo|split;[lia|exact Count]]]. }
assert(Suf:w2n endw<=w2n storage).
{ set(row:=Build_record_table 32 20 24 8).
destruct(Later row ltac:(unfold row;cbn[tx_rows List.tl List.In];tauto))as(x & (_ & X) & Le & _).
change(gas_cell s ts 32=Word x)in X;rewrite(proj2 Slot)in X;injection X as <-;exact Le. }
exists rd,wr,storage,a,d,e;split;[exact(conj Rdom Rword)|split;[exact(conj Wdom Wword)|split;[exact Slot|split;[exact Lr|split;[exact Lw|split;[exact Ls|split;[exact End|]]]]]]].
exists endw;split;[lia|split;[exact Suf|split;[exact Later|]]].
split;[|exact Pairs];intros q In;destruct(Items q In)as(Ready & Apart).
split;[exact Ready|intros b n c k [Owned|(-> & ->)] Seg;[exact(Apart _ _ _ _ Owned Seg)|right]].
destruct In as[<-|[<-|[<-|[]]]];
first[rewrite(Span _ _ _ _ _ BR Ready)in Seg;pose proof(instance_span _ _ _ _ _ BR Seg);lia
|rewrite(Span _ _ _ _ _ RR Ready)in Seg;pose proof(instance_span _ _ _ _ _ RR Seg);lia
|rewrite(Span _ _ _ _ _ WR Ready)in Seg;pose proof(instance_span _ _ _ _ _ WR Seg);lia].
Qed.
End QcPI.

Module QcaW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QawT Qi1 Qb4 QaE Qe3 QSP QaJ QaS Qdi Qbj Qdn QWk QaD QY QaX Qar Qeh QaH QafY Qae QaG Qap.
Open Scope N_scope.
Import QcPI Qyg QcB QG QQ QN QJ Qai QXZ Qaze Qad QaO QiX Qbv.
Lemma initialized_withdrawal_suffix {F}(start s t:state 64 F)lower bo arr idx:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start QcB.fresh_tx_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock s ->
evaluate(QcB.fresh_tx_call,s)=(None,t) ->journal_output_state s bo arr idx ->
exists hp buf log bs bt ts,FLOOKUP(globals s)sk_key=Some(ValWord buf) /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\leaf_table_slot t bs 72 bt /\FLOOKUP(globals t)(strlit "ts")=Some(ValWord ts) /\heap_ptr_at t hp /\
exists rd wr storage a d e,leaf_table_slot t ts 8 rd /\leaf_table_slot t ts 16 wr /\leaf_table_slot t ts 32 storage /\
w2n ts+72<=w2n rd /\w2n rd+88<=w2n wr /\w2n wr+88<=w2n storage /\w2n storage+88<=w2n hp /\
exists suffix, w2n wr+88<=w2n suffix /\w2n suffix<=w2n storage /\
(forall row,List.In row(List.tl(List.tl tx_rows)) ->exists tab,leaf_table_slot t ts(record_offset row)tab /\w2n suffix<=w2n tab /\w2n tab+88<=w2n hp /\gas_cell t tab 24=Word(n2w 0)) /\
instance_group t hp(fun b n=>withdrawal_regions buf log bs bo arr ts storage b n \/ (b=suffix /\n=w2n hp-w2n suffix))[address_table bt a;address_table rd d;address_table wr e].
Proof.
intros M B At U P Cut Run S;destruct S as(hp & buf & log & bs & bt & H & Sk & J & Cap & Low & Key & Past & Gap & Fields & Rows).
destruct(fresh_call_block_frame start s t lower M B At U P Cut Run)as(base & Ptr & Ts & Frame).
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(fresh_record_geometry start s t M B At Run)as(owner & stop & Lo & Step & Tx & Q & Al & Span & New).
rewrite Ts in Tx;injection Tx as <-.
pose proof(prefix_keeps_owned_block s t hp hp bs bt _ Frame(N.le_refl _)Rows)as Old.
destruct Fields as(_ & _ & (h & Ph & Fit & Hi) & _);rewrite H in Ph;injection Ph as <-.
exists stop,buf,log,bs,bt,hp;split;[exact Sk|split;[exact J|split;[exact(proj1 Old)|split;[exact(proj1(proj2 Old))|split;[exact Ts|split;[exact Q|]]]]]].
exact(initial_withdrawal_suffix_group t buf log bs bt bo arr hp stop Old Key Past Gap Fit Step New).
Qed.
End QcaW.

Module QaSy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qax5 Qfl Qyg Qbj QT QU QQ QG Qad Qae Qcr Qar Qam QaG QaJ.
Open Scope N_scope.
Import Qb24 QcaW QawT QaS QY QaD QZ.
Definition passive_withdrawal_rows {F}(s:state 64 F)tx (suffix stop:word 64):=forall row,List.In row(List.tl(List.tl tx_rows)) ->
exists tab,leaf_table_slot s tx(record_offset row)tab /\w2n suffix<=w2n tab /\w2n tab+88<=w2n(stop:word 64) /\gas_cell s tab 24=Word(n2w 0).
Definition passive_withdrawal_regions w bo arr (suffix stop:word 64) b n:=
withdrawal_owned w bo arr b n \/(b=suffix /\n=w2n stop-w2n suffix).
Definition passive_withdrawal_state {F}(s:state 64 F) w bo arr (suffix stop:word 64):=
w2n(w_ts w)+72<=w2n suffix /\88<=w2n suffix /\w2n suffix+88<=w2n stop /\passive_withdrawal_rows s(w_ts w)suffix stop /\
exists hp a d e,heap_ptr_at s hp /\w2n stop<=w2n hp /\
instance_group s hp(passive_withdrawal_regions w bo arr suffix stop)(withdrawal_table_list w a d e).
Lemma passive_rows_frame {F}(s t:state 64 F)w suffix stop:
passive_withdrawal_rows s(w_ts w)suffix stop ->w2n(w_ts w)+72<dimword 64 ->memaddrs t=memaddrs s ->
(forall b n cell,((b=w_ts w /\n=72) \/ (b=suffix /\n=w2n stop-w2n suffix)) ->contained_word b n cell ->memory t cell=memory s cell) ->
passive_withdrawal_rows t(w_ts w)suffix stop.
Proof.
intros Rows Fit Domain Frame row In;destruct(Rows row In)as(tab & (D & W) & Lo & Hi & Count).
assert(Off:record_offset row+8<=72)by(cbn[tx_rows List.tl List.In]in In;repeat destruct In as[<-|In];cbn[record_offset];lia).
assert(Ptr:gas_cell t(w_ts w)(record_offset row)=gas_cell s(w_ts w)(record_offset row)).
{ unfold gas_cell;apply(Frame(w_ts w)72);[left;auto|unfold contained_word;rewrite frame_slot_offset by lia;lia]. }
assert(C:gas_cell t tab 24=gas_cell s tab 24).
{ unfold gas_cell;apply(Frame suffix(w2n stop-w2n suffix));[right;auto|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt stop);lia);lia]. }
exists tab;split;[split;[rewrite Domain;exact D|now rewrite Ptr]|exact(conj Lo(conj Hi(eq_trans C Count)))].
Qed.
Theorem withdrawal_set_passive_rows {F}(s t:state 64 F)bo arr idx w suffix stop dest key val ret:
mapped s ->withdrawal_tables s bo arr idx w ->passive_withdrawal_state s w bo arr suffix stop ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->passive_withdrawal_state t w bo arr suffix stop.
Proof.
intros M State (Order & Low & Room & Rows & hp & a & d & e & H & Top & Group) Select L Bound T K V Run.
pose proof(withdrawal_set_bounds s bo arr idx w hp State H)as Size.
set(owns:=passive_withdrawal_regions w bo arr suffix stop)in *.
assert(Bounds:forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp)by(intros b n [Old|(-> & ->)];[exact(Size _ _ Old)|lia]).
destruct(withdrawal_set_frames_owned s t bo arr idx w dest key val ret hp a d e owns M State H Group ltac:(intros;left;assumption) Bounds Select L Bound T K V Run)
as(next & a' & d' & e' & N & Al & Span & G & Fm).
assert(End:w2n(w_ts w)+72<dimword 64).
{ destruct(Size (w_ts w) 72 ltac:(apply header_segment_owned;unfold header_segment;auto));pose proof(w2n_lt hp);lia. }
split;[exact Order|split;[exact Low|split;[exact Room|split;[|]]]].
- apply(passive_rows_frame s t w suffix stop Rows End (proj1(evaluate_invariants _ _ _ _ Run))).
intros b n x Sel C;apply(Fm b n x);[destruct Sel as[(-> & ->)|Suf];[left;apply header_segment_owned;unfold header_segment;auto|right;exact Suf]|exact C].
-
exists next,a',d',e';split;[exact N|split;[lia|exact G]].
Qed.
End QaSy.

Module QPR.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qie Qid Qcy QN QT QJ Qaf Qax QzK QU Qaa QY Qbc.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_merge_tx_into_block).
Import asm.
Import QbcW QO1 QaD Qyg Qaj Qbq.
Import QbkJ QGi QeX Qdj Qau Qbl QcA.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import QR5 QaSy QaJ QaS Qyg Qam QZ QaA Qau Qah.
Definition union_field_call off:=panLang.Call(Some(None,None))(strlit "htab_union_into")[field_load "bs" off;field_load "ts" off].
End QPR.

Module QG9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qie Qid Qcy QN QT QJ Qaf Qax QzK QU Qaa QY Qbc.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_merge_tx_into_block).
Import asm.
Import QbcW QO1 QaD Qyg Qaj Qbq.
Import QbkJ QGi QeX Qdj Qau Qbl QcA.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import QR5 QaSy QaJ QaS Qam QZ QaA Qau Qah.
Import QPR Qyg.
Definition pinned_sources {F}(s:state 64 F)(ts:word 64)(pins:list(N*word 64)):=
forall off tab,List.In(off,tab)pins ->leaf_table_slot s ts off tab /\gas_cell s tab 24=Word(n2w 0).
Definition pinned_word (ts cell:word 64)(pins:list(N*word 64))(a:word 64):=
a=cell \/ a=(ts+n2w 16)%w \/ exists off tab,List.In(off,tab)pins /\(a=(ts+n2w off)%w \/a=(tab+n2w 24)%w).
Lemma pinned_sources_frame {F}(s t:state 64 F)ts cell pins:
pinned_sources s ts pins ->memaddrs t=memaddrs s ->
(forall a,pinned_word ts cell pins a ->memory t a=memory s a) ->pinned_sources t ts pins.
Proof.
intros Rows D Keep off tab In;destruct(Rows off tab In)as((Dom & Slot) & Zero).
assert(Ptr:pinned_word ts cell pins (ts+n2w off)%w)by(right;right;exists off,tab;auto).
assert(Count:pinned_word ts cell pins (tab+n2w 24)%w)by(right;right;exists off,tab;auto).
split;[split;[now rewrite D|unfold gas_cell in *;now rewrite Keep by exact Ptr]|unfold gas_cell in *;now rewrite Keep by exact Count].
Qed.
Definition withdrawal_code_read_pins {F}(s:state 64 F) w suffix stop:
passive_withdrawal_rows s(w_ts w)suffix stop ->exists pins,map fst pins=[24;32;48] /\pinned_sources s(w_ts w)pins.
Proof.
intros Rows.
destruct(Rows (Build_record_table 24 52 56 32) ltac:(cbn[tx_rows List.tl List.In];tauto))as(x & A & _ & _ & B).
destruct(Rows (Build_record_table 32 20 24 8) ltac:(cbn[tx_rows List.tl List.In];tauto))as(y & C & _ & _ & D).
destruct(Rows (Build_record_table 48 32 32 8) ltac:(cbn[tx_rows List.tl List.In];tauto))as(z & E & _ & _ & G).
exists[(24,x);(32,y);(48,z)];split;[reflexivity|intros off tab [[= <- <-]|[[= <- <-]|[[= <- <-]|[]]]];auto].
Qed.
End QG9.

Module QPB.
Import Qas.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qyg Qfl Qb4 QaE Qfx QbN Qcr Qbe Qb8 Qa3 QaS Qae Qad QZ Qbd QbU Qam QY QaD.
Open Scope N_scope.
Import Qbj QaJ Qar QaG Qa2 QaX Qbw Qbe.
Import lemmas.
Import Parameters.
Import QG9.
Definition pinned_transaction_rows(pins:list(N*word 64)):=
forall off tab,List.In(off,tab)pins ->List.In off(map record_offset tx_rows).

Lemma transaction_offset_room off:List.In off(map record_offset tx_rows) ->off+8<=72.
Proof.
cbn[tx_rows map record_offset List.In];intro H.
repeat(destruct H as[<-|H];[lia|]);contradiction.
Qed.

Lemma withdrawal_pinned_transaction_rows pins:
map fst pins=[24;32;48] ->pinned_transaction_rows pins.
Proof.
intros Off off tab In.
assert(H:List.In off [24;32;48])by(rewrite <-Off;exact(in_map fst pins (off,tab) In)).
destruct H as[<-|[<-|[<-|[]]]];vm_compute;tauto.
Qed.

Lemma pinned_heap_interval_for_rows {F}(en:state 64 F)bs pl rows n bo arr tx log builder hp cell pins:
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->heap_ptr_at en hp ->
88<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs<=w2n tx ->pinned_transaction_rows pins ->
(forall off tab,List.In(off,tab)pins ->gas_cell en tx off=Word tab) ->
forall a,pinned_word tx cell pins a ->w2n cell<=w2n a /\w2n a+8<=w2n hp.
Proof.
intros(h & old & fresh & H & A & Hi & BsFit & TxFit & Bs & Ts & B & T & Unique & Gr & Bounds)
Ptr Low High Order Offsets Slots a Pin.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
destruct Pin as[->|[->|(off & tab & Pin & Sel)]];[lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|].
pose proof(Offsets off tab Pin)as Row.
pose proof(transaction_offset_room off Row)as Off.
destruct Sel as[->| ->];[rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|].
apply in_map_iff in Row as(spec & <- & Member).
destruct(row_binding_member en tx _ _ spec T Member)as(pre & peer & post & Eq & (_ & Field) & _).
rewrite(Slots _ _ Pin)in Field;injection Field as Addr.
assert(I:List.In peer(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr peer I)as(Ready & Apart).
assert(Head:instance_segments peer(table_address peer)88)by(left;auto).
pose proof(proj2(instance_span en hp peer _ _ Ready Head))as Bound.
assert(Prefix:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx (n2w 88)(w2n bs+80-88))
by(left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
specialize(Apart _ _ _ _ Prefix Head);unfold segment_apart in Apart;change(w2n(n2w 88:word 64))with 88 in Apart.
pose proof(proj1 Ready)as Base;rewrite <-Addr in *;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia).
assert(88<=sourceBase)by(vm_compute;discriminate);lia.
Qed.
End QPB.

Module QiI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QarG QG9 Qbe Qbw QaS Qa2 Qar Qbj QaX QZ Qam QsM QaJ.
Import QPB.
Open Scope N_scope.
Definition builder_protected_segments (bs tx:word 64)(members:list table_instance) b len:=
(b=n2w 88 /\len=w2n bs+80-88) \/(b=tx /\len=72) \/
exists peer,List.In peer members /\instance_segments peer b len.
Lemma builder_snapshot_word_for_rows {F}(s:state 64 F)bs tx cell pins old fresh hp owns:
88<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n tx ->w2n tx+72<=w2n hp ->
pinned_transaction_rows pins ->pinned_sources s tx pins ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall a,active_record_cells bs tx(old++fresh)a \/pinned_word tx cell pins a ->
exists b len,builder_protected_segments bs tx(old++fresh)b len /\
88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\contained_word b len a.
Proof.
intros Low Prior Before Fit Off Pins Rows Group.
assert(Prefix:forall a,88<=w2n a ->w2n a+8<=w2n bs+80 ->
exists b len,builder_protected_segments bs tx(old++fresh)b len /\88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\contained_word b len a).
{ intros a L R;exists(n2w 88),(w2n bs+80-88);split;[left;auto|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia. }
assert(Tx:forall a,contained_word tx 72 a ->exists b len,builder_protected_segments bs tx(old++fresh)b len /\
88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\contained_word b len a).
{ intros a W;exists tx,72;split;[right;left;auto|split;[lia|split;[lia|exact(conj Fit W)]]]. }
assert(Peer:forall r b len a,List.In r(old++fresh) ->instance_segments r b len ->contained_word b len a ->
exists base size,builder_protected_segments bs tx(old++fresh)base size /\88<=w2n base /\24<=size /\w2n base+size<=w2n hp /\contained_word base size a).
{ intros r b len a In Seg W;destruct(proj1(proj1 Group r In))as(Base & Width & Wide & Content).
destruct(table_contents_segments s hp _ _ _ _ Content Base Wide b len Seg)as(L & Size & End).
exists b,len;split;[right;right;exists r;auto|auto]. }
intros a [[B|[T|(r & b & len & R & Seg & Cell)]]|[->|[->|(off & tab & Pin & Sel)]]].
- apply Prefix;unfold contained_word in B;lia.
- exact(Tx a T).
- exact(Peer r b len a R Seg Cell).
- apply Prefix;lia.
- apply Tx;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- pose proof(Off off tab Pin)as Row.
pose proof(transaction_offset_room off Row)as Room.
destruct Sel as[->| ->].
+ apply Tx;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+apply in_map_iff in Row as(spec & <- & Inside).
destruct(row_binding_member s tx _ _ spec Rows Inside)as(xs & r & ys & Seq & (_ & Field) & _).
rewrite(proj2(proj1(Pins _ _ Pin)))in Field;injection Field as Eq;subst tab.
assert(R:List.In r(old++fresh))by(apply in_or_app;right;rewrite Seq;apply in_elt).
assert(Seg:instance_segments r(table_address r)88)by(left;auto).
apply(Peer r (table_address r)88 _ R Seg);unfold contained_word.
pose proof(instance_span s hp r _ _ (proj1(proj1 Group r R))Seg);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.




Lemma separated_builder_snapshot_for_rows {F}(s:state 64 F)bs tx cell pins old fresh hp owns h r:
88<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n tx ->w2n tx+72<=w2n hp ->
pinned_transaction_rows pins ->pinned_sources s tx pins ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
w2n hp<=w2n h ->apart_from(builder_protected_segments bs tx(old++fresh))r ->
forall a,active_record_cells bs tx(old++fresh)a \/pinned_word tx cell pins a ->separated_row_word h r a.
Proof.
intros Low Prior Before Fit Off Pins Rows Group Grow Frame a Owned.
destruct(builder_snapshot_word_for_rows s bs tx cell pins old fresh hp owns Low Prior Before Fit Off Pins Rows Group a Owned)
as(b & len & Region & L & Size & End & Cell).
exists b,len;split;[exact L|split;[exact Size|split;[lia|split;[exact(proj1(apart_as_segments _ _) Frame b len Region)|exact Cell]]]].
Qed.
End QiI.

Module QbpQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QarG QG9 Qbe Qbw QaS Qa2 Qar Qbj QaX QZ Qam QsM QaJ.
Open Scope N_scope.
Import Parameters.
Import Qas.
Import QdE Qd3 QaH Qby Qbd QiI Qeh Qjm QcU.
Theorem initialized_builder_index_row {F}(s:state 64 F)bs pl rows n log bo arr builder hp buf members:
sourceBase<=w2n bs ->w2n bs+80<=w2n builder ->w2n buf+64<=w2n hp ->
initialized_builder_tables s builder buf builder_rows ->
instance_group s hp(withdrawal_block_regions bs pl rows n log bo arr (BuilderArena builder) hp)members ->
exists r,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) /\
table_bytes r=28 /\w2n builder<=w2n(table_address r) /\instance_ready s hp r /\apart_from(builder_protected_segments bs hp members)r /\
apart_from(fun b len=>b=buf /\len=64)r.
Proof.
intros Low Before Fit Tables Group.
set(spec:=Build_builder_table(strlit "bal_idx_accts")28 32).
destruct(builder_table_at s builder buf builder_rows spec Tables ltac:(right;left;reflexivity))
as(tab & last & Name & Lo & Bounds & Empty).
destruct(empty_row_instance s tab last (Build_record_table 0 28 32 32) ltac:(lia)
ltac:(split;[change(table_key_width 28);unfold table_key_width;tauto|split;[vm_compute;discriminate|reflexivity]]) Empty)
as(r & Addr & Size & Stride & Ready).
pose proof Ready as(Base & Width & Wide & Content).
assert(Span:forall b len,instance_segments r b len ->w2n tab<=w2n b /\w2n b+len<=w2n last).
{ intros b len Seg;rewrite <-Addr;exact(instance_span s last r b len Ready Seg). }
exists r;split;[rewrite Addr;exact Name|split;[exact Size|split;[rewrite Addr;lia|split]]].
- split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(table_contents_frame s s last hp _ _ _ (table_lanes r) _ Content
ltac:(lia) Width eq_refl eq_refl eq_refl _);reflexivity.
- assert(Slab:withdrawal_block_regions bs pl rows n log bo arr (BuilderArena builder)hp builder(w2n hp-w2n builder))
by(unfold withdrawal_block_regions;cbn[builder_end builder_base];tauto).
split.
+ intros b len c k Own Seg;destruct(Span c k Seg)as(L & H).
destruct Own as[(-> & ->)|[(-> & ->)|(peer & In & PeerSeg)]].
* left;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
* right;lia.
* destruct(proj1 Group peer In)as(_ & Away).
pose proof(Away _ _ _ _ Slab PeerSeg);unfold segment_apart in *;lia.
+ intros b len c k (-> & ->) Seg;right;specialize(Span c k Seg);lia.
Qed.
End QbpQ.

Module Qhh.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbd.
Import Qk1 QbpQ QiI Qbj Qby.
Import alignment.
Definition indexed_block_tables {F}(s:state 64 F)bs pl rows n bo arr:=
exists hp log buf items r,heap_ptr_at s hp /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\aligned 3 buf /\w2n arr+128<=w2n buf /\w2n buf+64<=w2n hp /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items /\
instance_group s hp(buffer_block_regions bs pl rows n log bo arr buf)items /\List.NoDup(map table_address items) /\
(forall b len,buffer_block_regions bs pl rows n log bo arr buf b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) /\table_bytes r=28 /\w2n arr+128<=w2n(table_address r) /\
instance_ready s hp r /\apart_from(builder_protected_segments bs hp items)r /\apart_from(fun b len=>b=buf /\len=64)r.
Theorem prepared_indexed_block {F}(s:state 64 F)bs pl rows n bo arr:
sourceBase<=w2n bs ->w2n bs+80<=w2n arr ->installed_builder_regions s(w2n arr+128) ->
prepared_block_tables s bs pl rows n bo arr ->indexed_block_tables s bs pl rows n bo arr.
Proof.
intros Low Before (lo & key & stop & _ & _ & Align & _ & Name & _) (hp & log & builder & buf & items & H & J & Buf & Tables & Start & Fit & Bl & Gr & ND & Bounds).
rewrite Buf in Name;injection Name as <-.
destruct(initialized_builder_index_row s bs pl rows n log bo arr builder hp buf items Low ltac:(lia) Fit Tables Gr)
as(r & Index & Width & Order & Ready & Apart & Scratch).
pose proof(builder_extent s builder_rows buf builder Tables)as B.
exists hp,log,buf,items,r;split;[exact H|split;[exact J|split;[exact Buf|split;[exact Align|split;[lia|split;[exact Fit|split;[exact Bl|]]]]]]].
split;[exact(compact_block_group s bs pl rows n log bo arr builder hp buf items B Fit Gr)|split;[exact ND|split;[|exact(conj Index(conj Width(conj (N.le_trans _ _ _ Start Order)(conj Ready(conj Apart Scratch)))))]]].
intros b len Own;destruct(buffer_region_contained bs pl rows n log bo arr builder hp buf B Fit b len Own)
as[(base & size & Cover & L & R & Min)|Same];[specialize(Bounds _ _ Cover);lia|exact(Bounds _ _ Same)].
Qed.
End Qhh.

Module QbV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QarG QG9 Qbe Qbw QaS Qa2 Qar Qbj QaX QZ Qam QsM QaJ.
Open Scope N_scope.
Import Parameters.
Import QdE Qd3 QaH Qby Qbd QiI Qeh Qjm QcU.
Import QbL.
Lemma fresh_instance_is_reusable {F}(s:state 64 F)hp r:
instance_ready s hp r ->reusable_instance_ready s hp r.
Proof.
intros(L & W & S & C);exact(conj L(conj W(conj S(fresh_contents_reusable _ _ _ _ _ _ C)))).
Qed.
Lemma bound_instance_list_unique {F}(s:state 64 F)hp top base specs xs ys:
List.Forall2(represents_block_row s base)specs xs ->List.Forall2(represents_block_row s base)specs ys ->
(forall r,List.In r xs ->instance_ready s hp r) ->(forall r,List.In r ys ->instance_ready s top r) ->xs=ys.
Proof.
intros X;revert ys;induction X as[|spec r rest xs Bound X IH];intros ys Y Rx Ry;inversion Y;subst;[reflexivity|].
match goal with Other:represents_block_row s base spec ?peer|-_=>
assert(E:r=peer)by(apply(reusable_address_unique s hp top r peer
(fresh_instance_is_reusable s hp r (Rx r (or_introl eq_refl)))
(fresh_instance_is_reusable s top peer (Ry peer (or_introl eq_refl))));
destruct Bound as((_ & A) & _);destruct Other as((_ & B) & _);congruence);subst peer end.
f_equal;apply IH;[assumption|intros q I;apply Rx;now right|intros q I;apply Ry;now right].
Qed.

Lemma record_groups_agree {F}(s:state 64 F)hp top bs tx bspec tspec old fresh xs ys owns frame:
List.Forall2(represents_block_row s bs)bspec old ->List.Forall2(represents_block_row s tx)tspec fresh ->
instance_group s hp owns(old++fresh) ->
List.Forall2(represents_block_row s bs)bspec xs ->List.Forall2(represents_block_row s tx)tspec ys ->
instance_group s top frame(xs++ys) ->old=xs /\fresh=ys.
Proof.
intros B T G B' T' G';split.
- refine(bound_instance_list_unique s hp top bs _ old xs B B' _ _);intros q In.
+ exact(proj1(proj1 G q (in_or_app _ _ _ (or_introl In)))).
+ exact(proj1(proj1 G' q (in_or_app _ _ _ (or_introl In)))).
- refine(bound_instance_list_unique s hp top tx _ fresh ys T T' _ _);intros q In.
+ exact(proj1(proj1 G q (in_or_app _ _ _ (or_intror In)))).
+ exact(proj1(proj1 G' q (in_or_app _ _ _ (or_intror In)))).
Qed.
End QbV.

Module Q2o.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaD QaH Qar Qam QaX.
Open Scope N_scope.

Definition retained_read_row {F}(s:state 64 F) cap bo out bs r:=
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\leaf_table_slot s bs 72 (table_address r) /\
88<=w2n bs /\w2n bs+80<=w2n cap /\88<=w2n bo /\reusable_instance_ready s cap r /\Qar.table_stride r=24 /\
(let ar:=table_arrays_at r in table_outside_segment bo 72 (table_address r)(array_keys ar)(array_nodes ar)(array_order ar)(array_capacity ar)(Qar.table_stride r)) /\
(bs+n2w 72)%w<>(out+n2w 40)%w /\
forall b n a,instance_segments r b n ->contained_word b n a ->a<>(out+n2w 40)%w.
End Q2o.

Module Qax7.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Q2o QaH QZ Qar Qam QaD QY QaX Qg7 Qad.
Open Scope N_scope.

Theorem updated_retained_read_row {F}(s t:state 64 F) cap hp bs bo out r q:
retained_read_row s cap bo out bs r ->reusable_instance_ready t hp q ->
table_address q=table_address r ->table_stride q=table_stride r ->w2n cap<=w2n hp ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
leaf_table_slot t bs 72(table_address r) ->w2n bo+72<=w2n cap ->w2n out+48<=w2n cap ->
(q=r \/w2n cap<=w2n(array_keys(table_arrays_at q))) ->retained_read_row t hp bo out bs q.
Proof.
intros(Bs & _ & BL & BH & Lo & _ & Stride & Outside & Miss & Sep) New Address Width Grow Name Slot Bo Out Placement.
split;[now rewrite Name|split;[now rewrite Address|split;[exact BL|split;[lia|split;[exact Lo|split;[exact New|split;[congruence|]]]]]]].
destruct Placement as[->|Keys];[auto|].
pose proof New as(_ & _ & _ & _ & _ & _ & _ & End & pos & next & live & slots & Lay & _).
destruct Lay as((H & N & O) & Tk & Kn & _).
destruct Outside as(Header & _).
split.
- unfold table_outside_segment;split;[now rewrite Address|].
unfold segment_apart;repeat split;left;lia.
- split;[exact Miss|].
intros b n a [(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]] Cell.
+ eapply(Sep (table_address r) 88 a);[left;auto|now rewrite <-Address].
+ unfold contained_word in Cell;intro E;subst a;rewrite frame_slot_offset in Cell by(pose proof(w2n_lt cap);lia);lia.
+ unfold contained_word in Cell;intro E;subst a;rewrite frame_slot_offset in Cell by(pose proof(w2n_lt cap);lia);lia.
+ unfold contained_word in Cell;intro E;subst a;rewrite frame_slot_offset in Cell by(pose proof(w2n_lt cap);lia);lia.
Qed.
End Qax7.

Module QbQY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QG QQ Qaa Qbm QaV QbY Qax Qbi Qtg QrU Qot Qat Qad Qae QU Qcd QbJ Qbr QbB.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qv2 Qch Qck QcK Qdz.
Import QbB QapX Qcp.
Definition storage_hash_args:list(exp 64):=[Var Local(strlit "key");Const(n2w 32);Var Local(strlit "h")].
Definition storage_hash:=Call(Some(None,None))(strlit "keccak256")storage_hash_args.
Definition storage_hash_tail:=match find_binding(strlit "h")(function_body guestFn_ws_get_storage)with
|Some(DecCall _ _ _ _ (Seq _ q))=>q|_=>Skip end.
Definition storage_hash_site(p:prog 64):=match p with Call(Some(None,None)) f [Var Local k;Const n;Var Local h]=>
bool_decide(f=strlit "keccak256") &&bool_decide(k=strlit "key") &&bool_decide(n=n2w 32) &&bool_decide(h=strlit "h")|_=>false end.
Definition storage_hash_seq:=Seq storage_hash storage_hash_tail.
Definition storage_hash_seq_mark(p:prog 64):=match p with Seq a _=>storage_hash_site a|_=>false end.
Definition storage_hash_bind_mark(p:prog 64):=match p with DecCall _ _ _ _ b=>storage_hash_seq_mark b|_=>false end.
Example storage_hash_sources:sole_parent storage_hash_site storage_hash_seq /\sole_parent storage_hash_seq_mark(packet_alloc_bind(strlit "h")32 storage_hash_seq) /\
forallb(excluded_entry storage_hash_bind_mark Qcd.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example merge_heap_track:output_tail_floor_check system_incorporate_call=true.
Proof. vm_compute;reflexivity. Qed.
End QbQY.

Module QcPJ.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QQ QU QJ Qaf Qan Qcv Qck QcK Qju Qax Qnl Qf2 Qdz Qem Qd8 Qbi Qda QcN QtA Qwy Qxm QwT QjM QbJ Qai QG QY Qab.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import string.
Import Ast.
Import QbB Qcd QaO Qae Qaa.
Import Qch QjF QT.
Import Q7k Qad QZI QfH.
Import Qay Qdv QiE QgY QaY Qau Qf3 QaG.
Definition rlp_validator_head(p:prog 64):=match p with DecCall k _ f [] _=>bool_decide(k=strlit "mark") &&bool_decide(f=strlit "scratch_mark")|_=>false end.
End QcPJ.

Module QdfX.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QQ QU QJ Qaf Qan Qcv Qck QcK Qju Qax Qnl Qf2 Qdz Qem Qd8 Qbi Qda QcN QtA Qwy Qxm QwT QjM QbJ Qai QG QY Qab.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import string.
Import Ast.
Import QbB Qcd QaO Qae Qaa.
Import Qch QjF QT.
Import Q7k Qad QZI QfH.
Import Qay Qdv QiE QgY QaY Qau Qf3 QaG.
Import QbQY Qbeo QZ.
Definition witness_decoder_head(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "is_empty") &&bool_decide(f=strlit "memeq")|_=>false end.
Example witness_decoder_observed:forallb(excluded_entry witness_decoder_head Qcd.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QdfX.

Module QdfY.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf Qan QgN Qbb Qoh Qax QbY Qpq Qqm Qhc Qcc Qad QG QZ Qaa QQ Qda Qbi QU Qa9 QaG Qf3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QwH QH8 QvP Qbi QiT QhX Qah ProtectedGlobal Qck Qcd QcK Qd8 Qao.
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Local Abbreviation nib:=(function_body guestFn_key_to_nibbles).
Import QagC QdL Qaj2 Qau QaA Qab.
Definition walk_key_tail:prog 64:=Call None(strlit "trie_walk")[Var Local(strlit "root");Var Global nibble_key;Const(n2w 64)].
Example walk_keeps_cells:checked_frame_control writes_global(frame_call(fun _=>false)8)walk_key_tail=true.
Proof. vm_compute;reflexivity. Qed.
End QdfY.

Module QaIC.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QQ QU QJ Qaf Qan Qcv Qck QcK Qju Qax Qnl Qf2 Qdz Qem Qd8 Qbi Qda QcN QtA Qwy Qxm QwT QjM QbJ Qai QG QY Qab.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import string.
Import Ast.
Import QbB Qcd QaO Qae Qaa.
Import Qch QjF QT.
Import Q7k Qad QZI QfH.
Import Qay Qdv QiE QgY QaY Qau Qf3 QaG.
Import QbQY Qbeo QZ.
Import QdfX QSt.
Example storage_suffix_tracks_floor:output_tail_floor_check after_storage_mark=true.
Proof. vm_compute;reflexivity. Qed.
Theorem storage_witness_decoder_word {F}(start suffix en t:state 64 F) cap a lower rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start after_storage_mark suffix ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
heap_ptr_at suffix cap ->w2n cap<=w2n heap_limit ->w2n a+8<=w2n cap ->88<=w2n a ->
reached after_storage_mark suffix(function_body guestFn_decode_witness_to_mpt)en ->
evaluate(function_body guestFn_decode_witness_to_mpt,en)=(Some(panSem.Return rv),t) ->lower<=clock en ->
memory t a=memory en a.
Proof.
intros M B Root U P H Hi Old Low Here Run Time.
destruct(observed_output_floor witness_decoder_head after_storage_mark suffix en _ (w2n cap)
witness_decoder_observed (path_code _ _ (proj1 M) _ _ Root) storage_suffix_tracks_floor
(ex_intro _ cap(conj H(conj(N.le_refl _) Hi))) Here eq_refl)as(hp & Ptr & Grow & Top).
pose proof(reached_trans _ _ _ _ _ _ Root Here)as At.
assert(A:guest_arenas en).
{ eapply(paired_source_arena witness_decoder_head start en (function_body guestFn_decode_witness_to_mpt) lower);try eassumption;try reflexivity;
try solve[intros;reflexivity|vm_compute;reflexivity]. }
destruct A as(h & frame & sp & Ps & Ord);pose proof(proj1 Ps)as L;rewrite Ptr in L;injection L as <-.
apply(public_decoder_old_heap en t hp frame sp rv a (path_mapped _ _ _ _ M At) Ps Ord Run);[lia|].
intro Eq;apply(f_equal w2n)in Eq;change(w2n a=24)in Eq;lia.
Qed.

Import QcPJ QdfY Qaj2 QaM Qba Qa9 Qat QagC QdL QaL Qbi QaG QyS.
Theorem storage_validator_word {F}(start en t:state 64 F) a lower rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn_rlp_validate_items)en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n a+8<=w2n heap_limit ->lower<=clock en ->
evaluate(function_body guestFn_rlp_validate_items,en)=(Some(panSem.Return rv),t) ->memory t a=memory en a.
Proof.
intros M B At U P Low Cut Run.
assert(A:guest_arenas en).
{ eapply(paired_source_arena rlp_validator_head start en (function_body guestFn_rlp_validate_items)lower);try eassumption;try reflexivity;
try solve[intros;reflexivity|vm_compute;reflexivity]. }
destruct A as(h & frame & sp & Ptr & Ord).
destruct(validate_items_restores_frame en t h frame sp rv (path_mapped _ _ _ _ M At) Ptr Ord Run)as(_ & (_ & _ & Cells) & _).
apply Cells;change(w2n a+8<=scratchStart)in Low;destruct Ord as(_ & _ & Floor & _);lia.
Qed.
Import extra.
Import Qbl Qcc QZ QbT QaB Qpq QaA.
Lemma storage_trie_word {F}(s t:state 64 F)buf a rv:
code s=guest_table ->FLOOKUP(globals s)nibble_buffer=Some(ValWord buf) ->w2n buf+64<=w2n a ->
evaluate(function_body guestFn_trie_lookup,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros C K Low Run;pose proof(w2n_lt a)as Fit.
destruct(returning_sequence (Call(Some(None,None))(strlit "key_to_nibbles")trie_key_args) walk_key_tail s t rv eq_refl Run)as(u & Put & Walk).
pose proof(evaluate_code_invariant _ _ _ _ Put)as Cu.
assert(After:memory t a=memory u a).
{ exact(checked_returning_heap_frame walk_key_tail u (word_points_to a(memory u a)) (fun _=>false) 8 _ (eq_trans Cu C) ltac:(intros f vs b ls rt Bad;discriminate Bad) walk_keeps_cells u t rv (reached_root _ _) Walk eq_refl). }
rewrite After.
destruct(ordinary_call_exit _ _ _ _ _ Put Logic.I)as(vs & b & ls & rt & val & z & Args & Look & Done & _ & ->).
change(FLOOKUP(globals s)nibble_buffer=Some(ValWord buf))in K.
cbn [trie_key_args extra.OPT_MMAP eval]in Args;rewrite K in Args;destruct(FLOOKUP(locals s)(strlit "key_hash32"))as[x|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Done with evaluate(_,?st)=_=>destruct(nibble_output_range st z buf(n2w 32)val eq_refl eq_refl
ltac:(change(36<18446744073709551616);lia) ltac:(change(w2n buf+64<=dimword 64);lia) Done)as(_ & Keep)end.
apply Keep;right;change(w2n buf+64<=w2n a);exact Low.
Qed.
End QaIC.

Module QaK9.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf Qan QgN Qbb Qoh Qax QbY Qpq Qqm Qhc Qcc Qad QG QZ Qaa QQ Qda Qbi QU Qa9 QaG Qf3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Import Qae Qwh QbS Qwp QrU Qai QbJ Qsw QpL Qqf.
Import Qw9 QT1 QJ9 QapX QiT Qb6 Qa5 Qay QvP QaL Qbu Qdv Qab QcK Qck Qdz QakP Qch.
Import QbB QbQY Qarc QcPJ QfH QbZ QZI.
Import QaIC QSt Qv2.
Theorem storage_account_decoder_word {F}(start suffix u t:state 64 F) cap a lower rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start after_storage_mark suffix ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall key,List.In key root_constants ->global_word start key) ->
heap_ptr_at suffix cap ->w2n cap<=w2n heap_limit ->w2n a+8<=w2n cap ->
reached after_storage_mark suffix decoder_body u ->evaluate(decoder_body,u)=(Some(panSem.Return rv),t) ->lower<=clock u ->
memory t a=memory u a.
Proof.
intros M B Root U P Constants Hp Hi Old At Run Cut.
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
assert(Floor:pointer_property(above_floor(w2n cap))suffix)by(exists cap;split;[exact Hp|lia]).
destruct checked_decoder_header as(Decl & Parents & Mark).
destruct(reached_incoming decoder_header (fun _=>false)decoder_name Decl Parents after_storage_mark suffix u decoder_body C eq_refl eq_refl At Mark)
as(site & v & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All.
assert(Mat:decode_site site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(marked_left_source _ _ _ _ _ _ (proj1 decode_sources) eq_refl (proj1 M) All Mat)as ->.
assert(Fresh:exists dst,has_word v(strlit "a")dst /\w2n cap<=w2n dst /\w2n dst+56<=w2n heap_limit).
{ apply(scoped_fresh_destination after_storage_mark suffix v (w2n cap) decode_call decode_tail (strlit "a")56 decode_site decode_seq_mark decode_bind_mark);
first[exact(proj1 decode_sources)|exact(proj2 decode_sources)|exact(proj2 decode_alloc_sources)|exact storage_suffix_tracks_floor|exact C|exact Floor|exact Visit|reflexivity|vm_compute;discriminate]. }
destruct Fresh as(dst & A & Low & End).
pose proof(receipt_decoder_output_args v args _ ls rt dst (path_code _ _ C _ _ Visit) A Here Enter)as Name.
pose proof Enter as(vs & Args & Look & Tick).
assert(Arenas:guest_arenas v).
{ refine(paired_source_arena decode_site start v decode_call lower decoder_call_writers decoder_call_setup eq_refl eq_refl _ _ _ M B U P eq_refl All _).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- change(lower<=clock v-1)in Cut;lia. }
destruct Arenas as(h & f & sc & Ps & O).
destruct(observed_output_floor decode_site after_storage_mark suffix v decode_call _ decoder_call_allocations C storage_suffix_tracks_floor Floor Visit eq_refl)as(hp & Heap & Above & Top).
pose proof(proj1 Ps)as Ph;rewrite Heap in Ph;injection Ph as <-.
refine(older_decoder_cell start v t decode_call args decoder_body ls rt rv a dst M B All Here Enter Constants Name ltac:(lia) ltac:(pose proof(w2n_lt heap_limit);lia) _ Run).
exists hp,f,sc;split;[exact Ps|split;[exact O|lia]].
Qed.
End QaK9.

Module QcxB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf Qan Qax QbY Qtg Qqm Qae Qqf Qxj Qv2 Qa1 QsU QdG QeJ QbT Qap Qad QG QZ QgN Qaa QQ Qbi QU QaG Qf3 QaV Qbm.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qwj QapX QiT Qij Qah Qda QcK Qck Qcd.
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Import QbQY Qrx Qdj QyS.
Definition reader_hash_member f:=existsb(fun k=>bool_decide(f=k))(map strlit["_decode_step";"_decode_witness_node_body";"_decode_witness_node_mpt";"_resolve_step";"compact_to_nibbles";"node_new_branch";"node_new_ext";"node_new_hashed";"node_new_leaf";"_decode_witness_node";"_rlp_validate_items_body";"alloc";"bswap64";"decode_account_from_leaf";"decode_witness_to_mpt";"get_pre_tx_account";"get_pre_tx_storage";"heap_mark";"heap_release";"htab_find_leaf";"htab_first_diff";"htab_get";"htab_grow";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"memcpy";"memeq";"memzero";"mpt_fail";"nodedb_lookup";"record_pre_state_read";"rlp_decode_fully";"rlp_fail";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";"rlp_list_count";"rlp_list_to_slices";"rlp_read_length";"rlp_validate_items";"scratch_alloc";"scratch_mark";"scratch_release";"stor_lookup";"trap_with";"trie_lookup";"trie_walk";"u256_from_be";"ws_account_leaf";"ws_get_account_optional";"ws_get_storage";"ws_storage_root_of";"ws_storage_trie"]).
Definition other_reader_hash(p:prog 64):=match p with Call _ f _ |DecCall _ _ f _ _=>
bool_decide(f=strlit "keccak256") && negb(hash_site p ||storage_hash_site p)|_=>false end.
Example reader_hash_entries:forallb(excluded_entry other_reader_hash reader_hash_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.


Lemma reader_hash_kind {F} root(en caller:state 64 F)site args:code en=guest_table ->
excludes_site other_reader_hash reader_hash_member root=true ->reached root en site caller ->
calls_here site(strlit "keccak256")args ->hash_site site=true \/storage_hash_site site=true.
Proof.
intros C Check At Here;pose proof(excluded_reach _ _ reader_hash_entries _ _ _ _ C Check At)as Good.
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];
lazymatch type of Good with other_reader_hash ?p=false =>change(negb(hash_site p ||storage_hash_site p)=false)in Good end;apply Bool.negb_false_iff in Good;apply Bool.orb_true_iff;exact Good.
Qed.
End QcxB.

Module Qclh.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf Qan Qax QbY Qtg Qqm Qae Qqf Qxj Qv2 Qa1 QsU QdG QeJ QbT Qap Qad QG QZ QgN Qaa QQ Qbi QU QaG Qf3 QaV Qbm.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qwj QapX QiT Qij Qah Qda QcK Qck Qcd.
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Import QbQY QyS.
Definition reader_hash_args(key:mlstring)(n:N):list(exp 64):=[Var Local key;Const(n2w n);Var Local(strlit "h")].
End Qclh.

Module QcPK.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf Qan Qax QbY Qtg Qqm Qae Qqf Qxj Qv2 Qa1 QsU QdG QeJ QbT Qap Qad QG QZ QgN Qaa QQ Qbi QU QaG Qf3 QaV Qbm.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qwj QapX QiT Qij Qah Qda QcK Qck Qcd.
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Import QbQY Qrx Qdj.
Import QaO Qai QbJ Qb6 Qa5 QcxB Qclh QyS QbB QZI.
Lemma exact_storage_hash p:storage_hash_site p=true ->p=storage_hash.
Proof.
destruct p;try discriminate 1;unfold storage_hash_site;repeat match goal with
| |- context[match ?x with _=>_ end]=>destruct x;try discriminate 1 end.
intro H;repeat rewrite Bool.andb_true_iff in H;destruct H as(((F & A) & N) & O);apply bool_decide_spec in F,A,N,O;subst;reflexivity.
Qed.
End QcPK.

Module QaJ1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf Qan Qax QbY Qtg Qqm Qae Qqf Qxj Qv2 Qa1 QsU QdG QeJ QbT Qap Qad QG QZ QgN Qaa QQ Qbi QU QaG Qf3 QaV Qbm.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qwj QapX QiT Qij Qah Qda QcK Qck Qcd.
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Import QbQY QyS.
Import QcPK QcxB Qclh QSt QaIC Qtg Qax Qbc Qij QbT Qav Qje QmT Qis.
Example early_storage_hash_exclusion:forallb(excluded_entry storage_hash_site early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_storage_hash {F} a b (s dest:state 64 F) p:
code s=guest_table ->excludes_site storage_hash_site early_calls a=true ->storage_hash_site p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(reach_first _ _ _ _ Visit) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ early_storage_hash_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem source_storage_hash_workspace {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
storage_hash_site p=true ->reached QG.entry_call s p u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(skip_before_storage_hash first_initializer _ entry u p C eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(skip_before_storage_hash sha_start _ a u p Ca eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(skip_before_storage_hash sponge_start _ b u p Cb eq_refl Mark T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge p u T3).
Qed.

Lemma reader_hash_older_word {F}(caller t:state 64 F)key n dst a ls rt ret:
code caller=guest_table ->n<2^64 ->has_word caller(strlit "h")dst ->w2n a+8<=w2n dst ->w2n dst+32<=w2n heap_limit ->
w2n sponge_frontier<=w2n a ->keccak_scratch_layout caller sponge_state_address sponge_pad_address sponge_frontier ->QJ.entry_call caller(strlit "keccak256")(reader_hash_args key n)hash_body ls rt ->
evaluate(hash_body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
memory t a=memory(set_locals ls(dec_clock caller))a.
Proof.
intros C Len Out Low End Floor (St & Pad & As_ & Ap & Rs & Rp)(vs & A & L & Tick) Run.
cbn [reader_hash_args extra.OPT_MMAP eval]in A;unfold has_word in Out;rewrite Out in A.
destruct(FLOOKUP(locals caller)key)as[val|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- _|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>apply(word_keccak256_preserves_frame entry t sponge_state_address sponge_pad_address dst n ret
C St Pad eq_refl eq_refl Len As_ Ap
ltac:(pose proof(w2n_lt sponge_frontier);lia) ltac:(pose proof(w2n_lt sponge_frontier);lia)
ltac:(pose proof(w2n_lt heap_limit);lia) Run (word_points_to a(memory entry a)))end.
- unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn [word_points_to cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
Theorem storage_witness_hash_word {F}(start suffix u t:state 64 F) cap a rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start after_storage_mark suffix ->
heap_ptr_at suffix cap ->w2n cap<=w2n heap_limit ->w2n a+8<=w2n cap ->w2n sponge_frontier<=w2n a ->
reached after_storage_mark suffix hash_body u ->evaluate(hash_body,u)=(Some(panSem.Return rv),t) ->memory t a=memory u a.
Proof.
intros M B Root H Hi Old Low At Run;pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
assert(Floor:pointer_property(above_floor(w2n cap))suffix)by(exists cap;split;[exact H|lia]).
destruct sponge_entry_checks as(Decl & Parents & Mark).
destruct(reached_incoming sponge_header (fun _=>false)sponge_name Decl Parents after_storage_mark suffix u hash_body C eq_refl eq_refl At Mark)
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All.
pose proof(path_code _ _ C _ _ Visit)as Cc.
destruct(reader_hash_kind after_storage_mark suffix caller site args C eq_refl Visit Here)as[Hsh|Hsh].
- apply exact_account_hash in Hsh;subst site;cbn[calls_here]in Here;destruct Here as[_ <-].
assert(Fresh:exists dst,has_word caller(strlit "h")dst /\w2n cap<=w2n dst /\w2n dst+32<=w2n heap_limit).
{ apply(scoped_fresh_destination after_storage_mark suffix caller (w2n cap) account_hash hash_tail (strlit "h")32 hash_site hash_seq_mark hash_bind_mark);
first[exact(proj1 hash_sources)|exact(proj2 hash_sources)|exact(proj1 hash_alloc_sources)|exact storage_suffix_tracks_floor|exact C|exact Floor|exact Visit|reflexivity|vm_compute;discriminate]. }
destruct Fresh as(dst & D & New & Top).
exact(reader_hash_older_word caller t (strlit "addr")20 dst a ls rt rv Cc ltac:(vm_compute;reflexivity) D ltac:(lia) Top Low (source_account_hash_workspace start caller account_hash M B eq_refl All) Enter Run).
- apply exact_storage_hash in Hsh;subst site;cbn[calls_here]in Here;destruct Here as[_ <-].
assert(Fresh:exists dst,has_word caller(strlit "h")dst /\w2n cap<=w2n dst /\w2n dst+32<=w2n heap_limit).
{ apply(scoped_fresh_destination after_storage_mark suffix caller (w2n cap) storage_hash storage_hash_tail (strlit "h")32 storage_hash_site storage_hash_seq_mark storage_hash_bind_mark);
first[exact(proj1 storage_hash_sources)|exact(proj1(proj2 storage_hash_sources))|exact(proj2(proj2 storage_hash_sources))|exact storage_suffix_tracks_floor|exact C|exact Floor|exact Visit|reflexivity|vm_compute;discriminate]. }
destruct Fresh as(dst & D & New & Top).
exact(reader_hash_older_word caller t (strlit "key")32 dst a ls rt rv Cc ltac:(vm_compute;reflexivity) D ltac:(lia) Top Low (source_storage_hash_workspace start caller storage_hash M B eq_refl All) Enter Run).
Qed.
End QaJ1.

Module QaGq.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO QEP QaB QY.
Import Q0X Qbp Qao.
Import QcX Qaj.
Import Qax.
Import Qid QSt.
Import Qanf QzK QbcW QbY Qbm Qg9 QU Qaa Qbc.
Import extra.
Definition cache_helpers:=Eval vm_compute in grow_preparation 18 [strlit "htab_get";strlit "decode_witness_to_mpt";strlit "htab_set"].
Definition cache_helper f:=existsb(fun k=>bool_decide(f=k))cache_helpers.
Definition cache_writer (p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>named_setter f|_=>false end.
Definition cache_operand (args:list(exp 64)):=match args with Var Local k::_=>bool_decide(k=strlit "t")|_=>false end.
Definition bad_operand (p:prog 64):=match p with panLang.Call _ f args|DecCall _ _ f args _=>named_setter f &&negb(cache_operand args)|_=>false end.
Definition cache_tail:=match function_body guestFn_ws_storage_trie with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition cache_source:=(panLang.Load One(Op Add[Var Global(strlit "ws");panLang.Const(n2w 32)]):exp 64).
Example cache_operands_checked:
forallb(excluded_entry cache_writer cache_helper)(functions guestAst)=true /\
forallb(excluded_entry bad_operand cache_helper)(functions guestAst)=true /\
excludes_site bad_operand cache_helper cache_body=true /\local_path_check(strlit "t")cache_helper cache_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem scoped_storage_cache_setter_source {F}(cache en:state 64 F):
code cache=guest_table ->reached cache_body cache (function_body guestFn_htab_set)en ->
exists tab key value,eval cache cache_source=Some(ValWord tab) /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\has_word en(strlit "value")value.
Proof.
intros Code Path.
destruct setter_incoming_checked as [Decl Parent].
destruct(reached_incoming setter_header (fun _=>false) named_setter Decl Parent cache_body cache en (function_body guestFn_htab_set)
Code eq_refl eq_refl Path eq_refl)
as(site & caller & Site & _ & [Bad|(fn & args & ls & rt & Name & Here & (vals & Args & Lookup & Tick) & ->)]);[discriminate|].
unfold named_setter in Name;apply bool_decide_spec in Name;subst fn.
destruct cache_operands_checked as(NoWriter & Safe & Root & Locals).
pose proof(excluded_reach _ _ Safe _ _ _ _ Code Root Site)as Ok.
assert(Mark:cache_writer site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
assert(Arg:cache_operand args=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
cbn[bad_operand named_setter]in Ok;apply Bool.negb_false_iff;exact Ok. }
rewrite(path_code _ _ Code _ _ Site)in Lookup.
destruct(setter_lookup_words _ _ _ Lookup)as(tab & key & value & -> & T & K & V).
assert(Bound:has_word caller(strlit "t")tab).
{ destruct args as[|e es];[discriminate Arg|];destruct e;try discriminate Arg;destruct v;try discriminate Arg.
cbn[cache_operand]in Arg;apply bool_decide_spec in Arg;subst.
cbn[extra.OPT_MMAP]in Args;destruct(eval caller _)eqn:E;[|discriminate Args];destruct(extra.OPT_MMAP _ _)in Args;[injection Args as -> _|discriminate Args];exact E. }
exists tab,key,value;split;[|auto].
destruct(reach_first _ _ _ _ Site)as[(<- & _)|(part & st & Step & Rest)];[discriminate Mark|].
change(child_run (Dec(strlit "t")One cache_source cache_tail)cache part st)in Step;inversion Step;subst.
pose proof(checked_local_at_site cache_writer cache_helper (strlit "t") cache_tail (set_var (strlit "t") val cache) NoWriter Code Locals site caller Rest Mark)as Same.
unfold has_word in Bound;rewrite Same in Bound;cbn[set_var set_locals locals]in Bound;rewrite FLOOKUP_UPDATE in Bound;injection Bound as <-;assumption.
Qed.

Theorem storage_cache_setter_source {F}(s t:state 64 F):
code s=guest_table ->reached after_storage_mark s (function_body guestFn_htab_set)t ->
exists cache tab key value,reached after_storage_mark s cache_body cache /\
eval cache cache_source=Some(ValWord tab) /\has_word t(strlit "t")tab /\has_word t(strlit "key")key /\has_word t(strlit "value")value.
Proof.
intros C At.
destruct(storage_cache_dominates_setter s t C At)as(cache & EnterCache & Path).
destruct(scoped_storage_cache_setter_source cache t (path_code _ _ C _ _ EnterCache) Path)
as(tab & key & value & Read & T & K & V).
exists cache,tab,key,value;exact(conj EnterCache(conj Read(conj T(conj K V)))).
Qed.
End QaGq.

Module QaLa.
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
Import QN QT QU Qcy Qfo QZ QaI QaU QaA Qau QaC QmI Qa9 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QZJ Qcu QfP QaZ.
Import QYv Qac QkN QdV.
Import Qo9 Q5w Qaj QY Qi9 Qof QaG Qfq QQ Qae Qaa Qad QaC Qat.
Import Qba QWS Qey Qao QJ Qaf.
Import QcD QVH QaM Qdk QalI.
Import Qatt QG8 Qbx Qab.
Import QagC QdL Qrx Qdj QmA Qbo.
Definition index_query_leaf(f:funname):=existsb(fun k=>bool_decide(f=k))
(map strlit["htab_set";"decode_account_from_leaf";"trie_lookup";"keccak256";"decode_witness_to_mpt";"rlp_validate_items"]).
End QaLa.

Module Qamu.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Q2o QaG Qar Qam QZ Qjm QQ QaP QbB QaH ProtectedGlobal Qawy Qbh QaD QY QT Qah.
Import Ast.
Local Abbreviation merge_body:=(function_body guestFn_merge_tx_into_block).
Open Scope N_scope.


Import QJ QU Qad.
Definition retained_read_regions bs r b n:Prop:=(b=bs /\n=80) \/instance_segments r b n.
End Qamu.

Module Qafd.
Import Qbd Q12 Qaw Qam.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import alignment.
Import QfF.
Import Qco.
Import Qbh QaH Qdc.
Import Q2o Qd4 Qb2 Qh6 Qax7.
Import QaK9 QaIC QaJ1 QSt QaGq Qanf QaLa Qamu QagC QdL Qdj Qg9 QQ QkB Qdz Qck QcK Qch Qje QG Qac Qbp QaG QjF QfH QbS QpL.
Local Abbreviation body:=after_storage_mark.
Local Abbreviation setter:=(function_body guestFn_htab_set).

Definition storage_cache_sites {F}(suffix:state 64 F) regions:=
forall origin en tab,reached body suffix cache_body origin ->eval origin cache_source=Some(ValWord tab) ->
reached body suffix setter en ->has_word en(strlit "t")tab ->
exists hp cache,heap_ptr_at en hp /\table_address cache=tab /\reusable_instance_ready en hp cache /\apart_from regions cache.

Theorem storage_suffix_word input ctxt s0 k sys s t rv bs cap a lower regions:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys body s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
heap_ptr_at s cap ->w2n cap<=w2n heap_limit ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n a ->
(exists b n,regions b n /\contained_word b n a /\88<=w2n b /\24<=n /\w2n b+n<=w2n cap) ->
storage_cache_sites s regions ->evaluate(body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
memory t a=memory s a.
Proof.
intros D start Sys At U P H Hi Bs Floor Low (b & n & Region & Cell & BL & Size & Top) Sites Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_code _ _ (proj1 M) _ _ Root)as C;pose proof Cell as [Lo End].
refine(checked_returning_heap_frame body s (word_points_to a(memory s a)) index_query_leaf 14 body C _ ltac:(vm_compute;reflexivity) s t rv (reached_root _ _) Run eq_refl).
intros f args p ls rt Q Look en z val Here Done Earlier;change(memory z a=memory s a);change(memory en a=memory s a)in Earlier;rewrite <-Earlier.
pose proof(reached_trans _ _ _ _ _ _ Root Here)as All.
pose proof(reached_exit_clock _ _ _ _ Here)as Time;rewrite Run in Time;change(clock t<=clock en)in Time.
unfold index_query_leaf in Q;apply existsb_exists in Q;destruct Q as(fn & In & Same);apply bool_decide_spec in Same;subst fn.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- lookup_merge_table_body Look (function_body guestFn_htab_set).
destruct(storage_cache_setter_source s en C Here)as(cache & tab & key & value & Origin & Read & T & K & V).
destruct(Sites cache en tab Origin Read Here T)as(hp & row & Ptr & <- & Ready & Sep).
destruct(observed_output_floor table_set_entry_observer body s en setter (w2n cap) setter_floor_checked C storage_suffix_tracks_floor
(ex_intro _ cap(conj H(conj(N.le_refl _)Hi))) Here eq_refl)as(h & Bound & Grow & Limit).
rewrite Ptr in Bound;injection Bound as <-.
exact(reusable_set_segment en z hp row key value val Ready Ptr Limit (path_mapped _ _ _ _ M All) T K V Done b n a BL Size ltac:(lia) (proj1(apart_as_segments _ _)Sep b n Region) Cell).
- lookup_merge_table_body Look (function_body guestFn_decode_account_from_leaf).
exact(storage_account_decoder_word start s en z cap a lower val M Base Root U P (installed_root_constants _ _ _ k D) H Hi ltac:(lia) Here Done ltac:(lia)).
- lookup_merge_table_body Look (function_body guestFn_trie_lookup).
destruct(initialized_system_nibble_order input ctxt s0 k sys _ en D Sys (reached_trans _ _ _ _ _ _ At Here))as(owner & nib & B & N & Order).
rewrite(proj2(reached_keeps_key _ _ (proj1 Qdc.block_pointer_after_init) body s _ en C eq_refl Here)),Bs in B;injection B as <-.
exact(storage_trie_word en z nib a val (path_code _ _ C _ _ Here) N ltac:(lia) Done).
- lookup_merge_table_body Look (function_body guestFn_keccak256).
exact(storage_witness_hash_word start s en z cap a val M Base Root H Hi ltac:(lia) ltac:(lia) Here Done).
- lookup_merge_table_body Look (function_body guestFn_decode_witness_to_mpt).
exact(storage_witness_decoder_word start s en z cap a lower val M Base Root U P H Hi ltac:(lia) ltac:(lia) Here Done ltac:(lia)).
- lookup_merge_table_body Look (function_body guestFn_rlp_validate_items).
exact(storage_validator_word start en z a lower val M Base All U P ltac:(lia) ltac:(lia) Done).
Qed.
End Qafd.

Module QaEi.
Import Qbd Q12 Qaw Qam.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import alignment.
Import QfF.
Import Qco.
Import Qbh QaH Qdc.
Import Q2o Qd4 Qb2 Qh6 Qax7.
Import Qafd QSt Qamu.
Theorem storage_witness_retains_read_index input ctxt s0 k sys en last lower bs bo out hp r rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
retained_read_row en hp bo out bs r ->truncate_row en hp r ->
heap_ptr_at en hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n(table_address r) ->
storage_cache_sites en (retained_read_regions bs r) ->
evaluate(after_storage_mark,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
exists next,heap_ptr_at last next /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
truncate_row last next r /\retained_read_row last next bo out bs r.
Proof.
intros D start Sys Here U P Row Link Hp Al Hi Floor Before Sites Run Time;pose proof(reached_trans _ _ _ _ _ _ Sys Here)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof Row as(Bs & (SlotD & SlotV) & BL & BH & Lo & Ready & Stride & Outside & Miss & Sep).
assert(Old:forall b n a,retained_read_regions bs r b n ->contained_word b n a ->w2n bs<=w2n a ->memory last a=memory en a).
{ intros b n a Region Cell Low;apply(storage_suffix_word input ctxt s0 k sys en last rv bs hp a lower (retained_read_regions bs r) D Sys Here U P Hp Hi Bs Floor Low);[|exact Sites|exact Run|exact Time].
exists b,n;split;[exact Region|split;[exact Cell|]];destruct Region as[(-> & ->)|Seg];[lia|].
destruct Ready as(L & Width & Wide & Content);exact(reusable_table_contents_segments en hp _ _ _ _ Content L Wide b n Seg). }
destruct(returning_marked_heap_floor after_storage_mark en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Range:heap_in_range en).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post QG.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_storage_mark,en)At eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(New:truncate_row last next r).
{ apply(widen_truncate_row last hp next r (proj1 Span));apply(truncate_row_segments en last hp r Link Dom Byte).
intros b n a Seg [Low End];destruct Ready as(L & Width & Wide & Content).
destruct(reusable_table_contents_segments en hp _ _ _ _ Content L Wide b n Seg)as(_ & _ & Fit).
apply(Old b n a (or_intror Seg)(conj Low End)). destruct Content as(_ & _ & _ & _ & _ & pos & nx & live & slots & ((Header & Nodes & Order) & Keys & Ends & _) & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia. }
exists next;split;[exact H|split;[exact Align|split;[exact Span|split;[exact New|]]]].
split;[rewrite(run_keeps_key _ _ (proj1 Qdc.block_pointer_after_init) (after_storage_mark,en) C eq_refl _ _ Run);exact Bs|].
split;[split;[now rewrite Dom|unfold gas_cell in *;rewrite(Old bs 80 _ (or_introl(conj eq_refl eq_refl)));[exact SlotV|unfold contained_word|];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]|].
split;[exact BL|split;[lia|split;[exact Lo|split;[exact(proj1 New)|auto]]]].
Qed.
End QaEi.
