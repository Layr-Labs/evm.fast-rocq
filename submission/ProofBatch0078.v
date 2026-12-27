From Candidate Require Import ProofBatch0063 ProofBatch0057 ProofBatch0006 ProofBatch0023 ProofBatch0024 ProofBatch0000 ProofBatch0055 ProofBatch0074 ProofBatch0036 ProofBatch0042 ProofBatch0037 ProofBatch0005 ProofBatch0015 ProofBatch0014 ProofBatch0077 ProofBatch0059 ProofBatch0073 ProofBatch0009 ProofBatch0054 ProofBatch0022 ProofBatch0067 ProofBatch0018 ProofBatch0053 ProofBatch0020 ProofBatch0016 ProofBatch0064 ProofBatch0056 ProofBatch0027 ProofBatch0013 ProofBatch0004 ProofBatch0035 ProofBatch0011 ProofBatch0001 ProofBatch0003 ProofBatch0007 ProofBatch0008 ProofBatch0012 ProofBatch0026 ProofBatch0030 ProofBatch0046 ProofBatch0068 ProofBatch0072 ProofBatch0047 ProofBatch0043 ProofBatch0070 ProofBatch0071 ProofBatch0044 ProofBatch0051 ProofBatch0069 ProofBatch0045 ProofBatch0019 ProofBatch0010 ProofBatch0076 ProofBatch0066 ProofBatch0038 ProofBatch0039 ProofBatch0052 ProofBatch0034 ProofBatch0058 ProofBatch0033 ProofBatch0025 ProofBatch0049 ProofBatch0031 ProofBatch0028 ProofBatch0041 ProofBatch0061 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0017 ProofBatch0032 ProofBatch0065 ProofBatch0060 ProofBatch0075 ProofBatch0021.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.

Module Q1H.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qkx Qaj Qab Qan QN QT Qel QIP QZU QjL Qbt QeX Qbp Qag Qac Qa4 QbC Qaa QG QQ QJ.
Open Scope N_scope.
Import QGB Qmf Qvk Qa9 Qbg Qab Qaa Qaf.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only.
Section Effects.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis M:mapped start.
Hypothesis transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis framed:forall x y,state_frame y=state_frame x ->P x ->P y.
Local Lemma lexical_handled_call f args tag key h:tag=strlit "EvmErr" ->
preserves_lexical_invocation root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args)f args ->
ProofBatch0063.Qmf.preserves_lexical_phrase root start P h ->ProofBatch0063.Qmf.preserves_lexical_phrase root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args).
Proof.
intros Tg Fn Hp s r t At Live E Flow;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _) as [[b [ls rt]]|] eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0) eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt) by(exists vs;auto).
destruct(evaluate(b,_)) as [[res|] u] eqn:B in E;[destruct res as [| | | |v|tag' exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _) in E;[injection E as <- <-;contradiction|].
pose proof(Fn _ _ _ _ _ _ At Live Enter B I) as Before;injection E as <- <-;match goal with |-P ?z=>exact(framed u z eq_refl Before) end.
- destruct(bool_decide(tag'=tag))eqn:Tq in E.
+ apply bool_decide_spec in Tq;subst tag'.
destruct(FLOOKUP(eshapes s)tag)as[sh|]eqn:Sh in E;[|injection E as <- <-;contradiction].
match type of E with context[if ?c then _ else _]=>destruct c eqn:V in E end;[|injection E as <- <-;contradiction].
apply andb_true_iff in V as(V1 & V2);apply bool_decide_spec in V1.
pose proof(Fn _ _ _ _ _ _ At Live Enter B Tg)as Before.
refine(Hp _ _ _ _ _ E Flow).
* eapply lrs;[exact At|exact(l_handler None tag key h f args s b ls rt exn u sh Enter B Sh V1 V2)].
* match goal with |-P ?z=>exact(framed u z eq_refl Before) end.
+ injection E as <- <-;cbn in Flow.
pose proof(Fn _ _ _ _ _ _ At Live Enter B Flow)as Before.
match goal with |-P ?z=>exact(framed u z eq_refl Before) end.
Qed.

Hypothesis global:forall k e,k=strlit "ev" \/k=strlit "cur_cont" ->ProofBatch0063.Qmf.preserves_lexical_phrase root start P(Assign Global k e).
Hypothesis store:forall de dv,return_store(panLang.Store de dv)=true ->ProofBatch0063.Qmf.preserves_lexical_phrase root start P(panLang.Store de dv).
Hypothesis calls:forall site f args,finish_allow f=true ->calls_here site f args ->preserves_lexical_invocation root start P site f args.
Local Lemma checked_finish_phrase leaf q:
(forall p,leaf p=true ->ProofBatch0063.Qmf.preserves_lexical_phrase root start P p) ->
invariant_check leaf(writes_or_reads finish_allow)q=true ->ProofBatch0063.Qmf.preserves_lexical_phrase root start P q.
Proof.
intros Leaves Check s r z Route Live E Flow.
pose proof(path_mapped _ _ _ _ M (lreach_reached _ _ _ _ Route))as Ms.
refine(mapped_lexical_check q s P leaf (writes_or_reads finish_allow) Ms (fun x y _=>transfer x y) _ _ Check r z Live E Flow).
- intros p H x o t At;apply(Leaves p H x o t(join_lexical_paths _ _ _ _ _ _ Route At)).
- intros site f args Ok Here x body ls rt o t At Own En R Fin.
pose proof(join_lexical_paths _ _ _ _ _ _ Route At)as Path.
apply orb_true_iff in Ok as[Read|Write];[|exact(calls site f args Write Here x body ls rt o t Path Own En R Fin)].
pose proof(proj1(path_mapped _ _ _ _ M (lreach_reached _ _ _ _ Path)))as C.
destruct En as(vs & _ & Lookup & _);rewrite C in Lookup.
destruct(evaluate_invariants _ _ _ _ R)as(D & _ & B & _).
exact(transfer x t(arithmetic_reader_sound 5 f Read vs body ls rt Lookup (set_locals ls(dec_clock x))t o C R) D B Own).
Qed.
Local Lemma lexical_read p:base_leaf p=true ->ProofBatch0063.Qmf.preserves_lexical_phrase root start P p.
Proof.
intros Read x r z At L E _;destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
apply(transfer x z);[|exact D|exact B|exact L].
exact(arithmetic_read_only_sound _(arithmetic_reader_sound 5)p Read x z r(proj1(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)))E).
Qed.
Theorem lexical_finish_effects:ProofBatch0063.Qmf.preserves_lexical_phrase root start P(function_body guestFn_finish_child).
Proof.
refine(checked_finish_phrase (finish_test return_handler) _ _ return_finish_checked).
intros p Test;destruct(finish_test_cases return_handler p Test)as[B|[(k & e & -> & K)|[(e & ->)|(tag & key & h & f & args & -> & Tg & -> & H)]]].
- exact(lexical_read p B).
- exact(global k e K).
- intros x r z At L E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _ <-;
match goal with |-P ?z=>exact(framed x z eq_refl L) end.
- subst tag;apply lexical_handled_call;[reflexivity|apply calls;[reflexivity|cbn;split;reflexivity]|].
refine(checked_finish_phrase return_handler h _ H).
intros q Pass;apply orb_true_iff in Pass as[B|S];[exact(lexical_read q B)|].
destruct q;cbn[return_store]in S;try discriminate S;now apply store.
Qed.
End Effects.
End Q1H.

Module Q2k.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qr0 QLR QKd QBr QGB QRL QJm QPA Qbt QbC Qa4 QaK QbL QU QN QT QJ Qaf Qab QQ Qlj QeO Qah QaE QiL QY QaU ProtectedGlobal QIo Qqn QdO Qan Qaw Qas Qb5 Qf1 Qkx QkK QbS Qbp Qad Qae QaD Qac Qaq.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition journal_binding_keys:=[journal_key;strlit "journal";strlit "journal_cap"].
Local Definition binding_check f:=forallb(fun k=>globals_check k(routine_keeps_global k 6)(ep_bodyof f))journal_binding_keys.
Local Example nonjournal_finish:forallb(fun f=>match classify_finish f with
|finish_other=>true|_=>binding_check f end)finish_names=true.
Proof. vm_compute;reflexivity. Qed.

Import Q1H Qmf Qa9 Qbc.
Section Finish.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)
(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.





End Finish.
End Q2k.

Module QZp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qvg QU QQ QG QT QN Qah QaW QIo Qqn.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma matched_access_frame {F}(call z:state 64 F) child rv:
mapped call ->has_word call(strlit "child")child ->
snapshot_covers(memory call)child 168 264 ->snapshot_covers(memory call)child 176 272 ->
evaluate(function_body guestFn_rollback_child_access,call)=(Some(panSem.Return rv),z) ->scratch_frame call z.
Proof.
intros M Child Ac St Run;destruct(unchanged_child_rollback call z child rv M Child Ac St Run)as(_ & Words).
split;[|intros;apply Words]. intros k Member.
refine(full_globals_sound k _ (preserves_key_sound k 12) (function_body guestFn_rollback_child_access) _ call z _ (proj1 M) Run).
destruct Member as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
Qed.
End QZp.

Module QbjJ.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaT Qaj QY Qmy Qi3 Qau QhG Qa1 Qdj QaI QaC QQ Qm5.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Lemma empty_union_state {F}(s t:state 64 F) src rv:
has_word s(strlit "src")src ->gas_cell s src 24=panSem.Word(n2w 0) ->
evaluate(union_body,s)=(Some(panSem.Return rv),t) ->memory t=memory s /\ globals t=globals s.
Proof.
intros Src Count E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(cap & z & Read & Body & ->).
pose proof(list_field_value s _ src 24 _ _ Src Count Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(i & last & [= <-] & Run & ->).
lazymatch type of Run with evaluate(Seq (While ?g ?b) _,?en)=_=>set(entry:=en)in Run;
assert(G:eval entry g=Some(ValWord(n2w 0)))by(unfold entry;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity) end.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run;cbn iota in Run.
apply return_zero_state in Run;subst last;split;reflexivity.
Qed.
Lemma empty_return_table_state {F}(s t:state 64 F) ev child src rv:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->has_word s(strlit "child")child ->
gas_cell s child 136=panSem.Word src ->gas_cell s src 24=panSem.Word(n2w 0) ->
(child+n2w 136)%w<>(ev+n2w 96)%w ->(src+n2w 24)%w<>(ev+n2w 96)%w ->
evaluate(log_loop_tail,s)=(Some(panSem.Return rv),t) ->
globals t=globals s /\ (forall a,a<>(ev+n2w 96)%w ->memory t a=memory s a).
Proof.
intros C Ev Ch Src Count Apart Header Run.
destruct(return_after_store _ _ _ _ _ _ Run)as(u & Store & Tail).
pose proof(sum_store_frame _ _ _ _ _ _ (gas_address_eval s _ ev 96 Ev) Store)as Keep.
destruct(store_keeps_bindings _ _ _ _ Store)as(L & Gl).
assert(Cu:code u=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Store) C).
assert(K:has_word u(strlit "child")child)by(unfold has_word;rewrite L;exact Ch).
assert(S:gas_cell u child 136=panSem.Word src)by(unfold gas_cell;rewrite Keep by exact Apart;exact Src).
assert(N:gas_cell u src 24=panSem.Word(n2w 0))by(unfold gas_cell;rewrite Keep by exact Header;exact Count).
destruct(call_then_return _ _ _ _ _ _ Tail)as(args & b & ls & sh & out & z & Args & Look & Call & End).
change(extra.OPT_MMAP(eval u)[frame_slot 136;child_gas_load 136]=Some args)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval u(frame_slot 136))as[dst|]eqn:D;[|discriminate].
destruct(eval u(child_gas_load 136))as[srcv|]eqn:R;[|discriminate].
injection Args as <-;pose proof(list_field_value u _ child 136 src srcv K S R)as ->.
assert(Fn:FLOOKUP guest_table(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(union_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cu,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_=>assert(B:has_word entry(strlit "src")src)by(unfold has_word;reflexivity);
pose proof(empty_union_state entry z src out B N Call)as[Same Keys] end.
apply return_zero_state in End;subst t;split;[change(globals z=globals s);rewrite Keys;exact Gl|];intros a Ne;change(memory z a=memory s a);rewrite Same;apply Keep,Ne.
Qed.
Theorem empty_collections_state {F}(s t:state 64 F) ev child logs src rv:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->has_word s(strlit "child")child ->
gas_cell s child 88=panSem.Word logs ->gas_cell s logs 8=panSem.Word(n2w 0) ->
gas_cell s child 136=panSem.Word src ->gas_cell s src 24=panSem.Word(n2w 0) ->
(child+n2w 136)%w<>(ev+n2w 96)%w ->(src+n2w 24)%w<>(ev+n2w 96)%w ->
evaluate(after_repayment,s)=(Some(panSem.Return rv),t) ->globals t=globals s /\ (forall a,a<>(ev+n2w 96)%w ->memory t a=memory s a).
Proof.
intros Code Ev Child Logs Empty Src Count Apart Header Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(cl & last & Read & Body & ->).
pose proof(list_field_value s _ child 88 _ _ Child Logs Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n & z & N & B & ->).
set(one:=set_var(strlit "cl")(ValWord logs)s)in *.
assert(Cl:has_word one(strlit "cl")logs)by(unfold one,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(list_field_value one _ logs 8 _ _ Cl Empty N)as ->.
destruct(returned_decl _ _ _ _ _ _ _ B)as(ptr & v & P & More & ->).
destruct(returned_decl _ _ _ _ _ _ _ More)as(i & w & [= <-] & Tail & ->).
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in Tail end.
assert(G:eval entry log_loop_guard=Some(ValWord(n2w 0))).
{ change(eval entry(Cmp Less (Var Local(strlit "i"))(Var Local(strlit "n")))=Some(ValWord(n2w 0))).
unfold entry,one;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(evaluate(Seq log_while log_loop_tail,entry)=(Some(panSem.Return rv),w))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
rewrite evaluate_eqn in Tail;cbn[log_while evaluate_body]in Tail;rewrite G in Tail;cbn iota in Tail.
assert(Ch:has_word entry(strlit "child")child)by(unfold entry,one,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Child).
exact(empty_return_table_state entry w ev child src rv Code Ev Ch Src Count Apart Header Tail).
Qed.
End QbjJ.

Module Qb9S.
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
Import QT QN QU Qlm Qng QQ QBi QyT QaZ Qa1 Qm3 Qmg QgB.
Import asm.
Import panLang.
Open Scope N_scope.

Import QD5 Qli Qhx QtE Qq0 QrA Qvi QbV.

Import QvQ QcG QrL QrR QgF QaF QaO QdG.
Import QaT Qat Qfn Qaj QaC.
Import QaI Qa6.
Import Qhz.
Local Opaque evaluate.
Import Qmy.


Import QhG.

Import QY.

Import Qc0 QbD QhV QaC.
Import QbJN QbJO QJ Qaa.
Import QbL Qaq Qdj QaM Qag Qcc ProtectedGlobal QaG QgY QEP Qcs.
Definition refund_prefix_state {F}(p tail:prog 64):=forall(s t:state 64 F) parent child ret,
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->has_word s(strlit "child")child ->
w2n parent+280<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F),evaluate(tail,u)=(Some(panSem.Return ret),last) /\memory t=memory last /\code u=guest_table /\
FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent) /\has_word u(strlit "child")child /\
globals t=globals last /\ globals u=globals s /\ (forall a,outside_refund parent a ->memory u a=memory s a).
Lemma adjust_prefix_state {F} i op q tail:List.In i [64;72;184;192] ->@refund_prefix_state F q tail ->
@refund_prefix_state F (Seq(adjust_slot i op)q)tail.
Proof.
intros I Next s t parent child ret C Ev Ch Room Run.
destruct(return_after_store _ _ _ _ _ _ Run)as(u & Put & Rest).
destruct(store_keeps_bindings _ _ _ _ Put)as(L & G).
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent))by(rewrite G;exact Ev).
assert(K:has_word u(strlit "child")child)by(unfold has_word;rewrite L;exact Ch).
destruct(Next u t parent child ret (eq_trans(evaluate_code_invariant _ _ _ _ Put) C) Eu K Room Rest)
as(z & last & T & Mem & Cz & Ez & Chz & Gz & Gs & Kept).
exists z,last;split;[exact T|split;[exact Mem|split;[exact Cz|split;[exact Ez|split;[exact Chz|]]]]].
split;[exact Gz|split;[now rewrite Gs,G|]].
intros a Sep;rewrite Kept by exact Sep.
destruct(stored_value _ _ _ _ Put)as(v & V);destruct(op_returns_word _ _ _ _ V)as(w & ->).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval s _ parent i Ev) V Put)as(_ & _ & Other).
apply Other,Sep,I.
Qed.
Lemma refund_stores_state {F} tail:@refund_prefix_state F (repay_stores tail)tail.
Proof.
do 3(apply adjust_prefix_state;[cbn;auto|]).
intros s t parent child ret C Ev Ch _ Run;exists s,t;auto 8.
Qed.
Lemma refund_region_state {F} tail:@refund_prefix_state F (repay_region tail)tail.
Proof.
intros s t parent child ret C Ev Ch Room Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & last & _ & Body & ->).
set(entry:=set_var repay_key v s)in *.
set(test:=If (Cmp Lower (frame_slot 192) repay_value)(Assign Local repay_key(frame_slot 192))panLang.Skip).
change(evaluate(Seq test (repay_stores tail),entry)=(Some(panSem.Return ret),last))in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(test,entry))as[[ex|]u]eqn:Test.
{ injection Body as -> ->;exfalso;exact(falls_through_sound test eq_refl entry _ _ Test). }
pose proof(read_only_sound _ (@no_reads_sound F) test eq_refl entry u _ C Test)as MG.
assert(Mu:memory u=memory s)by exact(f_equal fst MG).
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent))by(rewrite(f_equal snd MG : globals u=globals entry);exact Ev).
assert(ChU:has_word u(strlit "child")child).
{ unfold has_word;rewrite(framed_sound (strlit "child") test eq_refl _ _ _ Test Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ch. }
destruct(refund_stores_state tail u last parent child ret (eq_trans(evaluate_code_invariant _ _ _ _ Test) C) Eu ChU Room Body)
as(z & fin & End & Mlast & Cz & Ez & K & Gz & Gs & Keep).
exists z,fin;split;[exact End|split;[exact Mlast|split;[exact Cz|split;[exact Ez|split;[exact K|]]]]].
split;[exact Gz|split;[rewrite Gs;exact(f_equal snd MG)|]].
intros a Sep;rewrite Keep,Mu by exact Sep;reflexivity.
Qed.
End Qb9S.

Module Q2l.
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
Import QT QN QU Qlm Qng QQ QBi QyT QaZ Qa1 Qm3 Qmg QgB.
Import asm.
Import panLang.
Open Scope N_scope.

Import QD5 Qli Qhx QtE Qq0 QrA Qvi QbV.

Import QvQ QcG QrL QrR QgF QaF QaO QdG.
Import QaT Qat Qfn Qaj QaC.
Import QaI Qa6.
Import Qhz.
Local Opaque evaluate.
Import Qmy.


Import QhG.

Import QY.

Import Qc0 QbD QhV QaC.
Import QbJN QbJO QJ Qaa.
Import Qaq QZ Qdj QaG QbbG QEP.
Import QbjJ Qb9S.
Lemma below_refund parent a:w2n parent+280<=dimword 64 ->w2n a<w2n parent ->outside_refund parent a.
Proof. intros P Low i [<-|[<-|[<-|[<-|[]]]]] Eq;subst a;rewrite frame_slot_offset in Low by lia;lia. Qed.
Lemma collection_below_parent child field handle count parent:field<280 ->w2n handle+count<w2n child ->
w2n child+280<=w2n parent ->w2n parent+280<=dimword 64 ->
disjoint_cells(cells(empty_collection child field handle count))(fun a=>~outside_refund parent a).
Proof.
intros Fd H Kid P a [A|A] Alias;apply Alias,below_refund;[exact P| |exact P|].
- change(a=(child+n2w field)%w)in A;subst;rewrite frame_slot_offset by lia;lia.
- change(a=(handle+n2w count)%w)in A;subst;rewrite frame_slot_offset by lia;lia.
Qed.
Theorem empty_child_success_state {F}(s t:state 64 F) parent child logs tab ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
has_word s(strlit "child")child ->w2n parent+280<=dimword 64 ->w2n child+280<=w2n parent ->
w2n logs+24<=w2n child ->w2n tab+88<=w2n child ->
holds(empty_collection child 88 logs 8)(memory s) ->holds(empty_collection child 136 tab 24)(memory s) ->
evaluate(function_body guestFn_incorporate_child_on_success,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\ (forall a,outside_refund parent a ->a<>(parent+n2w 96)%w ->memory t a=memory s a).
Proof.
intros Code Ev Child Room Gap Lr Tr Logs Table Run.
assert(Sep:separate_child parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by lia;lia. }
rewrite success_merge_site in Run;destruct(merge_call_cut _ _ _ _ _ Code Child Run)as(en & post & mid & value & Merge & Gen & Men & Kid & Gmid & Mmid & Lmid & Tail & First).
assert(G:FLOOKUP(globals en)(strlit "ev")=Some(ValWord parent))by(rewrite Gen;exact Ev).
destruct(child_return_cells _ _ _ _ _ G Kid Sep Merge)as(Gl & _ & Outside).
assert(Parent:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord parent))by(rewrite Gmid,Gl;exact G).
assert(Ch:has_word mid(strlit "child")child)by(unfold has_word;rewrite Lmid;exact Child).
destruct(return_after_store _ _ _ _ _ _ Tail)as(w & Add & Repay).
destruct(merge_slot_effect _ _ _ _ 192 Parent Ch Add)as(ps & cs & _ & _ & _ & Other).
destruct(store_keeps_bindings _ _ _ _ Add)as(Lw & Gw).
assert(Ew:FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent))by(rewrite Gw;exact Parent).
assert(Kw:has_word w(strlit "child")child)by(unfold has_word;rewrite Lw;exact Ch).
assert(Cmid:code mid=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ First) Code).
destruct(refund_region_state after_repayment w t parent child ret (eq_trans(evaluate_code_invariant _ _ _ _ Add) Cmid) Ew Kw Room Repay)
as(u & last & Finish & End & Cu & Eu & Ku & LastG & EntryG & Keep).
assert(Prefix:forall a,outside_refund parent a ->memory u a=memory s a).
{ intros a Out;rewrite Keep,Other,Mmid,Outside,Men;try reflexivity;try exact Out.
- intros i In;apply Out;destruct In as[<-|[<-|[<-|[]]]];cbn;auto.
- apply Out;cbn;auto. }
assert(W:writes_within(fun a=>~outside_refund parent a)(memory s)(memory u)).
{ intros a Clear;apply Prefix;destruct(classical_dec(outside_refund parent a));tauto. }
destruct(heap_frame _ _ _ _ W (collection_below_parent child 88 logs 8 parent ltac:(lia) ltac:(lia) Gap Room) Logs)as(_ & Ptr & Len).
destruct(heap_frame _ _ _ _ W (collection_below_parent child 136 tab 24 parent ltac:(lia) ltac:(lia) Gap Room) Table)as(_ & Src & Count).
destruct(empty_collections_state u last parent child logs tab ret Cu Eu Ku Ptr Len Src Count)as[Gs Last];try exact Finish;
try (intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia).
split;[now rewrite LastG,Gs,EntryG,Gw,Gmid,Gl,Gen|].
intros a Out Miss;rewrite End,Last,Prefix by assumption;reflexivity.
Qed.
End Q2l.

Module QIw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qvg QU QQ QG QT QN Qah QaW QIo Qqn.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Q2l QEP Qf1 QaK Qaq QbbG QaG QZ QY.
Definition empty_merge_input {F}(call:state 64 F)(parent:word 64):=
exists child,has_word call(strlit "child")child /\w2n child+280<=w2n parent /\
exists logs tab,w2n logs+24<=w2n child /\w2n tab+88<=w2n child /\
holds(empty_collection child 88 logs 8)(memory call) /\holds(empty_collection child 136 tab 24)(memory call).
Lemma empty_registered_merge {F}(call z:state 64 F) parent rv:
mapped call ->active_child call parent ->frame_record parent ->empty_merge_input call parent ->
evaluate(function_body guestFn_incorporate_child_on_success,call)=(Some(panSem.Return rv),z) ->scratch_frame call z /\gas_cell z parent 216=gas_cell call parent 216.
Proof.
intros M Parent Fr (child & Ch & Gap & logs & tab & LogFit & TabFit & Logs & Table) Run.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
destruct(empty_child_success_state call z parent child logs tab rv (proj1 M) Parent Ch
ltac:(change(dimword 64)with 18446744073709551616;lia) Gap LogFit TabFit Logs Table Run)as(G & W).
split.
2:{ apply W;[intros i I|];intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;cbn in *;lia);cbn in *;lia. }
split;[intros;now rewrite G|intros a Low;apply W].
- intros i I;apply(scratch_frame_slot_disjoint parent i a Fr);[cbn in I;lia|lia].
- apply(scratch_frame_slot_disjoint parent 96 a Fr);lia.
Qed.
End QIw.

Module QqV.
Import Base.
Import words.
Import panSem.
Import Qaq QZ QfH.
Open Scope N_scope.
Import Qa6.
Definition operand_stack_field(child a:word 64):=exists i,List.In i [8;16;232] /\a=(child+n2w i)%w.
Lemma operand_stack_field_offset child rec a:frame_record child ->w2n rec+104<=w2n child ->
operand_stack_field child a ->handler_outside child rec a /\w2n child<=w2n a.
Proof.
intros (_ & Fit & _) Gap (i & I & ->);change(w2n child+280<=2965299200)in Fit.
assert(L:i<=232)by(destruct I as[<-|[<-|[<-|[]]]];lia).
assert(Val:w2n(child+n2w i)%w=w2n child+i)by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
split;[split|lia].
- intros j Mask Eq.
assert(J:j<=192)by(destruct Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
apply(proj1(offset_equal child i j ltac:(change(dimword 64)with 18446744073709551616;lia) ltac:(change(dimword 64)with 18446744073709551616;lia)))in Eq.
destruct I as[<-|[<-|[<-|[]]]],Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];discriminate Eq || reflexivity.
- intro E;apply(f_equal w2n)in E;rewrite Val,frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QqV.

Module Qbyz.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbY Qid QwW Qays Qamk QaHe QaX Qar Q3l QavR QaD Qdw Qdt Qft QY Qac Qbn QjS QayX QcQ Qam Qey QU QG QQ QN QT Qaf QJ Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QaoD QaHQ QadY QaH Qve Qef.

Lemma reusable_storage_item {F}(s t:state 64 F) hp item index key value:
let r:=table_arrays_at item in let tab:=table_address item in
reusable_instance_ready s hp item ->has_word s(strlit "t")tab ->has_word s(strlit "ordinal")index ->
evaluate(function_body guestFn_htab_item,s)=
(Some(panSem.Return(panSem.RStruct [ValWord(n2w 1);ValWord key;ValWord value])),t) ->
exists count leaf,leaf_table_slot s tab 24 count /\w2n index<w2n count /\
memory s(order_slot(array_order r)index)=Word leaf /\
key=(array_keys r+leaf*n2w(Qar.table_stride item))%w /\
memory s(node_field_word(array_nodes r)leaf(n2w 8))=Word value /\
owned_query(table_bytes item)(instance_segments item)key.
Proof.
intros r tab Ready T I Run.
pose proof Ready as Ready0.
destruct Ready as(_ & _ & _ & _ & _ & _ & _ & _ & count & next & live & slots & Lay & _ & _ & _ & _ & _ & Shape).
destruct Lay as(_ & _ & _ & _ & _ & _ & Stride & Keys & Nodes & Count & Order).
destruct(item_return_cases _ _ _ _ _ _ T I Count Run)as[Bad|(Below & Tail)];[discriminate Bad|].
destruct Shape as[(-> & _)|(_ & root & tag & Tree & _)].
- change(w2n index<0)in Below;lia.
- destruct Tree as(_ & _ & _ & _ & _ & _ & _ & _ & Rows).
destruct(Rows index Below)as(leaf & Selected & Live).
destruct(storage_item_returns_live_row _ _ _ _ _ _ _ _ _ _ _ T I Count Keys Stride Order Selected Nodes Run)
as[Bad|(_ & Values)];[discriminate Bad|].
injection Values as Key Value.
exists count,leaf;repeat first[split;[assumption|]|assumption|exact(eq_sym Value)].
split;[exact(eq_sym Value)|].
apply(indexed_row_key_owned s hp item key Ready0).
exists index,count,(array_keys r),(n2w(Qar.table_stride item)),(array_order r),leaf.
repeat first[split;[assumption|]|assumption].
Qed.
End Qbyz.

Module QxQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QajD Qays Qamk QaDN QaIz QaHQ QaHe Qid QwW Qar QaX QaD Qdt Qdw QcQ Qac QU QG QQ QN QT Qaf QJ Qaa.
Open Scope N_scope.

Import QaIA Qbyz QadY QaH QaoD QjS.
Import QbK.
Import Q8d.
Import Qae Qad QN6 Qab Qam QafW QaeH Ql2 QlH Q9x.
Import Q8b Qa3 Qdh QaQ QaR Qa2 Qaw.
Definition covers_runtime_lookup {F}(en:state 64 F)bs tx msg owns (X:word 64->N->Prop):=
forall hp old fresh warm,heap_ptr_at en hp ->List.Forall2(represents_block_row en bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row en tx)tx_rows fresh ->List.Forall2(represents_block_row en msg)message_access_rows warm ->
reusable_instance_group en hp owns((old++fresh)++warm) ->forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->
exists b n,X b n /\contained_word b n a.
End QxQ.

Module Qall.
Import Qaw.
Import QkL.
Import Base Classical.
Import words.
Import panSem.
Import QaH Qbi QaQ QaR Qad Qa2 Qbe QbK Qar QaD QU Qbw Qam QbW Qbd QxQ Qdh QHK Qcq Qb8 Qa3 Qdl.
Open Scope N_scope.
Definition all_runtime_rows {F}(en:state 64 F)bs tx msg owns (P:list table_instance->Prop):=
forall hp old fresh warm,heap_ptr_at en hp ->
List.Forall2(represents_block_row en bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row en tx)tx_rows fresh ->
List.Forall2(represents_block_row en msg)message_access_rows warm ->
reusable_instance_group en hp owns((old++fresh)++warm) ->P((old++fresh)++warm).
Theorem runtime_row_property_return {F}(s t:state 64 F)bs tx msg fence first hp (stop:word 64) owns X:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->all_runtime_rows s bs tx msg owns X ->
(forall os fs ws,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->List.Forall2(represents_block_row s msg)message_access_rows ws ->
reusable_instance_group s hp owns((os++fs)++ws) ->
forall a,lookup_layout_cell bs tx msg((os++fs)++ws)a ->memory t a=memory s a) ->
all_runtime_rows t bs tx msg owns X.
Proof.
intros (h & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds) H Grow Dom Byte Cov Frame.
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof(Frame old fresh warm Block Tx Warm Gr)as Keep.
assert(Final:reusable_instance_group t stop owns((old++fresh)++warm)).
{ apply(runtime_group_data_frame s t hp stop _ _ Gr Grow Dom Byte);intros r b len a I Seg W;apply Keep;right;right;right;exists r,b,len;auto. }
assert(Bt:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tt:List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Wt:List.Forall2(represents_block_row t msg)message_access_rows warm).
{ apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate. }
intros h os fs ws P B T W G.
assert(SameOld:old=os).
{ apply(reusable_bound_rows_agree t stop h bs _ _ _ Bt B);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;left;apply in_or_app;auto. }
assert(SameFresh:fresh=fs).
{ apply(reusable_bound_rows_agree t stop h tx _ _ _ Tt T);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;left;apply in_or_app;auto. }
assert(SameWarm:warm=ws).
{ apply(reusable_bound_rows_agree t stop h msg _ _ _ Wt W);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;auto. }
subst os fs ws;exact(Cov hp old fresh warm H Block Tx Warm Gr).
Qed.

Theorem lookup_coverage_return {F}(s t:state 64 F)bs tx msg fence first hp (stop:word 64) owns X:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->covers_runtime_lookup s bs tx msg owns X ->
(forall os fs ws,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->List.Forall2(represents_block_row s msg)message_access_rows ws ->
reusable_instance_group s hp owns((os++fs)++ws) ->
forall a,lookup_layout_cell bs tx msg((os++fs)++ws)a ->memory t a=memory s a) ->
covers_runtime_lookup t bs tx msg owns X.
Proof.
apply(runtime_row_property_return s t bs tx msg fence first hp stop owns
(fun group=>forall a,lookup_layout_cell bs tx msg group a ->exists b n,X b n /\contained_word b n a)).
Qed.
End Qall.

Module Q20.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qaq QZ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf Qaa QhT QbM Qbf QdL QaF QaO QbB Qca Qbz Qlu QBb Qac QaA Qau Qao QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qaw.
Import Qk4 QaU Qhp Qd8 Qaq QZ Qab Qmj Qc5 Qbf QiO QaB QDJ Qag QbO QdU.
Import Parameters.
Import QC6 Qg1 Qrk Qmt Qaa QjL Qu4 QaZ QpT Qec QF8 QDI QsI Qaj.
Import QZT Qok Qah.
Import Qem QaT Qc1 Qa4 QAR QKa.
Import QdB Qhh QaQ Qbk Qad Qae QaY.
Import QRL QJm Qb5 QbG Qkx QkK QdO QGB QW0 Q1U QIo Qqn Qab Qan Qbt QbC QqV Qbg.
Import Qo2 QaaU Qa8e QNG Qqy Qg9 Qbn QeL QbL Qf1 QeJ.
Import alignment.
Import Qb9M QgX QkL QHK Qdh Qbi QaH QbK QaX Qhu QZ3 Qar QdC Qdu Qby QRr QgT QjX Qam Q1y Qd7 Qae Qdf.
Import Qall Qa2 Qbe Qa3 QaR.
Section ReturnArea.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation step:=(registered_frame_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition return_area(s:state 64 F)(dst:word 64)(size:N):=
w2n packet<=w2n dst /\(forall hp,heap_ptr_at s hp ->w2n dst+size<=w2n hp) /\
rows_avoid_buffer s bs tx msg owns dst size /\
return_buffer_catalog s bs pl rows n bo arr tx log buf ws dir floor packet bytes dst size.
Theorem reused_area_result(s t:state 64 F) ev dst cap len rv:
mapped s ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
active_child s ev ->frame_record ev ->has_word s(strlit "n")len ->
eval s(gas_load(strlit "ev")216)=Some(ValWord cap) ->eval s(gas_load(strlit "ev")144)=Some(ValWord dst) ->
len<>n2w 0 ->w2n len<=w2n cap ->return_area s dst(w2n cap) ->
evaluate(function_body guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
(gas_cell t ev 144=gas_cell s ev 144 /\gas_cell t ev 216=gas_cell s ev 216 /\return_area t dst(w2n cap)) /\(registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
forall a,watch a ->memory t a=memory s a).
Proof.
intros M Room Before Ev Fr Arg Cap Dst NZ Fits (After & Bounds & Separated & Catalog) Run (Tables & Original).
pose proof Tables as(hp & os & fs & ws0 & Ptr & Al & Max & BsEnd & TxEnd & Fence & Msg & FF & _).
pose proof(Bounds hp Ptr)as Fit.
pose proof(returned_retdata_body_length s t len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
destruct(source_work_total statement_steps(function_body guestFn_set_retdata)s)as(k & Work).
destruct(reused_retdata_body s t ev dst cap len rv k (proj1 M) Ev Arg Cap Dst NZ Fits Small ltac:(pose proof(w2n_lt hp);lia) Run Work)
as(_ & Keys & _ & Keep).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Outside:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n dst \/w2n dst+w2n cap<=w2n a) ->memory t a=memory s a).
{ intros a Low Sep;apply Keep;[destruct Sep;[left|right];lia|apply(scratch_frame_slot_disjoint ev 152 a Fr);[lia|change(w2n hp<=scratchStart)in Max;lia]]. }
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Tables Ptr)as(old & fresh & warm & Block & Tx & Warm & Gr & Recover).
assert(KeepLookup:forall os fs warm,
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->
List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns((os++fs)++warm) ->
forall a,lookup_layout_cell bs tx msg((os++fs)++warm)a ->memory t a=memory s a).
{ intros o f w B0 T0 W0 G0.
intros a [B|[T|[MsgCell|(r & b & n0 & I & Seg & Cell)]]];apply Outside;unfold contained_word in *;try lia;try(left;lia).
+ destruct(proj1(proj1 G0 r I))as(Base & Width & Wide & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b n0 Seg)as(_ & _ & End);lia.
+ pose proof(Separated hp o f w Ptr B0 T0 W0 G0 r I b n0 Seg)as Far;unfold segment_apart in Far;destruct Far;[right|left];lia. }
assert(C:return_buffer_catalog t bs pl rows n bo arr tx log buf ws dir floor packet bytes dst(w2n cap)).
{ refine(area_edits_keep_buffer s t bs pl rows n bo arr tx log buf ws dir floor hp hp msg fence first owns packet bytes dst(w2n cap)
_ M Catalog Ptr Top (N.le_refl _) Tables Separated ltac:(lia) _ (Keys _)(Keys _) Dom Byte Outside).
intros h parts records zones idx D Name Ready (Saved & Written & IX) Apart;exact(conj Saved(conj Written(IX idx Name Ready Apart))). }
assert(Cells:forall i,List.In i [144;216] ->gas_cell t ev i=gas_cell s ev i).
{ pose proof Fr as(Floor & Roof & _);change(w2n heap_limit<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof.
assert(S:2965299200<dimword 64)by(vm_compute;reflexivity).
intros i I;apply Keep;[right|intro Eq;apply(f_equal w2n)in Eq];destruct I as[<-|[<-|[]]];rewrite ?frame_slot_offset in * by lia;lia. }
split.
- split;[apply Cells;cbn;tauto|split;[apply Cells;cbn;tauto|]].
split;[exact After|split].
+ intros h H;unfold heap_ptr_at in Top,H;rewrite Top in H;injection H as <-;exact Fit.
+ split;[|exact C].
exact(runtime_row_property_return s t bs tx msg fence first hp hp owns
(fun group=>forall r,List.In r group ->forall b len,instance_segments r b len ->segment_apart dst(w2n cap)b len)
Tables Ptr (N.le_refl _) Dom Byte Separated KeepLookup).
- split;[split|].
+ apply(Recover t hp Top Al(conj(N.le_refl _)Max)(Keys _)(Keys _)Dom Byte);exact(KeepLookup old fresh warm Block Tx Warm Gr).
+ destruct C as(h & parts & records & zones & o & f & ix & End & D & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Registered & _) & IX).
exists h,parts,records,zones,o,f,ix;do 17(split;[assumption|]);exact(conj Registered IX).
+ intros a W;apply Outside;pose proof(Before a W);[lia|left;lia].
Qed.
Theorem reused_area_step(s t:state 64 F) ev dst cap len rv:
mapped s ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
active_child s ev ->frame_record ev ->has_word s(strlit "n")len ->
eval s(gas_load(strlit "ev")216)=Some(ValWord cap) ->eval s(gas_load(strlit "ev")144)=Some(ValWord dst) ->
len<>n2w 0 ->w2n len<=w2n cap ->return_area s dst(w2n cap) ->
evaluate(function_body guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->step s t.
Proof.
intros M Room Before Ev Fr Arg Cap Dst NZ Fits Area Run Reg.
exact(proj2(reused_area_result s t ev dst cap len rv M Room Before Ev Fr Arg Cap Dst NZ Fits Area Run Reg)).
Qed.
End ReturnArea.
End Q20.

Module Qcww.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qaq QZ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf Qaa QhT QbM Qbf QdL QaF QaO QbB Qca Qbz Qlu QBb Qac QaA Qau Qao QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qaw.
Import Qk4 QaU Qhp Qd8 Qaq QZ Qab Qmj Qc5 Qbf QiO QaB QDJ Qag QbO QdU.
Import Parameters.
Import QC6 Qg1 Qrk Qmt Qaa QjL Qu4 QaZ QpT Qec QF8 QDI QsI Qaj.
Import QZT Qok Qah.
Import Qem QaT Qc1 Qa4 QAR QKa.
Import QdB Qhh QaQ Qbk Qad Qae QaY.
Import QRL QJm Qb5 QbG Qkx QkK QdO QGB QW0 Q1U QIo Qqn Qab Qan Qbt QbC QqV Qbg.
Import Qo2 QaaU Qa8e QNG Qqy Qg9 Qbn QeL QbL Qf1 QeJ.
Import alignment.
Import Qb9M QgX QkL QHK Qdh QaH QbK QaX Qhu QZ3 Qar QdC Qdu Qby QRr QgT QjX Qam Q1y Qd7 Qae Qdf.
Import Q20 Qall QxQ Qio QhU QfF QafW Qbj QbW Qcw Qbi.

Theorem fresh_registered_return_area {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top size:
mapped s ->registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
owns packet bytes ->table_heap_frame s t hp top ->w2n hp+size<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
return_area bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns t hp size.
Proof.
intros M (Tables & Catalog) Owned [H Top Al Grow BG TG Dom Byte Older] End Accounts Index.
pose proof Tables as(h & os & fs & ws0 & Ptr & A & Max & BsEnd & TxEnd & Fence & Msg & FF & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(eq_trans(eq_sym H)Ptr)as Eq;injection Eq as <-.
split;[pose proof(proj2(proj2(Fits _ _ Owned)));lia|split].
- intros h Hh;unfold heap_ptr_at in Top,Hh;rewrite Top in Hh;injection Hh as <-;exact End.
- split.
+ refine(runtime_row_property_return s t bs tx msg fence first hp top owns
(fun group=>forall r,List.In r group ->forall b len,instance_segments r b len ->segment_apart hp size b len)
Tables H (proj1 Grow) Dom Byte _ _).
* intros h os' fs' warm Hh B T W Gr r I b len Seg.
pose proof(eq_trans(eq_sym H)Hh)as EqH;injection EqH as <-.
destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Live).
right;exact(proj2(proj2(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b len Seg))).
* intros o f w B T W Gr a Cell;apply Older.
destruct Cell as[Block|[Tx|[Message|(r & b & len & I & Seg & C)]]];unfold contained_word in *;try lia.
destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b len Seg)as(_ & _ & Limit);lia.
+ pose proof Catalog as(h & parts0 & records0 & zones0 & o & f & ix & Hh & D0 & _ & _ & _ & _ & _ & Name & _ & _ & Ready & _).
pose proof(eq_trans(eq_sym H)Hh)as EqH;injection EqH as <-.
assert(Rt:instance_ready t top ix).
{ refine(joint_ready_frame s t hp top ix Ready (proj1 Grow) Dom Byte _).
intros b len a Seg In;apply Older;pose proof(instance_span s hp ix b len Ready Seg);unfold contained_word in *;lia. }
refine(transport_growing_packet_catalog s t bs pl rows n bo arr tx log buf ws dir floor packet bytes _ _ Catalog Dom Byte Index _).
intros h parts records zones old fresh Dir Regions Bind Group Separated Registered.
pose proof(eq_trans(eq_sym H)(proj1 Dir))as EqH;injection EqH as <-.
assert(Pieces:forall b n0,directory_read_piece s hp dir parts records zones b n0 ->forall a,contained_word b n0 a ->memory t a=memory s a).
{ intros b n0 Piece a In;apply Older;pose proof(directory_piece_bounds s hp dir parts records zones Dir b n0 Piece);unfold contained_word in *;lia. }
exists top,parts,records,zones;split;[exact(proj1 Grow)|split;[apply directory_growth_refl|split]].
* exact(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Top (proj1 Grow)(or_introl eq_refl)Accounts Pieces).
* split.
-- intros b n0 a ((q & length & Known & Lower & Upper) & Far) In.
apply Older;pose proof(proj1(proj2(proj2(proj2 Dir))) q length Known);unfold contained_word in *;lia.
-- split;[exact Registered|split].
++ intros b len Piece;left;exact(proj2(proj2(directory_piece_bounds s hp dir parts records zones Dir b len
(directory_read_piece_origin s t hp top dir parts parts records zones Dir Pieces b len Piece)))).
++ intros r Named R _ b len Seg;rewrite Index,Name in Named;unfold ValWord in Named.
assert(EqR:r=ix)by(apply(reusable_address_unique t top top r ix(fresh_instance_is_reusable _ _ _ R)(fresh_instance_is_reusable _ _ _ Rt));congruence).
subst r;left;exact(proj2(instance_span s hp ix b len Ready Seg)).
Qed.
End Qcww.

Module Q2L.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qg9 Qya Qjr QhL Qay QgV Qcg QaN QA4 Qbh QbG.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcn Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeO Qjf Qee QbL.
Import Qfd QaF QaO Qaj Qez Qim Qa4 Qiw QiD Qei.
Import Qf1 Qd8 Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdU Qir QbC Qag Qii QiR QdM Qhp Qbp Qm4 Qnf PlacedSites.
Import QpR QnP Qox Qg0 Qmu Qd6 Qa6 Qc0 Qbz QpM RunInvCont Qov.
Import QeJ QmA SiteEm QoH QoJ QoN QpW Qic Qf3.
Import Qog Qpa Qki QnV QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoE CoreSites2 Qon QoL Qkx Qm6 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qod QhI QnF QgR QnU QdR QkJ Qls QjR.
Import Qpn Qoy QeE QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qs9 Qte Qk9 QxO Qu6 QbA Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgh QAO QwQ QAo QAD Qr5 QcU QAG QA3 QsR.
Import QrF Qs1 Qe9 Qcr Quy Qgt Qga QbF Qh2 QwV.
Import QvO Qwd Qwr Qse Qp2 Qba QqL Qp9 Qea Qap.
Import QaV Qak QaP QbX Qbb QpG Qbc Qoa Qpf QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtq Qkk Qcb Qwf Qdx.
Import Qxt Qai Qnq Qh8 QfE QcL QeG Qxa QjK QbN.
Import QwC QeT Qes Qbm QgG QaH Qf0 Qq5 Qqt Qwn Qch QjE.
Import QAr Qx8 QAx Qnd Qau Qpi QsM Qwb Qhe Qw2.
Import QxM QzV Qbn Qda Qdj QhS Qcs Qn4 QlF QaM QcY QlO.
Import QkH Qhb Qca QnT Qff Qcm QtB QqR Qr6 QpQ Qr8.
Import QwL Qj8 QnX QnS QuU QxE QwM QxS Qg8 Qw1 QdT QqD.
Import Quu QvP QxF Qy0 Qo4 Qzr LowCells Qzy Qzz Qy1 Qy5 Qi6.
Import QbE QyE QzP QyF Qh1 QuD QAn Qav QcI.
Import QdX QAV QAP QzW QAm QmD Qk7 QyM QA2 QA1 QcC.
Import Qd3 Qbd QbI QbT Qas Qaz Qik Qbx Qeu QkA QaY Qfx.
Import QzQ QxT Qb6 Qqw Qdu QfF Qcd Qbr Qbv Qoj Qn3 QtI.
Import QvB Qn7 Qmw QwF Qx0 QdH QnW QnR Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdq QvY Qhw QpA Qvc Qlr Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrl Qwy Qar QaD QbH QAT Qfq QeB.
Import QfV QfN QaL QbY Qfa QbJ Qcz Qew Qfc Qa0 Qa5 QcH.
Import QdF Qbw Qdl Qdi QdP Qb9 QdA QdZ Qdd QcN QeK.
Import QdV Qex Qfj Qc9 Qfl Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5.
Import QeV Qgd Qge Qf8 Qgg Qgn Qgl Qgm Qfs Qek Qgp Qgi.
Import Qc2 QfX QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb4 Qf9 Qfz QgH Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeQ Qb2 Qgr Qc4 QcV QdN QeI Qet QdC Qe2.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeM Qfk Qb8 Qil Qe8.
Import QcB QcX Qe3 Qfg Qia Qfy QjM QcJ QqA QbQ QAU Qla.
Import QAs QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QAS QBq QBG QBl QCv QC0.
Import QBY QCC QvC QCE QC1 QCF QDe.
Import QkX QDq Qpl QCD QCZ QDa.
Import QnL QCs QCr QCY Qjn QkV QiU QbV Qko Qdy QBk.
Import QeU QkT QgP QdS Qhn QaB QjG Qiv Qig Qkm Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 QeC Qgb.
Import Qj5 QiY QlD Qkn QaI QeR QdQ QkU QaC Ql4 Qmv.
Import QaZ Qd0 Qci Qld QjD Qjh Qer QlY QlS Qk5 Qmi.
Import Qmh QmW Qmk Qmr Qmm QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlV QjY Qmq Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM Qie Qiu Qkt Qjl Qjs QlR Qtt QlA.
Import Qih Qsa Qsr QgZ QbM QsZ Qsl QtG Quh QuP.
Import QBx QBD QrH QBP QlT QBF QCe QDb QlQ QhT QCJ QDo.
Import Qj4 Qco QeW Qck QgN QeP Qcy Qcv QkN QbD Qfe.
Import QgO Qlo Qm2 Qna QhX QcD Qk0 Qjb QeZ QoK Qn1 Qu1.
Import QmX QmV Qns Qhk Qri QrJ QpL QdK Qem Qqd Qpc.
Import QDK QDF.
Import QCV Qtp Qs8 QDf QDp Qlv QCi QBH Qmg QDg QmS.
Import QhN Qly Qso Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCK QoW QCa Qdb QBf QAZ QAu Qzo Qtu QAL Qo7 Qlx.
Import Qbs Qyz QuR Qut QAY Qcc QsE QCI Qjt Qli QtQ Qq1.
Import Qvt Qzl QCp QCQ QsF Qsv.
Import QrP Qx4 QCH QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfY Qjc Qgc QjC Qj9 Qka QhE Qe7 Qcf.
Import QcE QcS Qib Qfp QhO Qg3 QeN Qkb Qg2 QjQ Qke Qeb.
Import Qgf QiK QjN Qkg Qkh QjS Qej Qe4 QcQ.
Import Qdt QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qlk QmO QkO Qj1 Qrb QjB Qqh Qi7 Qoc QiS.
Import Qt7 Qps Qwu QwJ QwK QwO Qwq Qwl QDP.
Import Qno QqQ Qc2.
Import QsO QrY Qrv QpH.
Import Qy6 QDX.
Import QDG Qne Ql6 QnQ Qjg QDr LinRel Qxh Qvs QwR Qx1 LinDom.
Import Qyp Qzi QDh.
Import QD7 Quv Qr3 QBg Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qww QyW QzY QAI QjT QqF QxU.
Import QeL Qm7 QrI Qu5 QCw QBB RmdEffect ShaEffect.
Import QD8.

Import QDY QCA Qlt Qno QqQ Qc2 Qpl.
Import Qvb Qyk Qx6 Qmb QCu QDv QmK Qwg Qp5 QyQ Qor.
Import Qpv QyB Qyw QC2 QA0 QCS Qyg QDw QCR QDx QyR.
Import QDS QBO Qqy QAB QDR QtU QDE QC9 QD9.
Import Qn5 Qui QD3 QEa QCL QEk Qyd QEo QpS QEb.
Import QoW Qg9 Qk9 QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB QnZ Qji QjP QcS Qad QaD Qi1 Qgz Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

 
Import QxN Qlp.
Import QN QQ Qa9 QJ Qan QU QaH Qos Qfw Quw QaE Qae Qat QdD Qa8 Qa1 Qha QcP Qbn Qbp Qag QxG Qhq QkV QlQ QdR Qn5 Qdv Qcj Qt5 QZ Qjg.
Import alignment.

Import Qdh QbU QlG QeE QaG QdD Qap.
Import QnM Qez QhI QkJ Qjv Qau Qaj QhC Qa8 Qbp.
Import QxN QEc Qa3 Qvq.
Import Qxd QBh QAe Qvo QxV Qc6 QbE Qaw Qaq Qjk Qay Qbh QBI QuG QN Qr9 QgW QaR QaJ Qas Qa7 Qbv QaE.
Open Scope N_scope.
Import QBQ Qwj Qzw QDi Qzm Qvq Qf7 Qpg Qof Qa8 Qt5 Qqf.
Import QsP Qxd QxV Qr9 QpS Qdb Qlp QZ Qas QgW.
Import QFF QBc QFa Qa9 QaB QzG QcR QCh QB5 QCq Qht Qab QAN Qrh.
Import QxG Qac.
Import Qar Qaw Qbl QbT Qbd Qbi.
Import QaQ QbK Qb0.
Import QEg.
Import QCg Qbx QiS QaH.
Import Qhq QyA QAH Qxg QfL Qbb QuF QFb QqG QaA Qws.
Import QE7.
Import Qs3 QzD QsA Qj3 Qam.
Import QFX QyG.
Import QGA.
Import Qa2 QaD Qd1 Qh3.
Import Qyh.
Import QC3 Qxz QzR QlK.


Import QEX QGt Qbe.
Import QGO.
Import QG3 QDT QBU.
Import QAC Qtc QzX.
Import QF2 QHk.
Import QzL QGL Qjq.
Import QFe Qfw QlH.
Import QGM QHl QBz Qos Qag.
Import QGS QiX Qlw Qh4.
Import QH8 QHo QHb QG7 QoG.
Import Qdl QaJ Qb9 QaR Qps.
Import QIc QvM QCM Qn8 Qdh.
Import QIv Qv0 Qw6 Qwp QIA QkV QuG QFM.
Import Qr0 QG4 Qa6R QaG QW8 Qft Qmy QPH QbE Qah Qau QkK QQ QiL QaE.
Local Opaque guest_table guestAst evaluate.
Program Definition keep_frame(c:footprint)(m0:word_heap):heap_assertion:={|cells:=c;holds:=fun m=>forall a,c a ->m a=m0 a|}.
Next Obligation. rewrite H by exact H1;exact(H0 a H1). Qed.
Example child_access_shape:function_body guestFn_rollback_child_access=Seq(trunc_call 168 264)(Seq(trunc_call 176 272)(panLang.Return(Const(n2w 0)))).
Proof. vm_compute;reflexivity. Qed.
Definition access_allow f:=existsb(fun g=>bool_decide(f=g))(List.map strlit["htab_truncate";"htab_del";"htab_find_leaf";"memeq"]).
Example access_keys:forallb(fun k=>forallb(Qah.entry_ok k access_allow)(functions guestAst) &&
Qah.keeps_key k access_allow(function_body guestFn_rollback_child_access))
[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
 


Import Qbft Qtc Qrh Qdh.


 
End Q2L.

Module Q3G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Q2k Qr0 QPA QaE Qas Qaq QIo Qqn QaK QQ Qah QaW Qvg QZp QIw Q2l Qo2 QbL Qf1 QdO QT QN QkK Qa4 QaU QiL Qaw QU QaG QeO QbS QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Import Qaj QG QaaU Qa8e QNG Qbk Qad Qae Qcww Qac.

Import QG4 Qbft Q2L QZ3 QaF QaO.
Section Reuse.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.


End Reuse.
End Q3G.

Module Q3H.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Q2k Qr0 QPA QaE Qas Qaq QIo Qqn QaK QQ Qah QaW Qvg QZp QIw Q2l Qo2 QbL Qf1 QdO QT QN QkK Qa4 QaU QiL Qaw QU QaG QeO QbS QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Section Footprints.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.









End Footprints.
End Q3H.

Module Q3I.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Q2k Qr0 QPA QaE Qas Qaq QIo Qqn QaK QQ Qah QaW Qvg QZp QIw Q2l Qo2 QbL Qf1 QdO QT QN QkK Qa4 QaU QiL Qaw QU QaG QeO QbS QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Import Qaj QG QaaU Qa8e QNG Qbk Qad Qae Qcww Qac.
Section Footprints.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.



End Footprints.
End Q3I.

Module Qb1P.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qr0 QLR QKd QBr QGB QRL QJm QPA Qbt QbC Qa4 QaK QbL QU QN QT QJ Qaf Qab QQ Qlj QeO Qah QaE QiL QY QaU ProtectedGlobal QIo Qqn QdO Qan Qaw Qas Qb5 Qf1 Qkx QkK QbS Qbp Qad Qae QaD Qac Qaq.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QJO Q3G Q2L QG4 QaG Qft QPH QW8 QbE Q2k Q3H Q3I Qvg QIw Qaj.
Inductive handled_child_return {F}(s:state 64 F):prog 64 ->option(result 64) ->Prop:=
| matched_access_case child rv:has_word s(strlit "child")child ->
snapshot_covers(memory s)child 168 264 ->snapshot_covers(memory s)child 176 272 ->
handled_child_return s (function_body guestFn_rollback_child_access)(Some(panSem.Return rv))
| empty_merge_case ev rv:active_child s ev ->frame_record ev ->empty_merge_input s ev ->
handled_child_return s (function_body guestFn_incorporate_child_on_success)(Some(panSem.Return rv))
| clear_retdata_case ev rv:active_child s ev ->frame_record ev ->has_word s(strlit "n")(n2w 0) ->
handled_child_return s (function_body guestFn_set_retdata)(Some(panSem.Return rv))
| grow_retdata_case ev len cap rv:active_child s ev ->frame_record ev ->has_word s(strlit "n")len ->
eval s(gas_load(strlit "ev")216)=Some(ValWord cap) ->w2n cap<w2n len ->
handled_child_return s (function_body guestFn_set_retdata)(Some(panSem.Return rv)).

Import Qa9.
Section Finish.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)
(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.

Let footprint (s:state 64 F):=wit_footprint s bs pl rows n bo arr tx log builder msg fence first kbuf.
Inductive placed_child_return(s:state 64 F):prog 64 ->option(result 64) ->Prop:=
| simple_child_case p r:handled_child_return s p r ->placed_child_return s p r
| reuse_retdata_case ev len cap dst rv:active_child s ev ->frame_record ev ->has_word s(strlit "n")len ->
eval s(gas_load(strlit "ev")216)=Some(ValWord cap) ->eval s(gas_load(strlit "ev")144)=Some(ValWord dst) ->
len<>n2w 0 ->w2n len<=w2n cap ->w2n dst+w2n len<=dimword 64 ->
(forall a,footprint s a ->w2n a+8<=w2n dst \/w2n dst+w2n len<=w2n a) ->
placed_child_return s (function_body guestFn_set_retdata)(Some(panSem.Return rv))
| truncate_child_case child rv:has_word s(strlit "child")child ->
(exists bytes nodes order cap,let tab:=load_table(memory s)child 168 in @journal_region F tab bytes nodes order cap(memory s) /\
disjoint_cells(footprint s)(journal_cell tab nodes order cap)) ->
(forall u,evaluate(trunc_call 168 264,s)=(None,u) ->exists bytes nodes order cap,let tab:=load_table(memory u)child 176 in
@journal_region F tab bytes nodes order cap(memory u) /\disjoint_cells(footprint s)(journal_cell tab nodes order cap)) ->
placed_child_return s (function_body guestFn_rollback_child_access)(Some(panSem.Return rv)).






End Finish.
End Qb1P.

Module QbGA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qr0 QKd Qbyy QZU QjL Qg1 QdO QbC Qaa Qac QQ QT QN QJ Qbt Qan Qaf Qaw Qas QaE Qa8t QaSM QZn QbVq Qb1P Q2k QRL QbS QbL Qbf Qab QU QY Qe6.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Section ChildArm.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.









End ChildArm.
End QbGA.

Module QaUz.
Import Qa4.
Import QbO Qpo QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QeH QdB QW0 QaU Qbf Qaq QQ Qcu Qlj Q2i Q2j QG6 Qql Q2w Qae Qad Qbk Qaa Qan Qaw QY Qac.
Import QaZc Qalk QG QJ Qab QaQ Qhh QaH Qby.
Open Scope N_scope.
Import Qa8s Qw3 Qd8 Qel QdU QZ QbC Qag.
Import RegisteredStackPhrase QaF QaO Qvv Qee QXB Qei QaU Qe6 Qp8.
Import Qah.
Import Ast.
Import QN QT.
Import Qfd.
Local Opaque evaluate guest_table dispatcher guestAst.
Import QF2 QZn QaE QiL Qel Qir Qas QeO.
Import QPA Qhp QaW Qbt Qe6 Qec QY QU Qaf.
Import QaLV QbjB QPY ProtectedGlobal.
Import Qbvm QbK6 QbrP Qr0 Qbyy Qa8t QjL Qg1 QaSM Qb3 QbM QbB Qc5 QaS Qbf QhS.
Definition rollback_priced_dispatch {F}(s:state 64 F):Prop:=exists op ev rec,
eval s frame_opcode_fetch=Some(ValWord op) /\frame_record ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev /\startup_stack s ev rec /\
((exists fuel,opcode_effect_check stack_effect fuel op=true) \/95<=w2n op<=127).
Import QbGA QbL QbS.
Section DriverRollback.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Ord:w2n tx+72<=w2n address.
Hypothesis Low:88<=w2n log.
Hypothesis Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.


End DriverRollback.
End QaUz.

Module Q9k.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Ast.
Import QJ Qaf Qac QT QN Qgb Qau Qao Qd2 QaDF QaA Qcs QU QQ QaI QaC QZ Qaa QaK QhD QV7 QoP Qeq Qc7.
Open Scope N_scope.
Import Parameters.
Import QaZ Qbf QF8 QjL QC6 Qg1 QpT Qu4 QbrP.
Local Opaque guest_table guestAst evaluate.
 

Import Qa8t.

 
Theorem finish_branches_root {F}(mid fin:state 64 F):has_word mid(strlit "done")(n2w 1) ->evaluate(frame_finish_select,mid)=(None,fin) ->
exists ep,reached frame_finish_select mid epilogue_call mid /\evaluate(epilogue_call,mid)=(None,ep) /\
((has_word fin(strlit "go")(n2w 0) /\evaluate(root_finish,ep)=(None,fin)) \/
(eval ep kind_test=Some(ValWord(n2w 0)) /\reached frame_finish_select mid child_arm ep /\evaluate(child_arm,ep)=(None,fin))).
Proof.
intros Done Finish.
change(evaluate(If finish_condition finish_when_done panLang.Skip,mid)=(None,fin))in Finish.
rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
assert(On:eval mid finish_condition=Some(ValWord(n2w 1)))by(cbn[finish_condition frame_finish_select frame_iteration function_body guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite On in Finish;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Finish;cbn iota in Finish;rewrite choose_child_shape in Finish.
destruct(seq_done _ _ _ _ Finish)as(z & Skip & Rest);rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(seq_done _ _ _ _ Rest)as(ep & Epi & Branch).
assert(Phase:reached frame_finish_select mid finish_when_done mid).
{ change(reached(If finish_condition finish_when_done panLang.Skip)mid finish_when_done mid).
eapply reached_child;[apply reached_root|exact(branch_run finish_condition finish_when_done panLang.Skip mid (n2w 1) On)]. }
rewrite choose_child_shape in Phase.
assert(Sq:reached frame_finish_select mid(Seq epilogue_call choose_child)mid)by(eapply reached_child;[exact Phase|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
exists ep;split;[eapply reached_child;[exact Sq|apply seq_left_run]|split;[exact Epi|]].
assert(Ch:reached frame_finish_select mid choose_child ep)by(eapply reached_child;[exact Sq|apply seq_right_run;exact Epi]).
unfold choose_child in Branch,Ch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch.
destruct(eval ep kind_test)as[[[w]| |]|]eqn:K;try discriminate Branch.
destruct(negb(bool_decide(w=n2w 0)))eqn:B.
- left;exact(conj(root_finish_clears_go ep fin Branch)Branch).
- right;assert(W:w=n2w 0)by(destruct(bool_decide(w=n2w 0))eqn:B2;[apply bool_decide_spec in B2;exact B2|discriminate B]);subst w.
split;[reflexivity|split;[|exact Branch]].
eapply reached_child;[exact Ch|];pose proof(branch_run kind_test root_finish child_arm ep(n2w 0)K)as Br;rewrite B in Br;exact Br.
Qed.
End Q9k.

Module QbPU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qr0 QKd Qbyy QZU QjL Qg1 QdO QbC Qaa Qac QQ QT QN QJ Qbt Qan Qaf Qaw Qas QaE Qa8t QaSM QZn QbVq Qb1P Q2k QRL QbS QbL Qbf Qab QU QY Qe6.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QbGA Q9k Qa8t.
Import Qu4.


Section ChildArmRoot.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.

 



End ChildArmRoot.
End QbPU.

Module Qcwx.
Import Qa4.
Import QbO Qpo QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QeH QdB QW0 QaU Qbf Qaq QQ Qcu Qlj Q2i Q2j QG6 Qql Q2w Qae Qad Qbk Qaa Qan Qaw QY Qac.
Import QaZc Qalk QG QJ Qab QaQ Qhh QaH Qby.
Open Scope N_scope.
Import Qa8s Qw3 Qd8 Qel QdU QZ QbC Qag.
Import RegisteredStackPhrase QaF QaO Qvv Qee QXB Qei QaU Qe6 Qp8.
Import Qah.
Import Ast.
Import QN QT.
Import Qfd.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qr0 QF2 QZn QaE QiL Qel Qir Qas QeO.
Import QPA Qhp QaW Qbt Qe6 Qec QY QU Qaf.
Definition rollback_counter_keys:=[journal_key;strlit "journal";strlit "journal_cap"].
Example stack_helpers_keep_rollback_counters:
forallb(fun k=>forallb(preserves_key k 7)effect_helpers)rollback_counter_keys=true.
Proof. vm_compute;reflexivity. Qed.
Import QbjB QPY ProtectedGlobal.
Import QaLV Qbvm Qq6 QaFC.

 
Theorem floored_stack_opcode {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first ev rec op fuel lo:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_live s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
opcode_effect_check stack_effect fuel op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
floored_live t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Before After Live Static Fetch M Fr Low Sep Stack Run.
apply(floored_dispatch_call bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo
Before After s t op ev rec Fetch M Fr Low Sep);[|exact Run].
set(en:=dispatch_entry s op).
intros z r Exec Good.
pose proof(opcode_rollback_keys en z op fuel r M eq_refl Static Exec Good)as Keys.
unfold opcode_effect_check in Static;destruct(dispatch_route op dispatcher)as[[d[p|]]|]eqn:R in Static;try discriminate Static.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Same & _);rewrite Same in Exec.
assert(Flow:launch_flow r)by(destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction).
destruct(stack_phrase_catalog_footprint p en z ev rec fuel r Static M Fr (startup_stack_data s en ev rec eq_refl Stack)Exec Flow)
as(S & K & W);split;[|exact S].
apply(floored_dispatch_words bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo
Before After en z p r (floored_live_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live) Exec);
[|exact Keys|exact W].
intros key I;apply K;apply in_or_app;right;apply in_or_app;now left.
Qed.

Theorem floored_push_opcode {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first ev rec b lo:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_live s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
95<=b<=127 ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
floored_live t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Before After Live Range Fetch M Fr Low Sep Stack Run.
pose proof Live as(prior & (rn & L & _ & _ & _ & _ & (hp & old & fresh & warm & H & Al & Max & _) & _) & _).
apply(floored_dispatch_call bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo
Before After s t _ ev rec Fetch M Fr Low Sep);[|exact Run].
set(en:=dispatch_entry s (n2w b)).
intros z r Exec Good.
destruct(push_dispatch_catalog b en z ev rec hp r Range eq_refl M Fr
(startup_stack_data s en ev rec eq_refl Stack) H Max Exec Good)as(S & Keys & Words).
split;[|exact S].
pose proof(push_byte_route b Range)as Leaf.
unfold routed_leaf in Leaf;destruct(dispatch_route _ _)as[[d[p|]]|]eqn:R;try discriminate Leaf;injection Leaf as ->.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Same & _).
assert(J:forall key,List.In key rollback_counter_keys ->FLOOKUP(globals z)key=FLOOKUP(globals s)key).
{ intros key In;pose proof((proj1(forallb_forall _ _))push_rollback_keys_checked key In)as Q.
rewrite Same in Exec;refine(full_globals_sound key (preserves_key key 8)(preserves_key_sound key 8)
(QPY.push_leaf b) _ en z r (proj1 M) Exec).
cbn[QPY.push_leaf call_global_check];rewrite Q;reflexivity. }
apply(floored_live_heap s z hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live);
[|apply J;cbn;tauto|apply J;cbn;tauto|apply J;cbn;tauto|exact Before|exact After].
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
constructor;[exact H|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|exact Words].
Qed.
End Qcwx.

Module Qb1Q.
Import Qa4.
Import QbO Qpo QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QeH QdB QW0 QaU Qbf Qaq QQ Qcu Qlj Q2i Q2j QG6 Qql Q2w Qae Qad Qbk Qaa Qan Qaw QY Qac.
Import QaZc Qalk QG QJ Qab QaQ Qhh QaH Qby.
Open Scope N_scope.
Import Qa8s Qw3 Qd8 Qel QdU QZ QbC Qag.
Import RegisteredStackPhrase QaF QaO Qvv Qee QXB Qei QaU Qe6 Qp8.
Import Qah.
Import Ast.
Import QN QT.
Import Qfd.
Local Opaque evaluate guest_table dispatcher guestAst.
Import QF2 QZn QaE QiL Qel Qir Qas QeO.
Import QPA Qhp QaW Qbt Qe6 Qec QY QU Qaf.
Import QaLV QbjB QPY ProtectedGlobal.
Import Qbvm QbK6 QbrP Qr0 Qbyy Qa8t QjL Qg1 QaSM Qb3 QbM QbB Qc5 QaS Qbf QhS.
Import panLang.
Import QG QT QN QQ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf Qaa QhT QbM QdL QaF QaO QbB Qca Qbz Qlu QBb Qac QaA Qau Qao QU.
Import Qaw.
Import Qk4 QaU Qhp Qd8 Qaq QZ Qab Qmj Qc5 Qbf QiO QaB QDJ Qag QbO QdU.
Import Qcu Qlj Q2i Q2j Qae Qad Qel.
Import QG6 Qql Q2w QxP.
Import QJ1 Qaj QNH Qt3 Q5M Q5v.
Import Qsw.
Import QbGw Qbvl QCx QpI Quq Qbhd QbD.
Import finite_map alist.
Import extra.
Import QN QT QJ Qaf QU.
Import QpL.
Import QaM.
Import QbR.
Import asm.
Import Ql7 QcX.
Import QDz QcB.
Import QDu QG.
Import QlR Qru QEr.
Import QjK Qan QlA.
Import QiQ QEi QY.
Import Q0s Qbn Qao.
Import Qc1 Qaj.
Import Qay.
Import Qe6 QeW Qbf Qc5 Qec QbM QmT Qbc Qaa.
Import QaO QLk Q9F Qac QaU QaF QeP Qag.
Import QF8.
Import QbG Qnd QjL Qj4 QaP Qcm Qah Qau.
Import QpT QaZ QbQ Qba Qg1 QaB QDI.
Import QaUz QbPU Qu4 QDJ QeH QC6.
Import QbGA Q9k Qa8t.

Section DriverRollbackReturn.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Ord:w2n tx+72<=w2n address.
Hypothesis Low:88<=w2n log.
Hypothesis Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

 


End DriverRollbackReturn.
End Qb1Q.

Module FlooredDriverReturn.
Import Qa4.
Import QbO Qpo QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QeH QdB QW0 QaU Qbf Qaq QQ Qcu Qlj Q2i Q2j QG6 Qql Q2w Qae Qad Qbk Qaa Qan Qaw QY Qac.
Import QaZc Qalk QG QJ Qab QaQ Qhh QaH Qby.
Open Scope N_scope.
Import Qa8s Qw3 Qd8 Qel QdU QZ QbC Qag.
Import RegisteredStackPhrase QaF QaO Qvv Qee QXB Qei QaU Qe6 Qp8.
Import Qah.
Import Ast.
Import QN QT.
Import Qfd.
Local Opaque evaluate guest_table dispatcher guestAst.
Import QF2 QZn QaE QiL Qel Qir Qas QeO.
Import QPA Qhp QaW Qbt Qe6 Qec QY QU Qaf.
Import QaLV QbjB QPY ProtectedGlobal.
Import Qbvm QbK6 QbrP Qr0 Qbyy Qa8t QjL Qg1 QaSM Qb3 QbM QbB Qc5 QaS Qbf QhS.
Import panLang.
Import QG QT QN QQ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf Qaa QhT QbM QdL QaF QaO QbB Qca Qbz Qlu QBb Qac QaA Qau Qao QU.
Import Qaw.
Import Qk4 QaU Qhp Qd8 Qaq QZ Qab Qmj Qc5 Qbf QiO QaB QDJ Qag QbO QdU.
Import Qcu Qlj Q2i Q2j Qae Qad Qel.
Import QG6 Qql Q2w QxP.
Import QJ1 Qaj QNH Qt3 Q5M Q5v.
Import Qsw.
Import QbGw Qbvl QCx QpI Quq Qbhd QbD.
Import finite_map alist.
Import extra.
Import QN QT QJ Qaf QU.
Import QpL.
Import QaM.
Import QbR.
Import asm.
Import Ql7 QcX.
Import QDz QcB.
Import QDu QG.
Import QlR Qru QEr.
Import QjK Qan QlA.
Import QiQ QEi QY.
Import Q0s Qbn Qao.
Import Qc1 Qaj.

Import Qe6 QeW Qbf Qc5 Qec QbM QmT Qbc Qaa.
Import QaO QLk Q9F Qac QaU QaF QeP Qag.
Import QF8.
Import Qnd QjL Qj4 QaP Qcm Qah Qau.
Import QpT QaZ QbQ Qba Qg1 QaB QDI.
Import QaUz QbPU Qu4 QDJ QeH QC6.
Import QbGA Q9k Qa8t.
Import QaLV Qbvm Qq6 QaFC.
Import Qg9 Qya Qjr QhL Qay QgV Qcg QaN QA4 Qbh QbG.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcn Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeO Qjf Qee QbL.
Import Qfd QaF QaO Qaj Qez Qim Qa4 Qiw QiD Qei.
Import Qf1 Qd8 Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdU Qir QbC Qag Qii QiR QdM Qhp Qbp Qm4 Qnf PlacedSites.
Import QpR QnP Qox Qg0 Qmu Qd6 Qa6 Qc0 Qbz QpM RunInvCont Qov.
Import QeJ QmA SiteEm QoH QoJ QoN QpW Qic Qf3.
Import Qog Qpa Qki QnV QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoE CoreSites2 Qon QoL Qkx Qm6 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qod QhI QnF QgR QnU QdR QkJ Qls QjR.
Import Qpn Qoy QeE QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qs9 Qte Qk9 QxO Qu6 QbA Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgh QAO QwQ QAo QAD Qr5 QcU QAG QA3 QsR.
Import QrF Qs1 Qe9 Qcr Quy Qgt Qga QbF Qh2 QwV.
Import QvO Qwd Qwr Qse Qp2 Qba QqL Qp9 Qea Qap.
Import QaV Qak QaP QbX Qbb QpG Qbc Qoa Qpf QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtq Qkk Qcb Qwf Qdx.
Import Qxt Qai Qnq Qh8 QfE QcL QeG Qxa QjK QbN.
Import QwC QeT Qes Qbm QgG QaH Qf0 Qq5 Qqt Qwn Qch QjE.
Import QAr Qx8 QAx Qnd Qau Qpi QsM Qwb Qhe Qw2.
Import QxM QzV Qbn Qda Qdj QhS Qcs Qn4 QlF QaM QcY QlO.
Import QkH Qhb Qca QnT Qff Qcm QtB QqR Qr6 QpQ Qr8.
Import QwL Qj8 QnX QnS QuU QxE QwM QxS Qg8 Qw1 QdT QqD.
Import Quu QvP QxF Qy0 Qo4 Qzr LowCells Qzy Qzz Qy1 Qy5 Qi6.
Import QbE QyE QzP QyF Qh1 QuD QAn Qav QcI.
Import QdX QAV QAP QzW QAm QmD Qk7 QyM QA2 QA1 QcC.
Import Qd3 Qbd QbI QbT Qas Qaz Qik Qbx Qeu QkA QaY Qfx.
Import QzQ QxT Qb6 Qqw Qdu QfF Qcd Qbr Qbv Qoj Qn3 QtI.
Import QvB Qn7 Qmw QwF Qx0 QdH QnW QnR Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdq QvY Qhw QpA Qvc Qlr Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrl Qwy Qar QaD QbH QAT Qfq QeB.
Import QfV QfN QaL QbY Qfa QbJ Qcz Qew Qfc Qa0 Qa5 QcH.
Import QdF Qbw Qdl Qdi QdP Qb9 QdA QdZ Qdd QcN QeK.
Import QdV Qex Qfj Qc9 Qfl Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5.
Import QeV Qgd Qge Qf8 Qgg Qgn Qgl Qgm Qfs Qek Qgp Qgi.
Import Qc2 QfX QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb4 Qf9 Qfz QgH Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeQ Qb2 Qgr Qc4 QcV QdN QeI Qet QdC Qe2.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeM Qfk Qb8 Qil Qe8.
Import QcB QcX Qe3 Qfg Qia Qfy QjM QcJ QqA QbQ QAU Qla.
Import QAs QqO.
Import Qlb.
Import panProps.
Import words alignment.
Import QAS QBq QBG QBl QCv QC0.
Import QBY QCC QvC QCE QC1 QCF QDe.
Import QkX QDq Qpl QCD QCZ QDa.
Import QnL QCs QCr QCY Qjn QkV QiU QbV Qko Qdy QBk.
Import QeU QkT QgP QdS Qhn QaB QjG Qiv Qig Qkm Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 QeC Qgb.
Import Qj5 QiY QlD Qkn QaI QeR QdQ QkU QaC Ql4 Qmv.
Import QaZ Qd0 Qci Qld QjD Qjh Qer QlY QlS Qk5 Qmi.
Import Qmh QmW Qmk Qmr Qmm QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlV QjY Qmq Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM Qie Qiu Qkt Qjl Qjs QlR Qtt QlA.
Import Qih Qsa Qsr QgZ QbM QsZ Qsl QtG Quh QuP.
Import QBx QBD QrH QBP QlT QBF QCe QDb QlQ QhT QCJ QDo.
Import Qj4 Qco QeW Qck QgN QeP Qcy Qcv QkN QbD Qfe.
Import QgO Qlo Qm2 Qna QhX QcD Qk0 Qjb QeZ QoK Qn1 Qu1.
Import QmX QmV Qns Qhk Qri QrJ QpL QdK Qem Qqd Qpc.
Import QDK QDF.
Import QCV Qtp Qs8 QDf QDp Qlv QCi QBH Qmg QDg QmS.
Import QhN Qly Qso Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCK QoW QCa Qdb QBf QAZ QAu Qzo Qtu QAL Qo7 Qlx.
Import Qbs Qyz QuR Qut QAY Qcc QsE QCI Qjt Qli QtQ Qq1.
Import Qvt Qzl QCp QCQ QsF Qsv.
Import QrP Qx4 QCH QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfY Qjc Qgc QjC Qj9 Qka QhE Qe7 Qcf.
Import QcE QcS Qib Qfp QhO Qg3 QeN Qkb Qg2 QjQ Qke Qeb.
Import Qgf QiK QjN Qkg Qkh QjS Qej Qe4 QcQ.
Import Qdt QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qlk QmO QkO Qj1 Qrb QjB Qqh Qi7 Qoc QiS.
Import Qt7 Qps Qwu QwJ QwK QwO Qwq Qwl QDP.
Import Qno QqQ Qc2.
Import QsO QrY Qrv QpH.
Import Qy6 QDX.
Import QDG Qne Ql6 QnQ Qjg QDr LinRel Qxh Qvs QwR Qx1 LinDom.
Import Qyp Qzi QDh.
Import QD7 Quv Qr3 QBg Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qww QyW QzY QAI QjT QqF QxU.
Import QeL Qm7 QrI Qu5 QCw QBB RmdEffect ShaEffect.
Import QD8.
Import QDY QCA Qlt Qno QqQ Qc2 Qpl.
Import Qvb Qyk Qx6 Qmb QCu QDv QmK Qwg Qp5 QyQ Qor.
Import Qpv QyB Qyw QC2 QA0 QCS Qyg QDw QCR QDx QyR.
Import QDS QBO Qqy QAB QDR QtU QDE QC9 QD9.
Import Qn5 Qui QD3 QEa QCL QEk Qyd QEo QpS QEb.
Import QoW Qg9 Qk9 QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB QnZ Qji QjP QcS Qad QaD Qi1 Qgz Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.

Import QJ Qan QU Quw Qae Qat Qa1 Qha QcP Qbn QlQ QdR Qn5 Qdv Qcj Qjg.

Import QbU QlG QeE QdD Qap.
Import QnM Qez QhI QkJ Qjv Qaj QhC Qbp.
Import QxN QEc Qa3.
Import QBh QAe Qvo Qc6 QbE Qaq Qjk Qay Qbh QBI QN Qa7 Qbv QaE.
Import QBQ Qwj Qzw QDi Qzm Qvq Qau Qf7 Qpg Qof Qa8 Qt5 Qqf.
Import QsP Qxd QxV Qr9 QpS Qdb Qlp Qas QgW.
Import QFF QBc QFa Qa9 QaB QcR QCh QB5 QCq Qab QAN Qrh.
Import QxG Qac.
Import Qar Qaw Qbl QbT Qbd Qbi.
Import QaQ QbK Qb0.
Import QEg.
Import QCg Qbx QiS QaH.
Import Qhq QyA QAH Qxg QfL Qbb Qah QuF QFb QqG QQ QaA Qws.
Import QE7.
Import Qs3 QzD QsA Qj3.
Import QFX.

Import Qa2 QaD Qd1 Qh3.
Import Qyh.
Import QC3 Qxz QlK.


Import QEX QGt Qbe.
Import QGO.
Import QG3 QDT QBU.
Import Qtc QzX.
Import QHk.
Import QzL QGL Qjq.
Import QFe Qfw QlH.
Import QGM QHl QBz Qag.
Import QGS QiX Qlw Qh4 QaG.
Import QH8.
Import Qdl QaJ Qb9 QaR Qps.
Import QIc QvM QCM Qn8 Qdh.
Import QkV QuG QFM QiL.
Import QHo QF2 QHb QIv QKI QbrJ QzG Qw6 Qwp Qv0 QoG Qg1.
Import QaSM QIA QG7 QGA QAC Qht QyG Qam1 QzR Qam Qos QZ Qbk.
Import Qr0.
Import QPA QZn QagC.
Import Qq6 QaFC Qcwx Qb1Q Q9k.

Section FlooredDriverReturn.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64)(lo:N).
Let P:=fun x:state 64 F=>floored_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Hypothesis Tx:88<=w2n tx.
Hypothesis Ord:w2n tx+72<=w2n address.
Hypothesis Low:88<=w2n log.
Hypothesis Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

 
Theorem floored_finish_step root(start a b:state 64 F):
mapped start ->reached root start frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->P a ->
(forall ep fin,evaluate(epilogue_call,a)=(None,ep) ->reached frame_finish_select a child_arm ep ->
P ep ->evaluate(child_arm,ep)=(None,fin) ->P fin) ->
(exists ep,mapped ep /\P ep /\evaluate(root_finish,ep)=(None,b)) \/P b.
Proof.
intros Ms Site Done Run Live Child.
pose proof(path_mapped _ _ _ _ Ms Site)as M.
destruct(finish_branches_root a b Done Run)as(ep & _ & Epi & Br).
pose proof(epilogue_floored a ep bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo M Live Tx Ord Low Regs Before After Epi)as L.
destruct Br as[(Stop & RootRun)|(_ & ArmSite & Arm)];[left;exists ep;exact(conj(mapped_preserved _ _ _ _ Epi M)(conj L RootRun))|right;exact(Child ep b Epi ArmSite L Arm)].
Qed.

 
Theorem floored_driver_return(s t:state 64 F)rv lower:mapped s ->P s ->
(forall a b,reached driver s frame_dispatch_call a ->evaluate(frame_dispatch_call,a)=(None,b) ->
~rollback_priced_dispatch a ->P a ->P b) ->
(forall a ep fin,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(epilogue_call,a)=(None,ep) ->
reached frame_finish_select a child_arm ep ->P ep ->evaluate(child_arm,ep)=(None,fin) ->P fin) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
P t \/exists ep fin,mapped ep /\P ep /\evaluate(root_finish,ep)=(None,fin) /\state_frame t=state_frame fin.
Proof.
intros M Head Other Child Run Limit.
set(G:=fun y:state 64 F=>P y \/exists ep fin,mapped ep /\P ep /\evaluate(root_finish,ep)=(None,fin) /\state_frame y=state_frame fin).
assert(Lf:forall x y:state 64 F,state_frame y=state_frame x ->P x ->P y)
by(intros x y E;exact(floored_live_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E)).
assert(Gf:forall x y:state 64 F,state_frame y=state_frame x ->G x ->G y).
{ intros x y E [Px|(ep & fin & Me & Pe & Rr & Fr)];[left;exact(Lf x y E Px)|right;exists ep,fin;split;[exact Me|split;[exact Pe|split;[exact Rr|rewrite E;exact Fr]]]]. }
apply(driver_continuing_invariant P G s t rv lower Lf Gf Head(or_introl Head));[|exact Run|exact Limit].
intros x y j At Iter Work Time Bef.
destruct(iteration_launch_results driver s x y(path_code _ _ (proj1 M) _ _ At)At Iter)as[(mid & fin & Site & _ & Done & Frame & End & ->)|(pc & out & Site & Body & ->)].
- destruct(floored_finish_step driver s mid fin M Site Done End(Lf _ _ Frame Bef)(fun ep fin'=>Child mid ep fin' Site Done))
as[(ep & Me & Pe & Rr)|Pf].
+ split;[right;exists ep,fin;split;[exact Me|split;[exact Pe|split;[exact Rr|reflexivity]]]|].
intro On;destruct(frame_loop_enter _ On)as(w & Guard & Pos & _).
pose proof(leave_word x fin(strlit "done")(strlit "go")(n2w 0) ltac:(discriminate)(root_finish_clears_go ep fin Rr))as Go.
cbn[frame_guard eval]in Guard;rewrite Go in Guard;injection Guard as <-;contradiction Pos;reflexivity.
+ split;[left;eapply(Lf fin);[reflexivity|exact Pf]|intros _;eapply(Lf fin);[reflexivity|exact Pf]].
- set(a:=frame_call_state(before_selection x)pc)in *.
pose proof(Lf x a eq_refl Bef)as La.
assert(Next:P out).
{ destruct(classic(rollback_priced_dispatch a))as[Priced|Miss];[|exact(Other a out Site Body Miss La)].
destruct Priced as(op & ev & rec & Fetch & Fr & Small & EndR & Stack & [(fuel & Check)|Range]).
+ exact(floored_stack_opcode a out bs pl rows n bo arr tx floor log kbuf address builder msg fence first ev rec op fuel lo
Before After La Check Fetch (path_mapped _ _ _ _ M Site) Fr Small EndR Stack Body).
+ rewrite <-(n2w_w2n op)in Fetch.
exact(floored_push_opcode a out bs pl rows n bo arr tx floor log kbuf address builder msg fence first ev rec (w2n op) lo
Before After La Range Fetch (path_mapped _ _ _ _ M Site) Fr Small EndR Stack Body). }
split;[left;eapply(Lf out);[reflexivity|exact Next]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End FlooredDriverReturn.
End FlooredDriverReturn.

Module QbGB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import Classical.
Open Scope N_scope.
Import Qag Qac QT QN QaX Qdn Qar QaD Qam QZ Qah Qay Qdb QdO Qvd Qjy Qee Qlu QfH QsN Qfd Qca QbL QfC QrT QQ Qab Qau QWJ Qak Qco QaS Qaq QY Qad QG QJ Qaa.
Import QadG Q6O Qr0 Qbk Qpj QaH Qae QaE.
Local Opaque guest_table guestAst evaluate.
 
Definition start_key_check(key:mlstring):bool:=
forallb(Qah.entry_ok key exc_allow)(functions guestAst) &&Qah.keeps_key key exc_allow exception_fn.
Example start_key_checks:start_key_check journal_key=true /\start_key_check(strlit "journal")=true /\
start_key_check(strlit "journal_cap")=true /\start_key_check(strlit "bs")=true /\start_key_check(strlit "ts")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem quiet_frame_start_key {F}(s t:state 64 F) child rec ret key:
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->handler_frame_cells child ->quiet_system_message s child ->start_key_check key=true ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Empty Ev Cur Rs Ord Cells Q Ck Run.
unfold start_key_check in Ck;apply andb_true_iff in Ck as[Cl Ck].
destruct(frame_start_path _ _ _(proj1 M)Run)as(en & z & before & last & Entry & C & Path & Tail & End).
assert(Before:FLOOKUP(globals before)key=FLOOKUP(globals s)key /\FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec)).
{ destruct Path as[(v & Body & Eq)|(v & handler & Body & Err & Eq & Hcode & Catch)].
- pose proof(eq_trans Eq(quiet_prologue_data s en z child(Some(panSem.Return v))M Ev Q Entry ltac:(discriminate)Body))as D.
rewrite(f_equal snd D:globals before=globals s);split;[reflexivity|exact Cur].
- destruct(caught_handler_body handler before v Hcode Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact Eq.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ Body Men)).
pose proof(quiet_prologue_data s en z child(Some(panSem.Exception(strlit "EvmErr")v))M Ev Q Entry ltac:(discriminate)Body)as Same.
pose proof(eq_trans(f_equal(@memory_globals F)Hst)Same)as Data.
assert(Gst:globals st=globals s)by exact(f_equal snd Data).
pose proof(f_equal(@memory_globals F)Res)as R.
assert(KG:forall k,Qah.keeps_key k exc_allow exception_fn=true ->forallb(Qah.entry_ok k exc_allow)(functions guestAst)=true ->
FLOOKUP(globals before)k=FLOOKUP(globals s)k).
{ intros k Ck0 Cl0;pose proof(run_keeps_key _ _ Cl0(_,st)(proj1 Mst)Ck0 _ _ Hand)as Kc;cbn[snd]in Kc.
rewrite(f_equal snd R:globals before=globals u),Kc;change(FLOOKUP(globals st)k=FLOOKUP(globals s)k);rewrite Gst;reflexivity. }
split;[exact(KG _ Ck Cl)|].
pose proof exc_cur_cont as Ck2;apply andb_true_iff in Ck2 as[Cl2 Ck2];rewrite(KG _ Ck2 Cl2);exact Cur. }
destruct Before as(Kb & Cb).
destruct(startup_tail_writes before last rec ret Cb Tail)as(Gl & _).
rewrite(f_equal snd End:globals t=globals last),Gl;exact Kb.
Qed.
Theorem launch_start_key {F}(x y:state 64 F) child rec key:
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->handler_frame_cells child ->empty_word x ->quiet_system_message x child ->
start_key_check key=true ->evaluate(start_call,x)=(None,y) ->FLOOKUP(globals y)key=FLOOKUP(globals x)key.
Proof.
intros Mx Ev Cur Rs Ord Cells Empty Q Ck Call.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & z & [= <-] & L & Body & _ & Ey).
rewrite(proj1 Mx),frame_start_lookup in L;injection L as <- <- <-.
set(en:=set_locals FEMPTY(dec_clock x))in *.
assert(Men:mapped en)by exact Mx.
assert(Same:memory_globals y=memory_globals z)by(rewrite Ey;reflexivity).
rewrite(f_equal snd Same:globals y=globals z).
exact(quiet_frame_start_key en z child rec ret key Men Empty Ev Cur Rs Ord Cells Q Ck Body).
Qed.
End QbGB.

Module QbGC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdH Qwy Qtv Qdq QbI Qhj Qa3 QaJ Qbd Qas Qaz Qac Qau QQ QG QN QT QJ Qaf QY Qbe QbT QU QbH.
Import Qx0 QarI QaxS Qayd QayH Qay1 Qay2 Qaou QazU.
Import QaX Qar Qad Qg5 Qcn Qaq QCL Qae Qa2 QaR.
Import Qbhw QaVu QaGL Qbhx QbGz QZ6 Qcwv Qa0A Qr0 Qcf QaD QaE Qpj QZ Qam Qaw.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import asm.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import Classical.
Import Qag Qac QT QN QaX Qdn Qar QaD Qam QZ Qah Qay Qdb QdO Qvd Qjy Qee Qlu QfH QsN Qfd Qca QbL QfC QrT QQ Qab Qau QWJ Qak Qco QaS Qaq QY Qad QG QJ Qaa.
Import QadG Q6O Qr0 Qbk Qpj QaH Qae QaE.
Local Opaque guest_table guestAst evaluate.
Import Qa0A QIc QvM Qv0 Qdh Qbl QiL Qw6 Qpj.
Import Qcwu QaFA Qb0 QyG QoG Qrh Qtc.
Import QadG QoS Qdk Qfb.
Import Qdn QdO Qvd Qjy Qlu QfH QsN QfC QrT QWJ.
Import Qg9 Qya Qjr QhL Qay QgV Qcg QaN QA4 Qbh QbG.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcn Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeO Qjf Qee QbL.
Import Qfd QaF QaO Qaj Qez Qim Qa4 Qiw QiD Qei.
Import Qf1 Qd8 Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdU Qir QbC Qag Qii QiR QdM Qhp Qbp Qm4 Qnf PlacedSites.
Import QpR QnP Qox Qg0 Qmu Qd6 Qa6 Qc0 Qbz QpM RunInvCont Qov.
Import QeJ QmA SiteEm QoH QoJ QoN QpW Qic Qf3.
Import Qog Qpa Qki QnV QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoE CoreSites2 Qon QoL Qkx Qm6 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qod QhI QnF QgR QnU QdR QkJ Qls QjR.
Import Qpn Qoy QeE QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qs9 Qte Qk9 QxO Qu6 QbA Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgh QAO QwQ QAo QAD Qr5 QcU QAG QA3 QsR.
Import QrF Qs1 Qe9 Qcr Quy Qgt Qga QbF Qh2 QwV.
Import QvO Qwd Qwr Qse Qp2 Qba QqL Qp9 Qea Qap.
Import QaV Qak QaP QbX QpG Qbc Qoa Qpf QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtq Qkk Qcb Qwf Qdx.
Import Qxt Qai Qnq Qh8 QfE QcL QeG Qxa QjK QbN.
Import QwC QeT Qes Qbm QgG QaH Qf0 Qq5 Qqt Qwn Qch QjE.
Import QAr Qx8 QAx Qnd Qau Qpi QsM Qwb Qhe Qw2.
Import QxM QzV Qbn Qda Qdj QhS Qcs Qn4 QlF QaM QcY QlO.
Import QkH Qhb Qca QnT Qff Qcm QtB QqR Qr6 QpQ Qr8.
Import QwL Qj8 QnX QnS QuU QxE QwM QxS Qg8 Qw1 QdT QqD.
Import Quu QvP QxF Qy0 Qo4 Qzr LowCells Qzy Qzz Qy1 Qy5 Qi6.
Import QbE QyE QzP QyF Qh1 QuD QAn Qav QcI.
Import QdX QAV QAP QzW QAm QmD Qk7 QyM QA2 QA1 QcC.
Import Qd3 Qbd QbI QbT Qas Qaz Qik Qbx Qeu QkA QaY Qfx.
Import QzQ QxT Qb6 Qqw Qdu QfF Qcd Qbr Qbv Qoj Qn3 QtI.
Import QvB Qn7 Qmw QwF Qx0 QdH QnW QnR Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdq QvY Qhw QpA Qvc Qlr Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrl Qwy Qar QaD QbH QAT Qfq QeB.
Import QfV QfN QaL QbY Qfa QbJ Qcz Qew Qfc Qa0 Qa5 QcH.
Import Qbw Qdl Qdi QdP Qb9 QdA QdZ Qdd QcN QeK.
Import QdV Qex Qfj Qc9 Qfl Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5.
Import QeV Qgd Qge Qf8 Qgg Qgn Qgl Qgm Qfs Qek Qgp Qgi.
Import QfX Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb4 Qf9 Qfz QgH Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeQ Qb2 Qgr Qc4 QcV QdN QeI Qet QdC Qe2.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeM Qfk Qb8 Qil Qe8.
Import QcB QcX Qe3 Qfg Qia Qfy QjM QcJ QqA QbQ QAU Qla.
Import QAs QqO.
Import Qlb.
Import QAS QBq QBG QBl QCv QC0.
Import QBY QCC QvC QCE QC1 QCF QDe.
Import QkX QDq Qpl QCD QCZ QDa.
Import QnL QCs QCr QCY Qjn QkV QiU QbV Qko Qdy QBk.
Import QeU QkT QgP QdS Qhn QaB QjG Qiv Qig Qkm Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 QeC Qgb.
Import Qj5 QiY QlD Qkn QaI QeR QdQ QkU QaC Ql4 Qmv.
Import QaZ Qd0 Qci Qld QjD Qjh Qer QlY QlS Qk5 Qmi.
Import Qmh QmW Qmk Qmr Qmm QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlV QjY Qmq Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM Qie Qiu Qkt Qjl Qjs QlR Qtt QlA.
Import Qih Qsa Qsr QgZ QbM QsZ Qsl QtG Quh QuP.
Import QBx QBD QrH QBP QlT QBF QCe QDb QlQ QhT QCJ QDo.
Import Qj4 Qco QeW Qck QgN QeP Qcy Qcv QkN QbD Qfe.
Import QgO Qlo Qm2 Qna QhX QcD Qk0 Qjb QeZ QoK Qn1 Qu1.
Import QmX QmV Qns Qhk Qri QrJ QpL QdK Qem Qqd Qpc.
Import QDK QDF.
Import QCV Qtp Qs8 QDf QDp QCi QBH Qmg QDg.
Import Qly Qso Qux QlG.
Import QDL.
Import QCK QoW QCa Qdb QBf QAZ QAu Qzo Qtu QAL Qo7 Qlx.
Import Qbs Qyz QuR Qut QAY Qcc QsE QCI Qjt Qli QtQ Qq1.
Import Qvt Qzl QCp QCQ QsF Qsv.
Import QrP Qx4 QCH QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfY Qjc Qgc QjC Qj9 Qka QhE Qe7 Qcf.
Import QcE QcS Qib Qfp QhO Qg3 QeN Qkb Qg2 QjQ Qke Qeb.
Import Qgf QiK QjN Qkg Qkh QjS Qej Qe4 QcQ.
Import Qdt QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qlk QmO QkO Qj1 Qrb QjB Qqh Qi7 Qoc QiS.
Import Qt7 Qps Qwu QwJ QwK QwO Qwq Qwl QDP.
Import Qno QqQ Qc2.
Import QsO QrY Qrv QpH.
Import Qy6 QDX.
Import QDG Qne Ql6 QnQ Qjg QDr LinRel Qxh Qvs QwR Qx1 LinDom.
Import Qyp Qzi QDh.
Import QD7 Quv Qr3 QBg Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qww QyW QzY QAI QjT QqF QxU.
Import QeL Qm7 QrI Qu5 QCw QBB RmdEffect ShaEffect.
Import QD8.
Import QDY QCA Qlt Qno QqQ Qc2 Qpl.
Import Qvb Qyk Qx6 Qmb QCu QDv QmK Qwg Qp5 QyQ Qor.
Import Qpv QyB Qyw QC2 QA0 QCS Qyg QDw QCR QDx QyR.
Import QDS QBO Qqy QAB QDR QtU QDE QC9 QD9.
Import Qui QD3 QEa QCL QEk Qyd QEo QEb.
Import QoW Qg9 Qk9 QjR Qo4.
Import QcE QlB QnZ Qji QjP QcS Qad Qi1 Qgz Qdw Qdt QY.
Import Qdg Qmx QaW Qbo QcM.

Import QJ Qan QU Quw Qae Qat Qa1 Qha QcP Qbn QlQ QdR Qn5 Qdv Qcj Qjg.

Import QbU QlG QeE QdD Qap.
Import QnM Qez QhI QkJ Qjv Qaj QhC Qbp.
Import QxN QEc Qa3.
Import QBh QAe Qvo Qc6 QbE Qaq Qjk Qay Qbh QBI QN Qa7 Qbv QaE.
Import QBQ Qwj Qzw QDi Qzm Qvq Qau Qf7 Qpg Qof Qa8 Qt5 Qqf.
Import QsP Qxd QxV Qr9 QpS Qdb Qlp Qas QgW.
Import QFF QBc QFa Qa9 QaB QzG QcR QCh QB5 QCq Qab QAN Qrh.
Import QxG Qac.
Import Qar Qaw Qbl QbT Qbd.
Import QaQ QbK Qb0.
Import QEg.
Import QCg Qbx QiS QaH.
Import Qhq QyA QAH Qxg QfL Qbb Qah QuF QFb QqG QQ QaA Qws.
Import QE7.
Import Qs3 QzD QsA Qj3.
Import QFX.
Import QGA.
Import Qa2 QaD Qd1 Qh3.
Import Qyh.
Import QC3 Qxz QlK.


Import QEX QGt Qbe.
Import QGO.
Import QG3 QDT QBU.
Import Qtc QzX.
Import QF2 QHk.
Import QzL QGL Qjq.
Import Qfw QlH.
Import QGM QHl QBz Qag.
Import QGS QiX Qlw Qh4 QaG.
Import QH8 QHo QHb QG7 QoG.
Import Qdl QaJ Qb9 QaR Qps.
Import QIc QvM QCM Qn8.
Import QIv Qv0 Qw6 Qwp QkV QuG QFM QiL.
Import QG4 Qa6R QIA Qr0 QFe QAC Qht QyG Qam1 QzR Qam Qos QZ Qbk Qdh Qbi.
Import Q7y QbVi Qbve QbdA QtD Qdn.
Import Q3F QbGB Qcwv Q6O QadG Qa0A.

 
Lemma seed_rollback_live_w {F}(x:state 64 F) bs pl rows count bo arr tx floor log kbuf address builder msg fence first:
active_message_tables x bs pl rows count bo arr tx log builder msg fence first ->sourceBase<=w2n bs ->w2n floor<=w2n first ->
launch_rollback_seed x tx log address ->
exists hp old fresh warm,rollback_live_w x bs pl rows count bo arr tx floor log kbuf address builder msg fence first(n2w 0)[][]hp old fresh warm.
Proof.
intros G Sb Fl((Z & J & C) & AF & LF & _ & Slot & Leaf & Roots).
exact(rollback_empty_message_entry x bs pl rows count bo arr tx floor log kbuf address builder msg fence first G Sb Fl ltac:(lia) Z J C Slot Leaf
(fun off Io=>match Roots off Io with ex_intro _ p(conj Gp(conj Rp _))=>ex_intro _ p(conj Gp Rp) end)).
Qed.

 
Lemma launch_seed_head {F}(x y head:state 64 F) child rec tx log address:
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->handler_frame_cells child ->empty_word x ->quiet_system_message x child ->
evaluate(start_call,x)=(None,y) ->state_frame head=state_frame y ->
launch_rollback_seed x tx log address ->launch_rollback_seed head tx log address.
Proof.
intros Mx Ev Cur Rs Ord Cells Empty Q Call Fr Seed.
destruct start_key_checks as(Cj & Cl & Cc & _ & _).
pose proof(launch_start_low x y child rec Mx Ev Cur Rs Ord Cells Empty(or_introl Q)Call)as(Lm & _ & _ & Dom & _).
assert(Sy:launch_rollback_seed y tx log address).
{ apply(seed_low x y tx log address Seed);[|exact Dom|exact Lm].
intros key Ik;cbn[List.In]in Ik;destruct Ik as[<-|[<-|[<-|[]]]].
- exact(launch_start_key x y child rec _ Mx Ev Cur Rs Ord Cells Empty Q Cj Call).
- exact(launch_start_key x y child rec _ Mx Ev Cur Rs Ord Cells Empty Q Cl Call).
- exact(launch_start_key x y child rec _ Mx Ev Cur Rs Ord Cells Empty Q Cc Call). }
apply(seed_low y head tx log address Sy).
- intros key _;exact(f_equal(fun g=>FLOOKUP g key)(f_equal (@globals 64 F) Fr)).
- exact(f_equal (@memaddrs 64 F) Fr).
- intros a _;exact(f_equal(fun m=>m a)(f_equal (@memory 64 F) Fr)).
Qed.
End QbGC.

Module QFm.
Import QjL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qaq QZ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf Qaa QhT QbM Qbf QdL QaF QaO QbB Qca Qbz Qlu QBb Qac QaA Qau Qao QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qaw.
Import Qk4 QaU Qhp Qd8 Qaq QZ Qab Qmj Qc5 Qbf QiO QaB QDJ Qag QbO QdU.
Import Parameters.
Import Qcu Qlj Q2i Q2j Qae Qad Qel.
Import QG6 Qql Q2w QxP.
Import QeH.
Import Qq6 Q3F FlooredDriverReturn Qcwx QaUz Qu4 Qg1 QC6 QaE QagC QbGC Qa0A Qcn QWA Qas.
Section BeaconLive.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Definition beacon_live(x:state 64 F):=floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Definition beacon_returned(x:state 64 F):=beacon_live x \/
exists ep fin,mapped ep /\beacon_live ep /\evaluate(root_finish,ep)=(None,fin) /\state_frame x=state_frame fin.

Lemma beacon_live_frame(x y:state 64 F):state_frame y=state_frame x ->beacon_live x ->beacon_live y.
Proof. exact(floored_live_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _). Qed.
Lemma beacon_returned_frame(x y:state 64 F):state_frame y=state_frame x ->beacon_returned x ->beacon_returned y.
Proof.
intros E [L|(ep & fin & M & P & Run & Same)];[left;exact(beacon_live_frame x y E L)|].
right;exists ep,fin;exact(conj M(conj P(conj Run(eq_trans E Same)))).
Qed.
Lemma beacon_live_init(head:state 64 F) owns:
message_tables_owning head bs tx msg fence first owns ->
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
sourceBase<=w2n bs ->launch_rollback_seed head tx log address ->beacon_live head.
Proof.
intros T Cover Low Seed.
pose proof(narrow_message_tables head bs tx msg fence first owns _ Cover T)as Tables.
destruct(seed_rollback_live_w head bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first Tables Low (N.le_refl _) Seed)
as(hp & os & fs & ws & J & Cap & Dir & Targets & Layout & Owners & Ext & Reg).
exists nil;split;[|apply pointer_floor_nil].
exists(n2w 0),nil;split;[exact J|split;[exact Cap|split;[exact Dir|split;[exact Targets|split;[exists hp,os,fs,ws;exact Layout|exact(conj Owners(conj Ext Reg))]]]]].
Qed.
Hypothesis Low:sourceBase<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis Addr:w2n tx+72<=w2n address.
Lemma beacon_live_dispatch(a out:state 64 F):
mapped a ->evaluate(frame_dispatch_call,a)=(None,out) ->beacon_live a ->
(~rollback_priced_dispatch a ->beacon_live out) ->beacon_live out.
Proof.
intros M Body La Other.
destruct(classic(rollback_priced_dispatch a))as[Priced|Miss];[|exact(Other Miss)].
destruct Priced as(op & ev & rec & Fetch & Fr & Small & EndR & Stack & [(fuel & Check)|Range]).
- exact(floored_stack_opcode a out bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ev rec op fuel lo
Before After La Check Fetch M Fr Small EndR Stack Body).
- rewrite <-(n2w_w2n op)in Fetch.
exact(floored_push_opcode a out bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ev rec (w2n op) lo
Before After La Range Fetch M Fr Small EndR Stack Body).
Qed.


End BeaconLive.
End QFm.

Module QdeX.
Import Qa4.
Import QbO Qpo QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QeH QdB QW0 QaU Qbf Qaq QQ Qcu Qlj Q2i Q2j QG6 Qql Q2w Qae Qad Qbk Qaa Qan Qaw QY Qac.
Import QaZc Qalk QG QJ Qab QaQ Qhh QaH Qby.
Open Scope N_scope.
Import Qa8s Qw3 Qd8 Qel QdU QZ QbC Qag.
Import RegisteredStackPhrase QaF QaO Qvv Qee QXB Qei QaU Qe6 Qp8.
Import Qah.
Import Ast.
Import QN QT.
Import Qfd.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qr0 QF2 QZn QaE QiL Qel Qir Qas QeO.
Import QPA Qhp QaW Qbt Qe6 Qec QY QU Qaf.

Import Qad9 QFm QaFC Qq6 QxP QaUz.
Theorem beacon_priced_live {F}(s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo owns (op:word 8):
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
runtime_tables_owning s bs tx msg fence first owns ->driver_stack_placed s ->
beacon_live bs pl rows n bo arr tx log buf address msg fence first lo s ->
(~rollback_priced_dispatch s -> ~priced_stack_opcode op ->
beacon_live bs pl rows n bo arr tx log buf address msg fence first lo t) ->
beacon_live bs pl rows n bo arr tx log buf address msg fence first lo t.
Proof.
intros Before After M Fetch Call (hp & os & fs & ws & H & A & Max & _) (ev & rec & Fr & Small & Gap & Stack) Live Other.
apply(beacon_live_dispatch bs pl rows n bo arr tx log buf address msg fence first lo Before After s t M Call Live).
intro Miss;destruct(classic(priced_stack_opcode op))as[Price|No];[|exact(Other Miss No)].
assert(Check:counter_route(w2w op)=true).
{ destruct Price as[Static|[Range|Tail]].
- exfalso;apply Miss;exists(w2w op),ev,rec;exact(conj Fetch(conj Fr(conj Small(conj Gap(conj Stack(or_introl(ex_intro _ 3%nat Static))))))).
- exfalso;apply Miss;exists(w2w op),ev,rec;split;[exact Fetch|split;[exact Fr|split;[exact Small|split;[exact Gap|split;[exact Stack|]]]]].
right;change(95<=w2n(n2w(w2n op):word 64)<=127);rewrite w2n_n2w;rewrite N.mod_small by(change(dimword 64)with 18446744073709551616;lia);exact Range.
- change(counter_route(n2w(w2n op))=true);apply counter_route_tail.
destruct Tail as[Swap|[Data|[([|] & E)|([|] & E)]]];unfold jump_byte,extended_swap_byte in *;lia. }
destruct(priced_dispatch_footprint s t ev rec hp op (or_introl Price) Fetch M Fr Small Gap Stack H Max Call)as(_ & Keys & Words).
destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
pose proof(dispatch_counter_frame s t (w2w op) M Fetch Check Call)as J.
apply(floored_live_heap s t hp hp bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo Live);
[|apply J;cbn;tauto|apply J;cbn;tauto|apply J;cbn;tauto|exact Before|exact After].
constructor;[exact H|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|exact Words].
Qed.
End QdeX.

Module QcOo.
Import QaK.
Import Qa4.
Import QbO Qpo QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QeH QdB QW0 QaU Qbf Qaq QQ Qcu Qlj Q2i Q2j QG6 Qql Q2w Qae Qad Qbk Qaa Qan Qaw QY Qac.
Import QaZc Qalk QG QJ Qab QaQ Qhh QaH Qby.
Open Scope N_scope.
Import Qa8s Qw3 Qd8 Qel QdU QZ QbC Qag.
Import RegisteredStackPhrase QaF QaO Qvv Qee QXB Qei QaU Qe6 Qp8.
Import Qah.
Import Ast.
Import QN QT.
Import Qfd.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qr0 QF2 QZn QaE QiL Qel Qir Qas QeO.
Import QPA Qhp QaW Qbt Qe6 Qec QY QU Qaf.

Import Qad9 QFm QaFC Qq6 QxP QaUz.

Import Qsw Qbyx QRQ QNH Q5M Q5v QJ1 Qaj QdeX.

 
Lemma operand_counter_check f cost:
operand_binding_price f=Some cost ->
forallb(fun k=>preserves_key k 7 f)Qad9.rollback_counter_keys=true.
Proof.
unfold operand_binding_price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst;vm_compute;reflexivity.
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst;vm_compute;reflexivity|discriminate].
Qed.

Theorem beacon_reject_live {F}(s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo owns (op:word 8):
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
runtime_tables_owning s bs tx msg fence first owns ->driver_stack_placed s ->
beacon_live bs pl rows n bo arr tx log buf address msg fence first lo s ->
(~rollback_priced_dispatch s -> ~priced_stack_at s op ->
beacon_live bs pl rows n bo arr tx log buf address msg fence first lo t) ->
beacon_live bs pl rows n bo arr tx log buf address msg fence first lo t.
Proof.
intros Before After M Fetch Call T Stack Live Other.
apply(beacon_priced_live s t bs pl rows n bo arr tx log buf address msg fence first lo owns op Before After M Fetch Call T Stack Live).
intros Miss No;destruct(classic(priced_stack_at s op))as[[Bad|Test]|Open];[contradiction| |exact(Other Miss Open)].
destruct Stack as(ev & rec & Fr & Low & Gap & St).
apply(floored_dispatch_call bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo
Before After s t (w2w op) ev rec Fetch M Fr Low Gap);[|exact Call].
intros z r Run Good.
destruct Test as[Check|(other & Active & Short)].
- assert(Same:state_frame z=state_frame s).
{ destruct Check as[(Pop & Zero)|(Byte & owner & message & flag & Static)].
- exact(rejecting_dispatch (dispatch_entry s(w2w op)) z (w2w op) r Pop eq_refl (proj1 M) Zero Run).
- exact(proj2(static_write_dispatch (w2n op)(dispatch_entry s(w2w op)) z owner message flag r Byte eq_refl (proj1 M) Static Run Good)). }
split;[exact(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first lo s z Same Live)|].
change(startup_stack(state_frame z)ev rec);now rewrite Same.
- unfold active_child in Active;rewrite(proj1 St)in Active;injection Active as <-.
set(en:=dispatch_entry s(w2w op))in *.
set(Q:=fun x:state 64 F=>swap_catalog_state s x ev rec /\
forall k,List.In k Qad9.rollback_counter_keys ->FLOOKUP(globals x)k=FLOOKUP(globals s)k).
assert(Out:Q z).
{ refine(short_operand_dispatch ev rec Q (fun x H=>proj1(proj1 H)) _ _ en z (w2w op) r Short eq_refl M Fr
(conj(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))(fun _ _=>eq_refl)) Run Good).
- intros x y E (C & K);split;[exact(swap_catalog_data s x y ev rec E C)|].
intros k In;rewrite(f_equal snd E:globals y=globals x);exact(K k In).
- intros site x f args cost Price Mx Frame Here p ls rt res y (C & K) Entry Body End;split.
+ exact(operand_catalog_invocation s site x ev rec f args cost Price Mx Frame Here p ls rt res y C Entry Body End).
+ intros k In;destruct Entry as(vs & _ & L & _);rewrite(proj1 Mx)in L.
exact(eq_trans(preserves_key_sound k 7 f(proj1(forallb_forall _ _)(operand_counter_check f cost Price)k In)
vs p ls rt L(set_locals ls(dec_clock x)) y res(proj1 Mx)Body)(K k In)). }
destruct Out as((Stack & Keys & Words) & Journal);split;[|exact Stack].
apply(floored_dispatch_words bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo
Before After en z dispatcher r (beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first lo s en eq_refl Live) Run);
[|exact Journal|exact Words].
intros key I;apply Keys;apply in_or_app;right;apply in_or_app;now left.
Qed.
End QcOo.

Module Qau7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qaq QZ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf Qaa QhT QbM Qbf QdL QaF QaO QbB Qca Qbz Qlu QBb Qac QaA Qau Qao QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qaw.
Import Qk4 QaU Qhp Qd8 Qaq QZ Qab Qmj Qc5 Qbf QiO QaB QDJ Qag QbO QdU.
Import Parameters.
Import Qcu Qlj Q2i Q2j Qae Qad Qel.
Import QG6 Qql Q2w QxP.
Import QeH.
Import Qb3.
Definition finish_origin {F}(s a b:state 64 F):=exists pre,
driver_prefix s pre /\enters_loop frame_guard pre=true /\state_frame a=state_frame(dec_clock pre) /\
clock b<=clock pre /\ clock a<=clock pre.

Theorem prefix_continuing_invariant {F}(Live Result:state 64 F->Prop)(s t:state 64 F)rv lower:
(forall x y:state 64 F,state_frame y=state_frame x ->Live x ->Live y) ->
(forall x y:state 64 F,state_frame y=state_frame x ->Result x ->Result y) ->
Live s ->Result s ->
(forall x y j,(exists pre,driver_prefix s pre /\enters_loop frame_guard pre=true /\x=dec_clock pre) ->reached driver s frame_iteration x ->evaluate(frame_iteration,x)=(None,y) ->
source_work statement_steps frame_iteration x=Some j ->lower<=clock y ->Live x ->
Result y /\(enters_loop frame_guard y=true ->Live y)) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Result t.
Proof.
intros Lf Rf L0 R0 Step Run Time;destruct(source_work_total statement_steps driver s)as(k & W).
destruct(run_frames_trace s t rv k Run W)as(fin & j & Trace & End & _);apply(Rf fin t End).
assert(Keep:forall u z n,frame_trace u z n ->driver_prefix s u ->reached driver s frame_loop u ->Result u ->(enters_loop frame_guard u=true ->Live u) ->Result z).
{ intros u z n Tr;induction Tr as[x Off|x y z j' rest On Iter Cost Tail IH];intros Prefix At Before More;[exact Before|].
destruct(frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ At (while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(inner_exit_after_outer _ _ _ _ Inside)as Clock;rewrite Run,Iter in Clock;cbn[snd]in Clock.
destruct(Step (dec_clock x)y j' (ex_intro _ x(conj Prefix(conj On eq_refl))) Inside Iter Cost ltac:(lia) (Lf x (dec_clock x) eq_refl (More On)))as(R & L).
apply IH;[exact(prefix_next _ _ _ Prefix On Iter)|eapply reached_child;[exact At|apply(while_next_run _ _ _ w None y Guard NZ Cl Iter (or_introl eq_refl))]|exact R|exact L]. }
apply(Keep _ _ _ Trace (prefix_entry s) (reaches_frame_loop s));[exact(Rf s (initial_frames s) eq_refl R0)|intros _;exact(Lf s (initial_frames s) eq_refl L0)].
Qed.

 
Theorem synchronized_driver_return {F}(s t:state 64 F)rv lower (G P R:state 64 F->Prop):
let L:=fun u=>(G u /\driver_stack_placed u) /\P u in
(forall x y,state_frame y=state_frame x ->P x ->P y) ->
(forall x y,state_frame y=state_frame x ->R x ->R y) ->(forall x,P x ->R x) ->
mapped s ->L s ->(forall x y,state_frame y=state_frame x ->G x ->G y) ->
(forall x,G x ->exists hp,heap_ptr_at x hp /\w2n hp<=w2n heap_limit) ->
(forall x y hp,reached driver s frame_dispatch_call x ->evaluate(frame_dispatch_call,x)=(None,y) ->heap_ptr_at x hp ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->G x ->G y) ->
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->finish_origin s a b ->L a ->(G b /\R b) /\(has_word b(strlit "go")(n2w 0) \/L b)) ->
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->L a ->L b) ->
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
priced_stack_at a op ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->L a ->P b) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->G t /\R t.
Proof.
intros L Pf Rf PR M Start Gf Heap Transfer Finish Other Priced Run Limit.
assert(EndFrame:forall x y,state_frame y=state_frame x ->G x /\R x ->G y /\R y)
by(intros x y E (A & B);exact(conj(Gf x y E A)(Rf x y E B))).
assert(Lf:forall x y:state 64 F,state_frame y=state_frame x ->L x ->L y).
{ intros x y E ((A & ev & rec & Fr & Low & Gap & Stack) & B);split;[|exact(Pf x y E B)];split;[exact(Gf x y E A)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(startup_stack(state_frame y)ev rec);now rewrite E]]]]. }
apply(prefix_continuing_invariant L (fun x=>G x /\R x) s t rv lower Lf EndFrame Start (conj(proj1(proj1 Start))(PR s(proj2 Start))));[|exact Run|exact Limit].
intros x y j (pre & Prefix & On0 & ->) At Iter Work Time Before.
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
destruct(iteration_launch_results driver s (dec_clock pre) y (path_code _ _ (proj1 M) _ _ At) At Iter)as[(mid & fin & Site & Select & Done & Frame & End & ->)|(pc & out & Site & Body & ->)].
- assert(MidClock:clock mid<=clock pre).
{ pose proof(evaluate_clock _ _ _ _ Select)as C;change(clock mid<=clock pre-1)in C;lia. }
destruct(Finish _ _ Site Done End Time (ex_intro _ pre(conj Prefix(conj On0(conj Frame (conj (N.le_trans _ _ _ ClockBound (N.le_sub_l _ _)) MidClock))))) (Lf _ _ Frame Before))as(Z & [Stop|Next]);split;try solve[eapply(EndFrame fin);[reflexivity|exact Z]].
+ intro On;destruct(frame_loop_enter _ On)as(w & Guard & Pos & _).
pose proof(leave_word (dec_clock pre) fin (strlit "done")(strlit "go")(n2w 0) ltac:(discriminate) Stop)as Go.
cbn[frame_guard eval]in Guard;rewrite Go in Guard;injection Guard as <-;contradiction Pos;reflexivity.
+ intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=frame_call_state(before_selection (dec_clock pre))pc)in *.
pose proof(Lf (dec_clock pre) a eq_refl Before)as La;destruct(frame_fetch_byte a out Body)as(op & Fetch).
assert(Next:L out).
{ destruct(classic(priced_stack_at a op))as[Test|No];[|exact(Other a out op Site Fetch No Body Time La)].
split;[|exact(Priced a out op Site Fetch Test Body Time La)]. destruct La as((Ga & ev & rec & Fr & Low & Gap & St) & _). destruct(Heap a Ga)as(hp & H & Max).
assert(Lift:startup_stack out ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) /\forall p,w2n p+8<=w2n hp ->memory out p=memory a p).
{ exact(priced_dispatch_footprint a out ev rec hp op Test Fetch (path_mapped _ _ _ _ M Site) Fr Low Gap St H Max Body). }
destruct Lift as(S & K & W);split;[exact(Transfer a out hp Site Body H K W Ga)|exists ev,rec;auto]. }
split;[eapply(EndFrame out);[reflexivity|exact(conj(proj1(proj1 Next))(PR out(proj2 Next)))]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End Qau7.

Module QbdB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import Qg1 Qrk QC6 Qc5 QpT QF8 QjL QDI Qmt Qaj Qu4 QaZ Qbf QU QY Qbab Qcn Qbk Qaw Qas Qby Q8b Qpx Qad QaW ProtectedGlobal Qah Qac QN QT QJ Qaf QQ QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma framed_root_finish_evaluation {F}(mid fin:state 64 F):
has_word mid(strlit "done")(n2w 1) ->
(forall ep,evaluate(Qg1.epilogue_call,mid)=(None,ep) ->state_frame ep=state_frame mid) ->
eval mid kind_test=Some(ValWord(n2w 1)) ->evaluate(frame_finish_select,mid)=(None,fin) ->
exists ep,state_frame ep=state_frame mid /\evaluate(root_finish,ep)=(None,fin).
Proof.
intros Done Preserve Kind Finish.
change(evaluate(If finish_condition finish_when_done panLang.Skip,mid)=(None,fin))in Finish.
rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
assert(On:eval mid finish_condition=Some(ValWord(n2w 1))).
{ change(eval mid(Cmp asm.NotEqual(Var Local(strlit "done"))(Const(n2w 0)))=Some(ValWord(n2w 1))).
cbn[eval];rewrite Done;reflexivity. }
rewrite On in Finish;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Finish;cbn iota in Finish;rewrite choose_child_shape in Finish.
destruct(seq_done _ _ _ _ Finish)as(z & Skip & Rest);rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(seq_done _ _ _ _ Rest)as(ep & Epi & Branch).
pose proof(Preserve ep Epi)as Same.
assert(Ke:eval ep kind_test=Some(ValWord(n2w 1)))
by(change(eval(state_frame ep)kind_test=Some(ValWord(n2w 1)));rewrite Same;exact Kind).
unfold choose_child in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite Ke in Branch.
exists ep;exact(conj Same Branch).
Qed.
End QbdB.

Module QaHg.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qbk Qul Qcn Qaw Q8b Qn7 QbI Qas Qby Qpx QQ.
Open Scope N_scope.

Import Qbab QarI QaxS Qayd QayH Qay1 Qay2 Qaou QazU QaDe QaE3 QaGM QaIC Qawl.

 

Theorem owned_catalog_heap_frame_before_pair {F}(s t:state 64 F) hp top bs pl rows n bo arr tx log buf cell directory floor
msg fence first ceiling owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
table_heap_frame s t hp top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cover M Tables Catalog [Old Top Align Span Bs Ts Dom Byte Keep] Accounts Index IndexS.
split.
- exact(owned_message_tables_frame s t bs tx msg fence first owns hp top Tables Old Top Align Span Bs Ts Dom Byte Keep).
- pose proof(message_group_block_rows s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
refine(proj2(active_catalog_older_frame_before_pair s t hp top bs pl rows n bo arr tx log buf cell directory floor
ceiling M Group Catalog Old Top Align Span Dom Byte (fun a _=>Keep a) _)).
intros k [<-|[<-|[<-|[<-|[<-|[]]]]]];assumption.
Qed.
End QaHg.

Module QaXO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qwy QbI QdH Qpx Qaw Qcn QgW Q8b Qar Qcq QbW Qbe QbT Qbd QaR Qa2 Qa3 QaJ Qas Qaz QY QU QN QT QJ Qaf QQ QG Qad QbH Qam.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QaGK QarI QaxS Qayd QayH Qay1 Qay2 Qaou QazU QaDe QaE3 QaGM QaIC Qawl QaHg.

 

Theorem owned_catalog_message_record_set_before_pair {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
msg fence first (owns:word 64->N->Prop) (block:bool) row tab key value ret ceiling:
let builder:=BuilderKeyBuffer buf in
let base:=message_table_regions bs pl rows n bo arr tx log builder fence first in
(forall b len,base b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
List.In row(if block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s(if block then bs else tx)(record_offset row)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros builder base Cover Warm Catalog Cell Buf Key Member Slot M T K V Fit Query Run.
pose proof(message_group_block_rows s bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Active.
pose proof Warm as(hp & old & fresh & warm & Ptr & A & Hi & Bf & Tf & Mf & Top & Hf & B & X & Block & Tx & W & Group & ND & Bounds).
assert(Extent:forall h,heap_ptr_at s h ->forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros h P;unfold heap_ptr_at in Ptr,P;rewrite Ptr in P;injection P as <-;exact Bounds. }
set(regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Ready:instance_group s hp owns(old++fresh))
by(eapply same_table_members;[|exact Group];intros item I;apply in_or_app;now left).
assert(Apart:forall h os fs,heap_ptr_at s h ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->instance_group s h regular(os++fs) ->
forall item,List.In item(os++fs) ->apart_from owns item).
{ intros h os fs P Bl Tr All item I.
destruct(record_groups_agree s hp h bs tx _ _ old fresh os fs owns regular Block Tx Ready Bl Tr All)as(<- & <-).
exact(proj2(proj1 Ready item I)). }
assert(Record:owns bs 80)by(apply Cover;left;left;left;auto).
assert(Trans:owns tx 72)by(apply Cover;left;right;auto).
assert(Message:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(Updated:message_tables_owning t bs tx msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
{ destruct block.
- exact(owned_message_record_set s t bs tx msg fence first owns block_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run).
- exact(owned_message_record_set s t bs tx msg fence first owns transaction_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run). }
destruct(Updated)as(Tables & Words).
split;[exact Tables|].
exact(withdrawal_catalog_owned_record_set_before_pair s t bs pl rows n bo arr tx log buf cell directory floor
block row tab key value ret owns ceiling Active Catalog Cell Buf Key Member Slot M T K V Fit
ltac:(intros h os fs Bl Tr G a Q;destruct(Query a Q)as(b & len & R & Wd);exists b,len;exact(conj(or_intror(or_introl R))Wd))
Extent Apart Run).
Qed.
End QaXO.

Module Qau8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaGK QdH Qas Qpx Qaw Qcn Qar Qdq QjZ Qbe QbT Qbd QaR Qa2 QaJ Qa3 Qaz QY QU Qac QaD QN QT QJ Qaf QQ QG Qad QbH Qam.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QxH QarI QaxS Qayd QayH Qay1 Qay2 Qaou QazU QaDe QaE3 QaGM QaIC Qawl QaHg QaXO.

 

Section CatalogMessageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.


Definition query_owned (addr:word 64):=
w2n addr+20<=dimword 64 /\forall a,query_words addr 20 a ->exists b len,owns b len /\contained_word b len a.



Definition catalog_message_before_pair ceiling(s:state 64 F):=
message_tables_owning s bs tx msg fence first owns /\
withdrawal_catalog_before_pair s bs pl rows count bo arr tx log buf cell directory floor ceiling.

Lemma catalog_message_before_at_frame_pair ceiling(s t:state 64 F):
state_frame t=state_frame s ->catalog_message_before_pair ceiling s ->catalog_message_before_pair ceiling t.
Proof.
intros Frame (Tables & C);split.
- change(message_tables_owning(state_frame t)bs tx msg fence first owns);rewrite Frame;exact Tables.
- exact(withdrawal_catalog_before_same_frame_pair s t bs pl rows count bo arr tx log buf cell directory floor ceiling Frame C).
Qed.




Theorem owned_catalog_mark_transaction_before_pair ceiling(s t:state 64 F) addr:
mapped s ->catalog_message_before_pair ceiling s ->query_owned addr ->has_word s(strlit "addr")addr ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->catalog_message_before_pair ceiling t.
Proof.
intros M C (Fit & Query) Addr Run.
pose proof C as(Tables & Catalog).
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(row_binding_member s tx tx_rows fresh row Tx In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 8 "addr" tx (table_address item) addr (proj1 M) Ts Slot Addr Run)
as(ent & fin & ret & T & K & V & En & Body & Exit).
pose proof(catalog_message_before_at_frame_pair ceiling s ent En C)as(Te & Ce).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent tx 8=Word(table_address item))
by(change(gas_cell(state_frame ent)tx 8=Word(table_address item));rewrite En;exact(proj2 Slot)).
destruct(owned_catalog_message_record_set_before_pair ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns false
row (table_address item) addr (n2w 1) ret ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)
as(Warm & Final & _).
exact(catalog_message_before_at_frame_pair ceiling fin t Exit(conj Warm Final)).
Qed.


Theorem owned_catalog_mark_block_before_pair ceiling(s t:state 64 F) addr ret:
mapped s ->catalog_message_before_pair ceiling s ->query_owned addr ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->catalog_message_before_pair ceiling t.
Proof.
intros M C (Fit & Query) Addr Run.
pose proof C as(Tables & Catalog).
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(In:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)
as(ent & fin & val & key & En & Exit & Bind & T & K & V & Body).
unfold has_word in Bind,Addr;rewrite Addr in Bind;injection Bind as <-.
pose proof(catalog_message_before_at_frame_pair ceiling s ent En C)as(Te & Ce).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent bs 72=Word(table_address item))
by(change(gas_cell(state_frame ent)bs 72=Word(table_address item));rewrite En;exact(proj2 Slot)).
destruct(owned_catalog_message_record_set_before_pair ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns true
account_index_table (table_address item) addr (n2w 1) val ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)
as(Warm & Final & _).
exact(catalog_message_before_at_frame_pair ceiling fin t Exit(conj Warm Final)).
Qed.


End CatalogMessageMarks.
End Qau8.

Module QaJg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qpx QjX QdH QhU Qdf Qcw Qd7 QgA Qds Qby Q8b QNp QbW Qcn Qaw QbI Qas Qar Qcq QaX Qam Qad Qbe QbT Qbd QaR Qa2 Qa3 QaJ QU QY QN QJ Qaf QQ QG.
Open Scope N_scope.

Import QboR QarI QaxS Qayd QayH Qay1 Qay2 Qaou QazU QaDe QaE3 QaGM QaIC Qawl QaHg Qau8.

 

Theorem catalog_outside_message_region_frame_pair {F}(s t:state 64 F) hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns (packet protected:word64) (size bytes:N):
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
mapped s ->message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
heap_ptr_at s hp ->heap_ptr_at t hp ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
owns protected bytes ->w2n fence<=w2n packet ->w2n protected<=w2n packet ->w2n packet+size<=w2n protected+bytes ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+size<=w2n a) ->memory t a=memory s a) ->
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Tables (h & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
Ptr Top Domain Byte DirectoryName IndexName IndexNameS Protected PacketFloor PacketLow PacketHigh Keep.
pose proof(proj1 Dir)as H;unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct Tables as(h & os & fs & ws & Hw & _ & _ & BsEnd & TxEnd & LowMsg & HighMsg & FirstEnd & _ & _ & B & X & _ & All & _).
unfold heap_ptr_at in Hw;rewrite Ptr in Hw;injection Hw as <-.
destruct Snap as(old & fresh & Bo & Tx & Group & Sep).
assert(Full:instance_group s hp owns(os++fs)).
{ apply(same_table_members s hp owns ((os++fs)++ws));[intros r Mem;apply in_or_app;now left|exact All]. }
destruct(record_groups_agree s hp hp bs tx _ _ old fresh os fs _ _ Bo Tx Group B X Full)as(<- & <-).
assert(KeepTable:forall r b len a,List.In r(old++fresh) ->instance_segments r b len ->contained_word b len a ->
memory t a=memory s a).
{ intros r b len a Mem Seg (Lo & End).
destruct(proj1 Full r Mem)as((FloorT & Width & Stride & Contents) & Apart).
pose proof(table_contents_segments _ _ _ _ _ _ Contents FloorT Stride b len Seg)as(_ & _ & Cap).
pose proof(Apart protected bytes b len Protected Seg)as Outside.
apply Keep;[lia|destruct Outside;lia]. }
assert(BsFrame:table_bindings_frame s t bs 80).
{ split;[exact Domain|intros a (L & H);apply Keep;[lia|left;lia]]. }
assert(TxFrame:table_bindings_frame s t tx 72).
{ split;[exact Domain|intros a (L & H);apply Keep;[lia|left;lia]]. }
destruct(table_groups_data_frame s t hp hp bs pl rows n bo arr tx log (BuilderKeyBuffer buf) old fresh
Bo Tx Group (N.le_refl _) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia)
Domain Byte BsFrame TxFrame KeepTable)as(AfterBlock & AfterTx & AfterGroup).
assert(DirectoryKeep:forall b len,directory_read_piece s hp directory parts records zones b len ->
forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len D a (L & H);pose proof(proj1(proj1 Reads) b len D).
apply Keep;[lia|left;lia]. }
destruct(proj1 Ix hp old fresh Ptr Bo Tx Group)as(item & Index & Width & Order & Ready & Apart & Scratch & Separated).
destruct(proj1(proj2 Ix) hp old fresh Ptr Bo Tx Group)as(sitem & SIndex & SWidth & SOrder & SReady & SApart & SScratch & SSeparated).
assert(IndexReady:instance_ready t hp item).
{ pose proof Ready as(B0 & W & Stride & Contents).
split;[exact B0|split;[exact W|split;[exact Stride|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes item) _ Contents (N.le_refl _) W eq_refl Domain Byte).
intros b len a S (L & H);pose proof(proj2(proj1 Reads) item Index Ready b len S).
apply Keep;[lia|left;lia]. }
assert(SIndexReady:instance_ready t hp sitem).
{ pose proof SReady as(B0 & W & Stride & Contents).
split;[exact B0|split;[exact W|split;[exact Stride|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes sitem) _ Contents (N.le_refl _) W eq_refl Domain Byte).
intros b len a S (L & H);pose proof(proj2 Reads sitem SIndex SReady b len S).
apply Keep;[lia|left;lia]. }
exists hp,parts,records,zones;split.
- exact(catalog_directory_piece_frame s t hp hp directory parts parts records zones Dir M Domain Byte Top
(N.le_refl _)(or_introl eq_refl) DirectoryName DirectoryKeep).
- split;[exists old,fresh;exact(conj AfterBlock(conj AfterTx(conj AfterGroup Sep)))|].
split.
+ refine(conj _(conj _ _));[intros top post fresh' H' B' T' G'..|].
3:{ exact(apart_kept s t item sitem hp hp hp hp(proj2(proj2 Ix))Index Ready SIndex SReady IndexName IndexNameS IndexReady SIndexReady). }
all:unfold heap_ptr_at in H';unfold heap_ptr_at in Top;
rewrite Top in H';injection H' as <-;
destruct(record_groups_agree t hp hp bs tx _ _ old fresh post fresh' _ _ AfterBlock AfterTx AfterGroup B' T' G')as(<- & <-).
* exists item;split;[now rewrite IndexName|].
exact(conj Width(conj Order(conj IndexReady(conj Apart(conj Scratch Separated))))).
* exists sitem;split;[now rewrite IndexNameS|].
exact(conj SWidth(conj SOrder(conj SIndexReady(conj SApart(conj SScratch SSeparated))))).
+ split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
exact(catalog_reads_before_frame_pair s t hp hp directory parts parts records zones (w2n fence) item sitem
Dir Reads DirectoryKeep Index IndexName Ready IndexReady SIndex IndexNameS SReady SIndexReady).
Qed.
End QaJg.

Module QaNX.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qbk Qul Qcn Qaw Q8b Qn7 QbI Qas Qby Qpx QQ.
Open Scope N_scope.

Import Qbab Qaou QaHg Qau8 QaJg.
Theorem owned_catalog_heap_frame_pair {F}(s t:state 64 F) hp top bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
table_heap_frame s t hp top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
apply(owned_catalog_heap_frame_before_pair s t hp top bs pl rows n bo arr tx log buf cell directory floor
msg fence first (w2n fence) owns).
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qpx QjX QdH QhU Qdf Qcw Qd7 QgA Qds Qby Q8b QNp QbW Qcn Qaw QbI Qas Qar Qcq QaX Qam Qad Qbe QbT Qbd QaR Qa2 Qa3 QaJ QU QY QN QJ Qaf QQ QG.
Open Scope N_scope.

Import QboR Qaou QaHg Qau8 QaJg.
Theorem catalog_outside_message_frame_pair {F}(s t:state 64 F) hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
mapped s ->message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
heap_ptr_at s hp ->heap_ptr_at t hp ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n msg \/w2n msg+176<=w2n a) ->memory t a=memory s a) ->
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Tables C Ptr Top D B Names Index Storage Keep.
pose proof Tables as(h & old & fresh & warm & _ & _ & _ & _ & _ & Low & High & _).
exact(catalog_outside_message_region_frame_pair s t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns
msg fence 176 (w2n first-w2n fence) Cover M Tables C Ptr Top D B Names Index Storage
ltac:(apply Cover;right;auto) Low Low ltac:(lia) Keep).
Qed.
End QaNX.

Module QbVr.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Qbi QaQ QrN QaH Qa2 QaD QY QaX Qar Qbj Qad QhU QjX Qdu Qby QQ.
Open Scope N_scope.

Section Preservation.
Context {F}(s t:state 64 F)(Mem:memory t=memory s)(Dom:memaddrs t=memaddrs s)(Byte:be t=be s).
Lemma preserved_bound_rows base specs rows:
List.Forall2(represents_block_row s base)specs rows ->List.Forall2(represents_block_row t base)specs rows.
Proof.
intros R;induction R;constructor;[|assumption].
unfold represents_block_row,leaf_table_slot,gas_cell in *;now rewrite Dom,Mem.
Qed.
Lemma preserved_insert_row hp r:instance_ready s hp r ->instance_ready t hp r.
Proof.
intros(Base & Width & Wide & Live);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes r)_ Live(N.le_refl _)Width eq_refl Dom Byte).
intros;now rewrite Mem.
Qed.
Lemma preserved_reusable_rows hp owns rows:reusable_instance_group s hp owns rows ->reusable_instance_group t hp owns rows.
Proof.
intro Rows;apply(runtime_group_data_frame s t hp hp owns rows Rows(N.le_refl _)Dom Byte);intros;now rewrite Mem.
Qed.

Theorem runtime_catalog_unchanged_data bs pl rows n bo arr tx log buf cell dir floor ceiling msg fence first owns:
mapped s ->
(forall k,List.In k [strlit "heap_ptr";strlit "ts";strlit "bs";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t) k=FLOOKUP(globals s)k) ->
runtime_tables_owning s bs tx msg fence first owns ->runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
runtime_tables_owning t bs tx msg fence first owns /\runtime_catalog_before t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M Keys (h & os & fs & ws & H & A & Max & Bs & TxBound & Fence & Msg & Top & B & T & O & R & W & Group0 & Unique & Bounds)
(hp & parts & records & zones & old & fresh & index & Ptr & Dir & Block & Tx & Group & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & SI & Floor & Bound & Regions & Reads).
assert(PtrKeep:forall p,heap_ptr_at s p ->heap_ptr_at t p).
{ intros p P;unfold heap_ptr_at;rewrite Keys;[exact P|cbn;auto]. }
assert(Index:FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))by(apply Keys;right;right;right;right;left;reflexivity).
split.
- exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try solve[apply PtrKeep;assumption|apply preserved_bound_rows;assumption|apply preserved_reusable_rows;assumption|rewrite Keys;[assumption|cbn;auto]].
- exists hp,parts,records,zones,old,fresh,index;do 17(split;[shelve|]). Unshelve. all:try assumption.
all:try solve[apply PtrKeep;assumption|apply preserved_bound_rows;assumption|apply preserved_reusable_rows;assumption|apply preserved_insert_row;assumption|rewrite Index;assumption].
+ refine(catalog_reads_before_frame s t hp hp dir parts parts records zones ceiling index Dir Reads _ Name Index Ready (preserved_insert_row _ _ Ready)).
intros;now rewrite Mem.
+ refine(catalog_directory_piece_frame s t hp hp dir parts parts records zones Dir M Dom Byte (PtrKeep hp Ptr)(N.le_refl _)(or_introl eq_refl) _ _).
* apply Keys;right;right;right;left;reflexivity.
* intros;now rewrite Mem.
+ intros r I Case;apply preserved_insert_row,Strong;[exact I|].
unfold gas_cell in Case |- *;now rewrite Mem in Case.
Qed.
End Preservation.
End QbVr.

Module Qcwy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import Qg1 Qrk QC6 Qc5 QpT QF8 QjL QDI Qmt Qaj Qu4 QaZ Qbf QU QY Qbab Qcn Qbk Qaw Qas Qby Q8b Qpx Qad QaW ProtectedGlobal Qah Qac QN QT QJ Qaf QQ QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QbdB QbVr QaQ QrN.
Theorem reusable_root_finish {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling msg fence first owns:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
has_word s(strlit "done")(n2w 1) ->
(forall ep,evaluate(Qg1.epilogue_call,s)=(None,ep) ->state_frame ep=state_frame s) ->
eval s kind_test=Some(ValWord(n2w 1)) ->evaluate(frame_finish_select,s)=(None,t) ->
runtime_tables_owning t bs tx msg fence first owns /\runtime_catalog_before t bs pl rows n bo arr tx log buf cell dir floor ceiling /\memory t=memory s.
Proof.
intros M Tables Cat Done Epi Kind Run.
destruct(framed_root_finish_evaluation s t Done Epi Kind Run)as(ep & Frame & Finish).
assert(Me:mapped ep)by(change(mapped(state_frame ep));now rewrite Frame).
assert(Mem:memory t=memory s)by(exact(eq_trans(root_restore_memory _ _ Finish)(f_equal (@memory 64 F)Frame))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keys:forall k,keeps_key k(fun _=>false)root_finish=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;rewrite <-(f_equal(fun st=>FLOOKUP(globals st)k) Frame:FLOOKUP(globals ep)k=FLOOKUP(globals s)k).
refine(run_keeps_key k(fun _=>false)_ (root_finish,ep)(proj1 Me) K _ _ Finish).
apply forallb_forall;intros item _;reflexivity. }
assert(Names:forall k,List.In k [strlit "heap_ptr";strlit "ts";strlit "bs";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k [<-|[<-|[<-|[<-|[<-|[]]]]]];apply Keys;reflexivity. }
destruct(runtime_catalog_unchanged_data s t Mem Dom Byte bs pl rows n bo arr tx log buf cell dir floor ceiling msg fence first owns M Names Tables Cat)as(T & C).
exact(conj T(conj C Mem)).
Qed.
End Qcwy.

Module QSf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa23 QaTz Qbhr QaHN QbZ QdH QbI Qas Qxk Qeq QeA Qe0 Qh0 QAh Q9M Q6e Q7w QY Qbz Qca QbA Qbh QaS Qa7 QbF Qai QaA Qac QaY Qak QU QN QT QJ Qaf QQ QG Qab Qaa Qa8o Qa8p Qbdy Qbdz QaK Qav Qbs QHL Qaw Qcn Qbl QxH QWA Qa0w Qpx QaD QiI QtC QhF Qjk QZ.
Import QoF.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qbmr Qk3 Qap Qa7 QaY.
Import Qbvc Qaq QaFy QaK QuV Qd2 Qae.
Import Qb9q QaP Qb9r Qfm Qb1 Qla Qn3 QaUy.
Import Qb1C Qcjw Q8b QaU Qbf.
Import QrN QaQ.
Import QuF Qcwy QpT Qaj.
Definition simple_root_finish {F}(s:state 64 F):=
eval s kind_test=Some(ValWord(n2w 1)) /\(eval s(gas_load(strlit "ev")160)=Some(ValWord(n2w 0)) \/
exists saved,eval s(gas_load(strlit "cur_cont")24)=Some(ValWord saved) /\FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord saved)).
End QSf.

Module Qb9T.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qcn Qbk QQ Qah ProtectedGlobal QbG Qad Qae Qaa.
Import QeO Qfd.
Import Qaj Qez Qim Qiw QiD Qei QY QZ.
Import Qf1 Qd8 Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5 Qaf.
Import QdU Qir Qee QbL QaU Qjf QaO QaF QbC Qag.
Import Qii QiR QdM Qhp.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qk4 Qj6.
Import Qlj Qwm Qg0 Qcu Qbo QdM ProtectedGlobal QbL.
Import Qw3 QaNX Qau8 QgA.
Import Qby Qas Qaq.
Example stack_helpers_keep_storage_index:
forallb(preserves_key(builder_index_name true)7)effect_helpers=true.
Proof. vm_compute;reflexivity. Qed.

Lemma stack_phrase_keeps_storage_index {F} stmt(s t:state 64 F)fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true).
Proof.
intros Static M Run Flow.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true)).
assert(Frame:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _ Prior;unfold P in *;now rewrite(f_equal snd Eq:globals y=globals x). }
refine(checked_effects_sound stmt s P Frame _ (checked_function_invocation stmt s P Frame stack_effect _ M fuel) M stmt Static s r t (reached_root _ _) eq_refl Run Flow).
intros site f args Check Here x p ls rt o z At Prior Enter Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
exact(eq_trans(preserves_key_sound (builder_index_name true) 7 f
((proj1(forallb_forall _ _))stack_helpers_keep_storage_index f(effect_member f Check))
vs p ls rt L (set_locals ls(dec_clock x)) z o (proj1 Mx) Body) Prior).
Qed.

Section PairedStack.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(msg fence first:word 64)(owns:word 64->N->Prop).
Local Abbreviation G := (catalog_message_before_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(w2n fence)).
Hypothesis cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.






End PairedStack.
End Qb9T.

Module QbyA.
Import Base.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QZ QaC QaI QaZ QaA Qpt QU Q6L Qi9 Qae.
Open Scope N_scope.
Local Opaque evaluate.
Import Qau QMb QlZ QQ QN Qag.
Definition ancestor_separated_cell (p:prog 64):=forall F(s t:state 64 F) bs offset a,
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->has_word s(strlit "offset")offset ->
(forall i,i<72 ->a<>(bs+n2w i)%w) ->evaluate(p,s)=(None,t) ->
globals t=globals s /\ locals t=locals s /\ memory t a=memory s a.
Lemma ancestor_separated_store off e:off<72 ->
(forall F(s:state 64 F)offset,has_word s(strlit "offset")offset -> exists w,eval s e=Some(ValWord w)) ->
ancestor_separated_cell(panLang.Store(ancestor_addr off)e).
Proof.
intros Bound Scalar F s t bs offset a B O Room Run.
assert(A:eval s(ancestor_addr off)=Some(ValWord(bs+n2w off)%w)).
{ cbn[ancestor_addr eval extra.OPT_MMAP];rewrite B;change(Some(ValWord(bs+(n2w off+n2w 0))%w)=Some(ValWord(bs+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Scalar _ s offset O)as(w & V).
destruct(store_keeps_bindings _ _ _ _ Run)as[L G];split;[exact G|split;[exact L|]].
apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run)));exact(Room off Bound).
Qed.
Lemma ancestor_separated_if g p q:ancestor_separated_cell p ->ancestor_separated_cell q ->ancestor_separated_cell(If g p q).
Proof.
intros P Q F s t bs off a B O Room Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|];try discriminate;destruct(negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma ancestor_separated_seq p q:ancestor_separated_cell p ->ancestor_separated_cell q ->ancestor_separated_cell(Seq p q).
Proof.
intros P Q F s t bs off a B O Room Run;destruct(seq_done _ _ _ _ Run)as(u & X & Y).
destruct(P _ s u bs off a B O Room X)as(G & L & M).
destruct(Q _ u t bs off a ltac:(rewrite G;exact B) ltac:(unfold has_word;rewrite L;exact O) Room Y)as(H & J & K).
split;[congruence|split;congruence].
Qed.

Lemma ancestor_separated_prefix:ancestor_separated_cell ancestor_prefix.
Proof.
apply ancestor_separated_if;[apply ancestor_separated_seq|apply ancestor_separated_if].
- apply(ancestor_separated_store 56);[reflexivity|intros;eexists;reflexivity].
- apply(ancestor_separated_store 64);[reflexivity|intros;eexists;eassumption].
- apply(ancestor_separated_store 64);[reflexivity|intros;eexists;eassumption].
- intros F s t bs offset a B O Room Run;rewrite evaluate_eqn in Run;injection Run as <-;auto.
Qed.
Lemma ancestor_separated_return {F}(s t:state 64 F) bs off a v:
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->has_word s(strlit "offset")off ->
(forall i,i<72 ->a<>(bs+n2w i)%w) ->evaluate(function_body guestFn_track_ancestor_access,s)=(Some(panSem.Return v),t) ->
globals t=globals s /\ memory t a=memory s a.
Proof.
intros B O Room Run.
destruct(returning_sequence ancestor_prefix (panLang.Return(panLang.Const(n2w 0))) s t v eq_refl Run)as(u & Stores & Tail).
destruct(ancestor_separated_prefix _ s u bs off a B O Room Stores)as(G & L & M).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;injection Tail as _ <-;auto.
Qed.

Lemma history_ancestor_earlier {F}(s t:state 64 F)bs target:mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
w2n target<w2n bs ->w2n bs+72<=dimword 64 ->evaluate(history_ancestor_call,s)=(None,t) ->memory t target=memory s target.
Proof.
intros M B Low High Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Body & _ & ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(function_body guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:Valid;[|discriminate Look];injection Look as <- <- <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
change(memory z target=memory s target);refine(proj2(ancestor_separated_return en z bs (n2w 1) target val B _ _ Body)).
- unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia.
Qed.
End QbyA.

Module QbPV.
Import Qap Qbq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QUc QGE QSw Qb4 Qbs QkI Qa0 Qbm Qd0 QaP QbB QwU QdQ QkP.
Open Scope N_scope.
Import QnA QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqx Qae.
Import QbF Qc9 Qci.
Import QaA QfJ QaG9 Qazs Qb7 Qdz Qbu.
Import QfI QaNR QaGG Qato.
Import QaZ Qcp QaL Qem Qag Qcc Qa0 Qa5 QU.
Import Qcy QaW Qa1 Q1F QaM9 QbU QaMp QgO QbP Qab QbV.
Import extra.
Import Qah Qbb QkX Qaa ProtectedGlobal QfP QcN.
Import Qai Qak QbbV QaDa.
Import SourceSemantics.
Import Qba Qa1J Qazs QaC QfM QaRw.
Import QeV QaG Qfz Qcul Qgu.
Definition input_table_cell (pl arr:word 64)(n:N)(a:word 64):Prop:=
a=(pl+n2w 32)%w \/a=(pl+n2w 40)%w \/exists j,j<n /\(a=(arr+n2w(16*j))%w \/a=tx_length_cell arr j).
Definition input_table_frame (pl arr:word 64)(n:N) (m:word_heap):heap_assertion.
Proof.
refine {|cells:=input_table_cell pl arr n;holds:=fun h=>forall a,input_table_cell pl arr n a ->h a=m a|}.
intros x y Same H a Cell;rewrite Same by exact Cell;exact(H a Cell).
Defined.
Lemma input_table_owned_before pl arr (bs:word 64) n:
w2n pl+136<=w2n bs ->(0<n ->w2n pl+136<=w2n arr) ->w2n arr+16*n<=w2n bs ->
forall m,owned_below(input_table_frame pl arr n m)bs.
Proof.
intros P A B m a [->|[->|(j & J & [->| ->])]];unfold tx_length_cell;rewrite frame_slot_offset;pose proof(w2n_lt bs);lia.
Qed.
Lemma input_table_frame_endpoints {F}(s t:state 64 F) pl arr n (bs:word 64):
memory s(pl+n2w 32)%w=Word arr ->memory s(pl+n2w 40)%w=Word(n2w n) ->n<1073741824 ->
decoded_tx_spans s pl bs ->holds(input_table_frame pl arr n (memory s))(memory t) ->
memory t(pl+n2w 40)%w=Word(n2w n) /\decoded_tx_spans t pl bs.
Proof.
intros A N Bound (Room & rows & count & R & C & Small & After & Size & Values) Keep.
rewrite A in R;injection R as <-;rewrite N in C;injection C as Eq.
change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;subst count.
assert(Cells:forall a,input_table_cell pl arr n a ->memory t a=memory s a)by exact Keep.
assert(T:memory t(pl+n2w 40)%w=Word(n2w n))by(rewrite Cells;[exact N|right;left;reflexivity]).
split;[exact T|split;[exact Room|exists arr,n]].
split;[rewrite Cells;[exact A|left;reflexivity]|split;[exact T|split;[exact Bound|split;[exact After|split;[exact Size|]]]]].
intros j J;destruct(Values j J)as(ptr & len & P & L & Range);exists ptr,len.
split;[rewrite Cells;[exact P|right;right;exists j;auto]|split;[rewrite Cells;[exact L|right;right;exists j;auto]|exact Range]].
Qed.
End QbPV.

Module Qb9U.
Import Qap Qbq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QUc QGE QSw Qb4 Qbs QkI Qa0 Qbm Qd0 QaP QbB QwU QdQ QkP.
Open Scope N_scope.
Import QnA QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqx Qae.
Import QbF Qc9 Qci.
Import QaA QfJ QaG9 Qazs Qb7 Qdz Qbu.
Import QfI QaNR QaGG Qato.
Import QaZ Qcp QaL Qem Qag Qcc Qa0 Qa5 QU.
Import Qcy QaW Qa1 Q1F QaM9 QbU QaMp QgO QbP Qab QbV.
Import extra.
Import Qah Qbb QkX Qaa ProtectedGlobal QfP QcN.
Import Qai Qak QbbV QaDa.
Import SourceSemantics.
Import Qa1J Qazs QaC QfM QaRw.
Import QbrN QFi Qdy Qai QsZ Qiy QlA Qih Qal4 Qa6I Qav Qgw.
Import Qf9 QacN QaG Qfz QaI QcD Qba.
Import QbJ Qi8 Qdi QlZ QbyA QcV QcC Qaf Qek Qaa Qjb.
Definition after_history_route:=[seq_second;seq_second;seq_second].
Example transaction_pointer_from_history:unique_route after_history_route (path_mark[declaration_tail;declaration_tail]block_tx_spine) after_history after_ancestor.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem after_history_transaction_spans {F}(start s t:state 64 F) pl bs n lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start after_history s ->follows_route after_history_route after_history s after_ancestor t ->lower<=clock t ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n sponge_frontier<=w2n pl ->
allocated_through(w2n bs+72)(globals s) ->has_word s(strlit "pl")pl ->has_word s(strlit "ntx")(n2w n) ->
memory s(pl+n2w 40)%w=Word(n2w n) ->decoded_tx_spans s pl bs ->
has_word t(strlit "pl")pl /\has_word t(strlit "ntx")(n2w n) /\memory t(pl+n2w 40)%w=Word(n2w n) /\decoded_tx_spans t pl bs /\allocated_through(w2n bs)(globals t).
Proof.
intros M B Prior Saved Visit Path Cut Block Front (hp & Ptr & Low & High) Pl Ntx Count Rows.
pose proof(route_reaches _ _ _ _ _ Path)as To.
destruct Path as(q & a & [= <-] & E1 & q2 & b & [= <-] & E2 & q3 & c & [= <-] & E3 & _ & <-).
assert(S:evaluate(panLang.Skip,s)=(None,a))by(inversion E1;subst;assumption);rewrite evaluate_eqn in S;injection S as <-.
assert(Fresh:evaluate(QcC.fresh_tx_call,s)=(None,b))by(inversion E2;subst;assumption).
assert(Anc:evaluate(history_ancestor_call,b)=(None,c))by(inversion E3;subst;assumption).
assert(Hit:reached QG.entry_call start QcC.fresh_tx_call s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|apply seq_left_run]).
destruct(fresh_call_block_frame start s b lower M B Hit Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ To);lia) Fresh)as(base & Hp & Ts & Stable & _ & _ & Keep).
unfold heap_ptr_at in Hp;rewrite Ptr in Hp;injection Hp as <-.
pose proof(mapped_preserved _ _ _ _ Fresh (path_mapped _ _ _ _ M Visit))as Mb.
assert(Cells:forall a,w2n pl<=w2n a ->w2n a+8<=w2n bs ->memory c a=memory s a).
{ intros a A End;rewrite(history_ancestor_earlier b c bs a Mb (eq_trans Stable Block) ltac:(lia) ltac:(pose proof(w2n_lt hp);lia) Anc).
apply Keep;[assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia|lia]. }
assert(Loc:locals c=locals s).
{ destruct(ordinary_call_exit _ _ _ _ _ Anc Logic.I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & _ & ->).
change(locals b=locals s);destruct(ordinary_call_exit _ _ _ _ _ Fresh Logic.I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & _ & ->);reflexivity. }
split;[unfold has_word;rewrite Loc;exact Pl|split;[unfold has_word;rewrite Loc;exact Ntx|split]].
- rewrite Cells;[exact Count|rewrite frame_slot_offset;pose proof(proj1 Rows);pose proof(w2n_lt bs);lia|rewrite frame_slot_offset;pose proof(proj1 Rows);pose proof(w2n_lt bs);lia].
- split;[apply(transport_decoded_spans s c pl bs bs Rows (N.le_refl _));exact Cells|].
destruct(fresh_record_geometry start s b M B Hit Fresh)as(base & stop & _ & _ & Ts' & End & _ & Fit & _).
rewrite Ts in Ts';injection Ts' as <-.
exists stop;split;[|lia].
destruct(ordinary_call_exit _ _ _ _ _ Anc Logic.I)as(vs & body & ls & rt & rv & mid & _ & Look & Run & _ & ->).
rewrite(proj1 Mb)in Look;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord stop)).
rewrite(QaW.preserves_key_sound (strlit "heap_ptr") 3 (strlit "track_ancestor_access") ltac:(vm_compute;reflexivity) _ _ _ _ Look (set_locals ls(dec_clock b)) mid _ (proj1 Mb) Run);exact End.
Qed.
End Qb9U.

Module QdeY.
Import Qap Qbq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QUc QGE QSw Qb4 Qbs QkI Qa0 Qbm Qd0 QaP QbB QwU QdQ QkP.
Open Scope N_scope.
Import QnA QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqx Qae.
Import QbF Qc9 Qci.
Import QaA QfJ QaG9 Qazs Qb7 Qdz Qbu.
Import QfI QaNR QaGG Qato.
Import QaZ Qcp QaL Qem Qag Qcc Qa0 Qa5 QU.
Import Qcy QaW Qa1 Q1F QaM9 QbU QaMp QgO QbP Qab QbV.
Import extra.
Import Qah Qbb QkX Qaa ProtectedGlobal QfP QcN.
Import Qai Qak QbbV QaDa.
Import SourceSemantics.
Import Qa1J Qazs QaC QfM QaRw.
Import QbrN QFi Qdy Qai QsZ Qiy QlA Qih Qal4 Qa6I Qav Qgw.
Import Qf9 QacN QaG Qfz QaI QcD Qba.
Import Qi8 Qdi QlZ QbyA QcC Qaf Qek Qaa Qjb.
Import Qga Qc4 Qb1 QdN QcV QbJ.
Definition system_return_site (p:prog 64):=match p with
|Dec k _ _ _=>bool_decide(k=strlit "lasth")
|Seq panLang.Skip(Seq(Call _ f _)(Seq(Call _ g _) _))=>bool_decide(f=strlit "state_fresh_tx") &&bool_decide(g=strlit "track_ancestor_access")
|_=>false end.
Theorem system_continuation_floor {F}(start t:state 64 F) lower site:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(site=after_beacon \/site=after_history) ->reached QG.entry_call start site t ->lower<=clock t ->
exists bo hp,FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\heap_ptr_at t hp /\w2n bo+88<=w2n hp<=w2n heap_limit.
Proof.
intros M B U P [->| ->] Site Cut;
eapply(block_record_at_observer system_return_site _ start t lower);try eassumption;vm_compute;repeat split;reflexivity.
Qed.
End QdeY.

Module QbVs.
Import Qap Qbq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QUc QGE QSw Qb4 Qbs QkI Qa0 Qbm Qd0 QaP QbB QwU QdQ QkP.
Open Scope N_scope.
Import QnA QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqx Qae.
Import QbF Qc9 Qci.
Import QaA QfJ QaG9 Qazs Qb7 Qdz Qbu.
Import QfI QaNR QaGG Qato.
Import QaZ Qcp QaL Qem Qag Qcc Qa0 Qa5 QU.
Import Qcy QaW Qa1 Q1F QaM9 QbU QaMp QgO QbP Qab QbV.
Import extra.
Import Qah Qbb QkX Qaa ProtectedGlobal QfP QcN.
Import Qai Qak QbbV QaDa.
Import SourceSemantics.
Import Qa1J Qazs QaC QfM QaRw.
Import QbrN QFi Qdy Qai QsZ Qiy QlA Qih Qal4 Qa6I Qav Qgw.
Import Qf9 QacN QaG Qfz QaI QcD Qba.
Import QbJ Qi8 Qdi QlZ QbyA QcV QcC Qaf Qek Qaa Qjb.
Import QdeY Qga QdJ QbPV QDj Qb9U Qc4 Qb1 QdN QeQ Qd3.
Definition system_input_rows {F}(s:state 64 F) pl bs n:=
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\allocated_through(w2n bs+72)(globals s) /\memory s(pl+n2w 40)%w=Word(n2w n) /\decoded_tx_spans s pl bs.
Definition system_call_input_frame {F}(start:state 64 F) lower:=forall call (s t:state 64 F) pl bs n arr,
(call=beacon_call \/ call=history_call) ->reached QG.entry_call start call s ->
evaluate(call,s)=(None,t) ->lower<=clock t ->has_word s(strlit "pl")pl ->has_word s(strlit "ntx")(n2w n) ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->n<1073741824 ->system_input_rows s pl bs n ->
memory s(pl+n2w 32)%w=Word arr ->owned_below(input_table_frame pl arr n(memory s))bs ->
holds(input_table_frame pl arr n(memory s))(memory t).

Local Lemma return_system_rows {F}(start:state 64 F) lower call s t pl bs n:
mapped start ->system_call_input_frame start lower ->(call=beacon_call \/call=history_call) ->
reached QG.entry_call start call s ->evaluate(call,s)=(None,t) ->lower<=clock t ->
has_word s(strlit "pl")pl ->has_word s(strlit "ntx")(n2w n) ->w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->n<1073741824 ->
system_input_rows s pl bs n ->allocated_through(w2n bs+72)(globals t) ->system_input_rows t pl bs n.
Proof.
intros M Calls Which At Run Cut Pl Ntx Low Nibble Bound R Fl;pose proof R as(Block & Floor & Count & Rows).
pose proof Rows as(Room & arr & cnt & A & C & Small & After & Size & Values).
rewrite Count in C;injection C as Eq;change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;subst cnt.
pose proof(Calls call s t pl bs n arr Which At Run Cut Pl Ntx Low Nibble Bound R A (input_table_owned_before pl arr bs n Room After Size (memory s)))as Keep.
destruct(input_table_frame_endpoints s t pl arr n bs A Count Bound Rows Keep)as(Ct & Rt).
split;[|exact(conj Fl(conj Ct Rt))].
destruct Which as[->| ->];lazymatch type of Run with evaluate(?pc,s)=_=>rewrite(run_keeps_key _ _ (proj1 Qek.block_pointer_after_init)(pc,s)(proj1(path_mapped _ _ _ _ M At)) eq_refl _ _ Run);exact Block end.
Qed.
Definition system_pair_route:=[seq_second;declaration_tail;seq_second;seq_second].
Example system_pair_route_checked:unique_route system_pair_route (path_mark[seq_second;seq_second;seq_second;declaration_tail;declaration_tail]block_tx_spine) beacon_call_site after_history.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma table_stops_before_buf {F}(s:state 64 F) rows buf:forall lo,initialized_builder_tables s lo buf rows ->w2n lo<=w2n buf.
Proof. induction rows as[|a rest IH];intros lo H;[exact H|destruct H as(hi & _ & Gap & _ & T);specialize(IH hi T);lia]. Qed.
Theorem initialized_history_spans input ctxt s0 k site lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock site ->
reached QG.entry_call start after_history site ->system_call_input_frame start lower ->
exists pl bs n,has_word site(strlit "pl")pl /\has_word site(strlit "ntx")(n2w n) /\w2n sponge_frontier<=w2n pl /\n<1073741824 /\system_input_rows site pl bs n.
Proof.
intros D start Prior Saved Cut Root Calls.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof system_pair_route_checked as U.
destruct(recover_route _ _ _ _ _ _ U (proj1 M) Root)as(s & Visit & Path).
pose proof(path_mapped _ _ _ _ M Visit)as Ms;pose proof(route_reaches _ _ _ _ _ Path)as To.
destruct(initialized_beacon_spans input ctxt s0 k s lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ To);lia) Visit)
as(pl & bs & bo & n & Block & Nibble & Front & Pl & Ntx & Count & Small & Bo & Before & Fit & Rows & lo & buf & stop & Lo & Stop & _ & End & _ & Tables).
pose proof(table_stops_before_buf s _ _ lo Tables)as Below.
assert(Layout:system_input_rows s pl bs n)by(split;[exact Block|split;[exists stop;split;[exact Stop|lia]|exact(conj Count Rows)]]).
pose proof(lexical_slot _ _ _ _ (strlit "pl") _ _ U eq_refl (proj1 Ms) Path)as PlT.
pose proof(lexical_slot _ _ _ _ (strlit "ntx") _ _ U eq_refl (proj1 Ms) Path)as NT.
destruct Path as(q & a & [= <-] & E1 & q2 & b & [= <-] & E2 & q3 & c & [= <-] & E3 & q4 & t & [= <-] & E4 & _ & <-).
assert(First:evaluate(beacon_call,s)=(None,a))by(inversion E1;subst;assumption).
assert(Last:evaluate(history_call,c)=(None,t))by(inversion E4;subst;assumption).
assert(AtC:reached QG.entry_call start history_call_site c)by(eapply reached_child;[eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]|exact E3]).
assert(Rest:reached after_beacon a after_history t)by(eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E2]|exact E3]|exact E4]).
assert(Aroot:reached QG.entry_call start after_beacon a)by(eapply reached_child;[exact Visit|exact E1]).
assert(Acut:lower<=clock a)by(pose proof(path_clock_bound _ _ _ _ Rest);lia).
destruct(system_continuation_floor start a lower after_beacon M (declaration_base _ _ _ D) Prior Saved (or_introl eq_refl) Aroot Acut)as(ba & ha & B1 & H1 & L1).
destruct(system_continuation_floor start t lower after_history M (declaration_base _ _ _ D) Prior Saved (or_intror eq_refl) Root Cut)as(bt & ht & B2 & H2 & L2).
assert(Ba0:FLOOKUP(globals a)(strlit "bo")=Some(ValWord bo)).
{ rewrite(run_keeps_key _ _ (proj1 block_output_name_checked)(beacon_call,s)(proj1 Ms) eq_refl _ _ First);exact Bo. }
rewrite Ba0 in B1;injection B1 as <-.
rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) beacon_call_site _ _ _ (proj1 Ms) eq_refl To)),Bo in B2;injection B2 as <-.
destruct(return_system_rows start lower beacon_call s a pl bs n M Calls (or_introl eq_refl) (reached_child _ _ _ _ _ _ Visit (seq_left_run _ _ _)) First ltac:(pose proof(path_clock_bound _ _ _ _ Rest);lia) Pl Ntx Front Nibble Small Layout ltac:(exists ha;split;[exact H1|lia]))as(Ba & Fa & Ca & Ra).
assert(Test:evaluate(choose_history_hash,b)=(None,c))by(inversion E3;subst;assumption).
pose proof(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ Visit E1) E2))as Mb.
pose proof(read_only_sound _ no_reads_sound _ (proj2(proj2 history_prefix_shape)) b c _ (proj1 Mb) Test)as Same.
assert(Mem:memory c=memory a)by(inversion E2;subst;exact(f_equal fst Same)).
assert(G:globals c=globals a)by(inversion E2;subst;exact(f_equal snd Same)).
assert(Rc:system_input_rows c pl bs n).
{ split;[rewrite G;exact Ba|split;[rewrite G;exact Fa|split;[rewrite Mem;exact Ca|]]].
apply(transport_decoded_spans a c pl bs bs Ra (N.le_refl _));intros;rewrite Mem;reflexivity. }
assert(Loc:locals t=locals c)by(destruct(ordinary_call_exit _ _ _ _ _ Last Logic.I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & _ & ->);reflexivity).
exists pl,bs,n;split;[unfold has_word;rewrite PlT;exact Pl|split;[unfold has_word;rewrite NT;exact Ntx|split;[exact Front|split;[exact Small|]]]].
eapply(return_system_rows start lower history_call c t pl bs n M Calls (or_intror eq_refl));[eapply reached_child;[exact AtC|apply seq_left_run]|exact Last|exact Cut|unfold has_word;rewrite <-Loc,PlT;exact Pl|unfold has_word;rewrite <-Loc,NT;exact Ntx|exact Front|exact Nibble|exact Small|exact Rc|exists ht;split;[exact H2|lia]].
Qed.
End QbVs.

Module QJ7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qb4 QkP Qa0 Qbq.
Import extra.
Import QaDa Qbdi QeV Qgu Qcy.
Import asm.
Import lemmas.
Import QbB Qbm QnA QUc QayU QaGG Qd0 Qaa.
Definition iteration_input_bounded {F}(s:state 64 F) :=
exists arr n j pl (base:word 64),
has_word s(strlit "ptxs")arr /\has_word s(strlit "i")(n2w j) /\j<n /\
descriptors_below_payload s arr n pl /\guest_arenas s /\heap_ptr_at s base /\w2n pl<=w2n base.
Definition iterator_table {F}(s:state 64 F) arr n pl:=
descriptors_below_payload s arr n pl /\exists hp,heap_ptr_at s hp /\guest_arenas s /\w2n pl<=w2n hp /\w2n arr+16*n<=w2n hp.
End QJ7.

Module QbK7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qb4 QkP Qa0 Qbq.
Import extra.
Import QaDa Qbdi QeV Qgu Qcy.
Import asm.
Import lemmas.
Import QbB Qbm QnA QUc QayU QaGG Qd0 Qaa.
Import QkI Qa0 Qap.
Definition payload_pointer_decl:=Dec(strlit "ptxs") One (panLang.Load One(Op Add[loc "pl";panLang.Const(n2w 32)]))index_site.
Example transaction_pointer_path:unique_route[declaration_tail;declaration_tail]block_tx_spine payload_pointer_decl (Seq tx_loop tx_loop_tail).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma declared_state {F} k sh e q (s u:state 64 F):
child_run (Dec k sh e q)s q u ->exists v,eval s e=Some v /\u=set_var k v s.
Proof. intros H;inversion H;subst;eauto. Qed.
Theorem initial_transaction_pointer {F}(start init:state 64 F):
mapped start ->reached QG.entry_call start (Seq tx_loop tx_loop_tail)init ->
exists s,reached QG.entry_call start payload_pointer_decl s /\memory init=memory s /\globals init=globals s /\
FLOOKUP(locals init)(strlit "ntx")=FLOOKUP(locals s)(strlit "ntx") /\
forall pl arr,has_word s(strlit "pl")pl ->gas_cell s pl 32=Word arr ->has_word init(strlit "ptxs")arr.
Proof.
intros M R;destruct(recover_route _ _ _ _ _ _ transaction_pointer_path (proj1 M) R)
as(s & At & p & mid & [= <-] & First & q & last & [= <-] & Second & _ & <-).
destruct(declared_state _ _ _ _ s mid First)as(v & Read & ->).
destruct(declared_state _ _ _ _ _ last Second)as(i & _ & ->).
exists s;split;[exact At|split;[reflexivity|split;[reflexivity|split]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros pl arr P Cell.
assert(Addr:eval s(Op Add[loc "pl";panLang.Const(n2w 32)])=Some(ValWord(pl+n2w 32)%w)).
{ cbn[eval loc extra.OPT_MMAP];rewrite P;reflexivity. }
pose proof(successful_descriptor_load s _ _ _ _ Addr Cell Read)as ->.
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Import QJ7.
End QbK7.

Module QagX.
Import Qap Qbq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QUc QGE QSw Qb4 Qbs QkI Qa0 Qbm Qd0 QaP QbB QwU QdQ QkP.
Open Scope N_scope.
Import QnA QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqx Qae.
Import QbF Qc9 Qci.
Import QaA QfJ QaG9 Qazs Qb7 Qdz Qbu.
Import QfI QaNR QaGG Qato.
Import QaZ Qcp QaL Qem Qag Qcc Qa0 Qa5 QU.
Import Qcy QaW Qa1 Q1F QaM9 QbU QaMp QgO QbP Qab QbV.
Import extra.
Import Qah Qbb QkX Qaa ProtectedGlobal QfP QcN.
Import Qai Qak QbbV QaDa.
Import SourceSemantics.
Import Qa1J Qazs QaC QfM QaRw.
Import QbrN QFi Qdy Qai QsZ Qiy QlA Qih Qal4 Qa6I Qav Qgw.
Import Qf9 QacN QaG Qfz QaI QcD Qba.
Import QbJ Qi8 Qdi QlZ QbyA QcV QcC Qaf Qek Qaa Qjb.
Import QbPV QDj Qb9U Qc4 Qb1 QdN QeQ Qd3.
Import QbVs QJ7 QbK7.
Definition transaction_pointer_mark(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "ptxs")|_=>false end.
Local Lemma transaction_pointer_arenas {F}(start t:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->reached QG.entry_call start payload_pointer_decl t ->lower<=clock t ->guest_arenas t.
Proof.
intros M B U P Visit Cut;eapply(paired_source_arena transaction_pointer_mark start t payload_pointer_decl lower);try eassumption;try reflexivity.
Qed.
Definition installed_input_array {F}(start:state 64 F) arr n pl:=exists t (bs:word 64),
reached QG.entry_call start payload_pointer_decl t /\has_word t(strlit "pl")pl /\
has_word t(strlit "ntx")(n2w n) /\memory t(pl+n2w 32)%w=Word arr /\n<1073741824 /\
w2n sponge_frontier<=w2n pl /\w2n pl+136<=w2n bs /\w2n arr+16*n<=w2n bs /\decoded_tx_spans t pl bs.
End QagX.

Module Qcwz.
Import Qap Qbq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QUc QGE QSw Qb4 Qbs QkI Qa0 Qbm Qd0 QaP QbB QwU QdQ QkP.
Open Scope N_scope.
Import QnA QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqx Qae.
Import QbF Qc9 Qci.
Import QaA QfJ QaG9 Qazs Qb7 Qdz Qbu.
Import QfI QaNR QaGG Qato.
Import QaZ Qcp QaL Qem Qag Qcc Qa0 Qa5 QU.
Import Qcy QaW Qa1 Q1F QaM9 QbU QaMp QgO QbP Qab QbV.
Import extra.
Import Qah Qbb QkX Qaa ProtectedGlobal QfP QcN.
Import Qai Qak QbbV QaDa.
Import SourceSemantics.
Import Qba Qa1J Qazs QaC QfM QaRw.
Import QdJ Qek Qah.
Import Qaf QyB Qb02 QbVl Qkf Qcwj Qcwi QagX QbK7.
Local Lemma execute_si_digit_order input ctxt s0 k t si:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start execute_suffix t ->has_word t(strlit "si")si ->digit_workspace_before start si.
Proof.
intros D start Root S;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct execute_from_setup as(_ & U & Ch & SlotCheck).
destruct(recover_route _ _ _ _ _ _ U C Root)as(s & Site & Path).
assert(MsCode:code s=guest_table)by exact(path_code _ _ C _ _ Site).
assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::after_alloc_to_execute)environment_setup s execute_suffix t)in Path.
destruct Path as(q & i & [= <-] & Sk & b & j & [= <-] & Al & Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as <-.
assert(Alloc:evaluate(env_alloc,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route after_alloc_to_execute (before_call "execute_block")setup_after_alloc execute_suffix)by(exact(proj2(proj2 U))).
rewrite(lexical_slot _ _ _ _ _ _ _ U' SlotCheck (eq_trans(evaluate_code_invariant _ _ _ _ Alloc)MsCode) Rest0),(global_call_locals _ _ _ _ _ Alloc);reflexivity. }

unfold has_word in S;rewrite SiT in S.
destruct(recover_route _ _ _ _ _ _ (proj1 count_validation_path) C Site)as(v & At & q & endp & [= <-] & Edge & _ & <-).
assert(Normal:evaluate(validation_call,v)=(None,endp))by(inversion Edge;subst;assumption).
destruct(ordinary_call_exit _ _ _ _ _ Normal Logic.I)as(_ & _ & _ & _ & _ & mid & _ & _ & _ & _ & ->).
exact(validation_input_digit_order input ctxt s0 k v si D At S).
Qed.
Theorem output_payload_after_digit_workspace input ctxt s0 k lower out pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start output_init out ->lower<=clock out ->has_word out(strlit "pl")pl ->digit_workspace_before start pl.
Proof.
intros D start U P Root Cut Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(recover_route _ _ _ _ _ _ (proj1 count_read_path) (proj1 M) Root)as(en & Entry & a & u & [= <-] & E1 & b & v & [= <-] & E2 & _ & <-).
assert(Path:reached block_body en output_init v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]).
destruct(initialized_block_entry_spans input ctxt s0 k en lower D U P ltac:(pose proof(path_clock_bound _ _ _ _ Path);lia) Entry)as(si & p & bs & _ & _ & Si & _ & Gap & Obj & _).
destruct(ProofBatch0075.Qa1J.timed_execute_caller start en M Entry)as(c & Call & Time & G & Mem & Slots & Same).
destruct(recover_route _ _ _ _ start c (proj1 execute_from_setup)(proj1 M) Call)as(z & Z & q & endp & [= <-] & Edge & _ & ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
assert(SiC:has_word c(strlit "si")si)by(unfold has_word in Si|-*;rewrite <-Same;exact Si).
pose proof(execute_si_digit_order input ctxt s0 k c si D Z SiC)as Digit.
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(scalar_load_word _ _ _ V)as(w & ->);destruct(local_field_pointer en(strlit "si")0 w V)as(ptr & B & W);unfold has_word in B;rewrite Si in B;injection B as <-;unfold gas_cell in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as <- end.
unfold has_word in Pl;cbn[set_var set_locals locals]in Pl;rewrite !FLOOKUP_UPDATE in Pl;injection Pl as <-.
intros ws H;specialize(Digit ws H);lia.
Qed.
End Qcwz.

Module Qab8.
Import Qap Qbq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QUc QGE QSw Qb4 Qbs QkI Qa0 Qbm Qd0 QaP QbB QwU QdQ QkP.
Open Scope N_scope.
Import QnA QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqx Qae.
Import QbF Qc9 Qci.
Import QaA QfJ QaG9 Qazs Qb7 Qdz Qbu.
Import QfI QaNR QaGG Qato.
Import QaZ Qcp QaL Qem Qag Qcc Qa0 Qa5 QU.
Import Qcy QaW Qa1 Q1F QaM9 QbU QaMp QgO QbP Qab QbV.
Import extra.
Import Qah Qbb QkX Qaa ProtectedGlobal QfP QcN.
Import Qai Qak QbbV QaDa.
Import SourceSemantics.
Import Qba Qa1J Qazs QaC QfM QaRw.
Import QdJ Qek Qah.
Import Qaf QyB Qb02 QbVl Qkf Qcwj Qcwi QagX QbK7.
Import Qcj QbJ QbrN Qcwz.
Fixpoint preserved_slot_route (key:mlstring) ds (p:prog 64):bool:=match ds,p with
|[],_=>true|seq_second::rest,Seq a b=>keeps_local key a &&preserved_slot_route key rest b
|declaration_tail::rest,Dec k _ _ b|binding_tail::rest,DecCall k _ _ _ b=>negb(bool_decide(key=k)) &&preserved_slot_route key rest b
|_,_=>false end.
Theorem preserved_lexical_slot {F} ds mark p goal key(s t:state 64 F):unique_route ds mark p goal ->
preserved_slot_route key ds p=true ->code s=guest_table ->follows_route ds p s goal t ->
FLOOKUP(locals t) key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Unique Frame C Path.
- destruct Path as(_ & <-);reflexivity.
- destruct Path as(b & u & Child & Edge & Steps).
assert(Tail:unique_route rest mark b goal) by(cbn [unique_route] in Unique;rewrite Child in Unique;exact(proj2 Unique)).
assert(Cu:code u=guest_table) by(exact(child_code _ _ _ _ C Edge)).
destruct d,p;try discriminate Frame;injection Child as <-;apply andb_true_iff in Frame as(Safe & Next);
rewrite(IH _ _ Tail Next Cu Steps).
+ inversion Edge;subst;[reflexivity|];eapply(keeps_local_sound _ (_,_) Safe);[eassumption|left;reflexivity].
+ inversion Edge;subst;cbn [set_var set_locals locals];apply slot_update_unequal;exact Safe.
+ destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ Unique C Edge) as(pc & ls & rt & val & z & _ & _ & ->).
cbn [set_var set_locals locals];apply slot_update_unequal;exact Safe.
Qed.

Definition output_to_input_table:=spine_route transaction_pointer_mark output_init.
Local Example pointer_after_output:unique_route output_to_input_table transaction_pointer_mark output_init payload_pointer_decl /\preserved_slot_route(strlit "pl")output_to_input_table output_init=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem pointer_after_digit_workspace input ctxt s0 k t pl lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start payload_pointer_decl t ->lower<=clock t ->has_word t(strlit "pl")pl ->digit_workspace_before start pl.
Proof.
intros D start U P Hit Cut Pl;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct pointer_after_output as[Origin Slot];destruct(recover_route _ _ _ _ _ _ Origin C Hit)as(out & R & Path).
apply(output_payload_after_digit_workspace input ctxt s0 k lower out pl D U P R);[pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Path));lia|].
unfold has_word in Pl|-*;rewrite <- (preserved_lexical_slot _ _ _ _ _ _ _ Origin Slot (path_code _ _ C _ _ R) Path);exact Pl.
Qed.
Theorem pointer_nibble_before_payload input ctxt s0 k t pl lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start payload_pointer_decl t ->lower<=clock t ->has_word t(strlit "pl")pl ->input_nibble_order start pl.
Proof.
intros D start U P Hit Cut Pl;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct pointer_after_output as[Origin Slot];destruct(recover_route _ _ _ _ _ _ Origin C Hit)as(out & R & Path).
destruct(initialized_output_spans input ctxt s0 k out lower D U P ltac:(pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Path));lia) R)as(p0 & _ & _ & _ & _ & Nibble & _ & Bind & _).
unfold has_word in Pl,Bind;rewrite(preserved_lexical_slot _ _ _ _ _ _ _ Origin Slot (path_code _ _ C _ _ R) Path),Bind in Pl;injection Pl as <-;exact Nibble.
Qed.
End Qab8.

Module QBV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q0G QbZ Qb2 QdY QG Qc4 Qb1 Qa5 QcV Q4G Qns QmX QCX Qcd Qoj Qbb Qah QQ Qak Qaf QJ QN QT Qab Qac Qaa QU Qav Qai Qap Qaz QaE QY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qkv Qakf QaoE QDj QaP QZ Qta QdJ.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import QbPP QbPQ QBm QCB QkI Qdr.
Import Qb1M QbVm Qbvh Qfu QeQ QbZ QS4.
Import QcjK QXb.
Import QaCH Qet QeI Qkv Qbd.
Import Qcwz QaY5 Qa5y Qa0 Qbq QbF QFi QbJ QJK Qkf.
Import QcI Qab8.
Definition output_to_first:=spine_route beacon_site_mark output_init.
Example beacon_payload_route:unique_route output_to_first beacon_site_mark output_init beacon_call_site /\
preserved_slot_route(strlit "pl")output_to_first output_init=true.
Proof. vm_compute;split;repeat split;reflexivity. Qed.
Theorem beacon_payload_digits input ctxt s0 k b lower pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->digit_workspace_before start pl.
Proof.
intros D start U P At Cut Pl.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct beacon_payload_route as(Route & Slot).
destruct(recover_route _ _ _ _ start b Route(proj1 M)At)as(out & Visit & Path).
pose proof(preserved_lexical_slot _ _ _ _ _ _ _ Route Slot (proj1(path_mapped _ _ _ _ M Visit))Path)as Keep.
apply(output_payload_after_digit_workspace input ctxt s0 k lower out pl D U P Visit).
- pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Path));lia.
- unfold has_word in *;rewrite <-Keep;exact Pl.
Qed.
End QBV.

Module QbVt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import Qg1 Qrk QC6 Qc5 QpT QF8 QjL QDI Qmt Qaj Qu4 QaZ Qbf QU QY Qbab Qcn Qbk Qaw Qas Qby Q8b Qpx Qad QaW ProtectedGlobal Qah Qac QN QT QJ Qaf QQ QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QbdB QaNX Qau8 Qaou Qab QeH QSf Qlj QeO QwQ Qd4 Qah QC6 Qrk Qaj Qc5 QaU Qbf QaS.



Local Example dispatch_keeps_storage_name:
keeps_key(builder_index_name true)after_builder_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.
End QbVt.

Module QdeZ.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbO Qpo QhS QaF QaO QgT QU QT QN Qau Qaq.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qt3 Qa4 Qac QJ1 Qaj Q5v Qao.
Local Abbreviation pop_body:=(function_body guestFn_stack_pop).
Definition pop_work_limit:=Eval vm_compute in match block_bound statement_steps pop_body with Some n=>n|None=>0 end.
Example pop_work_limit_checked:block_bound statement_steps pop_body=Some pop_work_limit.
Proof. reflexivity. Qed.

 
Lemma rejecting_pop_binding_work {F} p(s t:state 64 F)r k:
starts_stack_pop p=true ->code s=guest_table ->
eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)) ->
evaluate(p,s)=(r,t) ->source_work statement_steps p s=Some k ->k<=1+pop_work_limit.
Proof.
intros Check C Empty Run W;unfold starts_stack_pop in Check;destruct p;try discriminate Check.
lazymatch type of Run with evaluate(DecCall _ _ _ ?args _,_)=_=>destruct args end;try discriminate Check.
apply bool_decide_spec in Check;subst.
assert(Look:lookup_code guest_table (strlit "stack_pop") (@nil(v 64))=Some(pop_body,(FEMPTY,Comb[One;One;One;One]))).
{ unfold lookup_code;assert(Fn:FLOOKUP guest_table(strlit "stack_pop")=Some([],(pop_body,Comb[One;One;One;One])))by(vm_compute;reflexivity);rewrite Fn.
match goal with |-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;constructor);rewrite B end;reflexivity. }
rewrite source_work_unfold in W;cbn[work_layer]in W;unfold call_work in W;cbn[extra.OPT_MMAP]in W;rewrite C,Look in W.
destruct(clock s=?0)eqn:Tick in W;[injection W as <-;change(1<=1+pop_work_limit);apply N.le_add_r|].
set(en:=set_locals FEMPTY(dec_clock s))in *.
destruct(block_bound_sound _ _ _ pop_work_limit_checked en)as(j & J & Bnd);apply source_work_block in J;rewrite J in W.
pose proof(empty_stack_pop_rejects F en C Empty)as Reject.
destruct(evaluate(pop_body,en))as[[out|]z]eqn:E;destruct Reject as[Stop _];[destruct out|];try contradiction Stop;
injection W as <-;change(1+(j+0)<=1+pop_work_limit);lia.
Qed.
End QdeZ.

Module Qde0.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbO Qpo QhS QaF QaO QgT QU QT QN Qau Qaq.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qt3 Qa4 Qac QJ1 Qaj Q5v Qao.
Local Opaque evaluate dispatcher guest_table.
Definition rejection_budget (p:prog 64)(n:N):=forall F(s t:state 64 F)r k,
code s=guest_table ->eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)) ->
evaluate(p,s)=(r,t) ->finish_or_error r ->source_work statement_steps p s=Some k ->k<=n.

Lemma rejecting_call_budget f args tail ps b rt n:
FLOOKUP guest_table f=Some(ps,(b,rt)) ->rejects_empty_stack b ->rejection_budget b n ->
let call:=panLang.Call(Some(None,None))f args in
rejection_budget(Seq call tail)(1+statement_steps call+n).
Proof.
intros Fn Reject Budget call F s t r k C Zero Run Good W.
rewrite work_seq in W;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn call)in Run,W;unfold call in Run,W;cbn[evaluate_body]in Run,W.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:Args;[|injection Run as <- <-;contradiction].
destruct(lookup_code(code s)f vs)as[[body[ls sh]]|]eqn:L;[|injection Run as <- <-;contradiction].
assert(Same:body=b)by(exact(mapped_body _ _ _ _ _ _ _ _ _ C Fn L));subst body.
destruct(clock s=?0)eqn:Tick;[injection Run as <- <-;contradiction|].
rewrite fix_clock_evaluate in Run,W.
set(en:=set_locals ls(dec_clock s))in *;pose proof(Reject F en C Zero)as No.
destruct(evaluate(b,en))as[[o|]u]eqn:B;[destruct o|];try solve[injection Run as <- <-;contradiction];try solve[exfalso;exact(proj1 No)].
injection Run as <- <-.
fold call in W;rewrite(source_work_unfold statement_steps call)in W;unfold call in W;cbn[work_layer]in W.
unfold call_work in W;rewrite Args,L,Tick in W.
fold en in W;rewrite B in W.
destruct(source_work_total statement_steps b en)as(j & J);fold en in W;rewrite J in W.
pose proof(Budget F en u _ j C Zero B Good J)as Cap.
change(Some(1+(statement_steps call+(j+0)))=Some k)in W;injection W as <-;change(1+(statement_steps call+(j+0))<=1+statement_steps call+n);lia.
Qed.

Lemma rejecting_decl_budget name sh e body n:
rejection_budget body n ->rejection_budget(Dec name sh e body)(statement_steps(Dec name sh e body)+n).
Proof.
intros Budget F s t r k C Zero Run Good W.
rewrite source_work_unfold in W;cbn[work_layer]in W.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s e)as[v|]eqn:E;[|injection Run as <- <-;contradiction].
destruct(bool_decide _)in Run,W;[|injection Run as <- <-;contradiction].
rewrite <-source_work_unfold in W.
lazymatch type of Run with context[evaluate(body,?st)]=>set(en:=st)in * end.
destruct(evaluate(body,en))as[o u]eqn:B;injection Run as <- <-.
destruct(source_work_total statement_steps body en)as(j & J);rewrite J in W;injection W as <-.
apply N.add_le_mono_l;exact(Budget F en u o j C Zero B Good J).
Qed.

Lemma static_check_price {F}(s:state 64 F)k:code s=guest_table ->
source_work statement_steps static_check s=Some k ->k<=16.
Proof.
intros C W;set(body:=function_body guestFn_require_not_static).
assert(L:lookup_code guest_table(strlit "require_not_static")(@nil(v 64))=Some(body,(FEMPTY,One)))by(apply nullary_lookup;vm_compute;reflexivity).
rewrite source_work_unfold in W;cbn[static_check work_layer]in W;unfold call_work in W;cbn[extra.OPT_MMAP]in W;rewrite C,L in W.
destruct(clock s=?0)eqn:Tick;[injection W as <-;change(1<=16);lia|].
set(en:=set_locals FEMPTY(dec_clock s))in *;destruct(evaluate(body,en))as[[o|]u];[destruct o|];
destruct(block_bound_sound statement_steps body 15 eq_refl en)as(j & J & Cap);apply source_work_block in J;rewrite J in W;injection W as <-;change(1+(j+0)<=16);lia.
Qed.
Lemma rejecting_guard_budget tail n:rejection_budget tail n ->rejection_budget(Seq static_check tail)(17+n).
Proof.
intros Budget F s t r k C Zero Run Good W;rewrite work_seq in W;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(source_work_total statement_steps static_check s)as(j & J);rewrite J in W;pose proof(static_check_price s j C J)as Cap.
destruct(evaluate(static_check,s))as[o u]eqn:E;destruct o;[injection W as <-;change(1+j<=17+n);lia|].
destruct(guard_call_frame s u None C E)as(Same & _).
assert(Cu:code u=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C).
assert(Zu:eval u(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)))by(change(eval(state_frame u)(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)));now rewrite Same).
destruct(source_work_total statement_steps tail u)as(h & H);rewrite H in W;injection W as <-.
pose proof(Budget F u t r h Cu Zu Run Good H);change(1+(j+h)<=17+n);lia.
Qed.
End Qde0.

Module Qde1.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbO Qpo QhS QaF QaO QgT QU QT QN Qau Qaq.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qt3 Qa4 Qac QJ1 Qaj Q5v Qao.
Import QdeZ Qde0.

Fixpoint rejection_phrase_quote (fuel:nat)(p:prog 64):option N:=
if starts_stack_pop p then Some(1+pop_work_limit)else match fuel with O=>None|S d=>
match p with
|Dec _ _ _ tail=>option_map (N.add(statement_steps p)) (rejection_phrase_quote d tail)
|Seq(panLang.Call(Some(None,None)) f args as call)tail=>
if bool_decide(f=strlit "require_not_static") && (match args with []=>true|_=>false end)
then option_map(N.add 17)(rejection_phrase_quote d tail)
else match FLOOKUP guest_table f with Some(_,(b,_))=>option_map(N.add(1+statement_steps call))(rejection_phrase_quote d b)|None=>None end
|_=>None end end.
Local Opaque evaluate dispatcher guest_table starts_stack_pop.
Theorem rejection_phrase_quote_sound fuel:forall p price,rejection_phrase_quote fuel p=Some price ->
rejects_empty_stack p /\rejection_budget p price.
Proof.
induction fuel as[|d IH];intros p price;cbn[rejection_phrase_quote];destruct(starts_stack_pop p)eqn:First.
1,3:intros[= <-];split;[exact(starts_pop_rejects p First)|intros F s t r k C Zero Run _ W;exact(rejecting_pop_binding_work p s t r k First C Zero Run W)].
1:discriminate.
destruct p;try solve[intro Bad;change(None=Some price)in Bad;discriminate].
all:try solve[destruct(rejection_phrase_quote d p)as[n|]eqn:Q;[|discriminate];intros[= <-];destruct(IH _ _ Q)as(R & B);split;[exact(rejecting_local _ _ _ _ R)|exact(rejecting_decl_budget _ _ _ _ _ B)]].
destruct p1;try discriminate.
match goal with k:option(option _ * option _) |- _=>destruct k as[[[a|][h|]]|]end;try discriminate.
destruct(bool_decide _ && _)%bool eqn:G.
- apply andb_true_iff in G as(Name & Args);apply bool_decide_spec in Name;subst;destruct l;[|discriminate Args].
destruct(rejection_phrase_quote d p2)as[n|]eqn:Q;[|discriminate];intros[= <-];destruct(IH _ _ Q)as(R & B).
split;[exact(rejecting_static_prefix _ R)|exact(rejecting_guard_budget _ _ B)].
- destruct(FLOOKUP guest_table _)as[[ps[b sh]]|]eqn:Fn;[|discriminate].
destruct(rejection_phrase_quote d b)as[n|]eqn:Q;[|discriminate];intros[= <-];destruct(IH _ _ Q)as(R & B).
split;[exact(rejecting_plain_call _ _ _ _ _ _ Fn R)|exact(rejecting_call_budget _ _ _ _ _ _ _ Fn R B)].
Qed.
Definition nested_reject_quote op:=match dispatch_route op dispatcher with
|Some(route,Some leaf)=>option_map(N.add route)(rejection_phrase_quote 4 leaf)|_=>None end.
Theorem nested_reject_quote_sound {F} op(s t:state 64 F)r k quote:
nested_reject_quote op=Some quote ->has_word s(strlit "op")op ->code s=guest_table ->
eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)) ->
evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
source_work statement_steps dispatcher s=Some k ->no_continuation r /\state_frame t=state_frame s /\k<=quote.
Proof.
intros Check Arg C Zero Run Good W;unfold nested_reject_quote in Check.
destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:Route;try discriminate Check.
destruct(rejection_phrase_quote 4 leaf)as[n|]eqn:Q;[|discriminate Check];injection Check as <-.
destruct(rejection_phrase_quote_sound 4 leaf n Q)as(Reject & Budget).
destruct(dispatch_route_sound _ _ _ Route s Arg)as(_ & Eq & Grade);rewrite Eq in Run;rewrite Grade in W.
destruct(source_work_total statement_steps leaf s)as(j & J);rewrite J in W;injection W as <-.
pose proof(Reject F s C Zero)as End;rewrite Run in End.
exact(conj(proj1 End)(conj(proj2 End)(proj1(N.add_le_mono_l j n cost)(Budget F s t r j C Zero Run Good J)))).
Qed.
End Qde1.

Module QcjV.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbO Qpo QhS QaF QaO QgT QU QT QN Qau Qaq.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qt3 Qa4 Qac QJ1 Qaj Q5v Qao.
Import Qde1.
Definition direct_raise_quote op:option N:=match dispatch_route op dispatcher with
|Some(route,Some(Raise ex e))=>Some(route+statement_steps(Raise ex e))|_=>None end.
Definition empty_dispatch_quote op:=match direct_raise_quote op with
|Some n=>Some n|None=>nested_reject_quote op end.
Local Opaque evaluate dispatcher guest_table.
Lemma direct_raise_quote_sound {F} op(s t:state 64 F)r k quote:
direct_raise_quote op=Some quote ->has_word s(strlit "op")op ->
evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->source_work statement_steps dispatcher s=Some k ->
no_continuation r /\state_frame t=state_frame s /\k=quote.
Proof.
intros Check Arg Run Flow W;unfold direct_raise_quote in Check.
destruct(dispatch_route op dispatcher)as[[route[leaf|]]|]eqn:R;try discriminate Check.
destruct leaf;try discriminate Check;injection Check as <-.
destruct(dispatch_route_sound _ _ _ R s Arg)as(_ & Path & Grade);rewrite Path in Run;rewrite Grade in W.
rewrite source_work_unfold in W;cbn[work_layer prefix_grade]in W;injection W as <-.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(FLOOKUP _ _), (eval s e);try solve[injection Run as <- <-;contradiction].
destruct(_ && _)%bool;injection Run as <- <-;[split;[exact Logic.I|split;[reflexivity|lia]]|contradiction].
Qed.
Theorem empty_dispatch_quote_sound {F} op(s t:state 64 F)r k quote:
empty_dispatch_quote op=Some quote ->has_word s(strlit "op")op ->code s=guest_table ->
eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)) ->
evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
source_work statement_steps dispatcher s=Some k ->no_continuation r /\state_frame t=state_frame s /\k<=quote.
Proof.
unfold empty_dispatch_quote;destruct(direct_raise_quote op)as[n|]eqn:D;intros Q Arg C Zero Run Good W.
- injection Q as <-;destruct(direct_raise_quote_sound op s t r k n D Arg Run Good W)as(No & Frame & ->);exact(conj No(conj Frame(N.le_refl _))).
- exact(nested_reject_quote_sound op s t r k quote Q Arg C Zero Run Good W).
Qed.
End QcjV.

Module QcjW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qcn Qbk QQ Qah ProtectedGlobal QbG Qad Qae Qaa.
Import asm.
Import panLang.
Import Qaj QaI Qu4 Qtz QbM Qe6 QDI QZ QaC QpT QaF QaO QdL Qc5 Qfr.
Import lemmas.
Import Qba Qty QaM QbQ QaB QgT.
Definition code_exhausted {F}(s:state 64 F):=exists pc size,
eval s(gas_load(strlit "ev")0)=Some(ValWord pc) /\eval s(gas_load(strlit "ev")56)=Some(ValWord size) /\w2n size<=w2n pc.
Lemma exhausted_frame_selection {F}(s t:state 64 F)k:
code_exhausted s ->evaluate(frame_step_select,s)=(None,t) ->source_work statement_steps frame_step_select s=Some k ->
has_word t(strlit "done")(n2w 1) /\state_frame t=state_frame s /\(k=9 \/k=16 \/k=28).
Proof.
intros(pc & size & Pc & Size & Over) E W.
destruct(choose_frame_step _ _ _ _ _ E W)as[(-> & ->)|(j & Next & J & ->)];[split;[apply bind_same|auto]|].
destruct(choose_frame_step _ _ _ _ _ Next J)as[(-> & ->)|(h & More & H & ->)];[split;[apply bind_same|auto]|].
destruct(scoped_step_work _ _ _ _ _ _ _ More H)as(v & z & g & P & Sel & Work & -> & ->).
change(eval s(gas_load(strlit "ev")0)=Some v)in P;rewrite Pc in P;injection P as <-.
set(en:=set_var(strlit "pc")(ValWord pc)s)in *.
assert(Gr:eval en(Cmp NotLower (Var Local(strlit "pc"))(gas_load(strlit "ev")56))=Some(ValWord(n2w 1))).
{ assert(A:has_word en(strlit "pc")pc)by apply bind_same.
assert(B:eval en(gas_load(strlit "ev")56)=Some(ValWord size))by exact Size.
cbn[eval];rewrite A,B;cbn[ValWord word_cmp];rewrite word_lo_w2n.
rewrite(proj2(N.ltb_ge _ _) Over);reflexivity. }
rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;lazymatch type of Sel with context[eval ?st ?q]=>assert(Guard:eval st q=Some(ValWord(n2w 1)))by exact Gr end;rewrite Guard in Sel.
rewrite source_work_unfold in Work;cbn[work_layer]in Work;rewrite Guard in Work.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Sel,Work.
destruct(assignment_state _ _ _ _ Sel)as(v & [= <-] & ->).
split;[apply leave_word;[discriminate|apply bind_same]|split;[reflexivity|right;right;injection Work as <-;reflexivity]].
Qed.
Theorem exhausted_iteration_cleanup {F}(s t:state 64 F)k:
code_exhausted s ->evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some k ->cleanup_step s t k.
Proof.
intros Ex E W;destruct(scoped_step_work _ _ _ _ _ _ _ E W)as(v & u & n & [= <-] & Body & N & -> & K).
destruct(normal_sequence_work _ _ _ _ _ Body N)as(mid & j & h & Sel & J & Fin & H & ->).
assert(B:code_exhausted(before_selection s))by(destruct Ex as(pc & size & P & S & Max);exists pc,size;auto).
destruct(exhausted_frame_selection (before_selection s) mid j B Sel J)as(Done & Same & Cases).
exists mid,u,h;split;[exact Sel|split;[exact Done|split;[exact Same|split;[exact Fin|split;[exact H|split;[reflexivity|]]]]]].
change(k=2+(1+j+h))in K;lia.
Qed.
End QcjW.

Module QcwA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qcn Qbk QQ Qah ProtectedGlobal QbG Qad Qae Qaa.
Import asm.
Import panLang.
Import Qaj QaI Qu4 Qtz QbM Qe6 QDI QZ QaC QpT QaF QaO QdL Qc5 Qfr.
Import QcjW.
Lemma stopped_root_tail {F}(u fin:state 64 F) rest:
has_word u(strlit "go")(n2w 0) ->frame_trace u fin rest ->fin=u /\rest=4.
Proof.
intros Off Trace;inversion Trace as[x End|x y last a b On Iter W T];subst;[auto|].
destruct(frame_loop_enter _ On)as(w & Guard & NZ & _).
cbn[frame_guard eval]in Guard;rewrite Off in Guard;injection Guard as <-;contradiction NZ;reflexivity.
Qed.
End QcwA.

Module QcwB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Ast.
Import QJ Qaf Qac QT QN Qgb Qau Qao Qd2 QaDF QaA Qcs QU QQ QaI QaC QZ Qaa QaK QhD QV7 QoP Qeq Qc7.
Open Scope N_scope.
Import Parameters.
Import QG QhX Qavy QuV QiL QaB Qe6 Qbh QgC Qajx QgN QaB6 Qazf Qak Qai QbN Qab Qv5 Qax Qih QQ.
Import lemmas.
Local Opaque evaluate guest_table.
Import Qad4 Qmt Qg1 Qat QaT Qaj.
Import QaF QaO QgT Qu4 QG1 QdG.
Lemma matched_restore_work {F}(s:state 64 F) w:
has_word s (strlit "snap") w -> FLOOKUP(globals s)journal_key=Some(ValWord w) ->
source_work statement_steps restore_body s=Some 7.
Proof.
intros A B.
assert(G:eval s journal_guard=Some(ValWord(n2w 0))).
{ cbn[journal_guard eval];unfold has_word in A;rewrite A,B.
cbn [ValWord word_cmp];rewrite word_lo_w2n,N.ltb_irrefl;reflexivity. }
change (source_work statement_steps (Seq restore_loop (panLang.Return(Const(n2w 0)))) s=Some 7).
assert(E:evaluate(restore_loop,s)=(None,s)).
{ unfold restore_loop;rewrite evaluate_eqn;cbn[evaluate_body];change (Cmp Lower (Var Local(strlit "snap"))(Var Global(strlit "journal_n"))) with journal_guard;rewrite G;reflexivity. }
rewrite source_work_unfold;cbn[work_layer];rewrite E.
rewrite <-source_work_unfold.
assert(L:source_work statement_steps restore_loop s=Some 4).
{ unfold restore_loop;rewrite source_work_unfold;cbn[work_layer];unfold QbB.enters_loop;rewrite G;reflexivity. }
rewrite L;reflexivity.
Qed.

Import Qpw Qgz Qrk.
Lemma matched_restore_call_work {F}(s t:state 64 F) arg w k:
code s=guest_table -> eval s arg=Some(ValWord w) -> FLOOKUP(globals s)journal_key=Some(ValWord w) ->
evaluate(Call(Some(None,None))(strlit "state_restore")[arg],s)=(None,t) ->
source_work statement_steps (Call(Some(None,None))(strlit "state_restore")[arg]) s=Some k ->
k=statement_steps (Call(Some(None,None))(strlit "state_restore")[arg])+7.
Proof.
intros C A Size E W.
destruct(discard_returned_grade _ _ _ _ _ E W)as(vs & p & ls & sh & rv & z & j & Args & L & Run & J & _ & ->).
cbn[extra.OPT_MMAP]in Args;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(restore_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
erewrite (matched_restore_work _ w) in J;[now injection J as <-|reflexivity|exact Size].
Qed.

Lemma matched_epilogue_work {F}(s t:state 64 F) w rv k:
code s=guest_table -> eval s(gas_load(strlit "cur_cont")24)=Some(ValWord w) ->
FLOOKUP(globals s)journal_key=Some(ValWord w) ->
evaluate(function_body guestFn_frame_epilogue,s)=(Some(panSem.Return rv),t) ->
source_work statement_steps (function_body guestFn_frame_epilogue) s=Some k -> k<=22.
Proof.
intros C A Size E W.
cbv [function_body guestFn_frame_epilogue body] in E,W.
lazymatch type of E with evaluate(Seq ?p _,_)=_=>destruct(returned_seq_grade p _ _ _ _ _ (fun a b v H=>falls_through_sound p eq_refl a b _ H) E W)
as(mid & g & h & Choose & G & End & H & ->)end.
rewrite source_work_unfold in H;injection H as <-.
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
rewrite source_work_unfold in G;cbn[work_layer]in G.
destruct(eval s _)as[[[flag]| |]|]eqn:Guard in Choose;try discriminate Choose;rewrite Guard in G.
destruct(negb _)eqn:Which in Choose;rewrite Which in G.
-
destruct(source_work_total statement_steps (Call(Some(None,None))(strlit "state_restore")[gas_load(strlit "cur_cont")24]) s)as(j & J).
pose proof J as J';rewrite source_work_unfold in J';cbn[work_layer]in J'; unfold gas_load,gas_addr in J'; rewrite J' in G;injection G as <-.
assert(P:j=12) by exact(matched_restore_call_work s mid (gas_load(strlit "cur_cont")24) w j C A Size Choose J). subst j;change(22<=22);lia.
- injection G as <-;change(11<=22);lia.
Qed.

Import Qbf Qfr QaU QfG Qba Qc5 QbM QbQ QaZ.
Lemma matched_root_finish_price {F} (s t:state 64 F) w k:
code s=guest_table -> has_word s (strlit "done")(n2w 1) ->
eval s (gas_load(strlit "cur_cont")24)=Some(ValWord w) -> FLOOKUP(globals s)journal_key=Some(ValWord w) ->
eval s (gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0)) ->
evaluate(frame_finish_select,s)=(None,t) -> source_work statement_steps frame_finish_select s=Some k ->
k<=51 /\ has_word t (strlit "go")(n2w 0).
Proof.
intros C D Snap Size Root E W.
assert (On:eval s (Cmp NotEqual (Var Local(strlit "done")) (Const(n2w 0)))=Some(ValWord(n2w 1))) by (cbn [eval];rewrite D;reflexivity).
destruct (take_true_grade _ _ _ _ _ _ On E W) as (j & Selected & J & K).
destruct (normal_sequence_work _ _ _ _ _ Selected J) as (u & a & b & Skip & A & Remaining & B & ->).
rewrite evaluate_eqn in Skip;injection Skip as <-;rewrite source_work_unfold in A;injection A as <-.
destruct (normal_sequence_work _ _ _ _ _ Remaining B) as (z & c & d & Epi & Cost & Branch & U & ->).
pose proof(matched_epilogue_state _ _ w C Snap Size Epi)as Data.
destruct (discard_returned_grade _ _ _ _ _ Epi Cost) as (vs & p & ls & sh & rv & fin & g & Args & L & Run & G & -> & ->).
assert (Fn:FLOOKUP guest_table(strlit "frame_epilogue")=Some([],(function_body guestFn_frame_epilogue,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
pose proof(matched_epilogue_work (set_locals ls (dec_clock s)) fin w rv g C Snap Size Run G)as CheapEpi.
lazymatch type of Branch with evaluate(_,?st)=_=>set (start:=st) in * end.
assert (R:eval start (gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0))).
{ change (eval (state_frame start) (gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0)));rewrite Data;exact Root. }
assert (Ctl:eval start (Cmp Equal (gas_load(strlit "cur_cont")16) (Const(n2w 0)))=Some(ValWord(n2w 1))) by (cbn [eval] in *;rewrite R;reflexivity).
destruct(take_true_grade _ _ _ _ _ _ Ctl Branch U) as (h & Finish & H & ->).
assert (Cz:code start=guest_table) by (change (code fin=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Run);exact C).
pose proof(guest_quote_sound statement_steps 0 root_finish 14 root_finish_quote start h Cz H) as Cheap.
split.
- change (k=4+(1+1+(1+(1+g)+(7+h)))) in K;lia.
- destruct(seq_done _ _ _ _ Finish) as (x & _ & More);destruct(seq_done _ _ _ _ More) as (y & _ & Put).
destruct(assignment_state _ _ _ _ Put) as (v & [= <-] & ->);apply bind_same.
Qed.


Lemma matched_cleanup_root_budget {F} (s t:state 64 F) w k:
code s=guest_table -> eval s (gas_load(strlit "cur_cont")24)=Some(ValWord w) ->
FLOOKUP(globals s)journal_key=Some(ValWord w) ->
eval s (gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0)) -> cleanup_step s t k -> 4+k<=86.
Proof.
intros C Snap Size Root (mid & u & j & _ & D & Same & Run & J & End & Which).
assert (Cm:code mid=guest_table) by (change (code (state_frame mid)=guest_table);rewrite Same;exact C).
assert (Sm:eval mid (gas_load(strlit "cur_cont")24)=Some(ValWord w)) by
(change (eval (state_frame mid) (gas_load(strlit "cur_cont")24)=Some(ValWord w));rewrite Same;exact Snap).
assert (Nm:FLOOKUP(globals mid)journal_key=Some(ValWord w)) by
(change (FLOOKUP(globals(state_frame mid))journal_key=Some(ValWord w));rewrite Same;exact Size).
assert (Rm:eval mid (gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0))) by
(change (eval (state_frame mid) (gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0)));rewrite Same;exact Root).
destruct(matched_root_finish_price mid u w j Cm D Sm Nm Rm Run J);lia.
Qed.

Import Qok QpT.
Theorem unmodified_root_cleanup_budget {F}(s t:state 64 F) k:
code s=guest_table -> unmodified_root s -> cleanup_step s t k -> 4+k<=86.
Proof.
intros C [K Cases] Step.
assert(R:eval s(gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0))).
{ unfold kind_test in K;cbn [eval] in K.
destruct(eval s(gas_load(strlit "cur_cont")16))as[[[kind]| |]|]eqn:E;try discriminate K.
cbn[ValWord word_cmp]in K;destruct(bool_decide(kind=n2w 0))eqn:B in K;[apply bool_decide_spec in B;subst;reflexivity|discriminate K]. }
destruct Cases as [Clean|(w & A & B)].
- pose proof(cleanup_root_budget s t k C Clean R Step);lia.
- exact(matched_cleanup_root_budget s t w k C A B R Step).
Qed.
End QcwB.

Module Q5n.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qaq QZ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf Qaa QhT QbM Qbf QdL QaF QaO QbB Qca Qbz Qlu QBb Qac QaA Qau Qao QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qaw.
Import Qk4 QaU Qhp Qd8 Qaq QZ Qab Qmj Qc5 Qbf QiO QaB QDJ Qag QbO QdU.
Import Parameters.
Import QC6 Qg1 Qrk Qmt Qaa QjL Qu4 QaZ QpT Qec QF8 QDI QsI Qaj.
Import QZT Qok Qah.
Import Qem QaT Qc1 Qa4 QAR QKa.
Import QdB Qhh QaQ Qbk Qad Qae QaY.
Import QW0 QbdB QcwA Qtz QcjW Qfr Qe6 QaB QcwB.
Definition settled_root_entry {F}(s:state 64 F):=
(needs_cleanup s \/code_exhausted s) /\unmodified_root s.
Theorem cleanup_root_trace_result {F}(s t:state 64 F)k:
mapped s ->unmodified_root s ->
(forall u j,evaluate(frame_iteration,dec_clock s)=(None,u) ->source_work statement_steps frame_iteration(dec_clock s)=Some j ->cleanup_step(dec_clock s)u j) ->frame_trace s t k ->
k<=90 /\(state_frame t=state_frame s \/exists ep fin,state_frame ep=state_frame s /\
evaluate(root_finish,ep)=(None,fin) /\state_frame t=state_frame fin).
Proof.
intros M (Kind & Quiet) AtCleanup Trace.
remember s as entry eqn:Entry in Trace;destruct Trace as[x Off|x u fin j rest On Iter J Tail];subst x.
- split;[change(4<=90);lia|left;reflexivity].
- set(step:=dec_clock s)in *.
pose proof(AtCleanup u j Iter J)as Cleanup.
pose proof(unmodified_root_cleanup_budget step u j (proj1 M)(conj Kind Quiet) Cleanup)as Price.
destruct Cleanup as(mid & last & h & Select & Done & Frame & Finish & _ & Last & _).
change(state_frame mid=state_frame s)in Frame.
assert(Cm:code mid=guest_table)by(change(code(state_frame mid)=guest_table);rewrite Frame;exact(proj1 M)).
assert(Same:forall ep,evaluate(Qg1.epilogue_call,mid)=(None,ep) ->state_frame ep=state_frame mid).
{ intros ep Epi;destruct Quiet as[Clean|(w & Snap & Count)].
- apply(clean_epilogue_state mid ep Cm);[change(eval(state_frame mid)(gas_load(strlit "ev")160)=Some(ValWord(n2w 0)));rewrite Frame;exact Clean|exact Epi].
- apply(matched_epilogue_state mid ep w Cm);[change(eval(state_frame mid)(gas_load(strlit "cur_cont")24)=Some(ValWord w));rewrite Frame;exact Snap|
rewrite(f_equal (@globals _ _) Frame:globals mid=globals s);exact Count|exact Epi]. }
assert(Km:eval mid kind_test=Some(ValWord(n2w 1)))by(exact(eq_trans(f_equal(fun x=>eval x kind_test)Frame)Kind)).
destruct(framed_root_finish_evaluation mid last Done Same Km Finish)as(ep & Ep & Root).
assert(Off:has_word u(strlit "go")(n2w 0)).
{ destruct(normal_decl _ _ _ _ _ _ Iter)as(v & after & [= <-] & Body & ->).
destruct(seq_done _ _ _ _ Body)as(first & Take & Next).
change(evaluate(frame_step_select,before_selection step)=(None,first))in Take;rewrite Select in Take;injection Take as <-.
change(evaluate(frame_finish_select,mid)=(None,after))in Next;rewrite Finish in Next;injection Next as <-.
apply leave_word;[discriminate|exact(root_finish_clears_go ep last Root)]. }
destruct(stopped_root_tail _ _ _ Off Tail)as(-> & ->).
split;[lia|right];exists ep,last;exact(conj(eq_trans Ep Frame)(conj Root Last)).
Qed.
Theorem finished_root_trace_result {F}(s t:state 64 F)k:
mapped s ->settled_root_entry s ->frame_trace s t k ->
k<=90 /\(state_frame t=state_frame s \/exists ep fin,state_frame ep=state_frame s /\
evaluate(root_finish,ep)=(None,fin) /\state_frame t=state_frame fin).
Proof.
intros M (Needs & Unmodified);apply cleanup_root_trace_result;[exact M|exact Unmodified|].
intros u j Iter J;set(step:=dec_clock s)in *.
destruct Needs as[[H|H]|Ex];[exact(halted_iteration_cleanup step u j H Iter J)| |exact(exhausted_iteration_cleanup step u j Ex Iter J)].
destruct(stopped_iteration_work step u j H Iter J)as(mid & z & h & S & D & Eq & R & W & Last & Cost);exists mid,z,h;auto 10.
Qed.
Theorem finished_root_result {F}(s t:state 64 F)rv k:
mapped s ->settled_root_entry s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->
source_work statement_steps driver s=Some k ->
k<=95 /\(state_frame t=state_frame s \/exists ep fin,state_frame ep=state_frame s /\
evaluate(root_finish,ep)=(None,fin) /\state_frame t=state_frame fin).
Proof.
intros M Ready Run Work;destruct(run_frames_trace s t rv k Run Work)as(fin & j & Trace & End & ->).
destruct(finished_root_trace_result (set_var(strlit "go")(ValWord(n2w 1))s) fin j M Ready Trace)as(Bound & [Same|(ep & last & Eq & Root & Final)]).
- split;[lia|left;exact(eq_trans End Same)].
- split;[lia|right;exists ep,last;exact(conj Eq(conj Root(eq_trans End Final)))].
Qed.

Section Registered.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@registered_heap F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Theorem finished_root_registered(s t:state 64 F)rv:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->settled_root_entry s ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->reg s ->reg t /\forall a,watch a ->memory t a=memory s a.
Proof.
intros M Owned Room Ready Run Reg.
destruct(source_work_total statement_steps driver s)as(k & Work).
destruct(proj2(finished_root_result s t rv k M Ready Run Work))as[Same|(ep & fin & E & Root & Back)].
- split;[exact(registered_message_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same Reg)|intros a _;exact(f_equal(fun x=>memory x a)Same)].
- assert(Me:mapped ep)by(change(mapped(state_frame ep));now rewrite E).
destruct(root_finish_registered bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
ep fin Me Owned Room Root (registered_message_frame s ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Reg))as(G & W).
split;[exact(registered_message_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Back G)|].
intros a A;exact(eq_trans(f_equal(fun x=>memory x a)Back)(eq_trans(W a A)(f_equal(fun x=>memory x a)E))).
Qed.
End Registered.
End Q5n.

Module Qb9V.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbO Qpo QhS QaF QaO QgT QU QT QN Qau Qaq.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qt3 Qa4 Qac QJ1 Qaj Q5v Qao.
Import QcjV Qbf Qfr QaU Qc5 Qe6.
Definition empty_iteration_quote (op:word 64):=option_map (fun j=>44+j+95) (empty_dispatch_quote op).
Theorem empty_iteration_work {F}(s t:state 64 F)k:
code s=guest_table ->eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)) ->
evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some k ->~cleanup_step s t k ->
(forall pc (b:word 8),eval s(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
exists price,empty_dispatch_quote(w2w b)=Some price) ->
frame_stopped t /\exists pc (b:word 8) cap,eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
empty_iteration_quote(w2w b)=Some cap /\k<=cap.
Proof.
intros C Empty Run W NotClean Quoted.
destruct(iteration_dispatch_work s t k C Run W)as[Clean|(pc & b & z & j & Pc & Fetch & J & Either)];[contradiction|].
destruct(Quoted pc b Pc Fetch)as(price & Price).
set(en:=dispatch_entry(frame_call_state(before_selection s)pc)(w2w b))in *.
destruct Either as[(rv & E & _)|(ex & h & E & Stopped & Handler & Cost)].
- exact(False_rect _ (proj1(empty_dispatch_quote_sound _ en z _ j price Price eq_refl C Empty E Logic.I J))).
- pose proof(proj2(proj2(empty_dispatch_quote_sound _ en z _ j price Price eq_refl C Empty E eq_refl J)))as Bound.
split;[exact Stopped|exists pc,b,(44+price+95);split;[exact Pc|split;[exact Fetch|split;[unfold empty_iteration_quote;now rewrite Price|lia]]]].
Qed.
Definition empty_byte_ledger:=
List.map (fun b=>empty_iteration_quote(n2w(N.of_nat b))) (List.seq 0 256).


Definition quoted_max:=List.fold_right(fun (q:option N) n=>match q with Some k=>N.max k n|None=>n end)0.
Definition empty_byte_max:=Eval vm_compute in quoted_max empty_byte_ledger.


Lemma empty_byte_max_checked:quoted_max empty_byte_ledger=empty_byte_max.
Proof. vm_compute;reflexivity. Qed.
Lemma member_quoted_max qs k:List.In(Some k)qs ->k<=quoted_max qs.
Proof.
induction qs as[|q rest IH];[contradiction|].
intros [E|In];[subst q;apply N.le_max_l|].
specialize(IH In);destruct q;[exact(N.le_trans _ _ _ IH(N.le_max_r _ _))|exact IH].
Qed.
Theorem empty_byte_price_bound (b:word 8) cap:empty_iteration_quote(w2w b)=Some cap ->cap<=empty_byte_max.
Proof.
intros Price;rewrite <-empty_byte_max_checked;apply member_quoted_max.
unfold empty_byte_ledger;apply List.in_map_iff;exists(N.to_nat(w2n b));split.
- rewrite N2Nat.id;exact Price.
- apply List.in_seq;pose proof(w2n_lt b)as B;change(w2n b<256)in B;lia.
Qed.
End Qb9V.

Module Qde2.
Import QaW.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbO Qpo QhS QaF QaO QgT QU QT QN Qau Qaq.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qt3 Qa4 Qac QJ1 Qaj Q5v Qao.
Import QcjV Qb9V Qbf Qfr QaU Qc5 Qe6 Qee Qfd.
Theorem empty_dispatch_handler {F}(s t:state 64 F)k:
code s=guest_table ->eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)) ->
evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some k ->~cleanup_step s t k ->
(forall pc (b:word 8),eval s(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
exists price,empty_dispatch_quote(w2w b)=Some price) ->
exists en last rv err,state_frame en=state_frame s /\has_word en(strlit "err")err /\
evaluate(exception_fn,en)=(Some(panSem.Return rv),last) /\state_frame t=state_frame last.
Proof.
intros C Empty Run W Op Byte.
destruct(frame_iteration_split s t k C Run W)as[Clean|(pc & u & b & j & Pc & Fetch & Call & Grade & End & Cost)];[contradiction|].
destruct(Byte pc b Pc Fetch)as(price & Price).
set(site:=frame_call_state(before_selection s)pc)in *.
destruct(frame_call_execution site u _ j C Fetch Call Grade)as(z & g & J & [(rv & E & _)|(ex & h & E & Handler & H & _)]).
- exact(False_rect _ (proj1(empty_dispatch_quote_sound _ (dispatch_entry site(w2w b)) z _ g price Price eq_refl C Empty E Logic.I J))).
- pose proof(proj1(proj2(empty_dispatch_quote_sound _ (dispatch_entry site(w2w b)) z _ g price Price eq_refl C Empty E eq_refl J)))as Same.
assert(Cz:code z=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ E) C).
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught u ex Cz eq_refl Handler)as(err & ls & v & rv & Id & Arg & Body & Finish).
exists (set_locals ls(dec_clock caught)),v,rv,err;exact(conj Same(conj Arg(conj Body(eq_trans End Finish)))).
Qed.
End Qde2.

Module Qde3.
Import Qde2.
Import QaW.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbO Qpo QhS QaF QaO QgT QU QT QN Qau Qaq.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qt3 Qa4 Qac QJ1 Qaj Q5v Qao.
Import QcjV Qb9V Qbf Qfr QaU Qc5 Qe6 Qee Qfd Qjy QbL QaK QwD Qok QpT Qah QQ.
Theorem empty_iteration_handler {F}(s t:state 64 F)k:
code s=guest_table ->eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)) ->
evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some k ->~cleanup_step s t k ->
(forall pc (b:word 8),eval s(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
exists price,empty_dispatch_quote(w2w b)=Some price) ->
exists en last rv err,state_frame en=state_frame s /\has_word en(strlit "err")err /\
evaluate(exception_fn,en)=(Some(panSem.Return rv),last) /\state_frame t=state_frame last.
Proof. exact(empty_dispatch_handler s t k). Qed.
Local Example exception_root_keys:forallb(fun key=>call_global_check key(preserves_key key 5)exception_fn)
[strlit "cur_cont";strlit "journal_n"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem exception_keeps_matched_root {F}(s t:state 64 F)ev rec err rv w:
mapped s ->empty_word s ->active_child s ev ->frame_record ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n ev ->
eval s(gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0)) ->
eval s(gas_load(strlit "cur_cont")24)=Some(ValWord w) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w) ->
has_word s(strlit "err")err ->evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->unmodified_root t.
Proof.
intros M E A Fr Cur Gap Kind Snap J Err Run.
destruct(exception_frame_keys s t ev rec err rv _ exception_root_keys M E A Cur Fr Gap Err Run)as(Keys & Words).
assert(Ct:FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys by(now left);exact Cur).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(Fit:w2n ev+280<=dimword 64)by(destruct Fr as(_ & H & _);change(w2n ev+280<=2965299200)in H;change(dimword 64)with 18446744073709551616;lia).
assert(Read:forall i,i<104 ->i<>32 ->eval t(gas_load(strlit "cur_cont")i)=eval s(gas_load(strlit "cur_cont")i)).
{ intros i B No;unfold gas_load;cbn[eval];rewrite(gas_address_eval s _ _ _ Cur),(gas_address_eval t _ _ _ Ct).
cbn[ValWord mem_load mem_load_f is_wf_shape];rewrite Dom.
destruct(classical_dec _);[rewrite Words by(exact(band_slot_outside ev rec rec i Gap Fit (or_introl eq_refl) B No))|];reflexivity. }
split;[unfold kind_test;cbn[eval];rewrite Read by lia;rewrite Kind;reflexivity|].
right;exists w;split;[rewrite Read by lia;exact Snap|rewrite Keys by(right;now left);exact J].
Qed.
End Qde3.

Module Q5o.
Import QcjV.
Import Qfd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qaq QZ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf Qaa QhT QbM Qbf QdL QaF QaO QbB Qca Qbz Qlu QBb Qac QaA Qau Qao QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qaw.
Import Qk4 QaU Qhp Qd8 Qaq QZ Qab Qmj Qc5 Qbf QiO QaB QDJ Qag QbO QdU.
Import Parameters.
Import QC6 Qg1 Qrk Qmt Qaa QjL Qu4 QaZ QpT Qec QF8 QDI QsI Qaj.
Import QZT Qok Qah.
Import Qem QaT Qc1 Qa4 QAR QKa.
Import QdB Qhh QaQ Qbk Qad Qae QaY.
Import QW0 QbdB QcwA Qtz QcjW Qfr Qe6 QaB QcwB.
Import Q5n Qde3 Qb9V Qcu Qee Qbt QaK.
Definition quoted_entry_byte {F}(s:state 64 F):=forall pc (b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
exists price,empty_dispatch_quote(w2w b)=Some price.
Definition matched_empty_root {F}(s:state 64 F):=exists ev rec w,
active_child s ev /\frame_record ev /\scratchStart<=w2n rec /\empty_word s /\
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\w2n rec+104<=w2n ev /\
eval s(gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0)) /\
eval s(gas_load(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w) /\
eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)) /\quoted_entry_byte s.

Theorem matched_empty_root_driver {F}(s t:state 64 F)rv k(P:state 64 F->Prop):
mapped s ->matched_empty_root s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->
source_work statement_steps driver s=Some k ->
(forall x y,state_frame y=state_frame x ->P x ->P y) ->
(forall x y,mapped x ->evaluate(root_finish,x)=(None,y) ->P x ->P y) ->
(forall en last err val,state_frame en=state_frame s ->has_word en(strlit "err")err ->
evaluate(exception_fn,en)=(Some(panSem.Return val),last) ->P en ->P last) ->
P s ->k<=99+empty_byte_max /\P t.
Proof.
intros M (ev & rec & w & Ev & Fr & Low & Emp & Cur & Gap & Kind & Snap & Count & Empty & Byte) Run Work Frame Finish Handler Ps.
destruct(run_frames_trace s t rv k Run Work)as(fin & j & Trace & End & ->).
set(head:=set_var(strlit "go")(ValWord(n2w 1))s)in *.
assert(Final:forall (a b:state 64 F),mapped a ->P a ->
(state_frame b=state_frame a \/exists ep last,state_frame ep=state_frame a /\evaluate(root_finish,ep)=(None,last) /\state_frame b=state_frame last) ->P b).
{ intros a b Ma Pa [Same|(ep & last & E & Root & Fm)];[exact(Frame a b Same Pa)|].
apply(Frame last b Fm);apply(Finish ep last);[change(mapped(state_frame ep));now rewrite E|exact Root|exact(Frame a ep E Pa)]. }
remember head as start eqn:Start in Trace;destruct Trace as[x Off|x u fin j rest On Iter J Tail];subst x.
- split;[change(5+4<=99+empty_byte_max);lia|exact(Frame s t End Ps)].
- set(step:=dec_clock head)in *.
assert(Um:unmodified_root head).
{ split;[unfold kind_test;cbn[eval];change(eval head (gas_load(strlit "cur_cont")16))with(eval s(gas_load(strlit "cur_cont")16));rewrite Kind;reflexivity|right;exists w;auto]. }
destruct(classic(cleanup_step step u j))as[Cleanup|Non].
+ assert(All:forall z n,evaluate(frame_iteration,dec_clock head)=(None,z) ->source_work statement_steps frame_iteration(dec_clock head)=Some n ->cleanup_step(dec_clock head)z n).
{ intros z n E W;fold step in E,W;rewrite Iter in E;rewrite J in W;injection E as <-;injection W as <-;exact Cleanup. }
destruct(cleanup_root_trace_result head fin _ M Um All (frames_stepped head u fin j rest On Iter J Tail))as(B & Ef).
split;[lia|exact(Frame fin t End(Final head fin M (Frame s head eq_refl Ps) Ef))].
+ destruct(empty_iteration_work step u j (proj1 M) Empty Iter J Non Byte)as(Stop & pc & b & cap & Pc & Fetch & Price & Cost).
destruct(empty_iteration_handler step u j (proj1 M) Empty Iter J Non Byte)as(en & last & val & err & Begin & Arg & Body & Last).
change(state_frame en=state_frame s)in Begin.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Begin;exact M).
assert(Ml:mapped last)by(exact(mapped_preserved _ _ _ _ Body Me)).
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite Last;exact Ml).
assert(After:unmodified_root last).
{ apply(exception_keeps_matched_root en last ev rec err val w Me);try assumption;
match goal with |- ?Z=>let app:=eval pattern en in Z in lazymatch app with ?Q _=>change(Q(state_frame en));rewrite Begin;assumption end end. }
assert(Settled:settled_root_entry u)by(split;[left;right;exact Stop|change(unmodified_root(state_frame u));rewrite Last;exact After]).
destruct(finished_root_trace_result u fin rest Mu Settled Tail)as(Bound & Ef).
pose proof(empty_byte_price_bound b cap Price);split;[lia|].
apply(Frame fin t End);apply(Final u fin Mu);[exact(Frame last u Last(Handler en last err val Begin Arg Body(Frame s en Begin Ps)))|exact Ef].
Qed.
End Q5o.

Module Qde4.
Import Qa4.
Import QbO Qpo QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QeH QdB QW0 QaU Qbf Qaq QQ Qcu Qlj Q2i Q2j QG6 Qql Q2w Qae Qad Qbk Qaa Qan Qaw QY Qac.
Import QaZc Qalk QG QJ Qab QaQ Qhh QaH Qby.
Open Scope N_scope.
Import Qa8s Qw3 Qd8 Qel QdU QZ QbC Qag.
Import RegisteredStackPhrase QaF QaO Qvv Qee QXB Qei QaU Qe6 Qp8.
Import Qb9T Qau8 Qaw Qas QgA QaNX QwQ Qah.
Import Ast.
Import QN QT.
Import Qfd.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Q5o Q5n Qu4 QDI QaK QaS QeO Qb9V QbL.
Section PairedDispatch.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(msg fence first:word 64)(owns:word 64->N->Prop).
Local Abbreviation G := (catalog_message_before_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(w2n fence)).
Hypothesis cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.







End PairedDispatch.
End Qde4.

Module Qa6T.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import Qfd.
Import Qb9T.
Import QbL.
Import QaF.
Import QaO.
Import Qak.
Import QBV.
Import QoF.
Import QbZ.
Import Qb1.
Import Qai.
Import Qaa.

Import QbD.
Import QaK.
Import Qalk.
Import Qg1 Qrk QC6 Qc5 QpT QF8 QjL QDI Qmt Qaj Qu4 QaZ Qbf QU QY Qbab Qcn Qbk Qaw Qas Qby Q8b Qpx Qad QaW ProtectedGlobal Qah Qac QN QT QJ Qaf QQ QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QbdB QaNX Qau8 Qaou Qab QeH QSf Qlj QeO QwQ Qd4 Qah QC6 Qrk Qaj Qc5 QaU Qbf QaS.



Local Example dispatch_keeps_storage_name:
keeps_key(builder_index_name true)after_builder_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Import QbVt QeH QDI QbE QY.

 
Definition tx40_floor {F}(buf tx:word 64)(s:state 64 F):=w2n buf<=w2n(load_table(memory s)tx 40).

 




 




Import Parameters.
Import Qde4 Q5o Q5n Qlj.
 
End Qa6T.

Module Qa4h.
Import Qb8 Qa3.
Import alignment.
Import Qbw Qaz.
Import Qbd.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO QaX.
Import QzK QbT Qbe.
Import Qxb Qbl QbI.
Import Qef.
Import QbE Qlw Qb0 Qvj Qa2 Qaw QaH Qad QZ Q1v.
Import Q4S Qcf.
Lemma empty_message_access_group {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->root_known_empty s(load_table(memory s)msg 152) ->
root_known_empty s(load_table(memory s)msg 160) ->
exists other,linked_access_group s hp msg other.
Proof.
intros(h & old & fresh & warm & H & Al & Hi & Bs & Tx & Fence & Msg & Bound & BG & TG & Bl & Tr & W & G & ND & Owned) Heap EA EB.
unfold heap_ptr_at in H;rewrite Heap in H;injection H as ->.
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? empty RB End];subst;inversion End;subst.
destruct RA as((Da & Sa) & Wa & Ta),RB as((Db & Sb) & Wb & Tb).
change(gas_cell s msg 152=Word(table_address a))in Sa;change(gas_cell s msg 160=Word(table_address b))in Sb.
unfold load_table in EA,EB;unfold gas_cell in Sa,Sb;rewrite Sa in EA;rewrite Sb in EB.
exists(old++fresh),a,b;split;[exact W|split;[left;exact EA|split;[left;exact EB|eexists;split;[exact G|exact ND]]]].
Qed.
End Qa4h.

Module Qkz.
Import Qaw Qxb Qbk.
Import Qaz.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql5 QmV QmX QCX Qbx.
Import QqB Qr2 Qb6 Qdi.
Import QYZ QYJ Qfy QsV.
Import QZx QqO QLs QGr QJT QKY Qvx Qcd QcU QcI.
Import Qa7.
Import Qbjt QadW QaPD Qc4 Qhk.
Import Qa4h Q4S QaH Qcf QbE QagB.
Definition message_warm_order {F}(s:state 64 F)msg:=
w2n msg+176<=w2n(load_table(memory s)msg 152) /\w2n(load_table(memory s)msg 152)+88<=w2n(load_table(memory s)msg 160).
Lemma initialized_message_warm_order input ctxt s0 k wrapper msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start system_route wrapper ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->lower<=clock wrapper ->has_word wrapper(strlit "m")msg ->
message_warm_order wrapper msg.
Proof.
intros D start W U P Time Name;destruct(initialized_warm_pair input ctxt s0 k wrapper msg lower D W U P Time Name)
as(a & b & hp & (_ & A) & (_ & B) & _ & Low & Order & _).
unfold message_warm_order,load_table;unfold gas_cell in A,B;rewrite A,B;exact(conj Low Order).
Qed.
Lemma message_warm_order_frame {F}(s t:state 64 F)msg:
w2n msg+176<=dimword 64 ->(forall addr,contained_word msg 176 addr ->memory t addr=memory s addr) ->
message_warm_order s msg ->message_warm_order t msg.
Proof.
intros Fit Keep;unfold message_warm_order,load_table;rewrite !Keep by(unfold contained_word;rewrite frame_slot_offset by lia;lia);trivial.
Qed.
End Qkz.

Module Qoh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qb4 QkP Qa0 Qbq.
Import QGE QnA QUc QSw QH7 Qaa QbB Qbm QaY Qac QaP.
Import Qai QJW Qku Qtr QhZ Qm9 QQt QbZ.
Section Loop.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs (fun c=>c=ws)).
Definition guarded_transaction_state(s:state 64 F):=mapped s /\ inv s /\ gas_cell s bo 24=gas_cell first bo 24 /\ block_receipt_rows s bs bo arr.
Local Abbreviation guard:=guarded_transaction_state.
Lemma guarded_transaction_frame u v:state_frame v=state_frame u ->guard u ->guard v.
Proof.
intros E (Mu & Iu & Word & Rows);split.
- change(mapped(state_frame v));rewrite E;exact Mu.
- split;[exact(ordinary_request_frame bo arr pl rows n bs _ u v Mu E Iu)|].
split;[change(gas_cell(state_frame v) bo 24=gas_cell first bo 24)|change(block_receipt_rows(state_frame v)bs bo arr)];rewrite E;assumption.
Qed.
Theorem guarded_transaction_entry en:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
(forall init,reached QG.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v rv,reached QG.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v) ->
reached QG.entry_call start tx_body en ->lower<=clock en ->guard en.
Proof.
intros M B U P Seed Body At Cut.
refine(reached_transaction_entry_invariant start lower guard guarded_transaction_frame _ Body en M At Cut Seed).
intros u v rv Site Run T (Mu & [Out Cat] & Word & Rows).
pose proof(evaluate_clock _ _ _ _ Run)as Time.
destruct(decoder_receipt_rows start u v lower bs pl rows n bo arr ws rv M B U P T Site Run (Cat ws eq_refl) Rows)as(E & End).
split;[exact(mapped_preserved _ _ _ _ Run Mu)|split;[split|exact(conj(eq_trans E Word)End)]].
- exact(decoder_preserves_output start u v lower rv bo arr (n2w 0) M B U P ltac:(lia) Site Run Out).
- intros c C;exact(decoder_prior_withdrawal_catalog start u v lower rv bo arr pl rows n bs c M B U P T Site Run (Cat c C)).
Qed.
End Loop.
End Qoh.

Module QagD.
Import Qas.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import lemmas.
Import QbI Qbd QbT Qbe Qar QaH QaR Qa2 Qa3 Qad Qef QaX Qam Qcq Qe9 Qcr Qe2 Qb2 QT QU QJ Qkq QQ QY QaJ Qak Qab Qa5 Qaj Qae.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import QeI.
Import Qet Qcd Qd3 QdC Qe2 QaE.
Import QzK.
Import Qas.
Import Qbd Qa2 Qar Qaz QaH Qej Qgx Qam QbH Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Definition environment_gap (bs bo:word 64)(b:word 64)(n:N):Prop:=
b=block_key_address bs /\n=w2n bo-w2n(block_key_address bs).










 



 



 



 
End QagD.

Module QF4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q0G QbZ Qb2 QdY QG Qc4 Qb1 Qa5 QcV Q4G Qns QmX QCX Qcd Qoj Qbb Qah QQ Qak Qaf QJ QN QT Qab Qac Qaa QU Qav Qai Qap Qaz QaE QY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qkv Qakf QaoE QDj QaP QZ Qta QdJ.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import QbPP QbPQ QBm QCB QkI Qdr QeI Qet.
Import Qku Qa2 QbW QfU Qar QaJ Qbj Qdl Qa3 Qae.
Theorem initial_block_receipt_rows {F}(s:state 64 F)bs bo arr:
sourceBase<=w2n bs ->initial_block_tables s bs ->w2n(block_key_address bs)<=w2n bo ->block_receipt_rows s bs bo arr.
Proof.
intros Low (Room & Key & Order) Before hp items Bind Ready.
destruct(record_instances s bs (block_key_address bs)(block_rows++[account_index_table])(heap_next bs(n2w 80))
ltac:(lia) block_row_compatible Order)as(initial & Fields & Ordered).
assert(Eq:items=initial).
{ apply(bound_instance_list_unique s hp (block_key_address bs) bs _ items initial Bind Fields Ready).
intros item I;destruct(ordered_instance_range s _ _ _ item Ordered I)as(stop & _ & Max & R);exact(instance_grow_floor s stop _ item R Max). }
subst items;apply(ordered_receipt_gap _ _ _ _ _ _ Ordered);now left.
Qed.

Theorem beacon_initial_block_rows input ctxt s0 k sys lower b first bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->reached QG.entry_call start beacon_call_site b ->
state_frame first=state_frame b ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->
sourceBase<=w2n bs /\initial_block_tables first bs /\w2n(block_key_address bs)<=w2n bo.
Proof.
intros D start Sys Cut U P At Frame Catalog.
destruct(first_beacon_table_groups input ctxt s0 k sys lower D Sys Cut U P)
as(b0 & f0 & header & out & a0 & p0 & rs & n0 & owner & B0 & _ & Fm & _ & J0 & W & KeyEnd & Order & Initial & _).
assert(b0=b)by(exact(unique_beacon_call_state start b0 b (evaluate_decls_functions _ guestAst s0 D)B0 At));subst b0.
destruct Catalog as((Bs & _ & _ & Rlo & Rend & _) & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (Bo & _) & _) & _).
destruct W as(_ & Owner & _).
change(FLOOKUP(globals(state_frame first))(strlit "bs")=Some(ValWord bs))in Bs;rewrite Frame in Bs.
change(FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Owner in Bs;injection Bs as <-.
destruct J0 as(h0 & key0 & l0 & head & tab0 & _ & _ & _ & _ & _ & _ & _ & _ & (Name & _) & _).
change(FLOOKUP(globals(state_frame f0))(strlit "bo")=Some(ValWord out))in Name;rewrite Fm in Name.
change(FLOOKUP(globals(state_frame first))(strlit "bo")=Some(ValWord bo))in Bo;rewrite Frame in Bo.
rewrite Bo in Name;injection Name as <-.
split;[lia|split;[|lia]].
change(initial_block_tables(state_frame first)owner);rewrite Frame,<-Fm;exact Initial.
Qed.

Theorem beacon_block_receipt_rows input ctxt s0 k sys lower b first bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->reached QG.entry_call start beacon_call_site b ->
state_frame first=state_frame b ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->
block_receipt_rows first bs bo arr.
Proof.
intros D start Sys Cut U P At Frame Catalog.
destruct(beacon_initial_block_rows input ctxt s0 k sys lower b first bs pl rows n bo arr ws D Sys Cut U P At Frame Catalog)
as(Low & Initial & Bound);exact(initial_block_receipt_rows first bs bo arr Low Initial Bound).
Qed.
End QF4.

Module QuK.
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
Import QN QT QJ QQ QG Qab Qa5 Qaa QcI QnA QoI Qbs Qb4 Qa0 QaL Qag Qdz Qcc.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition systems_to_loop:=spine_route block_tx_spine first_system_site.
Example systems_loop_route:unique_route systems_to_loop block_tx_spine first_system_site (Seq tx_loop tx_loop_tail).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem systems_before_loop {F}(start initial:state 64 F):
mapped start ->reached QG.entry_call start (Seq tx_loop tx_loop_tail)initial ->
exists first,reached QG.entry_call start first_system_site first /\
follows_route systems_to_loop first_system_site first (Seq tx_loop tx_loop_tail)initial.
Proof. intros M At;exact(recover_route _ _ _ _ start initial systems_loop_route (proj1 M) At). Qed.
Import Qdz Qcc.
Definition early_fresh:prog 64:=panLang.Call(Some(None,None))(strlit "state_fresh_tx")[].
Definition early_ancestor:prog 64:=panLang.Call(Some(None,None))(strlit "track_ancestor_access")[Const(n2w 1)].
Definition early_system(p:prog 64):=match p with panLang.Call(Some(None,None)) f _=>bool_decide(f=strlit "process_unchecked_system_transaction")|_=>false end.
Definition before_loop_effect(p:prog 64):=match p with
|panLang.Call(Some(None,None)) f []=>bool_decide(f=strlit "state_fresh_tx")
|panLang.Call(Some(None,None)) f [Const n]=>bool_decide(f=strlit "track_ancestor_access") && bool_decide(n=n2w 1)
|panLang.Call(Some(None,None)) f [_;_;_]=>bool_decide(f=strlit "process_unchecked_system_transaction")
|_=>false end.
Lemma classify_loop_effect p:before_loop_effect p=true ->p=early_fresh \/p=early_ancestor \/early_system p=true.
Proof.
destruct p;try discriminate;unfold before_loop_effect;repeat match goal with |-context[match ?x with _=>_ end]=>destruct x end;try discriminate;
intros Check;repeat match type of Check with _ && _=true=>apply andb_true_iff in Check as[Check Num] end;
try apply bool_decide_spec in Check;try apply bool_decide_spec in Num;subst;auto using eq_refl.
Qed.
Fixpoint loop_prefix_check(p:prog 64):bool:=if block_tx_spine p then true else match p with
|Dec _ _ _ q=>loop_prefix_check q
|Seq a b=>(read_only no_reads a ||before_loop_effect a) && loop_prefix_check b
|_=>false end.
Example system_effects_checked:
spine_check systems_to_loop block_tx_spine block_tx_spine first_system_site=true /\loop_prefix_check first_system_site=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma loop_prefix_effects {F} root(start fin:state 64 F) target p s (P:state 64 F->Prop):
(forall a b,memory_globals a=memory_globals b ->P a ->P b) ->
(forall a u v,before_loop_effect a=true ->reached root start a u ->evaluate(a,u)=(None,v) ->clock fin<=clock v ->P u ->P v) ->
caller_path block_tx_spine target fin p s ->loop_prefix_check p=true ->code s=guest_table ->
reached root start p s ->clock fin<=clock s /\(P s ->P fin).
Proof.
intros Same Effect Way;induction Way;intros Check Code Root.
- split;auto using N.le_refl.
- cbn [loop_prefix_check]in Check;rewrite H in Check.
destruct(IHWay Check Code (reached_child _ _ _ _ _ _ Root (dec_run _ _ _ _ _ _ H0 H1)))as(Time & Keep).
split;[exact Time|intro Init;apply Keep;exact(Same s (set_var k v s) eq_refl Init)].
- cbn [loop_prefix_check]in Check;rewrite H in Check;apply andb_true_iff in Check as(Left & Tail).
destruct(IHWay Tail (eq_trans(evaluate_code_invariant _ _ _ _ H0)Code) (reached_child _ _ _ _ _ _ Root (seq_right_run _ _ _ _ H0)))as(Time & Keep).
split;[eapply N.le_trans;[exact Time|exact(evaluate_clock _ _ _ _ H0)]|intro Init;apply Keep].
apply orb_true_iff in Left as[Read|Allowed].
+ eapply Same;[symmetry;exact(read_only_sound _ (@no_reads_sound F) _ Read _ _ _ Code H0)|exact Init].
+ eapply Effect;[exact Allowed|eapply reached_child;[exact Root|apply seq_left_run]|exact H0|exact Time|exact Init].
- cbn [loop_prefix_check]in Check;rewrite H in Check;discriminate Check.
Qed.
End QuK.

Module Qsp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import QbZ Qp3 QS3 QdY QtO Qqu QlZ Qb4 Qao Qcj QY Qad QZ QU Qab QQ QG QN QT Qaf QJ Qaa QaP Qai QaY QdW Qb2 Qdr QaN Qsm Qdu Qcw Qnz Qac QMb Qbx Qau Qcz Qbc QcV QdN Qc4 QcC.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import Qku Qp3 Qm9 QfU Qa3 Qbj Qa2 QbW Qar Qbe Qcq Qlg Qho Qam QaG.
Lemma sparse_frame_block_rows {F}(s t:state 64 F)bs pl rows n bo arr c hp property:
prior_withdrawal_catalog s bo arr pl rows n bs c ->heap_ptr_at s hp ->
memaddrs t=memaddrs s ->be t=be s ->block_words_frame s t hp bs ->
represented_rows s bs property ->represented_rows t bs property.
Proof.
intros((_ & PlLo & PlEnd & _) & _ & Ix & _) H Dom Byte Keep Sep.
destruct Ix as(h & log & buf & items & r & Ptr & _ & _ & _ & _ & _ & Bind & Group & _ & Bounds & _).
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as HB.
assert(BindT:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])items).
{ eapply (ProofBatch0069.Qp3.keep_block_slots s t hp hp bs);[reflexivity|exact Dom|exact Keep|split;lia|exact Bind]. }
assert(G:instance_group t hp(buffer_block_regions bs pl rows n log bo arr buf)items).
{ apply(group_data_frame s t hp hp _ items Group (N.le_refl _) Dom Byte).
intros q b len a In S (Lo & Hi).
pose proof(instance_span s hp q b len (proj1(proj1 Group q In)) S)as(Lower & End).
pose proof(proj1(proj1(proj1 Group q In)))as Min.
pose proof(proj2(proj1 Group q In)bs 80 b len (or_introl(conj eq_refl eq_refl)) S)as Apart.
unfold segment_apart in Apart;unfold sourceBase in Min;apply Keep;lia. }
intros top xs Slots Ready.
assert(E:xs=items)by(exact(bound_instance_list_unique t top hp bs _ xs items Slots BindT Ready (fun q I=>proj1(proj1 G q I)))).
subst xs;exact(Sep hp items Bind (fun q I=>proj1(proj1 Group q I))).
Qed.




Theorem ancestor_block_rows {F}(s t:state 64 F)bo arr pl rows n bs cell property:
mapped s ->evaluate(history_ancestor_call,s)=(None,t) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->represented_rows s bs property ->represented_rows t bs property.
Proof.
intros M Run C Sep.
pose proof C as((Bs & _)&(idx & Journal)&_&hp & directory & parts & records & zones & keybuf & floor &
Dir & _ & _ & _ & _ & _ & Block & _).
pose proof(proj1 Dir)as H.
destruct(proj1 Block)as(b & len & R & Lo & Hi).
pose proof(proj1(proj2(proj2(proj2 Dir))) b len R)as(_ & _ & Top).
assert(Fit:w2n bs+80<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct Journal as(h & key & log & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & Out & _).
destruct Out as(_ & _ & (q & Alloc & Range) & _).
unfold heap_ptr_at in H;rewrite H in Alloc;injection Alloc as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & v & last & Args & Look & Body & _ & ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(function_body guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Offset:has_word en(strlit "offset")(n2w 1)).
{ unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(AtBs:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(exact Bs).
assert(Effects:forall a,w2n a<w2n bs+56 \/w2n bs+72<=w2n a ->
globals last=globals s /\memory last a=memory s a)
by(intros a Safe;exact(ancestor_return_word_frame en last bs(n2w 1)a v AtBs Offset Fit Safe Body)).
eapply(sparse_frame_block_rows s (set_locals(locals s)last)bs pl rows n bo arr cell hp property C H Dom Byte);[|exact Sep].
intros a Lower Upper Safe;exact(proj2(Effects a Safe)).
Qed.

Theorem ancestor_receipt_rows {F}(s t:state 64 F)bo arr pl rows n bs cell:
mapped s ->evaluate(history_ancestor_call,s)=(None,t) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->block_receipt_rows s bs bo arr ->block_receipt_rows t bs bo arr.
Proof. exact(ancestor_block_rows s t bo arr pl rows n bs cell (receipt_separated_items bo arr)). Qed.
End Qsp.

Module QFG.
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
Import QN QT QJ QQ QG Qab Qa5 Qaa QcI QnA QoI Qbs Qb4 Qa0 QaL Qag Qdz Qcc.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QuK QFN QaP Qao Qkv Qc4.
Local Abbreviation loop_entry:=(Seq tx_loop tx_loop_tail).
Local Example distinct_systems_to_loop:route_distinct systems_to_loop first_system_site=true.
Proof. vm_compute;reflexivity. Qed.

Theorem unique_transaction_loop_entry {F}(start u v:state 64 F):
mapped start ->reached QG.entry_call start loop_entry u ->
reached QG.entry_call start loop_entry v ->u=v.
Proof.
intros M A B;destruct(systems_before_loop start u M A)as(b & R & P).
destruct(systems_before_loop start v M B)as(c & S & Q).
assert(E:b=c)by(exact(unique_beacon_call_state start b c (proj1 M) R S));subst c.
exact(follows_det _ _ _ _ _ _ (proj1(path_mapped _ _ _ _ M R)) distinct_systems_to_loop P Q).
Qed.

Theorem transaction_loop_entry_cut {F}(start en init:state 64 F) lower:
mapped start ->reached QG.entry_call start tx_body en ->lower<=clock en ->
reached QG.entry_call start loop_entry init ->lower<=clock init.
Proof.
intros M At T R.
destruct(reached_transaction_history_path start en M At)as(i & head & j & ls & rv & ret & I & P & _).
rewrite <-(unique_transaction_loop_entry start i init M I R).
exact(N.le_trans _ _ _ T (path_clock_bound _ _ _ _ P)).
Qed.
End QFG.

Module QMa.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qoh QkP QagD Qm9 QJW QbZ Qml Qam Qar QY Qad QJ Qaf QG QQ Qab Qaa Qai Qao QGE Qb4 Qac Qae QQt QhZ Qtr.
Open Scope N_scope.

Definition block_environment_rows {F}(s:state 64 F) bs bo:=
represented_rows s bs (fun items=>forall row,List.In row items ->apart_from(environment_gap bs bo)row).

Theorem decoder_environment_rows {F}(start s t:state 64 F) lower bs pl rows n bo arr ws rv:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start tx_decoder_body s ->evaluate(tx_decoder_body,s)=(Some(panSem.Return rv),t) ->
prior_withdrawal_catalog s bo arr pl rows n bs ws ->block_environment_rows s bs bo ->block_environment_rows t bs bo.
Proof.
intros M B U P Cut At Run C Gap.
pose proof C as((_ & PlLo & PlEnd & _)&_ &(h & log & buf & items & r & H & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _) & _).
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as Bound.
destruct(decoder_catalog_older start s t lower rv h M B U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) At H ltac:(lia) Run)
as(top & Top & Grow & Limit & Older & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(proj2(older_block_rows s t bs pl rows n bo arr ws h _ C H Dom Byte Older Gap)).
Qed.

Theorem guarded_transaction_environment_rows {F}(start first en:state 64 F) lower bo arr pl rows n bs ws:
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
let combined:=fun u=>guard u /\block_environment_rows u bs bo in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
(forall init,reached QG.entry_call start (Seq tx_loop tx_loop_tail)init ->combined init) ->
(forall u v rv,reached QG.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->combined u ->combined v) ->
reached QG.entry_call start tx_body en ->lower<=clock en ->combined en.
Proof.
intros guard combined M B U P Init Body At Cut.
refine(reached_transaction_entry_invariant start lower combined _ _ Body en M At Cut Init).
- intros u v E [G Gap];split;[exact(guarded_transaction_frame _ _ _ _ _ _ _ _ u v E G)|].
change(block_environment_rows (state_frame v) bs bo);rewrite E;exact Gap.
- intros u v rv Site Run T [(Mu & [Out Cat] & Word & Receipt) Gap].
destruct(decoder_receipt_rows start u v lower bs pl rows n bo arr ws rv M B U P T Site Run (Cat ws eq_refl) Receipt)as(E & End).
split;[|exact(decoder_environment_rows start u v lower bs pl rows n bo arr ws rv M B U P T Site Run (Cat ws eq_refl) Gap)].
split;[exact(mapped_preserved _ _ _ _ Run Mu)|split;[split|exact(conj(eq_trans E Word)End)]].
+ exact(decoder_preserves_output start u v lower rv bo arr (n2w 0) M B U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) Site Run Out).
+ intros c C;exact(decoder_prior_withdrawal_catalog start u v lower rv bo arr pl rows n bs c M B U P T Site Run (Cat c C)).
Qed.

Import QF4 Qc4 Qet Qb1 Qku Qaz QeI QfU Qa5 Q0G Qta QN QT.
Lemma initial_environment_rows {F}(s:state 64 F) bs bo:
sourceBase<=w2n bs ->initial_block_tables s bs ->block_environment_rows s bs bo.
Proof.
intros Low Init hp items Bind Ready row In b n x k (-> & ->) Seg.
pose proof(initial_block_receipt_rows s bs (block_key_address bs) bo Low Init (N.le_refl _) hp items Bind Ready row In x k Seg)as Apart.
unfold segment_apart,receipt_region_size in *;lia.
Qed.




Import QuK QoI Qsp QMj Qi8 QcC QEO QlZ Qta Qdz Qa0 Qkv Qcz Qtr QG Qbu QaP Qau Qbx QdW.




Import finite_map.
Import string.
Import mlstring.
Import QFG QaY Qbg Qav Qak.
Local Abbreviation system_body:=(function_body guestFn_process_unchecked_system_transaction).
End QMa.

Module QaiK.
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
Import QT QN QJ QEV Qb4 QaO QaF Qag Qga Qay Qab QQ Qax Qdy Qai Qce QbF QZ Qbr Qao Qaa QG.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition block_decode_site(p:prog 64):=match p with DecCall _ _ f _ (Seq Skip (Seq (Call _ g _) _))=>bool_decide(f=strlit "decode_transaction") && bool_decide(g=strlit "process_transaction")|_=>false end.
Example decoder_after_block_record:
forallb(cut_entry alloc_output_mark block_decode_site before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark block_decode_site before_block_output QG.entry_call=true /\
before_cut alloc_output_mark block_decode_site before_block_output tx_iteration=false /\
forallb(excluded_entry block_decode_site Qce.writer_family)(functions guestAst)=true /\
excludes_site block_decode_site Qce.writer_family allocate_output=true /\
forallb(excluded_entry block_decode_site clear_family)(functions guestAst)=true /\excludes_site block_decode_site clear_family clear_output=true /\
block_decode_site output_init=false /\block_decode_site(Seq clear_output output_tail)=false /\block_decode_site tx_iteration=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem iteration_record_frontier {F}(start s:state 64 F) lower bo:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->reached QG.entry_call start tx_iteration s ->lower<=clock s ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\w2n bo+88<=w2n hp.
Proof.
intros M B Prior Saved At Time Bo.
destruct(block_record_at_observer block_decode_site tx_iteration start s lower decoder_after_block_record M B Prior Saved At Time)
as(b & h & G & Hp & Room);rewrite Bo in G;injection G as <-.
assert(A:guest_arenas s).
{ eapply(paired_source_arena block_decode_site start s tx_iteration lower);try eassumption;try reflexivity;
try solve[vm_compute;reflexivity|intros tag;destruct tag;reflexivity|intros tag tail;destruct tag;reflexivity]. }
destruct A as(hp & fp & sp & Ptr & Ord);rewrite(proj1 Ptr)in Hp;injection Hp as <-.
exists hp,fp,sp;split;[exact Ptr|split;[exact Ord|apply Room]].
Qed.
End QaiK.

Module QaLW.
Import QU.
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
Import QT QN QJ QEV Qb4 QaO QaF Qag Qga Qay Qab QQ Qax Qdy Qai Qce QbF QZ Qbr Qao Qaa QG.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QaiK QnA QUc QaY QWx QbB QaP Qah.
Import Qbs QGE QSw Qa0 Qbm QkP.
Import QciC.
Definition previous_slot_writes {F}(start:state 64 F)lower bo off limit:=
forall initial head j finish en z rv,reached QG.entry_call start(Seq tx_loop tx_loop_tail)initial ->
earlier_transactions initial head j ->N.of_nat j<limit ->enters_loop tx_guard head=true ->
evaluate(tx_iteration,dec_clock head)=(None,finish) ->reached tx_iteration(dec_clock head)tx_body en ->
has_word en(strlit "index")(n2w(N.of_nat j)) ->evaluate(tx_body,en)=(Some(panSem.Return rv),z) ->lower<=clock z ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
memory z(bo+n2w off)%w=memory en(bo+n2w off)%w.


Theorem prior_slots_on_loop_prefix {F}(start initial head:state 64 F) j lower bo off limit:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->previous_slot_writes start lower bo off limit ->
reached QG.entry_call start(Seq tx_loop tx_loop_tail)initial ->earlier_transactions initial head j ->
FLOOKUP(globals initial)(strlit "bo")=Some(ValWord bo) ->off+8<=88 ->lower<=clock head ->N.of_nat j<=limit ->
FLOOKUP(globals head)(strlit "bo")=Some(ValWord bo) /\memory head(bo+n2w off)%w=memory initial(bo+n2w off)%w.
Proof.
intros M B U P Frame Loop Hist;revert Loop;induction Hist as[s|initial prior finish j Past IH Guard Run];intros Init Bo Small Cut Bound;[auto|].
rewrite Nat2N.inj_succ in Bound.
assert(Loop:reached QG.entry_call start tx_loop initial)by(eapply reached_child;[exact Init|apply seq_left_run]).
pose proof(reached_trans _ _ _ _ _ _ Loop (prefix_loop_path _ _ _ Past))as Visit.
destruct(loop_enters_children _ _ _ _ Visit Guard Run)as(Iter & Next).
pose proof(evaluate_clock _ _ _ _ Run)as Clock;change(clock finish<=clock(dec_clock prior))in Clock.
assert(Prev:clock(dec_clock prior)<=clock prior)by(change(clock prior-1<=clock prior);lia).
destruct(IH Init Bo Small ltac:(lia) ltac:(lia))as(Bp & Old).
pose proof(prefix_ordinal _ _ _ Past (reached_first_ordinal _ _ M Init))as Ix.
pose proof(path_mapped _ _ _ _ M Iter)as Mi.
destruct(indexed_iteration_states (dec_clock prior) finish (N.of_nat j) (proj1 Mi) Ix Run)
as(d & dz & en & z & val & rv & DecodeAt & Decode & Min & Reach & Index & Men & Body & Out & _ & Gin).
destruct(iteration_record_frontier start (dec_clock prior) lower bo M B U P Iter ltac:(lia) Bp)
as(hp & fp & sp & Ptr & Ord & Room).
assert(Pd:arena_pointers d hp fp sp)by(unfold arena_pointers;rewrite Gin;exact Ptr).
destruct(decoder_prior_word d dz hp fp sp val (bo+n2w off)%w (path_mapped _ _ _ _ Mi DecodeAt) Pd Ord ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia) Decode)
as(_ & _ & _ & _ & Input).
pose proof(reached_return_time _ _ _ _ Reach)as End;rewrite Run,Body in End;change(clock finish<=clock z)in End.
pose proof(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ (proj1(path_mapped _ _ _ _ M Iter)) (eq_refl:keeps_key(strlit "bo")outside_block_callers tx_iteration=true) Reach))as Name.
pose proof(Frame initial prior j finish en z rv Init Past ltac:(lia) Guard Run Reach Index Body ltac:(lia) (eq_trans Name Bp))as Keep.
split.
- rewrite(run_keeps_key _ _ (proj1 block_output_name_checked) (_,dec_clock prior) (proj1(path_mapped _ _ _ _ M Iter)) (eq_refl:keeps_key(strlit "bo")outside_block_callers tx_iteration=true) _ _ Run);exact Bp.
- rewrite Out,Keep,Men,Input,Min;exact Old.
Qed.
Theorem reached_indexed_slot {F}(start en:state 64 F) lower bo off i:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->previous_slot_writes start lower bo off i ->
reached QG.entry_call start tx_body en ->has_word en(strlit "index")(n2w i) ->i<2^32 ->lower<=clock en ->off+8<=88 ->
exists initial,reached QG.entry_call start (Seq tx_loop tx_loop_tail) initial /\
reached (Seq tx_loop tx_loop_tail) initial tx_body en /\
(FLOOKUP(globals initial)(strlit "bo")=Some(ValWord bo) ->
memory en(bo+n2w off)%w=memory initial(bo+n2w off)%w).
Proof.
intros M B U P Frame Site Ix Cap Cut Small.
destruct(reached_transaction_caller_edge start en M Site)as(u & Dispatch & CallEdge & G & Mem & Dom & Index).
destruct(decoder_before_dispatch_path start u M Dispatch)as(iter & ls & rv & last & At & Inner & Call & Decode & G2 & Mem2 & Dom2 & Iv).
destruct(recover_sole_parent _ _ _ _ _ (proj1 transaction_loop_origins) (proj1 M) At eq_refl)as(head & Loop & Edge).
inversion Edge;subst.
destruct(reached_loop_prefix start head M Loop)as(initial & j & Init & Past).
assert(Branch:reached tx_iteration (dec_clock head) tx_body en)by(eapply reached_child;eassumption).
pose proof(path_clock_bound _ _ _ _ Branch)as Time.
assert(Visit:reached QG.entry_call start tx_loop initial)by(eapply reached_child;[exact Init|apply seq_left_run]).
exists initial;split;[exact Init|split].
- eapply reached_trans;[|exact Branch]. eapply reached_child;[|exact Edge].
eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact(prefix_loop_path _ _ _ Past)].
- intro Bo;assert(CutHead:lower<=clock head)by(change(clock en<=clock head-1)in Time;lia).
pose proof(prefix_ordinal _ _ _ Past (reached_first_ordinal _ _ M Init))as Ordinal.
assert(Same:N.of_nat j=i).
{ assert(J:has_word en(strlit "index")(n2w(N.of_nat j)))by(unfold has_word;rewrite Index,Iv;exact Ordinal);unfold has_word in Ix,J;rewrite J in Ix;injection Ix as Eq.
pose proof(prefix_rank _ _ _ Past (proj2(path_mapped _ _ _ _ M Init)))as(_ & Rank).
pose proof(transaction_rank_cap initial)as R;assert(transaction_capacity<18446744073709551616)by(vm_compute;reflexivity).
change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;exact Eq. }
destruct(prior_slots_on_loop_prefix start initial head j lower bo off i M B U P Frame Init Past Bo Small CutHead ltac:(lia))as(Bh & Eh).
destruct(iteration_record_frontier start (dec_clock head) lower bo M B U P At ltac:(lia) Bh)as(hp & fp & sp & Ptr & Ord & Room).
pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct(decoder_prior_word (set_locals ls(dec_clock(dec_clock head))) last hp fp sp rv (bo+n2w off)%w Mi Ptr Ord ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia) Decode)as(_ & _ & _ & _ & Keep).
rewrite Mem,Mem2,Keep;exact Eh.
Qed.
End QaLW.

Module QEp.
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
Import QT QN QJ QEV Qb4 QaO QaF Qag Qga Qay Qab QQ Qax Qdy Qai Qce QbF QZ Qbr Qao Qaa QG.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QaiK Qpv QbBP.
Import SourceSemantics.


Import QU.

Import QnA QUc QaP.
Import Qbs QGE QSw Qa0 Qbm QkP.
Import QciC.
Import QT QN QJ QEV Qb4 QaO QaF Qag Qga Qay Qab QQ Qax Qdy Qai Qce QbF QZ Qbr Qao QG.
Import QaiK Qpv QbBP.
Import QbB Qbb Qah QWx QbKt QmT Qaa QaY Qoj Qcd.
Import QaLW.

Example environment_name_checked:forallb(Qah.entry_ok(strlit "be")outside_block_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

 
Theorem transaction_entry_word input ctxt s0 k en lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->reached QG.entry_call start tx_body en ->lower<=clock en ->
exists iter,reached QG.entry_call start tx_iteration iter /\reached tx_iteration iter tx_body en /\
FLOOKUP(globals en)(strlit "be")=FLOOKUP(globals iter)(strlit "be") /\
forall bo target,FLOOKUP(globals iter)(strlit "bo")=Some(ValWord bo) ->w2n target+8<=w2n bo ->memory en target=memory iter target.
Proof.
intros D start M B Prior Saved At Time.
destruct(reached_transaction_caller_edge start en M At)as(u & U & Edge & Ge & Me & _ & _).
destruct(decoder_before_dispatch_path start u M U)as(iter & ls & rv & last & Iter & IU & Entry & Dec & Gu & Mu & _ & _).
pose proof(reached_trans _ _ _ _ _ _ IU(reached_child _ _ _ _ _ _ (reached_root _ _) Edge))as IE.
pose proof(path_clock_bound _ _ _ _ IE)as Ct.
pose proof(path_mapped _ _ _ _ M Iter)as Mi.
exists iter;split;[exact Iter|split;[exact IE|split]].
- exact(proj2(reached_keeps_key _ _ environment_name_checked _ _ _ _ (proj1 Mi) (eq_refl:keeps_key(strlit "be")outside_block_callers tx_iteration=true) IE)).
- intros bo target Bo Small.
destruct(iteration_record_frontier start iter lower bo M B Prior Saved Iter ltac:(lia) Bo)as(hp & fp & sp & Ptr & Ord & Room).
destruct Entry as(vs & Args & Look & Ls).
assert(Md:mapped(set_locals ls(dec_clock iter)))by exact Mi.
destruct(decoder_prior_word _ last hp fp sp rv target Md Ptr Ord ltac:(lia) Dec)as(_ & _ & _ & _ & Keep).
rewrite Me,Mu,Keep;reflexivity.
Qed.

 
Definition returning_environment_word {F}(start:state 64 F) lower:=forall en z rv be,
reached QG.entry_call start tx_body en ->evaluate(tx_body,en)=(Some(panSem.Return rv),z) ->
lower<=clock z ->FLOOKUP(globals en)(strlit "be")=Some(ValWord be) ->memory z(be+n2w 32)%w=memory en(be+n2w 32)%w.

 
Theorem iteration_decoder_below_output input ctxt s0 k s t lower bo target work:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->reached QG.entry_call start tx_iteration s ->lower<=clock s ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->w2n target+8<=w2n bo ->
evaluate(tx_iteration,s)=(None,t) ->source_work statement_steps tx_iteration s=Some work ->
exists entry z rv, reached tx_iteration s tx_body entry /\ evaluate(tx_body,entry)=(Some(panSem.Return rv),z) /\ memory entry target=memory s target /\memory_globals t=memory_globals z.
Proof.
intros D start M B Prior Saved At Time Bo Small Run Work.
destruct(iteration_record_frontier start s lower bo M B Prior Saved At Time Bo)as(hp & fp & sp & Ptr & Ord & Room).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(completed_tx_iteration s t work (proj1 Ms) Run Work)as(d & dz & en & z & tx & rv & cost & proc & Decode & _ & _ & Dom & Code & InMem & OutMem & EndMem & Exec & _ & _ & Reach & _).
assert(Md:mapped d)by(split;[rewrite Code;apply Ms|rewrite Dom;apply Ms]).
assert(Pd:arena_pointers d hp fp sp)by(unfold arena_pointers;rewrite(f_equal snd InMem:globals d=globals s);exact Ptr).
exists en,z,rv;split;[exact Reach|split;[exact Exec|split;[|exact EndMem]]].
destruct(decoder_prior_word d dz hp fp sp tx target Md Pd Ord ltac:(lia) Decode)as(_ & _ & _ & _ & Keep).
rewrite(f_equal fst OutMem:memory en=memory dz),Keep.
exact(f_equal(fun g=>fst g target)InMem).
Qed.

Lemma earlier_transactions_word input ctxt s0 k initial head j lower bo be:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->returning_environment_word start lower ->
reached QG.entry_call start tx_loop initial ->earlier_transactions initial head j ->
FLOOKUP(globals initial)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals initial)(strlit "be")=Some(ValWord be) ->
w2n(be+n2w 32)%w+8<=w2n bo ->lower<=clock head ->
FLOOKUP(globals head)(strlit "bo")=Some(ValWord bo) /\FLOOKUP(globals head)(strlit "be")=Some(ValWord be) /\
memory head(be+n2w 32)%w=memory initial(be+n2w 32)%w.
Proof.
intros D start M B U P Frame Loop Hist;revert Loop;induction Hist as[s|initial prior finish j Past IH Guard Run];intros Loop Bs Be Small Cut;[auto|].
pose proof(reached_trans _ _ _ _ _ _ Loop (prefix_loop_path _ _ _ Past))as Visit.
destruct(loop_enters_children _ _ _ _ Visit Guard Run)as(Iter & Next).
pose proof(evaluate_clock _ _ _ _ Run)as Clock;change(clock finish<=clock(dec_clock prior))in Clock.
assert(Prev:clock(dec_clock prior)<=clock prior)by(change(clock prior-1<=clock prior);lia).
destruct(IH Loop Bs Be Small ltac:(lia))as(Bp & Ep & Old).
destruct(source_work_total statement_steps tx_iteration (dec_clock prior))as(w & Price).
assert(Bi:FLOOKUP(globals(dec_clock prior))(strlit "bo")=Some(ValWord bo))by exact Bp.
destruct(iteration_decoder_below_output input ctxt s0 k (dec_clock prior) finish lower bo(be+n2w 32)%w w D M B U P Iter ltac:(lia) Bi Small Run Price)as(en & z & rv & Reach & Body & Input & Out).
pose proof(reached_return_time _ _ _ _ Reach)as End;rewrite Run,Body in End;change(clock finish<=clock z)in End.
pose proof(path_mapped _ _ _ _ M Iter)as Mi.
assert(Ee:FLOOKUP(globals en)(strlit "be")=Some(ValWord be)).
{ rewrite(proj2(reached_keeps_key _ _ environment_name_checked _ _ _ _ (proj1 Mi) (eq_refl:keeps_key(strlit "be")outside_block_callers tx_iteration=true) Reach));exact Ep. }
pose proof(Frame _ _ _ _ (reached_trans _ _ _ _ _ _ Iter Reach) Body ltac:(lia) Ee)as Keep.
split;[|split].
- rewrite(run_keeps_key _ _ (proj1 block_output_name_checked) (_,dec_clock prior) (proj1 Mi) (eq_refl:keeps_key(strlit "bo")outside_block_callers tx_iteration=true) _ _ Run);exact Bp.
- rewrite(run_keeps_key _ _ environment_name_checked (_,dec_clock prior) (proj1 Mi) (eq_refl:keeps_key(strlit "be")outside_block_callers tx_iteration=true) _ _ Run);exact Ep.
- rewrite(f_equal fst Out:memory finish=memory z),Keep,Input;exact Old.
Qed.

 
Theorem reached_entry_word input ctxt s0 k en lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->returning_environment_word start lower ->
reached QG.entry_call start tx_body en ->lower<=clock en ->
exists initial,reached QG.entry_call start (Seq tx_loop tx_loop_tail) initial /\
reached (Seq tx_loop tx_loop_tail) initial tx_body en /\
FLOOKUP(globals en)(strlit "be")=FLOOKUP(globals initial)(strlit "be") /\
forall bo be,FLOOKUP(globals initial)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals initial)(strlit "be")=Some(ValWord be) ->
w2n(be+n2w 32)%w+8<=w2n bo ->memory en(be+n2w 32)%w=memory initial(be+n2w 32)%w.
Proof.
intros D start M B U P Frame Site Cut.
destruct(transaction_entry_word input ctxt s0 k en lower D M B U P Site Cut)as(iter & At & Inner & Be & Words).
destruct(recover_sole_parent _ _ _ _ _ (proj1 transaction_loop_origins) (proj1 M) At eq_refl)as(head & Loop & Edge).
inversion Edge;subst.
destruct(reached_loop_prefix start head M Loop)as(initial & j & Init & Past).
pose proof(path_clock_bound _ _ _ _ Inner)as Time.
assert(Visit:reached QG.entry_call start tx_loop initial)by(eapply reached_child;[exact Init|apply seq_left_run]).
assert(ToHead:reached (Seq tx_loop tx_loop_tail) initial tx_loop head).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact(prefix_loop_path _ _ _ Past)]. }
assert(Whole:reached (Seq tx_loop tx_loop_tail) initial tx_body en).
{ eapply reached_trans;[|exact Inner]. eapply reached_child;[exact ToHead|exact Edge]. }
exists initial;split;[exact Init|split;[exact Whole|split]].
- exact(proj2(reached_keeps_key _ _ environment_name_checked _ _ _ _ (proj1(path_mapped _ _ _ _ M Init)) (eq_refl:keeps_key(strlit "be")outside_block_callers(Seq tx_loop tx_loop_tail)=true) Whole)).
- intros bo be Bs Ee Small.
destruct(earlier_transactions_word input ctxt s0 k initial head j lower bo be D M B U P Frame Visit Past Bs Ee Small ltac:(change(clock en<=clock head-1)in Time;lia))as(Bh & _ & Eh).
rewrite(Words bo _ Bh Small);exact Eh.
Qed.
End QEp.

Module QLg.
Import Base Classical.
Import words.
Import panSem panProps.
Import Qku Qa2 QaD Qar QaX Qam QY QaG QXc Qph QeC QaL Qbu Qjp QaY QbY Qaa QJ Qac Qa5 QbA Qi4.
Import QQ Qab Qao Qae QcL.
Import QaA Qtr QhZ.
Open Scope N_scope.

Import finite_map.
Import string.
Import mlstring.
Import QTj QKG.
Import Qm9 QEp Qah Qga.
Lemma same_memory_represented_rows {F}(s t:state 64 F)bs prop:
memaddrs t=memaddrs s ->be t=be s ->(forall a,memory t a=memory s a) ->
represented_rows s bs prop ->represented_rows t bs prop.
Proof.
intros D B Mem Sep hp xs Bind Ready.
apply(Sep hp xs).
- clear Ready;induction Bind as[|row item rs items R Rest IH];constructor;[|exact IH].
destruct R as((Dom & Read) & Fields);split;[split|exact Fields].
+ now rewrite <-D.
+ unfold gas_cell in *;now rewrite <-Mem.
- intros r I;destruct(Ready r I)as(L & W & S & C).
split;[exact L|split;[exact W|split;[exact S|]]].
exact(table_contents_frame t s hp hp _ _ _ (table_lanes r) _ C (N.le_refl _) W eq_refl
(eq_sym D)(eq_sym B)(fun b len a _ _=>eq_sym(Mem a))).
Qed.

Lemma same_memory_receipt_rows {F}(s t:state 64 F)bs bo arr:
memaddrs t=memaddrs s ->be t=be s ->(forall a,memory t a=memory s a) ->
block_receipt_rows s bs bo arr ->block_receipt_rows t bs bo arr.
Proof.
intros D B Mem R;exact(same_memory_represented_rows s t bs _ D B Mem R).
Qed.
End QLg.

Module QoC.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qoh QkP QagD Qm9 QJW QbZ Qml Qam Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qao QGE Qb4 Qac Qae QQt QhZ.
Import QF4 Qc4 Qet Qb1 Qku Qaz QeI QfU Qa5 Q0G QN QT.
Import QuK QoI Qsp QMj Qi8 QcC QEO QlZ Qta Qdz Qa0 Qkv Qcz Qtr QG Qbu QaP Qau Qbx QdW.
Import finite_map.
Import string.
Import mlstring.
Import QFG QaY Qbg Qav Qak.
Import QMa Qku QfU QagD Qar QaX Qg5.
Import QvI QbA Qm9 QbY QJ.
Import QdK Qag Qcc QLg QeT Qdg Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Lemma environment_rows_from_receipt_base {F}(s:state 64 F) bs bo arr:
w2n(block_key_address bs)<=w2n bo ->w2n bo<=w2n arr+128 ->
block_receipt_rows s bs(block_key_address bs)arr ->block_environment_rows s bs bo.
Proof.
intros Lo Hi R hp items Bind Ready row In b n x k(-> & ->)Seg.
pose proof(R hp items Bind Ready row In x k Seg)as A;unfold segment_apart,receipt_region_size in *;lia.
Qed.

Lemma receipt_rows_from_base {F}(s:state 64 F) bs bo arr:
w2n(block_key_address bs)<=w2n bo ->w2n bo<=w2n arr+128 ->
block_receipt_rows s bs(block_key_address bs)arr ->block_receipt_rows s bs bo arr.
Proof.
intros Lo Hi R hp items Bind Ready row In x k Seg.
pose proof(R hp items Bind Ready row In x k Seg)as A;unfold segment_apart,receipt_region_size in *;lia.
Qed.

Lemma receipt_base_from_rows {F}(s:state 64 F) bs bo arr:
w2n(block_key_address bs)<=w2n bo ->w2n bo<=w2n arr+128 ->
block_environment_rows s bs bo ->block_receipt_rows s bs bo arr ->block_receipt_rows s bs(block_key_address bs)arr.
Proof.
intros Lo Hi E R hp items Bind Ready row In x k Seg.
pose proof(E hp items Bind Ready row In _ _ x k(conj eq_refl eq_refl)Seg)as A.
pose proof(R hp items Bind Ready row In x k Seg)as B.
assert(Pos:0<k).
{ destruct(Ready row In)as(_ & _ & St & _).
unfold instance_segments,array_segments,table_segment in Seg.
destruct Seg as[(_ & ->)|[(_ & ->)|[(_ & ->)|(_ & ->)]]];lia. }
unfold segment_apart,receipt_region_size in *;lia.
Qed.

 
Theorem system_rows_from_base_frame {F}(s t:state 64 F) bs bo arr:
w2n(block_key_address bs)<=w2n bo ->w2n bo<=w2n arr+128 ->
(block_receipt_rows s bs(block_key_address bs)arr ->block_receipt_rows t bs(block_key_address bs)arr) ->
block_environment_rows s bs bo ->block_receipt_rows s bs bo arr ->
block_environment_rows t bs bo /\block_receipt_rows t bs bo arr.
Proof.
intros Lo Hi Frame E R.
pose proof(Frame(receipt_base_from_rows s bs bo arr Lo Hi E R))as T.
exact(conj(environment_rows_from_receipt_base t bs bo arr Lo Hi T)(receipt_rows_from_base t bs bo arr Lo Hi T)).
Qed.

 
Lemma represented_rows_frame {F}(u v:state 64 F) bs property:
state_frame v=state_frame u ->represented_rows u bs property ->represented_rows v bs property.
Proof. intros E R;change(represented_rows(state_frame v)bs property);rewrite E;exact R. Qed.

 



 
Definition rows_at_base {F}(s:state 64 F) bs arr:=block_receipt_rows s bs(block_key_address bs)arr.




 



Definition name_in(names:list string)(f:mlstring):=existsb(fun k=>bool_decide(f=strlit k))names.




Definition row_readers:=name_in["htab_item";"u256_eq";"memeq"].



 






 



 
End QoC.

Module Qauj.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qoh QkP QagD Qm9 QJW QbZ Qml Qam Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qao QGE Qb4 Qac Qae QQt QhZ.
Import QF4 Qc4 Qet Qb1 Qku Qaz QeI QfU Qa5 Q0G QN QT.
Import QuK QoI Qsp QMj Qi8 QcC QEO QlZ Qta Qdz Qa0 Qkv Qcz Qtr QG Qbu QaP Qau Qbx QdW.
Import finite_map.
Import string.
Import mlstring.
Import QFG QaY Qbg Qav Qak.
Import QMa Qku QaX Qg5.
Import QvI QbA Qm9 QbY.
Import Qag Qcc QLg.
Import QoC QbW QbK QbH Qam Qa2 Qa3 Qaz QaD Qae QZ QaJ Qar QagD QfU QU QJ Qau QdK QeT Qdg.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma block_record_offsets spec:List.In spec(block_rows++[account_index_table]) ->record_offset spec+8<=80.
Proof.
intros H;repeat(destruct H as[<-|H];[vm_compute;intro X;discriminate X|]);destruct H.
Qed.

 
Lemma aligned_rows {F}(s t:state 64 F) bs specs xs items:
(forall spec,List.In spec specs ->gas_cell t bs(record_offset spec)=gas_cell s bs(record_offset spec)) ->
List.Forall2(represents_block_row t bs)specs xs ->List.Forall2(represents_block_row s bs)specs items ->
forall q,List.In q xs ->exists i,List.In i items /\table_address i=table_address q.
Proof.
intros Same X;revert Same items;induction X as[|spec x specs' xs' Rx X IH];intros Same items Y q Inq;[contradiction|].
inversion Y as[|sp i sps items' Ri Y' E1 E2];subst.
destruct Inq as[<-|Inq].
- exists i;split;[left;reflexivity|].
destruct Rx as((_ & Gx) & _);destruct Ri as((_ & Gi) & _).
rewrite(Same spec(or_introl eq_refl))in Gx;rewrite Gx in Gi;injection Gi as E;exact(eq_sym E).
- destruct(IH(fun sp I=>Same sp(or_intror I))items' Y' q Inq)as(j & Ij & E);exists j;split;[right;exact Ij|exact E].
Qed.

 






 



 
End Qauj.

Module QaSN.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qoh QkP QagD Qm9 QJW QbZ Qml Qam Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qao QGE Qb4 Qac Qae QQt QhZ.
Import QF4 Qc4 Qet Qb1 Qku Qaz QeI QfU Qa5 Q0G QN QT.
Import QuK QoI Qsp QMj Qi8 QcC QEO QlZ Qta Qdz Qa0 Qkv Qcz Qtr QG Qbu QaP Qau Qbx QdW.
Import finite_map.
Import string.
Import mlstring.
Import QFG QaY Qbg Qav Qak.
Import QMa Qku QaX Qg5.
Import QvI QbA Qm9 QbY.
Import Qag Qcc QLg.
Import QoC QbW QbK QbH Qam Qa2 Qa3 Qaz QaD Qae QZ QaJ Qar QagD QfU QU QJ Qau QdK QeT Qdg.
Import alignment.
Import Qauj Q0H QNq QaH.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma reusable_group_with_gap {F}(s:state 64 F) hp owns(G:word 64->N->Prop) rows:
reusable_instance_group s hp(fun b n=>owns b n \/G b n)rows <->reusable_instance_group s hp owns rows /\(forall r,List.In r rows ->apart_from G r).
Proof.
split.
- intros(Items & Pairs);split;[split;[|exact Pairs]|].
+ intros r In;destruct(Items r In)as(Ready & A);split;[exact Ready|intros b n c k O S;exact(A b n c k(or_introl O)S)].
+ intros r In b n c k Gb S;exact(proj2(Items r In) b n c k(or_intror Gb)S).
- intros((Items & Pairs) & Gap);split;[|exact Pairs].
intros r In;destruct(Items r In)as(Ready & A);split;[exact Ready|].
intros b n c k[O|Gb]S;[exact(A b n c k O S)|exact(Gap r In b n c k Gb S)].
Qed.

 
Theorem reusable_insert_keeps_gap {F}(s t:state 64 F)hp owns(G:word 64->N->Prop) r rows key value ret:
instance_ready s hp r ->reusable_instance_group s hp owns(r::rows) ->(forall q,List.In q(r::rows) ->apart_from G q) ->
(forall q,List.In q rows ->table_address r<>table_address q) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->(forall b n,G b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall cell,query_words key(table_bytes r)cell ->exists b n,other_segments owns rows b n /\contained_word b n cell) ->
w2n key+table_bytes r<=dimword 64 ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
(replace_arrays r new=r \/w2n hp<=w2n(array_keys new)) /\instance_ready t stop(replace_arrays r new) /\
reusable_instance_group t stop owns(replace_arrays r new::rows) /\(forall q,List.In q(replace_arrays r new::rows) ->apart_from G q) /\
forall b n a,other_segments owns rows b n ->contained_word b n a ->memory t a=memory s a.
Proof.
intros Ready Grp Gap Different Bounds GBounds Query Fit H Ah Hi M T K V Run.
set(owns':=fun b n=>owns b n \/G b n).
assert(Grp':reusable_instance_group s hp owns'(r::rows))by exact(proj2(reusable_group_with_gap s hp owns G _)(conj Grp Gap)).
assert(Bounds':forall b n,owns' b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp)by(intros b n[O|Gb];[exact(Bounds b n O)|exact(GBounds b n Gb)]).
assert(Query':forall cell,query_words key(table_bytes r)cell ->exists b n,other_segments owns' rows b n /\contained_word b n cell).
{ intros cell Q;destruct(Query cell Q)as(b & n & Os & C);exists b,n;split;[destruct Os as[O|(q & In & S)];[left;exact(or_introl O)|right;exists q;auto]|exact C]. }
destruct(insert_block_row_with_reusable_peers s t hp owns' r rows key value ret Ready Grp' Different Bounds' Query' Fit H Ah Hi M T K V Run)
as(stop & new & Ht & At & Range & Origin & Rd & Grp2 & Frame).
destruct(proj1(reusable_group_with_gap t stop owns G _)Grp2)as(G1 & G2).
exists stop,new;split;[exact Ht|split;[exact At|split;[exact Range|split;[exact Origin|split;[exact Rd|split;[exact G1|split;[exact G2|]]]]]]].
intros b n a Os C;apply(Frame b n a);[destruct Os as[O|(q & In & S)];[left;exact(or_introl O)|right;exists q;auto]|exact C].
Qed.

 
Theorem union_keeps_gap {F}(initial start t:state 64 F)hp owns(G:word 64->N->Prop) dst rows src rv:
mapped initial ->reached QG.entry_call initial(function_body guestFn_htab_union_into)start ->
has_word start(strlit "src")(table_address src) ->has_word start(strlit "dst")(table_address dst) ->
List.In src rows ->table_bytes src=table_bytes dst ->(forall q,List.In q rows ->table_address dst<>table_address q) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->(forall b n,G b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
heap_ptr_at start hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->instance_ready start hp dst ->
reusable_instance_group start hp owns(dst::rows) ->(forall q,List.In q(dst::rows) ->apart_from G q) ->
evaluate(function_body guestFn_htab_union_into,start)=(Some(panSem.Return rv),t) ->
exists h a,heap_ptr_at t h /\aligned 3 h /\w2n hp<=w2n h<=w2n heap_limit /\
(replace_arrays dst a=dst \/w2n hp<=w2n(array_keys a)) /\instance_ready t h(replace_arrays dst a) /\
reusable_instance_group t h owns(replace_arrays dst a::rows) /\(forall q,List.In q(replace_arrays dst a::rows) ->apart_from G q) /\
forall b n x,other_segments owns rows b n ->contained_word b n x ->memory t x=memory start x.
Proof.
intros M Root Src Dst Peer Width Unique Bounds GBounds H Ah Hi Ready Grp Gap Run.
set(owns':=fun b n=>owns b n \/G b n).
assert(Bounds':forall b n,owns' b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp)by(intros b n[O|Gb];[exact(Bounds b n O)|exact(GBounds b n Gb)]).
destruct(block_union_returns initial start hp owns' dst rows src M Root Src Dst Peer Width Unique Bounds' t rv H Ah Hi Ready
(proj2(reusable_group_with_gap start hp owns G _)(conj Grp Gap)) Run)
as(h & a & Ht & At & Range & Origin & Rd & Grp2 & Frame).
destruct(proj1(reusable_group_with_gap t h owns G _)Grp2)as(G1 & G2).
exists h,a;split;[exact Ht|split;[exact At|split;[exact Range|split;[exact Origin|split;[exact Rd|split;[exact G1|split;[exact G2|]]]]]]].
intros b n x Os C;apply(Frame b n x);[destruct Os as[O|(q & In & S)];[left;exact(or_introl O)|right;exists q;auto]|exact C].
Qed.

 
Theorem rows_from_reusable_group {F}(s0 t:state 64 F) stop owns bs arr items members:
let G:=fun(b:word 64)(n:N)=>b=block_key_address bs /\n=receipt_region_size(block_key_address bs)arr in
(forall spec,List.In spec(block_rows++[account_index_table]) ->gas_cell t bs(record_offset spec)=gas_cell s0 bs(record_offset spec)) ->
List.Forall2(represents_block_row s0 bs)(block_rows++[account_index_table])items ->
(forall i,List.In i items ->exists m,List.In m members /\table_address m=table_address i) ->
reusable_instance_group t stop owns members ->(forall q,List.In q members ->apart_from G q) ->
rows_at_base t bs arr.
Proof.
intros G Same Bind0 Cover Grp Gap hp' xs BindT ReadyT q Inq c k Seg.
destruct(aligned_rows s0 t bs _ xs items Same BindT Bind0 q Inq)as(i & Ii & Ai).
destruct(Cover i Ii)as(m & Im & Am).
assert(Eq:q=m).
{ apply(reusable_address_unique t hp' stop q m(fresh_instance_is_reusable t hp' q(ReadyT q Inq))(proj1(proj1 Grp m Im)));congruence. }
subst q;exact(Gap m Im _ _ c k(conj eq_refl eq_refl)Seg).
Qed.

Import Qbp QLg QoC.



 



 
End QaSN.

Module QqH.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qoh QkP QagD Qm9 QJW QbZ Qml Qam Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qao QGE Qb4 Qac Qae QQt QhZ.
Import QF4 Qc4 Qet Qb1 Qku Qaz QeI QfU Qa5 Q0G QN QT.
Import QuK QoI Qsp QMj Qi8 QcC QEO QlZ Qta Qdz Qa0 Qkv Qcz Qtr QG Qbu QaP Qau Qbx QdW.
Import finite_map.
Import string.
Import mlstring.
Import QFG QaY Qbg Qav Qak.
Import QMa Qku QaX Qg5.
Import QvI QbA Qm9 QbY.
Import Qag Qcc QLg.
Import QoC QbW QbK QbH Qam Qa2 Qa3 Qaz QaD Qae QZ QaJ Qar QagD QfU QU QJ Qau QdK QeT Qdg.
Import alignment.
Import Qauj Q0H QNq QaH.
Import Qbp QLg QoC.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI.
Import QJ Qaf Qbs Qch Qjc QbA Qf0 Qai QbN QG.
Import Qgc QfE QbY.
Import Qaa QjC Qj9 Qka QhE QcO Qcf QcE QcS Qad.
Import QjE Qg4 Qib Qac.
Import QcF Qfp QhO QaN.
Import Qg3 Qe7 QeN.
Import alignment.
Import Qkb Qg2 QdS.
Import QjQ.
Import Qke Qeb Qgf.
Import QiK.
Import Qkg Qkh.
Import QY QaD.

Import Qbx Qg4 QaZ.
Import Qlk Qam QbH QqN.
Import Qqh.
Import QQi QPZ QaRv QjN Qib QiS Qh9 Qaj Qe6.
Import QRr.
Import QaSN Qnn Qbe QuF QCM QaR Qah Qbb Qdd Qauj Qbj QaX Qar Qa3 QaJ Qa0 QJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).

Definition merge_gap(bs arr:word 64)(b:word 64)(n:N):Prop:=b=block_key_address bs /\ n=receipt_region_size(block_key_address bs)arr.
Definition ts_keepers f:=negb(existsb(fun k=>bool_decide(f=strlit k))["state_init";"state_fresh_tx";"process_unchecked_system_transaction";
"process_checked_system_transaction";"process_transaction";"process_withdrawals";"execute_block";
"process_general_purpose_requests";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"main"]).
Example union_keeps_records:
forallb(Qah.entry_ok(strlit "ts")ts_keepers)(functions guestAst)=true /\
keeps_key(strlit "ts")ts_keepers union_body=true /\keeps_key(strlit "bs")after_init_name union_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma tx_record_offsets spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof. intros H;repeat(destruct H as[<-|H];[vm_compute;intro X;discriminate X|]);destruct H. Qed.

 
Definition top_state {F}(s:state 64 F) hp owns bs ts arr old others:=
heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\
(forall spec,List.In spec tx_rows ->exists q,List.In q others /\represents_block_row s ts spec q) /\
(forall r,List.In r old ->instance_ready s hp r) /\
reusable_instance_group s hp owns(old++others) /\List.NoDup(map table_address(old++others)) /\
(forall q,List.In q(old++others) ->apart_from(merge_gap bs arr)q) /\
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) /\
88<=w2n(block_key_address bs) /\w2n(block_key_address bs)+24<=w2n arr+128 /\w2n arr+128<=w2n hp /\
owns bs 80 /\owns ts 72.

Definition same_shape(x y:table_instance):=Qar.table_address x=Qar.table_address y /\table_bytes x=table_bytes y /\Qar.table_stride x=Qar.table_stride y.
Lemma shape_rows {F}(s t:state 64 F) base specs xs ys:
(forall spec,List.In spec specs ->memaddrs t(base+n2w(record_offset spec))%w=memaddrs s(base+n2w(record_offset spec))%w /\
gas_cell t base(record_offset spec)=gas_cell s base(record_offset spec)) ->
List.Forall2(represents_block_row s base)specs xs ->List.Forall2 same_shape xs ys ->List.Forall2(represents_block_row t base)specs ys.
Proof.
intros Same X;revert ys Same;induction X as[|spec x specs' xs' Rx X IH];intros ys Same Y;inversion Y as[|x' y xs'' ys' Sh Y' E1 E2];subst;constructor.
- destruct(Same spec(or_introl eq_refl))as(D & G);destruct Rx as((Dx & Gx) & Bx & Sx);destruct Sh as(A & B & C).
split;[split;[rewrite D;exact Dx|rewrite G,<-A;exact Gx]|split;[rewrite <-B;exact Bx|rewrite <-C;exact Sx]].
- exact(IH ys'(fun sp I=>Same sp(or_intror I))Y').
Qed.
Lemma same_shape_refl l:List.Forall2 same_shape l l.
Proof. induction l;constructor;[repeat split|exact IHl]. Qed.

Theorem top_union_step {F}(initial s t:state 64 F) hp owns bs ts arr old others off bspec tspec:
mapped initial ->reached QG.entry_call initial(direct_union off)s ->
List.In bspec(block_rows++[account_index_table]) ->record_offset bspec=off ->
List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->
top_state s hp owns bs ts arr old others ->evaluate(direct_union off,s)=(None,t) ->
exists h old',w2n hp<=w2n h /\top_state t h owns bs ts arr old' others.
Proof.
intros M At Ib Ob It Ot Wd(H & Ah & Hi & Bs & Ts & Bind & TxB & ReadyOld & Grp & ND & Gap & Bounds & KL & KR & Top & OB & OT) Run.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(row_binding_member s bs _ old bspec Bind Ib)as(pre & dst & post & -> & Rd).
destruct(TxB tspec It)as(src & Isrc & Rs).
pose proof Rd as((Dd & Sd) & Bd & Std);pose proof Rs as((Ds & Ss) & Bsr & Sts).
rewrite Ob in Sd,Dd;rewrite Ot in Ss,Ds.
destruct(direct_union_return s t off bs ts(table_address src)(table_address dst)C Bs Ts(conj Dd Sd)(conj Ds Ss)Run)
as(en & fin & ret & Edge & Dst & Src & Fen & Eu & Ft).
assert(Root:reached QG.entry_call initial union_body en)by(eapply reached_child;[exact At|exact Edge]).
set(rows:=pre++post++others).
assert(InEq:forall x,List.In x((pre++dst::post)++others) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Fen;exact H).
assert(ReadyDst:instance_ready en hp dst).
{ change(instance_ready(state_frame en)hp dst);rewrite Fen;apply ReadyOld;apply List.in_or_app;right;left;reflexivity. }
assert(GrpE:reusable_instance_group en hp owns(dst::rows)).
{ apply(reusable_rows_same_frame s en hp owns _ Fen);exact(group_same s hp owns _ _ InEq Grp). }
assert(GapE:forall q,List.In q(dst::rows) ->apart_from(merge_gap bs arr)q)by(intros q I;apply Gap;apply InEq;exact I).
assert(Peer:List.In src rows)by(unfold rows;rewrite !List.in_app_iff;tauto).
assert(Width:table_bytes src=table_bytes dst)by(rewrite Bsr,Bd;exact Wd).
assert(Unique:forall q,List.In q rows ->table_address dst<>table_address q).
{ intros q I E.
rewrite <-List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.map_app in *;exact I. }
assert(GB:forall b n,merge_gap bs arr b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n(-> & ->);unfold receipt_region_size;lia. }
destruct(union_keeps_gap initial en fin hp owns(merge_gap bs arr)dst rows src ret M Root Src Dst Peer Width Unique Bounds GB Hen Ah Hi ReadyDst GrpE GapE Eu)
as(h & a & Hf & Af & Range & _ & ReadyNew & Grp2 & Gap2 & Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(DomR & _ & ByteR & _).
assert(MemT:forall x,memory t x=memory fin x)by(intros x;exact(f_equal(fun st=>memory st x)Ft)).
assert(MemE:forall x,memory en x=memory s x)by(intros x;exact(f_equal(fun st=>memory st x)Fen)).
assert(Keep:forall b n x,other_segments owns rows b n ->contained_word b n x ->memory t x=memory s x).
{ intros b n x O W;rewrite MemT,(Frame b n x O W);exact(MemE x). }
assert(Slot:forall base len off',owns base len ->w2n base+len<=dimword 64 ->off'+8<=len ->memory t(base+n2w off')%w=memory s(base+n2w off')%w).
{ intros base len off' O Fit Small;apply(Keep base len);[left;exact O|].
destruct(Bounds base len O)as(Lo & _ & Up).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(BsT:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(state_frame t))(strlit "bs")=Some(ValWord bs));rewrite Ft.
change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs)).
rewrite(run_keeps_key _ _ (proj1 block_pointer_after_init)(union_body,en)(eq_trans(path_code _ _ (proj1 M) _ _ Root)eq_refl)(proj2(proj2 union_keeps_records))_ _ Eu).
change(FLOOKUP(globals(state_frame en))(strlit "bs")=Some(ValWord bs));rewrite Fen;exact Bs. }
assert(TsT:FLOOKUP(globals t)(strlit "ts")=Some(ValWord ts)).
{ change(FLOOKUP(globals(state_frame t))(strlit "ts")=Some(ValWord ts));rewrite Ft.
change(FLOOKUP(globals fin)(strlit "ts")=Some(ValWord ts)).
rewrite(run_keeps_key _ _ (proj1 union_keeps_records)(union_body,en)(path_code _ _ (proj1 M) _ _ Root)(proj1(proj2 union_keeps_records))_ _ Eu).
change(FLOOKUP(globals(state_frame en))(strlit "ts")=Some(ValWord ts));rewrite Fen;exact Ts. }
set(old':=pre++replace_arrays dst a::post).
assert(InEq2:forall x,List.In x(replace_arrays dst a::rows) <->List.In x(old'++others)).
{ intros x;unfold rows,old';rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(HT:heap_ptr_at t h)by(change(heap_ptr_at(state_frame t)h);rewrite Ft;exact Hf).
exists h,old';split;[lia|].
split;[exact HT|split;[exact Af|split;[exact(proj2 Range)|split;[exact BsT|split;[exact TsT|split]]]]].
{ apply(shape_rows s t bs _ (pre++dst::post) old');[|exact Bind|].
- intros spec I;split;[rewrite DomR;reflexivity|].
unfold gas_cell;apply(Slot bs 80);[exact OB|destruct(Bounds bs 80 OB);pose proof(w2n_lt hp);lia|exact(block_record_offsets spec I)].
- unfold old';apply List.Forall2_app;[apply same_shape_refl|constructor;[repeat split|apply same_shape_refl]]. }
split.
{ intros spec I;destruct(TxB spec I)as(q & Iq & ((Dq & Gq) & Bq & Sq)).
exists q;split;[exact Iq|split;[split|split;[exact Bq|exact Sq]]].
- rewrite DomR;exact Dq.
- unfold gas_cell in *;rewrite(Slot ts 72);[exact Gq|exact OT|destruct(Bounds ts 72 OT);pose proof(w2n_lt hp);lia|exact(tx_record_offsets spec I)]. }
split.
{ intros r I;unfold old' in I;apply List.in_app_or in I;destruct I as[I|[<-|I]].
2:{ change(instance_ready(state_frame t)h(replace_arrays dst a));rewrite Ft;exact ReadyNew. }
all:assert(Rr:instance_ready s hp r)by(apply ReadyOld;rewrite List.in_app_iff;cbn[List.In];tauto).
all:destruct Rr as(Base & W & Wide & Cont);split;[exact Base|split;[exact W|split;[exact Wide|]]].
all:apply(table_contents_frame s t hp h _ _ _(table_lanes r)_ Cont(proj1 Range)W eq_refl DomR ByteR).
all:intros b n x Seg Cw;apply(Keep b n x);[right;exists r;split;[unfold rows;rewrite !List.in_app_iff;tauto|exact Seg]|exact Cw]. }
split;[apply(group_same t h owns _ _ InEq2);exact(reusable_rows_same_frame fin t h owns _ Ft Grp2)|].
split.
{ unfold old';rewrite !List.map_app;cbn[List.map];rewrite !List.map_app in ND;cbn[List.map]in ND;exact ND. }
split;[intros q I;apply Gap2;apply InEq2;exact I|].
split;[intros b n O;destruct(Bounds b n O);lia|].
repeat split;try assumption;lia.
Qed.

Definition five_unions:=[seq_second;seq_second;seq_second;seq_second;seq_second].

Lemma union_entry {F}(initial s u:state 64 F) off tail(r:prog 64):
reached QG.entry_call initial(Seq(direct_union off)tail)s ->child_run(Seq(direct_union off)tail)s r u ->
r=tail ->tail<>direct_union off ->reached QG.entry_call initial(direct_union off)s /\evaluate(direct_union off,s)=(None,u).
Proof.
intros At E -> Ne;split;[eapply reached_child;[exact At|apply seq_left_run]|].
inversion E;subst;first[assumption|exfalso;apply Ne;congruence|exfalso;apply Ne;reflexivity].
Qed.

 
Theorem top_unions {F}(initial x y:state 64 F) hp owns bs ts arr old others:
mapped initial ->reached QG.entry_call initial(function_body guestFn_merge_tx_into_block)x ->
follows_route five_unions(function_body guestFn_merge_tx_into_block)x after_direct_unions y ->
top_state x hp owns bs ts arr old others ->
exists h old',w2n hp<=w2n h /\top_state y h owns bs ts arr old' others.
Proof.
intros M At Route T0.
rewrite installed_union_order in At,Route;cbn[fold_right direct_union_order]in At,Route.
destruct Route as(q1 & u1 & D1 & E1 & q2 & u2 & D2 & E2 & q3 & u3 & D3 & E3 & q4 & u4 & D4 & E4 & q5 & u5 & D5 & E5 & Q & <-).
cbn[descend]in D1;injection D1 as <-.
destruct(union_entry initial x u1 24 _ _ At E1 eq_refl ltac:(vm_compute;discriminate))as(A1 & R1).
destruct(top_union_step initial x u1 hp owns bs ts arr old others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32)
M A1 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl T0 R1)as(h1 & o1 & L1 & T1).
pose proof(reached_child _ _ _ _ _ _ At E1)as At1.
cbn[descend]in D2;injection D2 as <-.
destruct(union_entry initial u1 u2 8 _ _ At1 E2 eq_refl ltac:(vm_compute;discriminate))as(A2 & R2).
destruct(top_union_step initial u1 u2 h1 owns bs ts arr o1 others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32)
M A2 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl T1 R2)as(h2 & o2 & L2 & T2).
pose proof(reached_child _ _ _ _ _ _ At1 E2)as At2.
cbn[descend]in D3;injection D3 as <-.
destruct(union_entry initial u2 u3 40 _ _ At2 E3 eq_refl ltac:(vm_compute;discriminate))as(A3 & R3).
destruct(top_union_step initial u2 u3 h2 owns bs ts arr o2 others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8)
M A3 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl T2 R3)as(h3 & o3 & L3 & T3).
pose proof(reached_child _ _ _ _ _ _ At2 E3)as At3.
cbn[descend]in D4;injection D4 as <-.
destruct(union_entry initial u3 u4 16 _ _ At3 E4 eq_refl ltac:(vm_compute;discriminate))as(A4 & R4).
destruct(top_union_step initial u3 u4 h3 owns bs ts arr o3 others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32)
M A4 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl T3 R4)as(h4 & o4 & L4 & T4).
pose proof(reached_child _ _ _ _ _ _ At3 E4)as At4.
cbn[descend]in D5;injection D5 as <-.
destruct(union_entry initial u4 u5 48 _ _ At4 E5 eq_refl ltac:(vm_compute;discriminate))as(A5 & R5).
destruct(top_union_step initial u4 u5 h4 owns bs ts arr o4 others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8)
M A5 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl T4 R5)as(h5 & o5 & L5 & T5).
exists h5,o5;split;[lia|exact T5].
Qed.

Import QdK QsH QaA QaB QeT Qac Qcs.
 
Definition dec_body(p:prog 64):prog 64:=match p with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition storage_seq:=dec_body(dec_body(dec_body(dec_body after_direct_unions))).
Definition storage_loop:prog 64:=match storage_seq with Seq w _=>w|_=>panLang.Skip end.
Definition storage_exit:prog 64:=match storage_seq with Seq _ r=>r|_=>panLang.Skip end.
Definition storage_body:prog 64:=match storage_loop with While _ b=>b|_=>panLang.Skip end.
Definition storage_guard:exp 64:=match storage_loop with While g _=>g|_=>panLang.Const(n2w 0) end.
Example storage_shapes:
(exists k e q,after_direct_unions=Dec k One e q /\(exists k2 e2 q2,q=Dec k2 One e2 q2 /\(exists k3 e3 q3,q2=Dec k3 One e3 q3 /\
(exists k4 e4,q3=Dec k4 One e4 storage_seq)))) /\
storage_seq=Seq storage_loop storage_exit /\storage_loop=While storage_guard storage_body /\
storage_exit=panLang.Return(panLang.Const(n2w 0)).
Proof. vm_compute;repeat split;repeat eexists;reflexivity. Qed.

 
Theorem storage_loop_frame {F}(root:prog 64)(start y z:state 64 F)(P:state 64 F->Prop) ret:
code start=guest_table ->reached root start after_direct_unions y ->
normal_frame root start P storage_body ->P(state_frame y) ->
evaluate(after_direct_unions,y)=(Some(panSem.Return ret),z) ->P(state_frame z).
Proof.
intros C R Body Py Run.
destruct storage_shapes as((k1 & e1 & q1 & S1 & k2 & e2 & q2 & S2 & k3 & e3 & q3 & S3 & k4 & e4 & S4) & Sq & Sl & Se).
rewrite S1 in R,Run.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R Run)as(v1 & l1 & _ & _ & R1 & E1 & ->).
rewrite S2 in R1,E1.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R1 E1)as(v2 & l2 & _ & _ & R2 & E2 & ->).
rewrite S3 in R2,E2.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R2 E2)as(v3 & l3 & _ & _ & R3 & E3 & ->).
rewrite S4 in R3,E3.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R3 E3)as(v4 & l4 & _ & _ & R4 & E4 & ->).
rewrite Sq in R4,E4.
assert(RL:reached root start storage_loop(set_var k4 v4(set_var k3 v3(set_var k2 v2(set_var k1 v1 y)))))
by(eapply reached_child;[exact R4|apply seq_left_run]).
pose proof(normal_frame_loop root start P storage_guard storage_body Body)as LoopFrame;rewrite <-Sl in LoopFrame.
rewrite evaluate_eqn in E4;cbn[evaluate_body]in E4;rewrite fix_clock_evaluate in E4.
destruct(evaluate(storage_loop,set_var k4 v4(set_var k3 v3(set_var k2 v2(set_var k1 v1 y)))))as[[out|]u]eqn:Loop.
- injection E4 as -> <-.
change(P(state_frame u));exact(LoopFrame _ _ _ RL Loop Logic.I Py).
- pose proof(LoopFrame _ _ _ RL Loop Logic.I Py)as Pu.
rewrite Se in E4;rewrite evaluate_eqn in E4;cbn[evaluate_body eval]in E4;injection E4 as _ <-.
exact Pu.
Qed.

Import QqN QbJ.
 
Definition member_value(others:list table_instance)(v:word 64):=exists q,List.In q others /\Qar.table_address q=v.
Definition storage_inv {F} owns bs ts arr(s:state 64 F):=exists h old others,top_state s h owns bs ts arr old others /\
(exists bouter,gas_cell s bs 32=panSem.Word bouter /\outer_values s bouter(member_value others)) /\
(exists outer,gas_cell s ts 32=panSem.Word outer /\outer_values s outer(member_value others)).

 
Definition storage_frame_inv {F} owns bs ts arr(s:state 64 F):=exists x,state_frame x=state_frame s /\storage_inv owns bs ts arr x.

Lemma top_state_rows {F}(s:state 64 F) h owns bs ts arr old others:
top_state s h owns bs ts arr old others ->rows_at_base s bs arr.
Proof.
intros(_ & _ & _ & _ & _ & Bind & _ & _ & Grp & _ & Gap & _).
apply(rows_from_reusable_group s s h owns bs arr old(old++others)(fun _ _=>eq_refl)Bind).
- intros i I;exists i;split;[apply List.in_or_app;left;exact I|reflexivity].
- exact Grp.
- exact Gap.
Qed.

 
Theorem merge_rows {F}(initial x y z:state 64 F) hp owns bs ts arr old others ret:
mapped initial ->reached QG.entry_call initial(function_body guestFn_merge_tx_into_block)x ->
follows_route five_unions(function_body guestFn_merge_tx_into_block)x after_direct_unions y ->
top_state x hp owns bs ts arr old others ->
(forall h old' others',top_state y h owns bs ts arr old' others' ->
(exists bouter,gas_cell y bs 32=panSem.Word bouter /\outer_values y bouter(member_value others')) /\
(exists outer,gas_cell y ts 32=panSem.Word outer /\outer_values y outer(member_value others'))) ->
normal_frame(function_body guestFn_merge_tx_into_block)x(storage_frame_inv owns bs ts arr)storage_body ->
evaluate(after_direct_unions,y)=(Some(panSem.Return ret),z) ->rows_at_base z bs arr.
Proof.
intros M At Route T0 Seed Iter Run.
destruct(top_unions initial x y hp owns bs ts arr old others M At Route T0)as(h & old' & _ & Ty).
assert(Iy:storage_frame_inv owns bs ts arr(state_frame y)).
{ exists y;split;[reflexivity|exists h,old',others;split;[exact Ty|exact(Seed h old' others Ty)]]. }
pose proof(storage_loop_frame _ x y z _ ret(path_code _ _ (proj1 M) _ _ At)(route_reaches _ _ _ _ _ Route)Iter Iy Run)as(w & Fw & h' & o & ot & Tw & _).
apply(represented_rows_frame w z bs _ (eq_sym Fw)).
exact(top_state_rows w h' owns bs ts arr o ot Tw).
Qed.
End QqH.

Module Qatg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import QajB Qam QaD Qad QZ Qar QaG QbA QbY QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QaqO QanD Q94 Qao8 QRb Qam0 Qao7 Qdu Qcw Qd7 QTE QbH QEm Qakg QyI QaiZ Qaba Qh2 Qrm Qdg.
Open Scope N_scope.
Import QatM QaQ QuW QaR Qa2 QaJ Qbe QaD QdH Qas QaiY Qdu Qbj Qa3 QaH QcQ Qk8 Qd7 QbK QY QbW Qbd.
Import Qat2 Qarg QarH QIF Qid.
Import QPr Qaux Qfm.
Theorem scan_vector_word_frame {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf pivot dir msg fence first floor owns packet bytes
f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start system_incorporate_call en ->
List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b account_scan_body x ->reached account_scan_body x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
runtime_tables_owning u bs tx msg fence first owns ->runtime_catalog_apart_from_packet u bs pl rows n bo arr tx log buf pivot dir floor packet bytes ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
scan_table_descriptor_words x u tx ->
(forall cell,104<=w2n cell ->w2n cell+8<=floor ->memory z cell=memory u cell) /\ scan_table_descriptor_words u z tx.
Proof.
intros M Base Root Target Look Build Scan At Run Tables Cat Rx Capture Retained.
assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"])).
{ change(List.In f(map fst account_vector_targets));apply in_map_iff;exists(f,cmd);auto. }
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
assert(Operand:forall key,has_word u(strlit "addr")key ->exists r h,owned_query 20 (instance_segments r) key /\reusable_instance_ready u h r /\gas_cell u tx 16=Word(table_address r)).
{ intros key K;destruct(account_scan_reusable_key start x u f cmd key bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (proj1 M)
(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan)) Target At K Capture Rx)as(h & r & Ptr & Row & Field & Width & Words).
destruct(scan_table_descriptor_retains_row x u bs tx msg fence first owns Tables Retained h r Ptr Row Field Width)as(top & Now & Slot);exists r,top;auto.
}
assert(Keep:forall cell,((104<=w2n cell /\w2n cell+8<=floor) \/account_header_field u tx cell) ->memory z cell=memory u cell).
{ intros cell Choice;refine(growing_vector_input_word start en b u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs cmd ls rt rv M Base Root Names Look Build Here Run Tables _ Operand).
destruct Choice as[(Low & End)|Header];[exact(packet_catalog_at_earlier_word u bs pl rows n bo arr tx log buf pivot dir floor packet bytes cell Cat Low End)|exact(packet_catalog_for_account_header u bs pl rows n bo arr tx log buf pivot dir floor packet bytes cell Cat Header)]. }
split;[intros cell Low End;apply Keep;auto|split].
- unfold gas_cell;apply Keep;right;left;reflexivity.
- intros aw off0 off Occ;unfold gas_cell;apply Keep;right;right;exists aw,off;auto.
Qed.
End Qatg.

Module Qatv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import QajB Qam QaD Qad QZ Qar QaG QbA QbY QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QaqO QanD Q94 Qao8 QRb Qam0 Qao7 Qdu Qcw Qd7 QTE QbH QEm Qakg QyI QaiZ Qaba Qh2 Qrm Qdg.
Open Scope N_scope.
Import QatM QaQ QuW QaR Qa2 QaJ Qbe QaD QdH Qas QaiY Qdu Qbj Qa3 QaH QcQ Qk8 Qd7 QbK QY QbW Qbd.
Import Qnz QPr Qat2 Qarg.
Import Qaux Qap0 QIF QfF QiB Q94.
Import QgX QF9 Qaso Qao9 Qid Qby QarH Qah Qho Qds.
Import Qn6 QawK Qaw QiP.
Import QdI QMS Qatg Qaxu Qkj QgS Qa9 QdK QeT.
Definition account_scan_remaining_calls:=map strlit["idx_start_account";"get_code"].
Definition account_scan_writer f:=listed_builder_call account_scan_remaining_calls f || listed_builder_call(map fst account_vector_targets) f.
Example checked_account_scan_writers:checked_frame_control(fun _=>false)(fun f=>listed_builder_call scan_readers f ||account_scan_writer f)account_scan_body=true.
Proof. vm_compute;reflexivity. Qed.
End Qatv.

Module QaFD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import QajB Qam QaD Qad QZ Qar QaG QbA QbY QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QaqO QanD Q94 Qao8 QRb Qam0 Qao7 Qdu Qcw Qd7 QTE QbH QEm Qakg QyI QaiZ Qaba Qh2 Qrm Qdg.
Open Scope N_scope.
Import QatM QaQ QuW QaR Qa2 QaJ Qbe QaD QdH Qas QaiY Qbj Qa3 QaH QcQ Qk8 Qd7 QbK QY QbW Qbd.
Import Qat2 Qarg QarH QIF Qid.
Import QPr Qaux Qfm.
Import Qep QaaV QdI Qn6 Qao9 Qby Qaso Qah Qho QgX QkL Qdu.
Theorem scan_vector_index_separation {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf pivot dir msg fence first floor owns packet bytes
f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start system_incorporate_call en ->
List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b account_scan_body x ->reached account_scan_body x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
registered_scan_tables u bs pl rows n bo arr tx log buf pivot dir floor packet bytes msg fence first owns ->index_message_separation u msg ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
scan_table_descriptor_words x u tx ->
index_message_separation z msg.
Proof.
intros M Base Root Target Look Build Scan At Run Init Stable Rx Capture Retained.
pose proof(proj1 Init)as Tables.
assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"])).
{ change(List.In f(map fst account_vector_targets));apply in_map_iff;exists(f,cmd);auto. }
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
assert(Operand:forall key,has_word u(strlit "addr")key ->exists r h,owned_query 20 (instance_segments r) key /\reusable_instance_ready u h r /\gas_cell u tx 16=Word(table_address r)).
{ intros key K;destruct(account_scan_reusable_key start x u f cmd key bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (proj1 M)
(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan)) Target At K Capture Rx)as(h & r & Ptr & Row & Field & Width & Words).
destruct(scan_table_descriptor_retains_row x u bs tx msg fence first owns Tables Retained h r Ptr Row Field Width)as(top & Now & Slot);exists r,top;auto.
}
destruct Init as(_ & hp & parts & records & zones & old & fresh & index & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX).
destruct Tables as(h & os & fs & ws & Ph & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & More).
unfold heap_ptr_at in H,Ph;rewrite H in Ph;injection Ph as <-.
pose proof(scan_catalog_key_operand u tx hp old fresh _ parts records zones Tr G Sep Operand)as Addr.
destruct(vector_directory_and_protected_words start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(lia) Addr)
as(top & more & rs & zs & Grow & Step & End & Keep).
assert(Key:keeps_key (builder_index_name false)vector_index_family cmd=true).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look (function_body guestFn_add_balance_change)|lookup_merge_table_body Look (function_body guestFn_add_nonce_change)|lookup_merge_table_body Look (function_body guestFn_add_code_change)|lookup_merge_table_body Look (function_body guestFn_bal_remove_change)];reflexivity. }
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ Build Here)))as Code.
assert(R:forall q,List.In q ws ->reusable_instance_ready u hp q)by(intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _ (or_intror I))))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(index_separation_memory_frame u z msg hp top index ws Stable H ltac:(lia)(proj1 Grow) Name (run_keeps_key _ _ vector_index_closed (cmd,u) Code Key _ _ Run) Ready Warm R Dom Byte _ _ _).
- intros a C;exact(Keep msg 176 a(proj1 Heat)C).
- intros p k a Seg C;exact(Keep p k a(Safe p k Seg)C).
- intros r I p k a Seg C;exact(Keep p k a(catalog_bound_warm_rows u hp parts records zones msg Heat ws Warm R r I p k Seg)C).
Qed.
End QaFD.

Module Q1p.
Import Qas.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import QCf QbW Qby QiM.
Import QgA Qvc.
Import QadJ QdI QaQ Qaw QaH Qas Qbl QnR QnW Qn6.
Import Qbi Qbe QanE Qrm QG QPr QZ Qac Qab.
Import Qdh QkL Qep Qah QHK.
Local Abbreviation allocation:=(index_record_alloc false).
Import QaAN Q8A Qjd.
Import Qep.
Lemma index_separation_same_frame {F}(s t:state 64 F)msg:
state_frame t=state_frame s ->index_message_separation s msg ->index_message_separation t msg.
Proof.
intros Frame S hp ix H N R b k Seg.
assert(To:forall h r,instance_ready t h r ->instance_ready s h r).
{ intros h r (L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame t s h h _ _ _ (table_lanes r)_ Live(N.le_refl _) W eq_refl _ _ _);
[exact(f_equal (@memaddrs 64 F)(eq_sym Frame))|exact(f_equal (@be 64 F)(eq_sym Frame))|intros;exact(f_equal(fun z=>memory z _)(eq_sym Frame))]. }
assert(B:heap_ptr_at s hp)by(change(heap_ptr_at(state_frame s)hp);rewrite <-Frame;exact H).
assert(G:FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)))by(change(FLOOKUP(globals(state_frame s))(builder_index_name false)=Some(ValWord(table_address ix)));rewrite <-Frame;exact N).
destruct(S hp ix B G (To _ _ R) b k Seg)as(M & A);split;[exact M|].
intros warm r p len Bind I (L & W & Wide & Live) Piece.
apply(A warm r p len);[|exact I| |exact Piece].
- change(List.Forall2(represents_block_row(state_frame s)msg)message_access_rows warm);rewrite <-Frame;exact Bind.
- split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(reusable_contents_frame t s hp hp _ _ _ (table_lanes r)_ Live(N.le_refl _) W eq_refl _ _ _);
[exact(f_equal (@memaddrs 64 F)(eq_sym Frame))|exact(f_equal (@be 64 F)(eq_sym Frame))|intros;exact(f_equal(fun z=>memory z _)(eq_sym Frame))].
Qed.
End Q1p.

Module Qhy.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz QbZ Qb2 QdY QY Qap.
Open Scope N_scope.

Import alignment.
Import QdH QbI Qd7 QgA QbW QbK Qar Qbj Qa2 QjV Qho Qbd QaR Qdu QiB QdC QbT Qlg QiM Qam Qd3 Qad.
Import QaH QrN Qaw.
Import QaJ Qh4 Quo QiX QET QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhU Qdf Qbi QaQ QaE Qfw Qcw Qa3 Qbe Qb8 Qcq QjX Qds.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb2 QZ QaE Qfw Qdh QQ Qab Qbd Qg6 Qac QJ Qhq QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbi Qa2 Qa3 Qbe Qb8 Qcq QaR QaX QaQ.
Import QkL QiP Qio.
Import QuW QF9 QfF Qtb.
Import QdI Qn6 QHK Qdh Qjd.
Import Qbl.
Import QxQ.
Import QgX.

Definition registered_scan_with {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(extra:word 64 ->(word 64->N->Prop)->(word 64->Prop)->list_zones->Prop):=
runtime_tables_owning s bs tx msg fence first owns /\packet_catalog_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun hp parts records zones=>(catalog_protected_region parts records zones packet bytes /\catalog_warm_rows s hp parts records zones msg) /\extra hp parts records zones).
Lemma registered_scan_with_tables {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra:
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros(T & hp & parts & records & zones & old & fresh & index & A & B & C & D & E & F1 & G & H & I & J & K & L & M & N1 & O & P & Q & (Heat & _) & IX).
split;[exact T|exists hp,parts,records,zones,old,fresh,index];do 18(split;[assumption|]);exact IX.
Qed.
End Qhy.

Module QLh.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz QbZ Qb2 QdY QY Qap.
Open Scope N_scope.

Import alignment.
Import QdH QbI Qd7 QgA QbW QbK Qar Qbj Qa2 QjV Qho Qbd QaR Qdu QiB QdC QbT Qlg QiM Qam Qd3 Qad.
Import QaH QrN Qaw.
Import QaJ Qh4 Quo QiX QET QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhU Qdf Qbi QaQ QaE Qfw Qcw Qa3 Qbe Qb8 Qcq QjX Qds.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb2 QZ QaE Qfw Qdh QQ Qab Qbd Qg6 Qac QJ Qhq QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbi Qa2 Qa3 Qbe Qb8 Qcq QaR QaX QaQ.
Theorem reserved_tables_across_layout_frame {F}(s t:state 64 F)bs tx msg fence first hp stop owns:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall old fresh warm,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns((old++fresh)++warm) ->forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory t a=memory s a) ->runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span BG TG Dom Byte Write.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
pose proof(Write old fresh warm Block Tx Warm Gr)as Keep.
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(runtime_group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
End QLh.

Module QBJ.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz QbZ Qb2 QdY QY Qap.
Open Scope N_scope.

Import alignment.
Import QdH QbI Qd7 QgA QbW QbK Qar Qbj Qa2 QjV Qho Qbd QaR Qdu QiB QdC QbT Qlg QiM Qam Qd3 Qad.
Import QaH QrN Qaw.
Import QaJ Qh4 Quo QiX QET QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhU Qdf Qbi QaQ QaE Qfw Qcw Qa3 Qbe Qb8 Qcq QjX Qds.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb2 QZ QaE Qfw Qdh QQ Qab Qbd Qg6 Qac QJ Qhq QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbi Qa2 Qa3 Qbe Qb8 Qcq QaR QaX QaQ.
Import QkL QiP Qio.
Import QuW QF9 QfF Qtb.
Import QdI Qn6 QHK Qdh Qjd.
Import Qbl.
Import QxQ.
Import Qhy.
Definition read_covered_scan {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (X:word 64->N->Prop):=
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun hp parts records zones=>forall b len,directory_read_piece s hp dir parts records zones b len ->X b len:Prop).
Lemma cover_current_directory {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (X:word 64->N->Prop) hp:
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
heap_ptr_at s hp ->
(forall parts records zones,catalog_directory s hp dir parts records zones ->
forall b len,directory_read_piece s hp dir parts records zones b len ->X b len) ->
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros(T & h & parts & records & zones & old & fresh & index & A & B & C & D & E & F1 & G & H & I & J & K & L & M & N1 & O & P & Q & Heat & IX) Ptr Cover.
unfold heap_ptr_at in A,Ptr;rewrite Ptr in A;injection A as <-.
split;[exact T|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]);split;[exact(conj Heat(Cover _ _ _ B))|exact IX].
Qed.

Theorem registered_scan_keeps_read_cover {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first hp top (owns X:word 64->N->Prop):
mapped s ->read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
covers_runtime_lookup s bs tx msg owns X ->
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->forall b n,instance_segments ix b n ->X b n) ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall b n a,X b n ->contained_word b n a ->memory t a=memory s a) ->
read_covered_scan t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X.
Proof.
intros M (Tables & h0 & parts & records & zones & old & fresh & index & H0 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Heat0 & DirCover) & IX) H Stop Al Span Cover IxCover G Dom Byte Keep.
destruct Heat0 as(Packet & Heat).
unfold heap_ptr_at in H0,H;rewrite H in H0;injection H0 as <-.
pose proof Tables as(h & os & fs & ws & Ptr & _ & Max & Bl & Tr & Fence & Msg & Top & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Tables H)as(os0 & fs0 & ws0 & Block & Tx & Warm & Gr & Recover).
assert(Read:forall a,lookup_layout_cell bs tx msg ((os0++fs0)++ws0)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os0 fs0 ws0 H Block Tx Warm Gr a C)as(b & n' & O & Word);exact(Keep b n' a O Word). }
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a).
{ intros r I b k a Seg Word;apply Read;right;right;right;exists r,b,k;auto. }
assert(BoEq:old=os0).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs /\n=80 \/ b=tx /\n=72 \/ b=msg /\ n=176) ->contained_word b n a ->memory t a=memory s a).
{ intros b k a [[-> ->]|[[-> ->]|[-> ->]]] W;apply Read;unfold lookup_layout_cell;tauto. }
assert(Full:runtime_tables_owning t bs tx msg fence first owns).
{ apply(Recover t top Stop Al Span (G (strlit "bs") ltac:(cbn;tauto)) (G (strlit "ts") ltac:(cbn;tauto)) Dom Byte).
intros a [C|[C|[C|(r & base & k & I & S & C)]]];[apply(FKeep _ _ _ (or_introl(conj eq_refl eq_refl)) C)|apply(FKeep _ _ _ (or_intror(or_introl(conj eq_refl eq_refl))) C)|apply(FKeep _ _ _ (or_intror(or_intror(conj eq_refl eq_refl))) C)|exact(RowWords r I base k a S C)]. }
assert(Dt:catalog_directory t top dir parts records zones).
{ eapply(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Stop (proj1 Span) (or_introl eq_refl) (G (strlit "bal_accounts") ltac:(cbn;tauto))).
intros b k Piece a Word;exact(Keep b k a (DirCover b k Piece)Word). }
assert(Move:forall r,instance_ready s hp r ->(forall b k a,instance_segments r b k ->contained_word b k a ->memory t a=memory s a) ->instance_ready t top r).
{ intros r (Base & W & Wide & Live) Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live(proj1 Span) W eq_refl Dom Byte Kept). }
assert(Ix:instance_ready t top index).
{ apply(Move index Ready);intros b k a Seg Word;exact(Keep b k a(IxCover index Name Ready b k Seg) Word). }
assert(HeatT:catalog_warm_rows t top parts records zones msg).
{ split;[exact(proj1 Heat)|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I))))as R.
split;[|exact(catalog_bound_warm_rows s hp parts records zones msg Heat ws0 Warm (fun q J=>proj1(proj1 Gr q(in_or_app _ _ _ (or_intror J)))) r I)].
destruct R as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(reusable_contents_frame s t hp top _ _ _ (table_lanes r)_ Live (proj1 Span) W eq_refl Dom Byte
(fun b k a=>RowWords r(in_or_app _ _ _ (or_intror I))b k a)). }
split;[exact Full|exists top,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
- eapply runtime_group_data_frame;[exact Group|exact(proj1 Span)|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _ (or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _ (or_introl I)))].
destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply(FKeep tx 72 _ (or_intror(or_introl(conj eq_refl eq_refl)))).
unfold contained_word;assert(i+8<=72)by(cbn in Off;lia);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- rewrite G by(cbn;tauto);exact Name.
- split;[exact(conj Packet HeatT)|].
intros b len Piece;apply DirCover;apply(directory_read_piece_origin s t hp top dir parts parts records zones Dir);[|exact Piece].
intros b0 k Q a C;exact(Keep b0 k a (DirCover b0 k Q) C).
Qed.
End QBJ.

Module QajY.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz QbZ Qb2 QdY QY Qap.
Open Scope N_scope.

Import alignment.
Import QdH QbI Qd7 QgA QbW QbK Qar Qbj Qa2 QjV Qho Qbd QaR Qdu QiB QdC QbT Qlg QiM Qam Qd3 Qad.
Import QaH QrN Qaw.
Import QaJ Qh4 Quo QiX QET QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhU Qdf Qbi QaQ QaE Qfw Qcw Qa3 Qbe Qb8 Qcq QjX Qds.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb2 QZ QaE Qfw Qdh QQ Qab Qbd Qg6 Qac QJ Qhq QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbi Qa2 Qa3 Qbe Qb8 Qcq QaR QaX QaQ.
Import QkL QiP Qio.
Import QuW QF9 QfF Qtb.
Import QdI Qn6 QHK Qdh Qjd.
Import Qbl.
Import QxQ.
Import QaJ QPr QaaV Qep.
Theorem scan_descriptor_owned_frame {F}(s t:state 64 F)bs tx msg fence first owns X:
runtime_tables_owning s bs tx msg fence first owns ->covers_runtime_lookup s bs tx msg owns X ->
(forall b n a,X b n ->contained_word b n a ->memory t a=memory s a) ->scan_table_descriptor_words s t tx.
Proof.
intros(hp & os & fs & ws & H & Al & Max & Bl & Tr & Fence & After & Top & _ & _ & Block & Rows & Warm & Group & _) Cover Keep.
assert(Read:forall a,lookup_layout_cell bs tx msg ((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os fs ws H Block Rows Warm Group a C)as(b & n & O & W);exact(Keep b n a O W). }
split;[unfold gas_cell;apply Read;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|].
intros aw Slot off I;set(spec:=Build_record_table 16 20 24 32).
destruct(row_binding_member s tx _ _ spec Rows ltac:(right;left;reflexivity))as(xs & q & ys & Eq & (_ & Field) & Width & Str).
change(gas_cell s tx 16=Word(table_address q))in Field;rewrite Slot in Field;injection Field as ->.
assert(Member:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Member)as((Base & W & Wide & Live) & Apart).
assert(Seg:instance_segments q(table_address q)88)by(left;auto).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide _ _ Seg)as(_ & _ & End).
unfold gas_cell;apply Read;right;right;right;exists q,(table_address q),88;split;[exact Member|split;[exact Seg|]].
assert(off+8<=88)by(cbn in I;lia);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem registered_separation_owned_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp (top:word 64) X:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
index_message_separation s msg ->heap_ptr_at s hp ->w2n hp<=w2n top ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
memaddrs t=memaddrs s ->be t=be s ->covers_runtime_lookup s bs tx msg owns X ->
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->forall b n,instance_segments ix b n ->X b n) ->
(forall b n a,X b n ->contained_word b n a ->memory t a=memory s a) ->index_message_separation t msg.
Proof.
intros owns (Rt & h & parts & records & zones & old & fresh & index & Ph & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Rest) S H Grow Nt Dom Byte Cover Ix Keep.
destruct Rt as(h0 & os & fs & ws & P0 & Al & Max & BTx & Tx & Fence & After & Top & Bg & Tg & Br & Trow & Warm & Gr & More).
unfold heap_ptr_at in H,Ph,P0;rewrite H in Ph,P0;injection Ph as <-;injection P0 as <-.
assert(Read:forall a,lookup_layout_cell bs tx msg ((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os fs ws H Br Trow Warm Gr a C)as(b & k & O & W);exact(Keep b k a O W). }
refine(index_separation_memory_frame s t msg hp top index ws S H ltac:(lia) Grow Name Nt Ready Warm (fun r I=>proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I)))) Dom Byte _ _ _).
- intros a W;apply Read;right;right;left;exact W.
- intros b k a Seg W;apply(Keep b k a(Ix index Name Ready b k Seg)W).
- intros r I b k a Seg W;apply Read;right;right;right;exists r,b,k;exact(conj(in_or_app _ _ _ (or_intror I))(conj Seg W)).
Qed.
End QajY.

Module Qb9W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QalN QdI QMS QPr QaQ QQ QG Qaa Qac Qab QN QT Qaf QJ Qla QbF Qaz QLr QyI QdK Qdg QtI Qh2 Qaj Qa7 Qak.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import QaD Q1y Qas Qaw QaH Qbi QajV Qcr Qe9 QaqP Qkq Qam Qar QaR Qa2 Qbj QbK Qad QY QaX QZ QaJ QU Qbl QiX Qbe Qbw QaG.
Import lemmas.
Import QuM QeM Qa3.
Theorem block_set_scan_field_words {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop spec dst key val rv:
let base:=message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first in
let owns:=add_interval base packet stop in
List.In spec(block_rows++[account_index_table]) ->gas_cell s bs(record_offset spec)=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->mapped s ->
runtime_tables_owning s bs tx msg fence first owns ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
scan_table_descriptor_words s t tx /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros base owns InSpec Field T K V M Tables Run.
pose proof(runtime_tables_with_packet s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first packet stop Tables)as R.
destruct Tables as(hp & os & fs & ws & H & Al & Max & Bl & Tr & Fence & After & Top & Bs & Ts & Old & Fresh & Warm & Group & Unique & Bounds).
destruct(row_binding_member s bs _ _ spec Old InSpec)as(pre & q & post & Eq & (_ & Slot) & Size & Str).
rewrite Slot in Field;injection Field as <-.
assert(InQ:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
destruct(proj1 Group q InQ)as(Ready & Sep).
assert(Keep:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a O Cell;destruct(Bounds b len O)as(L & W & Hi).
exact(reusable_set_segment s t hp q key val rv Ready H Max M T K V Run b len a L W Hi(proj1(apart_as_segments _ _)Sep b len O)Cell). }
split;[split|exact Keep].
- unfold gas_cell;apply(Keep tx 72);[left;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros aw Aw off InOff;set(peer:=Build_record_table 16 20 24 32).
assert(InP:List.In peer tx_rows)by(right;left;reflexivity).
destruct(row_binding_member s tx _ _ peer Fresh InP)as(xs & r & ys & Er & (_ & Other) & Width & Stride).
change(gas_cell s tx 16=Word(table_address r))in Other;rewrite Other in Aw;injection Aw as <-.
assert(InR:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Er;apply in_elt).
pose proof(proj1(proj1 Group r InR))as Good.
assert(Ne:table_address q<>table_address r).
{ intro E;rewrite Eq in Unique;repeat rewrite <-app_assoc in Unique;rewrite map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2 (map table_address pre)(map table_address(post++fs++ws))(table_address q)Unique).
rewrite <-map_app,E;apply in_map;apply in_or_app;right;cbn;apply in_or_app;right;apply in_or_app;left;rewrite Er;apply in_elt. }
pose proof(proj2 Group q r InQ InR Ne)as Apart.
destruct Good as(L & W & Wide & Live);assert(Seg:instance_segments r (table_address r)88)by(left;auto).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live L Wide _ _ Seg)as(Low & Len & Hi).
unfold gas_cell;eapply(reusable_set_segment s t hp q key val rv Ready H Max M T K V Run (table_address r)88 _ Low Len Hi (proj1(apart_as_segments _ _)Apart _ _ Seg)).
unfold contained_word;assert(off+8<=88)by(cbn in InOff;lia);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qb9W.

Module Qrt.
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
Import QuM QeM Qar Qbj QaX Qam QaD Qad QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrg QbI QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcM Qnn.
Open Scope N_scope.
Import QQk QgA QiP QfF QNQ Qd7 Qcw QiM Qby QbW Qxy.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QYL QqG QaQ QaH Qaw QuW QQD QbK QbW Qbl QBA Qio QkL Qdu QdH.
Import Qve QHX QXY.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QdI QYM Qn6 QaAO.
Import QaiJ QMS QjZ Qou Qve Qh2 Qac QaJ QU.
Import Qb9W QPr.
Definition index_scan_word (owns:word 64->N->Prop)(lo:N)(bs arr buf a:word 64):=
lo<=w2n a /\88<=w2n a /\(w2n a+8<=w2n bs \/w2n a+8<=w2n arr+128) /\
(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) /\exists b k,owns b k /\contained_word b k a.
Definition index_scan_observations {F}(s t:state 64 F)tx (wanted:word 64->Prop):=
scan_table_descriptor_words s t tx /\forall a,wanted a ->memory t a=memory s a.
Lemma scan_observations_same_frame {F}(s t:state 64 F)tx wanted:
state_frame t=state_frame s ->index_scan_observations s t tx wanted.
Proof.
intros E;split;[split|];[exact(f_equal(fun z=>gas_cell z tx 16)E)|intros q _ off _;exact(f_equal(fun z=>gas_cell z q off)E)|intros a _;exact(f_equal(fun z=>memory z a)E)].
Qed.
Lemma scan_observations_trans {F}(s u t:state 64 F)tx wanted:
index_scan_observations s u tx wanted ->index_scan_observations u t tx wanted ->index_scan_observations s t tx wanted.
Proof.
intros((A & B) & W)((C & D) & V);split;[split|];[exact(eq_trans C A)|intros q Q off I;exact(eq_trans(D q(eq_trans A Q)off I)(B q Q off I))|intros a I;exact(eq_trans(V a I)(W a I))].
Qed.
End Qrt.

Module Qat3.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz QbZ Qb2 QdY QY Qap.
Open Scope N_scope.

Import alignment.
Import QdH QbI Qd7 QgA QbW QbK Qar Qbj Qa2 QjV Qho Qbd QaR Qdu QiB QdC QbT Qlg QiM Qam Qd3 Qad.
Import QaH QrN Qaw.
Import QaJ Qh4 Quo QiX QET QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhU Qdf Qbi QaQ QaE Qfw Qcw Qa3 Qbe Qb8 Qcq QjX Qds.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb2 QZ QaE Qfw Qdh QQ Qab Qbd Qg6 Qac QJ Qhq QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbi Qa2 Qa3 Qbe Qb8 Qcq QaR QaX QaQ.
Import Qbb QLh Q8d Qek Qqg Qah.
Import Qh5 QxQ Qrm QUD QG.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Theorem storage_allocation_runtime {F}(initial s t:state 64 F)hp buf ret bs tx msg fence first region X:
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial alloc_body s ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->sourceBase<=w2n hp ->
88<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->has_word s(strlit "kb")buf ->
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall b n,X b n ->segment_apart b n buf 64) ->storage_index_live s hp buf X ->
runtime_tables_owning s bs tx msg fence first region ->covers_runtime_lookup s bs tx msg region X ->
evaluate(alloc_body,s)=(Some(panSem.Return ret),t) ->
index_live_at hp buf X t /\runtime_tables_owning t bs tx msg fence first region /\owns_kept X s t.
Proof.
intros M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover Run.
assert(Entry:index_live_at hp buf X s)by(exists hp;exact(conj H(conj Al(conj(conj(N.le_refl _)Limit)Live)))).
destruct(live_alloc initial alloc_body s hp buf X M Base Root Bounds Away Buf End Align Low s t ret(reached_root _ _)K Entry Run)
as(Final & Words).
split;[exact Final|split;[|exact Words]].
destruct Final as(top & P & A & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
refine(reserved_tables_across_layout_frame s t bs tx msg fence first hp top region Tables H P A Grow
(run_keeps_key _ _ (proj1 Qek.block_pointer_after_init)(alloc_body,s)C(proj1 storage_alloc_globals)_ _ Run)
(run_keeps_key _ _ (proj1 message_transaction_pointer)(alloc_body,s)C(proj2 storage_alloc_globals)_ _ Run) D B _).
intros old fresh warm Bl Tr Wa Group a Cell;destruct(Cover hp old fresh warm H Bl Tr Wa Group a Cell)as(b & n & O & W);exact(Words b n a O W).
Qed.
End Qat3.

Module QauB.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz QbZ Qb2 QdY QY Qap.
Open Scope N_scope.

Import alignment.
Import QdH QbI Qd7 QgA QbW QbK Qar Qbj Qa2 QjV Qho Qbd QaR Qdu QiB QdC QbT Qlg QiM Qam Qd3 Qad.
Import QaH QrN Qaw.
Import QaJ Qh4 Quo QiX QET QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhU Qdf Qbi QaQ QaE Qfw Qcw Qa3 Qbe Qb8 Qcq QjX Qds.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb2 QZ QaE Qfw Qdh QQ Qab Qbd Qg6 Qac QJ Qhq QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbi Qa2 Qa3 Qbe Qb8 Qcq QaR QaX QaQ.
Import Qbb QLh Q8d Qek Qqg Qah.
Import Qh5 QxQ Qrm QUD QG.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qbl Qaw QxQ ProtectedGlobal Qab QZ QBJ QajY QdI Qrt Qep Qat3 QgX QhU.
Import panLang.
Example storage_allocation_frame_keys:
forallb(fun k=>forallb(Qah.entry_ok k builder_fill_member)(functions guestAst) &&keeps_key k builder_fill_member alloc_body)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.
End QauB.

Module Qau9.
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
Import Parameters.
Import alignment.
Import QQE Ql2 QnG QU QN6 QQ Qab Qcv Qac QN QT QJ Qaf Qaa QbH Qam Qae Qad Qbc.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qayq QiB QtV QfF Qcw Qby QG Qeu.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QQE.loc "ad";Const(n2w 0)]))write_lookup).
End Qau9.

Module Qa5I.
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
Import Parameters.
Import alignment.
Import QQE Ql2 QnG QU QN6 QQ Qab Qcv Qac QN QT QJ Qaf Qaa QbH Qam Qae Qad Qbc.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qayq QiB QtV QfF Qcw Qby QG Qeu.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QQE.loc "ad";Const(n2w 0)]))write_lookup).
Import Q9x QaT QadF QlH QHJ Qar.
End Qa5I.

Module QcOp.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz QbZ Qb2 QdY QY Qap.
Open Scope N_scope.

Import alignment.
Import QdH QbI Qd7 QgA QbW QbK Qar Qbj Qa2 QjV Qho Qbd QaR Qdu QiB QdC QbT Qlg QiM Qam Qd3 Qad.
Import QaH QrN Qaw.
Import QaJ Qh4 Quo QiX QET QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhU Qdf Qbi QaQ QaE Qfw Qcw Qa3 Qbe Qb8 Qcq QjX Qds.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb2 QZ QaE Qfw Qdh QQ Qab Qbd Qg6 Qac QJ Qhq QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbi Qa2 Qa3 Qbe Qb8 Qcq QaR QaX QaQ.
Import Qbb QLh Q8d Qek Qqg Qah.
Import Qh5 QxQ Qrm QUD QG.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qbl Qaw QxQ ProtectedGlobal Qab QZ QBJ QajY QdI Qrt Qep Qat3 QgX QhU.
Import panLang.
Import QaG QTi Qh8 QauB.
Import QN6 Ql2 QHJ QaAG Qcf QB2 QPH Qh4 QbH Qtb Qo0.
Import QVz QaF7.
Theorem storage_upsert_physical_frame {F}(s t:state 64 F)hp R out l idx frame ret:
storage_regions_inv s hp R out ->R l 24 ->mapped s ->has_word s(strlit "l")l ->has_word s(strlit "idx")idx ->has_word s(strlit "esz")(n2w 40) ->
(forall a,cells frame a ->w2n a+8<=w2n hp /\forall b n,R b n ->w2n a+8<=w2n b \/w2n b+n<=w2n a) ->
evaluate(function_body guestFn_lst_upsert_idx,s)=(Some(panSem.Return ret),t) ->
upsert_cell_result s t 40 frame ret.
Proof.
intros(Below & Data & Disj & Formed & Ro & H & Al & Limit) Rl M L I W Apart Run.
destruct(Formed l Rl)as(data & used & slots & Sl).
pose proof Sl as(Vec & Used & Slots & Width & Before & Header & Buffer).
pose proof(Data l data used slots Rl Sl)as Rd.
destruct(Below l 24 Rl)as(Lb & Lw & Lh);destruct(Below data(slots*40)Rd)as(Db & Dw & Dh).
apply(builder_upsert_slot s t l data hp used slots 40 frame idx ret M H Limit L W I);[|exact Run].
split;[exact Vec|split;[exact Used|split;[exact Slots|split;[lia|split;[lia|]]]]].
intros a Cell;destruct(Apart a Cell)as(Old & Diff);split;[exact Old|split;[exact(Diff data(slots*40)Rd)|]].
intros off In ->;pose proof(Diff l 24 Rl)as D;assert(off<=16)by(cbn in In;lia).
rewrite frame_slot_offset in D by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcOp.

Module Qde5.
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
Import Parameters.
Import alignment.
Import QQE Ql2 QnG QU QN6 QQ Qab Qcv Qac QN QT QJ Qaf Qaa QbH Qam Qae Qad Qbc.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qayq QiB QtV QfF Qcw Qby QG Qeu.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QQE.loc "ad";Const(n2w 0)]))write_lookup).
Import Q9x QaT QadF QlH QHJ Qar.
Import QaY9 Qbym QaG QVz Qay Qh8 Qdg QbQ QqN QaF7 QRI Qqq QaD.


Local Definition tail_names:=Eval vm_compute in grow_preparation 16(map strlit["htab_get";"lst_new";"htab_set";"lst_upsert_idx"]).
Local Definition tail_member f:=existsb(fun k=>bool_decide(k=f))tail_names.
End Qde5.

Module QaGa.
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
Import Parameters.
Import alignment.
Import QQE Ql2 QnG QU QN6 QQ Qab Qcv Qac QN QT QJ Qaf Qaa QbH Qam Qae Qad Qbc.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qayq QiB QtV QfF Qcw Qby QG Qeu.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QQE.loc "ad";Const(n2w 0)]))write_lookup).
Import Q9x QaT QadF QlH QHJ Qar.
Import QaY9 Qbym QaG QVz Qay Qh8 Qdg QbQ QqN QaF7 QRI Qqq QaD.
Import Qch Qce Qcl QcK Qdx QjC QcOp Qde5 QN6 Qkq Qdf QaH Qo0 QadY.
Local Definition new_list_entry(p:prog 64):=match p with
|DecCall l One f [Const w] _=>bool_decide(l=strlit "l" /\f=strlit "alloc" /\w=n2w 24)
|_=>false end.
Local Example tail_floor_checks: output_tail_floor_check after_ensure=true /\
forallb(excluded_entry new_list_entry Qce.writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
End QaGa.

Module Qaxv.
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
Import Parameters.
Import alignment.
Import QQE Ql2 QnG QU QN6 QQ Qab Qcv Qac QN QT QJ Qaf Qaa QbH Qam Qae Qad Qbc.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qayq QiB QtV QfF Qcw Qby QG Qeu.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QQE.loc "ad";Const(n2w 0)]))write_lookup).
Import Qau9 Qa5I QaGa QhU Qtb Qdf Qtj QaG QlH Qar Qah.
Definition directory_read_assertion {F}(s:state 64 F)(hp tab:word 64)(parts:word 64->N->Prop)(records:word 64->Prop)(zones:list_zones):heap_assertion.
Proof.
set(read:=fun a=>exists b n,directory_read_piece s hp tab parts records zones b n /\contained_word b n a).
refine {|cells:=read;holds:=fun m=>forall a,read a ->m a=memory s a|}.
intros m m' Keep Earlier a In;exact(eq_trans(Keep a In)(Earlier a In)).
Defined.
End Qaxv.

Module QcwC.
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
Import Parameters.
Import QN QT QU Qcy Qfi QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Import QY9 Qcs QfG QaZ QXm.
Import QY Qaj Qci QJI Qc9.
Import Qah Qad Qae QaG Qam Qfu QyP Qpd QaeU.
Import QNY QOc.
Import QN6 Qafs Qo0 QN5.
Import alignment.
Import Qar Qb0 Qof QXP QAy QQN Qh4 QiX Qd1 Qef QaX QAA QfW Qh7.

Import Qfu Qo0 QKc.
Import Qqq QyP Qpd Qti Qdw Qba QVz Qafc Qadb Qbw.
Import Qe4 Qg5 Qej QcO Qj1 QkO Qi7 QcE Qe7.
Import QwB QcS QaD Qad5 Qaf QbA QG.
Import Qf0 QhE Qt1 QRb QaeG.

Import Qht.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaT.
Import Qat QaA Qer Qf3 QJ QaG Qam QbH QqN QN2 QCn Qcf.
Import QQA QmO Qb9 QmB QNY QaeV QN5 QOc QQE.
Import SourceSemantics.
Import extra.
Import Qht Qcs QCn Qf3 QaA QmB QN2 QqN.

Import Qej.
Import QaeW.
Import QHJ Qkq Qg2 QdS QaN QlK Qof.



Import QZI.
Import Ql2.
Open Scope N_scope.
Theorem storage_new_list_above {F} X(s0 s t:state 64 F) rows heap R out rv:
xgroup_inv X s0 s heap rows R out ->mapped s ->88<=w2n heap ->
has_word s(strlit "esz")(n2w 40) ->has_word s(strlit "cap")(n2w 2) ->
evaluate(function_body guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->
exists data hp,w2n heap+24<=w2n data /\rv=ValWord heap /\w2n heap<=w2n hp /\xgroup_inv X s0 t hp rows(new_list_regions R heap data)out /\
new_list_regions R heap data heap 24 /\(forall b len,R b len ->new_list_regions R heap data b len).
Proof.
intros(State & Below & Data & Disj & Formed & Ro & Hp & Al & Limit) M Floor Esz Cap Run.
destruct(xgroup_state_new_list X s0 s t rows heap R out rv State Below Data M Hp Limit Floor Esz Cap Run)
as(data & hp & -> & Ht & Bnd & State' & Below' & Data' & Rh & Head & Al').
destruct(builder_list_birth s t heap 40 2(ValWord heap)(proj1 M)Hp Limit Esz Cap ltac:(lia) ltac:(lia)
ltac:(change(80<18446744073709551616);lia)Run)as(data2 & stop2 & _ & _ & _ & _ & New).
destruct(Below out 96 Ro)as(_ & _ & O3).
pose proof(w2n_lt heap_limit)as HL;change(dimword 64)with 18446744073709551616 in HL.
exists data,hp;split;[exact Head|];split;[reflexivity|split;[lia|split;[|split;[exact Rh|intros b len H;left;exact H]]]].
split;[exact State'|split;[exact Below'|split;[exact Data'|split;[exact(new_list_disjoint R heap data Disj Below Head)|]]]].
split;[|split;[left;exact Ro|split;[exact Ht|split;[exact Al'|lia]]]].
intros l[Rl|[(-> & _)|(_ & Bad)]];[|exists data2,0,2;apply New;right;lia|lia].
destruct(Formed l Rl)as(d & u & c & Sl);exists d,u,c.
destruct(Below l 24 Rl)as(_ & _ & L3).
apply(sep_list_kept s t out l d u c ltac:(change(dimword 64)with 18446744073709551616;lia));[|exact Sl].
intros off In;apply(fresh_list_keeps_cell s t heap(Some(panSem.Return(ValWord heap)))_ M Hp Limit);[rewrite header_cells_word by hcw In;cbn in In;lia|exact Run].
Qed.
End QcwC.

Module Qde6.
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
Import Parameters.
Import QN QT QU Qcy Qfi QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Import QY9 Qcs QfG QaZ QXm.
Import QY Qaj Qci QJI Qc9.
Import Qah Qad Qae QaG Qam Qfu QyP Qpd QaeU.
Import QNY QOc.
Import QN6 Qafs Qo0 QN5.
Import alignment.
Import Qar Qb0 Qof QXP QAy QQN Qh4 QiX Qd1 Qef QaX QAA QfW Qh7.

Import Qfu Qo0 QKc.
Import Qqq QyP Qpd Qti Qdw Qba QVz Qafc Qadb Qbw.
Import Qe4 Qg5 Qej QcO Qj1 QkO Qi7 QcE Qe7.
Import QwB QcS QaD Qad5 Qaf QbA QG.
Import Qf0 QhE Qt1 QRb QaeG.

Import Qht.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaT.
Import Qat QaA Qer Qf3 QJ QaG Qam QbH QqN QN2 QCn Qcf.
Import QQA QmO Qb9 QmB QNY QaeV QN5 QOc QQE.
Import SourceSemantics.
Import extra.
Import Qht Qcs QCn Qf3 QaA QmB QN2 QqN.

Import Qej.
Import QaeW.
Import QHJ Qg2 QdS QaN QlK Qof.



Import QZI.
Import Ql2 Q5k Qjq QcwC Qkq.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem storage_miss_physical {F} X(s0 s u:state 64 F) rows rec0 r heap R out key base len:
let tab:=table_address r in
xgroup_inv X s0 s heap rows R out ->rows rec0 r ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "slot")key ->
resident_table_query tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(Qar.table_stride r)key 32 ->
88<=w2n base ->24<=len ->w2n base+len<=w2n heap ->(forall c k,instance_segments r c k ->segment_apart base len c k) ->
evaluate(write_miss,s)=(None,u) ->
exists stop R1 r1,(forall a,contained_word base len a ->memory u a=memory s a) /\(forall b k,R1 b k ->R b k \/w2n heap<=w2n b) /\w2n heap<=w2n stop /\(forall b len,R b len ->R1 b len) /\table_address r1=tab /\xgroup_inv X s0 u stop(replace_row rows rec0 r1)R1 out /\
R1 heap 24 /\FLOOKUP(locals u)(strlit "l")=Some(ValWord heap) /\
forall k,k<>strlit "l" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros tab Inv H0 M T K Rel Low Width End Diff Run.
unfold write_miss in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Call _ (strlit "lst_new") _,s))as[[res0|] w]eqn:First in Run;[discriminate Run|].
destruct(assignment_call _ _ _ _ _ First)as(vs & pc & ls & sh & val & u4 & Args & Look & Body & ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),new_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(en1:=en)in * end.
assert(Me:mapped en1)by exact M.
assert(Ie:xgroup_inv X s0 en1 heap rows R out)by(apply(xinv_frame X s0 s);[reflexivity|exact Inv]).
destruct(storage_new_list_above X s0 en1 u4 rows heap R out val Ie Me(xinv_floor X s0 _ _ _ _ _ Inv) eq_refl eq_refl Body)
as(data & hp & DataAbove & -> & Grow & Inv1 & Rh & Incl1).
set(w:=set_var(strlit "l")(ValWord heap)(set_locals(locals s)u4))in *.
assert(Iw:xgroup_inv X s0 w hp rows(new_list_regions R heap data)out)by(apply(xinv_frame X s0 u4);[reflexivity|exact Inv1]).
assert(Tw:FLOOKUP(locals w)(strlit "t")=Some(ValWord tab))by(unfold w;rewrite local_after_set by discriminate;exact T).
assert(Kw:FLOOKUP(locals w)(strlit "slot")=Some(ValWord key))by(unfold w;rewrite local_after_set by discriminate;exact K).
assert(Lw:FLOOKUP(locals w)(strlit "l")=Some(ValWord heap))by(unfold w;apply local_at_set).
assert(Ow:forall k,k<>strlit "l" ->FLOOKUP(locals w)k=FLOOKUP(locals s)k)by(intros k Nk;unfold w;rewrite local_after_set by exact Nk;reflexivity).
destruct(evaluate_invariants _ _ _ _ Body)as(D4 & _ & _ & _ & _ & _ & C4 & _).
assert(Mw:mapped w)by(split;[change(code u4=guest_table);rewrite C4;exact(proj1 Me)|change(memaddrs u4=ordinaryDomain);rewrite D4;exact(proj2 Me)]).
assert(FirstKeep:forall a,contained_word base len a ->memory w a=memory s a).
{ intros a C;destruct(proj2 Ie)as(_ & _ & _ & _ & _ & P & _ & Hi).
exact(fresh_list_keeps_cell en1 u4 heap _ a Me P Hi ltac:(unfold contained_word in C;lia) Body). }
clearbody w.
destruct(call_none _ _ _ _ Run)as(b & ls2 & rt & v & z & Entry & Body2 & ->).
pose proof Entry as(vs2 & Args2 & Look2 & Tick2).
change(extra.OPT_MMAP(eval w)[Var Local(strlit "t");Var Local(strlit "slot");Var Local(strlit "l")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;rewrite Tw,Kw,Lw in Args2;injection Args2 as <-.
unfold lookup_code in Look2;rewrite(proj1 Mw),set_decl in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- _|discriminate Look2].
lazymatch type of Body2 with evaluate(_,?en)=_=>set(en2:=en)in * end.
assert(Me2:mapped en2)by exact Mw.
assert(Ie2:xgroup_inv X s0 en2 hp rows(new_list_regions R heap data)out)by(apply(xinv_frame X s0 w);[reflexivity|exact Iw]).
destruct(xgroup_inv_insert_resident X s0 en2 z hp rows(new_list_regions R heap data)out rec0 r key heap v Ie2 H0(resident_raise _ heap hp _ _ _ _ _ _ 32 Rel ltac:(lia))
Me2 eq_refl eq_refl eq_refl Rh Body2)as(stop & r1 & Grow2 & Addr & Inv2).
exists stop,(new_list_regions R heap data),r1;split.
- intros a C;transitivity(memory w a);[|exact(FirstKeep a C)].
destruct(proj2 Ie2)as(_ & _ & _ & _ & _ & P & _ & Hi).
destruct(proj1(proj1(proj1 Ie2)) rec0 r H0)as(_ & _ & (_ & Ready & _) & _).
apply(reusable_set_segment en2 z hp r key heap v (proj1 Ready) P Hi Me2 eq_refl eq_refl eq_refl Body2 base len a Low Width ltac:(lia));[|exact C].
apply(proj1(apart_as_segments(fun c k=>c=base /\k=len)r));[intros c k x n [-> ->] In;exact(Diff x n In)|auto].
- split;[intros b k [Old|[[-> _]|[-> _]]];auto;right;lia|].
split;[lia|split;[exact Incl1|split;[exact Addr|split;[|split;[exact Rh|split]]]]].
+ apply(xinv_frame X s0 z);[reflexivity|exact Inv2].
+ exact Lw.
+ exact Ow.
Qed.
End Qde6.

Module Qde7.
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
Import QN QT QU Qcy Qfi QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QY9 Qcs QfG QaZ.
Import QXm QaM Qac QkD Qd0.
Import Qo0 Q4T Qaj QY Qi3 Qoq QaG Qfu QQ Qae Qbx Qaa Qad QaC Qat.
Import QVz Qeu Qao QJ Qaf.
Import list.
Import QaF7 Qei Q0v.
Import QaHc Qba.
Import Qbym QN6 QcOp Ql2.
Theorem storage_upsert_payload_physical {F}(s t:state 64 F) hp R out l idx frame payload ret:
storage_regions_inv s hp R out ->R l 24 ->mapped s ->has_word s(strlit "l")l ->has_word s(strlit "idx")idx ->
FLOOKUP(locals s)(strlit "new_value")=Some payload ->shape_of payload=Comb[One;One;One;One] ->
(forall a,cells frame a ->w2n a+8<=w2n hp /\forall b n,R b n ->w2n a+8<=w2n b \/w2n b+n<=w2n a) ->
evaluate(storage_upsert,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros Inv Part M L I Value Ty Apart Run a Own.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ s) Run)as(vs & body & ls & rt & slot & z & fin & Args & Look & Enter & Push & Post & Write & End & _).
change(extra.OPT_MMAP(eval s)[loc "l";Const(n2w 40);loc "idx"]=Some vs)in Args.
cbn[extra.OPT_MMAP loc eval]in Args;rewrite L,I in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "lst_upsert_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(function_body guestFn_lst_upsert_idx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Push with evaluate(_,?u)=_=>set(en:=u)in * end.
assert(Ie:storage_regions_inv en hp R out)by exact Inv.
destruct(storage_upsert_physical_frame en z hp R out l idx frame slot Ie Part M eq_refl eq_refl eq_refl Apart Push)as(ptr & -> & Fit & Keeps).
destruct(Keeps a Own)as(Away & Prior).
rewrite(f_equal(fun x=>memory x a)End:memory t a=memory fin a).
transitivity(memory z a);[|exact Prior].
eapply(store_u256_entry _ fin ptr (strlit "new_value") payload ret (bind_same _ _ _) _ Ty Fit Write a Away).
Unshelve. cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qde7.

Module QcOq.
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
Import Parameters.
Import QN QT QU Qcy Qfi QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Import QY9 Qcs QfG QaZ QXm.
Import QY Qaj Qci QJI Qc9.
Import Qah Qad Qae QaG Qam Qfu QyP Qpd QaeU.
Import QNY QOc.
Import QN6 Qafs Qo0 QN5.
Import alignment.
Import Qar Qb0 Qof QXP QAy QQN Qh4 QiX Qd1 Qef QaX QAA QfW Qh7.

Import Qfu Qo0 QKc.
Import Qqq QyP Qpd Qti Qdw Qba QVz Qafc Qadb Qbw.
Import Qe4 Qg5 Qej QcO Qj1 QkO Qi7 QcE Qe7.
Import QwB QcS QaD Qad5 Qaf QbA QG.
Import Qf0 QhE Qt1 QRb QaeG.

Import Qht.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaT.
Import Qat QaA Qer Qf3 QJ QaG Qam QbH QqN QN2 QCn Qcf.
Import QQA QmO Qb9 QmB QNY QaeV QN5 QOc QQE.
Import SourceSemantics.
Import extra.
Import Qht Qcs QCn Qf3 QaA QmB QN2 QqN.

Import Qej.
Import QaeW.
Import QHJ Qkq Qg2 QdS QaN QlK Qof.



Import QZI.
Import Ql2 Q5k Qjq Qde6 Qde7 QadF Qbym.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem storage_lookup_physical_word {F} X(s0 s z:state 64 F) rows rec0 r heap R out key idx nv ret base len a:
let tab:=table_address r in
xgroup_inv X s0 s heap rows R out ->rows rec0 r ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "slot")key ->
FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
resident_table_query tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(Qar.table_stride r)key 32 ->
88<=w2n base ->24<=len ->w2n base+len<=w2n heap ->contained_word base len a ->
(forall c k,instance_segments r c k ->segment_apart base len c k) ->(forall b k,R b k ->w2n a+8<=w2n b \/w2n b+k<=w2n a) ->
evaluate(write_lookup,s)=(Some(panSem.Return ret),z) ->
memory z a=memory s a.
Proof.
intros tab Inv H0 M T K I V Shp Rel Low Width End Cell Diff Apart Run.
assert(Old:w2n a+8<=w2n heap)by(unfold contained_word in Cell;lia).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z1 & u & Args & Look & Get & Tail & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Cen:code en=guest_table)by exact(proj1 M).
assert(Te:has_word en(strlit "t")tab)by reflexivity.
assert(Ke:has_word en(strlit "key")key)by reflexivity.
assert(Ien:xgroup_inv X s0 en heap rows R out)by(apply(xinv_frame X s0 s);[reflexivity|exact Inv]).
pose proof(get_return_frame en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in *.
assert(F1:state_frame s1=state_frame s)by(transitivity(state_frame z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(state_frame s1));rewrite F1;exact M).
assert(Ms1:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply local_at_set).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite local_after_set by exact Nk;reflexivity).
clearbody s1.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v0 & u2 & E0 & Run2 & ->);cbn[eval]in E0;injection E0 as <-.
set(s2:=set_var(strlit "l")(ValWord(n2w 0))s1)in *.
assert(F2:state_frame s2=state_frame s)by exact F1.
assert(M2:mapped s2)by exact M1.
assert(I2:xgroup_inv X s0 s2 heap rows R out)by(apply(xinv_frame X s0 s);[exact F2|exact Inv]).
assert(Ms2:FLOOKUP(locals s2)(strlit "m")=Some val)by(unfold s2;rewrite local_after_set by discriminate;exact Ms1).
assert(Ls2:FLOOKUP(locals s2)(strlit "l")=Some(ValWord(n2w 0)))by(unfold s2;apply local_at_set).
assert(Os2:forall k,k<>strlit "m" ->k<>strlit "l" ->FLOOKUP(locals s2)k=FLOOKUP(locals s)k)
by(intros k Nm Nl;unfold s2;rewrite local_after_set by exact Nl;exact(Os1 k Nm)).
clearbody s2.
destruct(returning_sequence write_choice write_upsert _ _ _ eq_refl Run2)as(u3 & Choice & Up).
unfold write_choice in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;cbv[ProofBatch0071.QQE.loc]in Choice.
destruct(lookup_return_value en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
-  
assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1))).
{ cbn[eval];rewrite Ms2,Missing;reflexivity. }
rewrite G in Choice;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Choice.
destruct(evaluate_invariants _ _ _ _ Choice)as(D3 & _ & _ & _ & _ & _ & C3 & _).
assert(T2:has_word s2(strlit "t")tab)by(unfold has_word;rewrite Os2 by discriminate;exact T).
assert(K2:has_word s2(strlit "slot")key)by(unfold has_word;rewrite Os2 by discriminate;exact K).
destruct(storage_miss_physical X s0 s2 u3 rows rec0 r heap R out key base len I2 H0 M2 T2 K2 Rel Low Width End Diff Choice)
as(stop1 & R1 & r1 & Kept & Fresh & Grow1 & Incl1 & Addr1 & I3 & Rh & Lu3 & Ou3).
assert(M3:mapped u3)by(split;[rewrite C3;exact(proj1 M2)|rewrite D3;exact(proj2 M2)]).
assert(Iu3:FLOOKUP(locals u3)(strlit "idx")=Some(ValWord idx))by(rewrite Ou3,Os2 by discriminate;exact I).
assert(Vu3:FLOOKUP(locals u3)(strlit "new_value")=Some nv)by(rewrite Ou3,Os2 by discriminate;exact V).
transitivity(memory u3 a).
+ refine(storage_upsert_payload_physical u3 u2 stop1 R1 out heap idx (word_points_to a(memory s a)) nv ret (proj2 I3) Rh M3 Lu3 Iu3 Vu3 Shp _ Up a eq_refl).
intros x E;change(x=a)in E;subst x;split;[lia|intros b k B;destruct(Fresh b k B)as[P|P];[exact(Apart b k P)|left;lia]].
+ rewrite(Kept a Cell);exact(f_equal(fun st=>memory st a)F2).

-  
assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite Ms2,Hit;reflexivity. }
rewrite G in Choice;change(evaluate(Assign Local(strlit "l")(RField 1(Var Local(strlit "m"))),s2)=(None,u3))in Choice.
assert(Ev:eval s2(RField 1(Var Local(strlit "m")))=Some v)by(cbn[eval];rewrite Ms2,Hit;reflexivity).
rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite Ev in Choice.
assert(Valid:is_valid_value s2 Local(strlit "l")v=bool_decide(shape_of v=shape_of(ValWord(n2w 0))))
by(unfold is_valid_value,lookup_kvar;rewrite Ls2;reflexivity).
rewrite Valid in Choice.
destruct(bool_decide(shape_of v=shape_of(ValWord(n2w 0))))eqn:Sh in Choice;[|discriminate Choice].
injection Choice as <-;apply bool_decide_spec in Sh.
destruct v as[[x]|vs'|nm fs];[|discriminate Sh|discriminate Sh].
assert(Outer:outer_values en tab(fun l=>R l 24)).
{ destruct Ien as(((Rows & _) & _) & _);destruct(Rows rec0 r H0)as(_ & _ & (B32 & Row & _ & Owned) & _).
exact(linked_outer_values en heap r(n2w 32*n2w 8)%w _ ltac:(rewrite B32;reflexivity) Row Owned). }
rewrite Hit in Get.
pose proof(outer_hit_owned en z1 tab key x _ Cen Te Ke Outer Get)as Rx.
set(s3:=set_var(strlit "l")(Val(Word x))s2)in *.
assert(I3:xgroup_inv X s0 s3 heap rows R out)by(apply(xinv_frame X s0 s2);[reflexivity|exact I2]).
assert(M3:mapped s3)by exact M2.
assert(Lu3:FLOOKUP(locals s3)(strlit "l")=Some(ValWord x))by(unfold s3;apply local_at_set).
assert(Iu3:FLOOKUP(locals s3)(strlit "idx")=Some(ValWord idx))by(unfold s3;rewrite local_after_set,Os2 by discriminate;exact I).
assert(Vu3:FLOOKUP(locals s3)(strlit "new_value")=Some nv)by(unfold s3;rewrite local_after_set,Os2 by discriminate;exact V).
assert(Same:memory s3 a=memory s a)by exact(f_equal(fun st=>memory st a)F2).
transitivity(memory s3 a);[|exact Same].
refine(storage_upsert_payload_physical s3 u2 heap R out x idx (word_points_to a(memory s a)) nv ret (proj2 I3) Rx M3 Lu3 Iu3 Vu3 Shp _ Up a eq_refl).
intros y E;change(y=a)in E;subst y;exact(conj Old Apart).
Qed.
End QcOq.

Module Qa6U.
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
Import Parameters.
Import alignment.
Import QQE Ql2 QnG QU QN6 QQ Qab Qcv Qac QN QT QJ Qaf Qaa QbH Qam Qae Qad Qbc.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qayq QiB QtV QfF Qcw Qby QG Qeu.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QQE.loc "ad";Const(n2w 0)]))write_lookup).
Import Q9x QaT QadF QlH QHJ Qar.
Import QcOq.
Theorem storage_add_suffix_physical_word {F} X(s0 s t:state 64 F)hp rows R out ad r slot idx nv ret base len a:
mapped s ->xgroup_inv X s0 s hp rows R out ->rows ad r ->has_word s(strlit "ad")ad ->
has_word s(strlit "slot")slot ->has_word s(strlit "idx")idx ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
(forall a,query_words slot 32 a ->exists b n,X b n /\contained_word b n a) ->
88<=w2n base ->24<=len ->w2n base+len<=w2n hp ->contained_word base len a ->
(forall c k,instance_segments r c k ->segment_apart base len c k) ->
(forall b k,R b k ->w2n a+8<=w2n b \/w2n b+k<=w2n a) ->
evaluate(after_ensure,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M Inv Hr Ad Slot Index Value Shape Query Low Width Bound Cell Diff Apart Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(tv & last & Read & Rest & ->).
pose proof Inv as(((Rows & _) & _ & Frozen) & _);destruct(Rows ad r Hr)as(Field & InDom & _).
cbn[ProofBatch0071.QQE.loc eval extra.OPT_MMAP]in Read;rewrite Ad in Read;cbn in Read.
rewrite !(proj1 WORD_ADD_0)in Read;destruct(classical_dec _)in Read;[|discriminate Read];rewrite Field in Read;injection Read as <-.
set(u:=set_var(strlit "t")(Val(Word(table_address r)))s)in *.
assert(Iu:xgroup_inv X s0 u hp rows R out)by exact(xinv_frame X s0 s u hp rows R out eq_refl Inv).
assert(T:has_word u(strlit "t")(table_address r))by(unfold u,has_word;apply local_at_set).
assert(K:has_word u(strlit "slot")slot)by(unfold u,has_word;rewrite local_after_set by discriminate;exact Slot).
assert(I:has_word u(strlit "idx")idx)by(unfold u,has_word;rewrite local_after_set by discriminate;exact Index).
assert(V:FLOOKUP(locals u)(strlit "new_value")=Some nv)by(unfold u;rewrite local_after_set by discriminate;exact Value).
pose proof(x_resident_any X s0 u hp rows R out ad r slot Iu Hr Query)as Key.
exact(storage_lookup_physical_word X s0 u last rows ad r hp R out slot idx nv ret base len a Iu Hr M T K I V Shape Key Low Width Bound Cell Diff Apart Rest).
Qed.
End Qa6U.

Module Qbag.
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
Import Parameters.
Import alignment.
Import QQE Ql2 QnG QU QN6 QQ Qab Qcv Qac QN QT QJ Qaf Qaa QbH Qam Qae Qad Qbc.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qayq QiB QtV QfF Qcw Qby QG Qeu.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QQE.loc "ad";Const(n2w 0)]))write_lookup).
Import Qau9 Qa5I QaGa QhU Qtb Qdf Qtj QaG QlH Qar Qah.
Import Qaxv Qa6U.
End Qbag.

Module Qde8.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi3 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qoq QDd Qat QQ Qad Qae Qfi Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLV QaG Qfu.
Import Qo0 Qti.
Import QKc Qpd Qf0.
Import QyP QaC Qaj QY.
Import Qqq QIR QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qgc QaJ Qbw Qb9 QaD Qfi QZ.
Import QLe QcL.
Import QKH QJb QMk.

Import Q4U QqN.
Import Qi7 Qtj QNI Qaa Qqa Qd4 Qah.
Local Opaque guestAst.
Import Qab Qva QaPF QaOQ QG QbH Qam.
Import Qk8.
Import Qtb Qcw Q8z QaWv QtV Qlk.
Import QfF.
Import Qcv1.
Theorem fill_catalog_private_floor {F}(start s t:state 64 F)ad tab1 accounts rv segments records zones:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start ensure_fields s ->
heap_ptr_at s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n heap_limit ->aligned 3 tab1 ->has_word s(strlit "ad")ad ->
96<=w2n ad ->w2n ad+40<=w2n tab1 ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->sourceBase<=w2n accounts ->
builder_index s ad accounts 20 24 segments (fun _ p=>records p) ->account_list_catalog s ad segments records zones ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n ad) ->
(forall caller key,reached ensure_fields s ensure_publish caller ->has_word caller(strlit "addr")key ->
w2n key+20<=dimword 64 /\forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->
evaluate(ensure_fields,s)=(Some(panSem.Return rv),t) ->
rv=ValWord ad /\exists end_fields hp fresh,heap_ptr_at t hp /\aligned 3 hp /\w2n ad+40<=w2n end_fields /\w2n end_fields<=w2n hp<=w2n heap_limit /\
builder_index t hp accounts 20 24 (with_builder_region segments ad end_fields) (fun _ p=>added_record records ad p) /\account_list_catalog t hp (with_builder_region segments ad end_fields)(added_record records ad)(added_zones zones ad fresh) /\(forall k b len,fresh k b len ->w2n ad<=w2n b) /\(exists l,gas_cell t ad 16=Word l /\forall k b len,fresh k b len ->w2n l<=w2n b) /\builder_segments_agree s t segments.
Proof.
intros M Base Enter H Low High Al A Older Old Tab Floor In Catalog Bounds Query Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(ensure_account_publish_frame s t ad tab1 rv Ms H Low High Al A Old Run)
as(caller & fin & tab2 & l1 & l2 & l3 & d1 & d2 & d3 & stop & At & Publish & Exit & Mc & AdC & Hc & S1 & S2 & L1 & D1 & L2 & D2 & L3 & D3 & Before & New).
destruct(publish_table_key caller fin rv (proj1 Mc) Publish)as(tab & key & Table & Key).
destruct accounts_key_preserved as(Entries & Good).
assert(Tc:FLOOKUP(globals caller)(strlit "bal_accounts")=Some(ValWord accounts))by(rewrite(proj2(reached_keeps_key _ _ Entries _ _ _ _ (proj1 Ms) Good At));exact Tab).
rewrite Tc in Table;injection Table as <-.
assert(Dom:memaddrs caller=memaddrs s)by(rewrite(proj2 Ms);exact(proj2 Mc)).
pose proof(extend_builder_index s caller ad stop accounts 20 24 3 segments (fun _ p=>records p) In ltac:(lia) Dom (reached_byte_order _ _ _ _ At) eq_refl (or_introl(or_introl eq_refl)) (fun b len Own=>proj2(proj2(Bounds b len Own))) Before)as Index.
pose proof(fresh_private_account_lists caller (n2w 0) ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop (New (n2w 0) ltac:(right;change(w2n(n2w 0:word 64))with 0;lia)) ltac:(lia) L1 D1 L2 D2 L3 (proj1 D3))as(Lists & Range & Apart).
assert(OldLists:account_list_catalog caller ad segments records zones).
{ refine(catalog_frame s caller ad ad segments segments records zones Catalog ltac:(lia) (fun b len Own=>proj2(proj2(Bounds b len Own))) (fun _ _ S=>S) _).
intros b len x Own Cell;apply Before;unfold contained_word in Cell;specialize(Bounds b len Own);lia. }
pose proof(catalog_add_account caller ad stop segments records zones _ OldLists (fun b len Own=>proj2(proj2(Bounds b len Own))) ltac:(lia) Lists Range Apart)as Added.
assert(Wider:builder_index caller stop accounts 20 24 (with_builder_region segments ad stop)(fun _ p=>added_record records ad p)).
{ destruct Index as[E|(Layout & Values)];[left;exact E|right;split;[exact Layout|]].
refine(terminal_table_mono caller accounts _ _ _ _ Values);intros p Known u Same;right;exact(Known u Same). }
destruct(Query caller key At Key)as(Fit & Covered).
assert(Space:forall b len,with_builder_region segments ad stop b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n stop).
{ intros b len [B|(-> & ->)];[specialize(Bounds b len B)|];lia. }
destruct(publish_account_property_frame caller fin ad stop accounts key rv (fun _ p=>added_record records ad p) (with_builder_region segments ad stop) Mc Hc
(account_publish_alignment start caller stop M Base (reached_trans _ _ _ _ _ _ Enter At) Hc) (proj2 D3) Floor AdC Tc Key Wider ltac:(intros;left;reflexivity) Space
ltac:(intros a W;destruct(Covered a W)as(b & len & B & Cell);exists b,len;split;[left;exact B|exact Cell]) Fit Publish)
as(Result & hp & Ptr & Align & Room & Next & Values & Resident & Kept).
assert(Final:builder_segments_agree caller t (with_builder_region segments ad stop)).
{ intros b len x Own Cell;change(memory(state_frame t)x=memory caller x);rewrite Exit;exact(Kept b len x Own Cell). }
split;[exact Result|exists stop,hp,(initial_list_segments l1 l2 l3 d1 d2 d3);split;[change(heap_ptr_at(state_frame t)hp);rewrite Exit;exact Ptr|split;[exact Align|split;[lia|split;[exact Room|]]]]].
split;[change(builder_index(state_frame t)hp accounts 20 24 (with_builder_region segments ad stop)(fun _ p=>added_record records ad p));rewrite Exit;exact Next|split].
- eapply catalog_frame;[exact Added|lia|intros b len Own;exact(proj2(proj2(Space b len Own)))|auto|exact Final].
- split;[intros k b len R;specialize(Range k b len R);lia|]. split.
+ exists l1;split.
* unfold gas_cell;rewrite(Final ad (w2n stop-w2n ad) _ (or_intror(conj eq_refl eq_refl))) by(unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt tab1);lia);lia).
destruct(New (n2w 0) ltac:(right;change(w2n(n2w 0:word 64))with 0;lia))as(_ & _ & Bal & _);exact(proj1(proj2(proj1 Bal))).
* intros [] b len [[-> _]|[-> _]];lia.
+ intros b len a OldSeg Cell;rewrite(Final b len a (or_introl OldSeg) Cell);apply Before;specialize(Bounds b len OldSeg);unfold contained_word in Cell;lia.
Qed.
End Qde8.

Module Qde9.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi3 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qoq QDd Qat QQ Qad Qae Qfi Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLV QaG Qfu.
Import Qo0 Qti.
Import QKc Qpd Qf0.
Import QyP QaC Qaj QY.
Import Qqq QIR QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qgc QaJ Qbw Qb9 QaD Qfi QZ.
Import QLe QcL.
Import QKH QJb QMk.

Import Q4U QqN.
Import Qi7 Qtj QNI Qaa Qqa Qd4 Qah.
Local Opaque guestAst.
Import Qva QaPF QtV QaOQ QG QbH Qam.
Import Qab QaSG QaSH.
Import QfF.
Lemma builder_index_transport {F}(s t:state 64 F)hp tab size stride segments owns:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->builder_index s hp tab size stride segments owns ->builder_index t hp tab size stride segments owns.
Proof. destruct s,t;cbn [panSem.memory panSem.memaddrs panSem.be];intros Mem Dom Endian;subst;exact(fun I=>I). Qed.
Import QcvZ Qk8.
Import Qtb Qcw QaWv Q8z Qcv1.
Import Qde8 Qa0u.
Theorem allocate_catalog_private_floor {F}(start s t:state 64 F)ad accounts key rv segments records zones:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start ensure_allocate s ->
heap_ptr_at s ad ->sourceBase<=w2n ad<=w2n heap_limit ->96<=w2n ad ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->sourceBase<=w2n accounts ->has_word s(strlit "addr")key ->
builder_index s ad accounts 20 24 segments (fun _ p=>records p) ->account_list_catalog s ad segments records zones ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n ad) ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
evaluate(ensure_allocate,s)=(Some(panSem.Return rv),t) ->
rv=ValWord ad /\exists end_fields hp fresh,heap_ptr_at t hp /\aligned 3 hp /\w2n ad+40<=w2n end_fields /\w2n end_fields<=w2n hp<=w2n heap_limit /\
builder_index t hp accounts 20 24 (with_builder_region segments ad end_fields) (fun _ p=>added_record records ad p) /\account_list_catalog t hp (with_builder_region segments ad end_fields)(added_record records ad)(added_zones zones ad fresh) /\(forall k b len,fresh k b len ->w2n ad<=w2n b) /\(exists l,gas_cell t ad 16=Word l /\forall k b len,fresh k b len ->w2n l<=w2n b) /\builder_segments_agree s t segments.
Proof.
intros M B Enter H (Low & High) Older Tab Base Key In Catalog Bounds Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(account_header_allocation s t ad accounts key rv Ms H Low High Tab Key Run)
as(entry & fin & tab1 & At & Fill & Exit & Me & He & (Lo & Hi) & Al & Ad & Old & G & Ke & Mem & Dom & Endian).
assert(EntryCatalog:account_list_catalog entry ad segments records zones).
{ eapply catalog_frame;[exact Catalog|lia|intros b len Own;exact(proj2(proj2(Bounds b len Own)))|auto|intros b len x Own Cell;rewrite Mem;reflexivity]. }
destruct(fill_catalog_private_floor start entry fin ad tab1 accounts rv segments records zones M B (reached_trans _ _ _ _ _ _ Enter At) He Lo Hi Al Ad Older Old G Base
(builder_index_transport s entry ad accounts 20 24 segments (fun _ p=>records p) Mem Dom Endian In) EntryCatalog Bounds
ltac:(intros caller k Here K;unfold has_word in K,Ke;rewrite(account_publish_addr F entry caller (proj1 Me) Here),Ke in K;injection K as <-;exact(conj Fit Query)) Fill)
as(Result & end_fields & hp & fresh & Ptr & Align & Size & Room & Next & Lists & NewRange & (l & Offset & FloorList) & Kept).
split;[exact Result|exists end_fields,hp,fresh;split;[change(heap_ptr_at(state_frame t)hp);rewrite Exit;exact Ptr|split;[exact Align|split;[exact Size|split;[exact Room|]]]]].
split;[change(builder_index(state_frame t)hp accounts 20 24 (with_builder_region segments ad end_fields)(fun _ p=>added_record records ad p));rewrite Exit;exact Next|split].
- eapply catalog_frame;[exact Lists|lia| |auto|].
+ intros b len [S|(-> & ->)];[specialize(Bounds b len S)|];lia.
+ intros b len x S C;change(memory(state_frame t)x=memory fin x);rewrite Exit;reflexivity.
- split;[exact NewRange|]. split.
+ exists l;split;[change(gas_cell(state_frame t)ad 16=Word l);rewrite Exit;exact Offset|exact FloorList].
+ intros b len a OldSeg Cell;change(memory(state_frame t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Kept b len a OldSeg Cell),Mem;reflexivity.
Qed.
End Qde9.

Module QaBG.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi3 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qoq QDd Qat QQ Qad Qae Qfi Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLV QaG Qfu.
Import Qo0 Qti.
Import QKc Qpd Qf0.
Import QyP QaC Qaj QY.
Import Qqq QIR QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qgc QaJ Qbw Qb9 QaD Qfi QZ.
Import QLe QcL.
Import QKH QJb QMk.

Import Q4U QqN.
Import Qi7 Qtj QNI Qaa Qqa Qd4 Qah.
Local Opaque guestAst.
Import Qva QaPF QtV QaOQ QG QbH Qam.
Import Qab QaSG QaSH.
Import Qadr QaWu Qk8 QaUx QabS QkS.
Import Qcw QaWv Q8z Qa0u.
Import QfF.
Import Qde9 Qa2Z.
Definition private_catalog_creation {F}(s:state 64 F)ptr records zones (rs:word 64->Prop)(zs:list_zones):=
(forall p,rs p ->records p \/p=ptr) /\forall b len,catalog_regions rs zs b len ->
catalog_regions records zones b len \/exists l,gas_cell s ptr 16=Word l /\w2n l<=w2n b.
Theorem ensure_private_catalog_creation {F}(start s t:state 64 F)hp accounts key ptr segments records zones:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn_bal_ensure_account)s ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->96<=w2n hp ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->has_word s(strlit "addr")key ->
builder_index s hp accounts 20 24 segments (fun _ p=>records p) ->account_list_catalog s hp segments records zones ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
evaluate(function_body guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists next more records' zones',heap_ptr_at t next /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
(forall b len,segments b len ->more b len) /\(forall b len,more b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n next) /\
builder_index t next accounts 20 24 more (fun _ p=>records' p) /\account_list_catalog t next more records' zones' /\records' ptr /\directory_growth hp segments records zones more records' zones' /\private_catalog_creation t ptr records zones records' zones' /\builder_segments_agree s t segments.
Proof.
intros M B Enter H Al High Older Table Key In Catalog Bounds Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(builder_index_values s hp accounts 20 24 segments (fun _ p=>records p) In)as(Layout & Values).
pose proof(table_address_floor s hp accounts 20 24 Ms Layout)as Base.
pose proof(builder_root_floor s accounts hp Ms Layout)as Low.
destruct(account_lookup_paths s t accounts key ptr records Ms Table Key Values Run)as[(Member & Fr)|(entry & fin & At & Tail & Pre & K & Exit)].
- exists hp,segments,records,zones;split;[change(heap_ptr_at(state_frame t)hp);rewrite Fr;exact H|split;[exact Al|split;[lia|split;[auto|split;[exact Bounds|]]]]].
split;[change(builder_index(state_frame t)hp accounts 20 24 segments (fun _ p=>records p));rewrite Fr;exact In|split].
+ eapply catalog_same_frame;[exact Fr|intros b len S;exact(proj2(proj2(Bounds b len S)))|exact Catalog].
+ split;[exact Member|split;[apply directory_growth_refl|]]. split;[split;intros;left;assumption|]. intros b len a Seg Cell;change(memory(state_frame t)a=memory s a);rewrite Fr;reflexivity.
- assert(He:heap_ptr_at entry hp)by(change(heap_ptr_at(state_frame entry)hp);rewrite Pre;exact H).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord accounts))by(change(FLOOKUP(globals(state_frame entry))(strlit "bal_accounts")=Some(ValWord accounts));rewrite Pre;exact Table).
assert(Ie:builder_index entry hp accounts 20 24 segments (fun _ p=>records p))by(change(builder_index(state_frame entry)hp accounts 20 24 segments (fun _ p=>records p));rewrite Pre;exact In).
assert(Ce:account_list_catalog entry hp segments records zones)by(eapply catalog_same_frame;[exact Pre|intros b len S;exact(proj2(proj2(Bounds b len S)))|exact Catalog]).
destruct(allocate_catalog_private_floor start entry fin hp accounts key (ValWord ptr) segments records zones M B (reached_trans _ _ _ _ _ _ Enter At) He (conj Low High) Older Te Base K Ie Ce Bounds Query Fit Tail)
as(Result & end_fields & next & fresh & Ptr & Align & Size & Room & Next & Rows & NewRange & (l & Slot & ListBase) & Kept).
injection Result as Eq;subst ptr.
exists next,(with_builder_region segments hp end_fields),(added_record records hp),(added_zones zones hp fresh);split;[change(heap_ptr_at(state_frame t)next);rewrite Exit;exact Ptr|split;[exact Align|split;[lia|split;[intros;left;assumption|split]]]].
+ intros b len [Old|(-> & ->)];[specialize(Bounds b len Old)|];lia.
+ split;[change(builder_index(state_frame t)next accounts 20 24 (with_builder_region segments hp end_fields)(fun _ p=>added_record records hp p));rewrite Exit;exact Next|split].
* eapply catalog_same_frame;[exact Exit|intros b len [S|(-> & ->)];[specialize(Bounds b len S)|];lia|exact Rows].
* split;[left;reflexivity|split;[split;[intros;left;assumption|split;[intros p [->|R];[right;lia|left;exact R]|apply region_transition_new_record;exact NewRange]]|]]. split.
-- split;[intros p [->|Old];tauto|].
intros b len (p & kind & A & Z);unfold added_zones in Z;destruct(decide(p=hp))as[->|N].
++ right;exists l;split;[change(gas_cell(state_frame t)hp 16=Word l);rewrite Exit;exact Slot|exact(ListBase kind b len Z)].
++ left;exists p,kind;destruct A as[Eq|Old];[congruence|auto].
-- intros b len a Seg Cell;change(memory(state_frame t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Kept b len a Seg Cell);change(memory(state_frame entry)a=memory s a);rewrite Pre;reflexivity.
Qed.
End QaBG.

Module QaDf.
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
Import QN QT QU Qaj QY QaT QaC QaI Qi3 Qa6 Qhz.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qoq QDd Qat QQ Qad Qae Qfi Qa8 QlC QZ Qau QaB.
Import QHv QaA.
Import QLI.
Import QLV QaG Qfu.
Import Qo0 Qti.
Import QKc Qpd Qf0.
Import QyP QaC Qaj QY.
Import Qqq QIR QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qgc QaJ Qbw Qb9 QaD Qfi QZ.
Import QLe QcL.
Import QKH QJb QMk.

Import Q4U QqN.
Import Qi7 Qtj QNI Qaa Qqa Qd4 Qah.
Local Opaque guestAst.
Import Qva QaPF QtV QaOQ QG QbH Qam.
Import Qab QaSG QaSH.
Import Qadr QaWu Qk8 QaUx QabS QkS.
Import Qcw QaWv Q8z Qa0u.
Import Qa2Z.
Import QfF.
Import QaBG.
Theorem catalog_directory_ensure_private {F}(start s t:state 64 F)hp tab segments records zones key ptr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn_bal_ensure_account)s ->
catalog_directory s hp tab segments records zones ->aligned 3 hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")key ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
evaluate(function_body guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists stop more rs zs,aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\rs ptr /\
(forall b len,segments b len ->more b len) /\builder_segments_agree s t segments /\directory_growth hp segments records zones more rs zs /\private_catalog_creation t ptr records zones rs zs /\catalog_directory t stop tab more rs zs.
Proof.
intros M Base Enter (H & Name & Floor & Bounds & Index & Lists) Al High Key Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(builder_index_values s hp tab 20 24 segments (fun _ p=>records p) Index)as(Layout & _).
pose proof(builder_root_floor s tab hp Ms Layout)as Low.
destruct(ensure_private_catalog_creation start s t hp tab key ptr segments records zones M Base Enter H Al High ltac:(unfold sourceBase in Low;lia) Name Key Index Lists Bounds Query Fit Run)
as(stop & more & rs & zs & Ptr & Align & Grow & Ext & Sized & Next & Post & Member & Progress & Private & Kept).
exists stop,more,rs,zs;split;[exact Align|split;[exact Grow|split;[exact Member|split;[exact Ext|split;[exact Kept|split;[exact Progress|split;[exact Private|]]]]]]].
split;[exact Ptr|split;[|exact(conj Floor(conj Sized(conj Next Post)))]].
rewrite(run_keeps_key _ _ (proj1 accounts_key_preserved)(function_body guestFn_bal_ensure_account,s)(proj1 Ms) eq_refl _ _ Run);exact Name.
Qed.
End QaDf.

Module Qa8u.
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
Import Parameters.
Import alignment.
Import QQE Ql2 QnG QU QN6 QQ Qab Qcv Qac QN QT QJ Qaf Qaa QbH Qam Qae Qad Qbc.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qayq QiB QtV QfF Qcw Qby QG Qeu.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QQE.loc "ad";Const(n2w 0)]))write_lookup).
Import Qar QY QaDf QaBG.
End Qa8u.

Module Qdfa.
Import Base Classical.
Import words.
Import panSem.
Import Qcw QfF Qk8 Qtb Qdf Qam QY.
Open Scope N_scope.

Definition private_directory_piece {F}(s:state 64 F)(records:word 64->Prop)(b:word 64) len:=
(records b /\len=40) \/exists ad kind,records ad /\gas_cell s ad(account_list_offset kind)=Word b /\len=24.

Theorem private_directory_growth_apart {F}(t:state 64 F)hp top tab parts records zones more rs zs (c:word 64) k:
directory_growth hp parts records zones more rs zs ->catalog_directory t top tab more rs zs ->
w2n c+k<=w2n hp ->(forall ad,records ad ->segment_apart ad 40 c k) ->
(forall b len,catalog_regions records zones b len ->segment_apart b len c k) ->
forall b len,private_directory_piece t rs b len ->segment_apart b len c k.
Proof.
intros(_ & GrowRecords & GrowZones) (_ & _ & _ & _ & _ & Lists) Below Recs Zones b len [(R & ->)|(ad & kind & R & Slot & ->)].
- destruct(GrowRecords b R)as[Old|New];[exact(Recs b Old)|right;lia].
- destruct(catalog_header_cover t top more rs zs ad kind b Lists R Slot)as(base & n & Region & Start & End).
destruct(GrowZones base n(ex_intro _ ad(ex_intro _ kind(conj R Region))))as[Old|Fresh];[|right;lia].
destruct(Zones base n Old);[left|right];lia.
Qed.
End Qdfa.

Module Qwh.
Import Base Classical.
Import words.
Import panSem.
Import QvD Qre QaD QcE Qe7 Qej Qam Qg5 Qad Qae QU Qb9 Qe4 QcS QY.
Open Scope N_scope.

Theorem account_table_piece_apart {F}(s:state 64 F) hp tab P vals parts b n c k:
accounts_state s hp tab P vals ->directory_table_piece s hp tab 20 24 parts b n ->
P c k ->segment_apart b n c k.
Proof.
intros Ac (ks & ns & ord & pos & cap & Layout & Limit & Min & Count & _ & Piece) Owned.
assert(Use:forall keys nodes order p capacity,insertion_table_layout s tab keys nodes order p 20 24 capacity ->
gas_cell s tab 80=Word(n2w capacity) ->w2n order+(capacity+1)*8<=w2n hp ->
separated_segments P tab 24 keys nodes order capacity ->segment_apart b n c k).
{ intros keys nodes order p capacity Other Read Bound Sep.
destruct Layout as(_ & _ & _ & _ & _ & _ & _ & (_ & Keys) & (_ & Nodes) & _ & (_ & Order)).
destruct Other as(_ & _ & _ & _ & _ & _ & _ & (_ & Keys') & (_ & Nodes') & _ & (_ & Order')).
rewrite Keys in Keys';injection Keys' as <-;rewrite Nodes in Nodes';injection Nodes' as <-;rewrite Order in Order';injection Order' as <-.
rewrite Count in Read;injection Read as Eq;rewrite !N.mod_small in Eq by(pose proof(w2n_lt hp);lia);subst capacity.
destruct(Sep c k Owned)as(T & K & N' & O).
destruct Piece as[[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]];unfold segment_apart in *;tauto. }
destruct Ac as[(keys & nodes & order & half & Ly & Head & _ & _ & _ & _ & _ & End & Sep)|
((keys & nodes & order & half & p & next & Sep & ((Ly & Head) & _) & _ & _ & _ & _ & _ & _ & End) & _)].
- exact(Use _ _ _ _ _ Ly (proj2(Head 80(n2w(2*half)) ltac:(auto))) End Sep).
- exact(Use _ _ _ _ _ Ly (proj2(Head 80(n2w(2*half)) ltac:(auto))) End Sep).
Qed.

Import QnG Qar Qtb Qdf.
Theorem storage_directory_pieces_apart {F}(s:state 64 F)hp tab registry R X parts records zones rec r:
accounts_inv s hp tab registry R X ->registry rec r ->
(forall b len,(records b /\len=40 \/exists ad kind,records ad /\gas_cell s ad(account_list_offset kind)=Word b /\len=24) ->
(forall c k,instance_segments r c k ->segment_apart b len c k) /\(forall c k,R c k ->segment_apart b len c k)) ->
forall b len,directory_read_piece s hp tab parts records zones b len ->
(forall c k,instance_segments r c k ->segment_apart b len c k) /\(forall c k,R c k ->segment_apart b len c k).
Proof.
intros(_ & _ & Accounts) Row Other b len [Table|Memory];[|exact(Other b len Memory)].
split;intros c k Owned;apply(account_table_piece_apart s hp tab (prot_regions registry R X)(acc_vals registry) parts b len c k Accounts Table).
- right;right;exists rec,r;exact(conj Row(or_introl Owned)).
- left;exact Owned.
Qed.
End Qwh.

Module Qsb.
Import Base Classical.
Import words.
Import panSem.
Import Qcw QfF Qk8 Qtb Qdf Qam QY QaBG Qdfa Qar Ql2 Qwh QnG QHJ Qb0 Qd1 Qh4.

Open Scope N_scope.
Definition private_storage_apart (registry:word 64->table_instance->Prop) (R:word 64->N->Prop) records zones:=
forall c k,R c k \/(exists p r,registry p r /\instance_segments r c k) ->
(forall ad,records ad ->segment_apart ad 40 c k) /\forall b len,catalog_regions records zones b len ->segment_apart b len c k.

Theorem ensured_storage_separation {F} X(origin s u:state 64 F)hp h rows nextrows R out tab parts records zones more rs zs ptr r:
xgroup_inv X origin s hp rows R out ->catalog_directory s hp tab parts records zones ->
accounts_inv u h tab nextrows R X ->nextrows ptr r ->catalog_directory u h tab more rs zs ->
(rows ptr r \/exists l,ptr=hp /\gas_cell u ptr 16=Word l /\forall c k,instance_segments r c k ->w2n ptr+40<=w2n c /\w2n c+k<=w2n l) ->
directory_growth hp parts records zones more rs zs ->private_catalog_creation u ptr records zones rs zs ->
private_storage_apart rows R records zones ->forall b len,directory_read_piece u h tab more rs zs b len ->
(forall c k,instance_segments r c k ->segment_apart b len c k) /\(forall c k,R c k ->segment_apart b len c k).
Proof.
intros Group Cat Accounts Row Current Origin Grow (Created & NewZones) Apart.
refine(storage_directory_pieces_apart u h tab nextrows R X more rs zs ptr r Accounts Row _).
intros b len Private.
assert(Old:forall c k,w2n c+k<=w2n hp ->(R c k \/exists p q,rows p q /\instance_segments q c k) ->segment_apart b len c k).
{ intros c k End Member;destruct(Apart c k Member)as(Rec & Zones).
exact(private_directory_growth_apart u hp h tab parts records zones more rs zs c k Grow Current End Rec Zones b len Private). }
split.
- intros c k Seg;destruct Origin as[Existing|(l & -> & Offset & Extent)].
+ apply Old;[|right;exists ptr,r;auto].
destruct(proj1(proj1(proj1 Group))ptr r Existing)as(_ & _ & (_ & Ready & _) & _).
exact(proj2(proj2(row_segment_bounds s hp r c k Ready Seg))).
+ destruct(Extent c k Seg)as(Low & High);destruct Cat as(_ & _ & _ & Bounds & _ & Catalog).
destruct Catalog as[Lists Recs Coverage RecordApart ListApart Limit].
destruct Private as[(Member & ->)|(ad & kind & Member & Slot & ->)].
* destruct(Created b Member)as[Was| ->];[|left;exact Low].
destruct(Recs b Was)as(v & n & O & Start & End);specialize(Bounds v n O);left;lia.
* destruct(catalog_header_cover u h more rs zs ad kind b (proj2(proj2(proj2(proj2(proj2 Current))))) Member Slot)as(v & n & Zone & Start & End).
destruct(NewZones v n(ex_intro _ ad(ex_intro _ kind(conj Member Zone))))as[(q & j & Src & Z)|(l' & Observed & Floor)].
-- specialize(Limit q j v n Src Z);left;lia.
-- rewrite Offset in Observed;injection Observed as <-;right;lia.
- intros c k L;apply Old;[exact(proj2(proj2(proj1(proj2 Group)c k L)))|left;exact L].
Qed.
End Qsb.

Module Qbah.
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
Import Parameters.
Import alignment.
Import QQE Ql2 QnG QU QN6 QQ Qab Qcv Qac QN QT QJ Qaf Qaa QbH Qam Qae Qad Qbc.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qayq QiB QtV QfF Qcw Qby QG Qeu.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QQE.loc "ad";Const(n2w 0)]))write_lookup).
Import Qau9 Qa5I QaGa QhU Qtb Qdf Qtj QaG QlH Qar Qah.
Import Qaxv Qa6U.
Import Qa8u Qsb.
End Qbah.

Module QaLb.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz QbZ Qb2 QdY QY Qap.
Open Scope N_scope.

Import alignment.
Import QdH QbI Qd7 QgA QbW QbK Qar Qbj Qa2 QjV Qho Qbd QaR Qdu QiB QdC QbT Qlg QiM Qam Qd3 Qad.
Import QaH QrN Qaw.
Import QaJ Qh4 Quo QiX QET QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhU Qdf Qbi QaQ QaE Qfw Qcw Qa3 Qbe Qb8 Qcq QjX Qds.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb2 QZ QaE Qfw Qdh QQ Qab Qbd Qg6 Qac QJ Qhq QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbi Qa2 Qa3 Qbe Qb8 Qcq QaR QaX QaQ.
Import QkL QiP Qio.
Import QuW QF9 QfF Qtb.
Import QdI Qn6 QHK Qdh Qjd.
Import Qbl.
Import QxQ.
Import QgX.

Import Qhy.
Theorem registered_scan_transports_witness {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top (X:word 64->N->Prop) extra (post:word 64->(word 64->N->Prop)->(word 64->Prop)->list_zones->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
mapped s ->registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns extra ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
covers_runtime_lookup s bs tx msg owns X ->
(forall parts records zones old fresh,extra hp parts records zones ->catalog_directory s hp dir parts records zones ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row s tx)tx_rows fresh ->
reusable_instance_group s hp (plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) ->
(forall r,List.In r(old++fresh) ->catalog_separates_table parts records zones r) ->
exists more rs zs,directory_growth hp parts records zones more rs zs /\catalog_directory t top dir more rs zs /\post top more rs zs) ->
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->forall b n,instance_segments ix b n ->X b n) ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall b n a,X b n ->contained_word b n a ->memory t a=memory s a) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns post.
Proof.
intros owns M (Tables & h0 & parts & records & zones & old & fresh & index & H0 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & ((Packet & Heat) & Evidence) & IX) H Stop Al Span Cover DirCover IxCover G Dom Byte Keep.
unfold heap_ptr_at in H0,H;rewrite H in H0;injection H0 as <-.
pose proof Tables as(h & os & fs & ws & Ptr & _ & Max & Bl & Tr & Fence & Msg & Top & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Tables H)as(os0 & fs0 & ws0 & Block & Tx & Warm & Gr & Recover).
assert(Read:forall a,lookup_layout_cell bs tx msg ((os0++fs0)++ws0)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os0 fs0 ws0 H Block Tx Warm Gr a C)as(b & n' & O & Word);exact(Keep b n' a O Word). }
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a).
{ intros r I b k a Seg Word;apply Read;right;right;right;exists r,b,k;auto. }
assert(BoEq:old=os0).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs /\n=80 \/ b=tx /\n=72 \/ b=msg /\ n=176) ->contained_word b n a ->memory t a=memory s a).
{ intros b k a [[-> ->]|[[-> ->]|[-> ->]]] W;apply Read;unfold lookup_layout_cell;tauto. }
assert(Full:runtime_tables_owning t bs tx msg fence first owns).
{ apply(Recover t top Stop Al Span (G (strlit "bs") ltac:(cbn;tauto)) (G (strlit "ts") ltac:(cbn;tauto)) Dom Byte).
intros a [C|[C|[C|(r & base & k & I & S & C)]]];[apply(FKeep _ _ _ (or_introl(conj eq_refl eq_refl)) C)|apply(FKeep _ _ _ (or_intror(or_introl(conj eq_refl eq_refl))) C)|apply(FKeep _ _ _ (or_intror(or_intror(conj eq_refl eq_refl))) C)|exact(RowWords r I base k a S C)]. }
destruct(DirCover parts records zones old fresh Evidence Dir B T Group Sep)as(more & rs & zs & Step & Dt & Post).
assert(Protect:forall b k,catalog_protected_region parts records zones b k ->catalog_protected_region more rs zs b k).
{ intros b k O;pose proof O as((q & m & Q & A & E) & _);pose proof(proj1(proj2(proj2(proj2 Dir))) q m Q).
apply(catalog_protected_region_after_growth hp _ _ _ _ _ _ _ _ O ltac:(lia)Step). }
assert(Move:forall r,instance_ready s hp r ->(forall b k a,instance_segments r b k ->contained_word b k a ->memory t a=memory s a) ->instance_ready t top r).
{ intros r (Base & W & Wide & Live) Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live(proj1 Span) W eq_refl Dom Byte Kept). }
assert(Ix:instance_ready t top index).
{ apply(Move index Ready);intros b k a Seg Word;exact(Keep b k a(IxCover index Name Ready b k Seg) Word). }
assert(HeatT:catalog_warm_rows t top more rs zs msg).
{ split;[exact(Protect _ _ (proj1 Heat))|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I))))as R.
split;[|intros b k S;apply Protect;exact(catalog_bound_warm_rows s hp parts records zones msg Heat ws0 Warm (fun q J=>proj1(proj1 Gr q(in_or_app _ _ _ (or_intror J)))) r I b k S)].
destruct R as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(reusable_contents_frame s t hp top _ _ _ (table_lanes r)_ Live (proj1 Span) W eq_refl Dom Byte
(fun b k a=>RowWords r(in_or_app _ _ _ (or_intror I))b k a)). }
split;[exact Full|exists top,more,rs,zs,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
- eapply runtime_group_data_frame;[exact Group|exact(proj1 Span)|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _ (or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _ (or_introl I)))].
destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply(FKeep tx 72 _ (or_intror(or_introl(conj eq_refl eq_refl)))).
unfold contained_word;assert(i+8<=72)by(cbn in Off;lia);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros r I b k S;apply Protect;exact(Sep r I b k S).
- rewrite G by(cbn;tauto);exact Name.
- intros b k S;apply Protect;exact(Safe b k S).
- exact(catalog_address_floor_after_growth hp dir _ _ _ _ _ _ floor Floor Bound Step).
- destruct Regions as(Bs & TxR & Ce & Bu & Ky);repeat first[split;[apply Protect;assumption|]|apply Protect;assumption].
- exact(conj(conj (Protect _ _ Packet) HeatT) Post).
Qed.
End QaLb.

Module Qb9X.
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
Import Parameters.
Import Qal8 QalC QQE QKH Qbw QNI QaiT QMk QJb QaG Qad Qae QU QJ Qaf QaJ QHJ Qaa Qac QQ QN QT QZ QY.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem ensure_account_publish_storage_extent {F}(s t:state 64 F)ad tab1 ret:
mapped s ->heap_ptr_at s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n heap_limit ->aligned 3 tab1 ->has_word s(strlit "ad")ad ->
w2n ad+40<=w2n tab1 ->evaluate(ensure_fields,s)=(Some(panSem.Return ret),t) ->
exists (caller fin:state 64 F) tab2 l1 l2 l3 d1 d2 d3 stop,stored_record_table caller ad tab1 l1(Build_record_table 0 32 32 4) /\heap_aligned caller /\FLOOKUP(locals caller)(strlit "addr")=FLOOKUP(locals s)(strlit "addr") /\reached ensure_fields s ensure_publish caller /\evaluate(ensure_publish,caller)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\mapped caller /\has_word caller(strlit "ad")ad /\heap_ptr_at caller stop /\w2n tab1+88<=w2n tab2 /\w2n tab2+88<=w2n l1 /\
w2n l1+24<=w2n d1 /\w2n d1+160<=w2n l2 /\w2n l2+24<=w2n d2 /\w2n d2+64<=w2n l3 /\w2n l3+24<=w2n d3 /\w2n d3+48<=w2n stop<=w2n heap_limit /\
(forall a,w2n a+8<=w2n ad ->memory caller a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l1 ->fresh_builder_account caller out ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop.
Proof.
intros M H Low High Al A Old Run;rewrite ensure_fields_schedule in Run.
destruct(table_stage_frame_tail_addr s t 0 _ ad tab1 ret M H Low High Al A ltac:(lia) Old Run)as(u & fin1 & tab2 & P1 & (Mu & Hu & Au & AdU & Space1 & T1 & Keep1) & Tail1 & Mem & KA1).
destruct(assigned_table_stage_tail_addr u fin1 8 _ ad tab2 ret Mu Hu ltac:(lia) (proj2 Space1) Au AdU ltac:(lia) ltac:(lia) Tail1)
as(v & l1 & P2 & (Mv & Hv & Av & AdV & Space2 & T2 & Keep2) & Tail2 & KA2).
destruct(ensure_list_frame_publication_ready v fin1 ad l1 ret Mv Hv (proj2 Space2) AdV ltac:(lia) Tail2)
as(caller & fin & l2 & l3 & d1 & d2 & d3 & stop & HA & KA3 & P3 & Publish & Exit & Mc & AdC & Hc & L1 & S1 & L2 & S2 & L3 & S3 & Keep3 & Lists).
assert(T1v:stored_record_table v ad tab1 l1(Build_record_table 0 32 32 4)).
{ apply(carry_empty_builder_table u v ad tab1 tab2 l1 0 [8] Mu Mv T1);try lia;try solve[cbn;intuition lia].
intros a Bound Off;apply Keep2;[exact Bound|apply Off;cbn;auto]. }
assert(Carry:forall off tab,(off=0 \/off=8) ->w2n ad+40<=w2n tab ->stored_record_table v ad tab l1(Build_record_table off 32 32 4) ->
stored_record_table caller ad tab stop(Build_record_table off 32 32 4)).
{ intros off tab Id Below T;apply(carry_empty_builder_table v caller ad tab l1 stop off [16;24;32] Mv Mc T);try lia;try solve[cbn;intuition lia];exact Keep3. }
exists caller,fin,tab2,l1,l2,l3,d1,d2,d3,stop;split.
{ apply(carry_empty_builder_table v caller ad tab1 l1 l1 0 [16;24;32] Mv Mc T1v);try lia;try solve[cbn;intuition lia];exact Keep3. }
split;[exact HA|];split;[rewrite KA3,KA2,KA1;reflexivity|];split;[rewrite ensure_fields_schedule;exact(reached_trans _ _ _ _ _ _ P1 (reached_trans _ _ _ _ _ _ P2 P3))|].
split;[exact Publish|split;[exact(eq_trans Mem Exit)|split;[exact Mc|split;[exact AdC|split;[exact Hc|]]]]].
split;[lia|split;[lia|split;[exact L1|split;[exact S1|split;[exact L2|split;[exact S2|split;[exact L3|split;[exact S3|]]]]]]]].
split.
{ intros a LowA;assert(Away:forall i,i<=32 ->a<>(ad+n2w i)%w).
{ intros i Bound Eq;rewrite Eq in LowA;rewrite frame_slot_offset in LowA by(pose proof(w2n_lt tab1);lia);lia. }
rewrite Keep3,Keep2,Keep1;try reflexivity;try lia;try(apply Away;lia).
intros i [<-|[<-|[<-|[]]]];apply Away;lia. }
intros out Order;split;[apply Carry;[now left|exact Old|exact T1v]|split;[apply Carry;[now right|lia|exact T2]|exact(Lists out Order)]].
Qed.
End Qb9X.

Module QHw.
Import Base Classical.
Import words.
Import panSem.
Import QvD Qre QaD QcE Qe7 Qej Qam Qg5 Qad Qae QU Qb9 Qe4 QcS QY.
Open Scope N_scope.

Import Qwh QlH Qcw QtV Qafr.
Lemma accounts_at_table_piece {F}(s:state 64 F)hp dir P vals ks ns ord half b n:
accounts_at s hp dir P vals ks ns ord half ->
table_segment dir ks ns ord(2*half)24 b n ->directory_table_piece s hp dir 20 24 P b n.
Proof.
intros[(Ly & Head & _ & Min & _ & _ & _ & End & Sep)|
(pos & next & Sep & ((Ly & Head) & _) & _ & _ & Min & _ & _ & _ & End & _)] Piece.
- exists ks,ns,ord,(n2w 0),(2*half);split;[exact Ly|split;[exact End|split;[lia|]]];exact(conj(proj2(Head 80(n2w(2*half)) ltac:(auto)))(conj Sep Piece)).
- exists ks,ns,ord,pos,(2*half);split;[exact Ly|split;[exact End|split;[lia|]]];exact(conj(proj2(Head 80(n2w(2*half)) ltac:(auto)))(conj Sep Piece)).
Qed.

Lemma account_table_apart_catalog_zone {F}(s:state 64 F)hp dir P vals ks ns ord half parts records zones b n ad k p len:
accounts_at s hp dir P vals ks ns ord half ->table_segment dir ks ns ord(2*half)24 b n ->
catalog_directory s hp dir parts records zones ->records ad ->zones ad k p len ->segment_apart b n p len.
Proof.
intros AT Seg (_ & _ & _ & _ & Index & Lists) Rec Zone.
destruct(catalog_coverage _ _ _ _ _ Lists ad k p len Rec Zone)as(q & span & Protected & Start & End).
pose proof(accounts_at_table_piece s hp dir P vals ks ns ord half b n AT Seg)as Piece.
pose proof(account_table_piece_apart s hp dir parts (framed_builder_value s parts (fun _ x=>records x)) P b n q span Index Piece Protected)as [Before|After];unfold segment_apart;lia.
Qed.
End QHw.

Module Qa5J.
Import Base Classical.
Import words alignment.
Import panSem.
Import string.
Import mlstring.
Import Ast.
Import Parameters.
Import QvD QlH QHw Qwh Qam Qej QaD Qht QtV Qcw QbH QT Qad QU QY QQ Qae.
Open Scope N_scope.

Lemma accounts_with_both_regions {F}(s:state 64 F)hp tab P Q v w:
sourceBase<=w2n tab ->accounts_state s hp tab P v ->accounts_state s hp tab Q w ->
accounts_state s hp tab(fun b len=>P b len \/Q b len)v.
Proof.
intros Low A B;destruct(accounts_at_intro _ _ _ _ _ A)as(ks & ns & ord & half & AT).
apply(accounts_at_elim _ _ _ _ _ ks ns ord half).
assert(Sep:separated_segments (fun b len=>P b len \/Q b len)tab 24 ks ns ord(2*half)).
{ apply separated_from_parts;intros b n [Own|Own] c k Seg.
- exact(proj2(proj2(proj2(accounts_at_segments s hp tab P v ks ns ord half Low AT c k Seg)))b n Own).
- exact(account_table_piece_apart s hp tab Q w P c k b n B (accounts_at_table_piece s hp tab P v ks ns ord half c k AT Seg)Own). }
destruct AT as[(Ly & Hd & Em & Mn & Ak & An & Ao & End & _)|
(pos & next & _ & Ready & Nx & Twice & Mn & Ak & An & Ao & End & Rows)].
- left;exact(conj Ly(conj Hd(conj Em(conj Mn(conj Ak(conj An(conj Ao(conj End Sep)))))))).
- right;exists pos,next;exact(conj Sep(conj Ready(conj Nx(conj Twice(conj Mn(conj Ak(conj An(conj Ao(conj End Rows))))))))).
Qed.

Definition physical_account_query {F}(s:state 64 F)(hp tab key:word 64):=
exists (Q:word 64->N->Prop) vals,accounts_state s hp tab Q vals /\
(forall b len,Q b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\
forall a,query_words key 20 a ->exists b len,Q b len /\contained_word b len a.

Lemma physical_account_query_frame {F}(s t:state 64 F)hp top tab key:
physical_account_query s hp tab key ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->physical_account_query t top tab key.
Proof.
intros(Q & vals & A & Fits & Cover) Grow Dom Byte Keep.
exists Q,vals;split;[exact(accounts_state_frame_extend s t hp top tab Q Q vals vals A Grow Dom Byte (fun b len O=>or_introl O)(fun v O=>O)Keep)|].
split;[intros b len O;specialize(Fits b len O);lia|exact Cover].
Qed.

Lemma catalog_physical_account_query {F}(s:state 64 F)hp tab parts records zones key:
catalog_directory s hp tab parts records zones ->
(forall a,query_words key 20 a ->exists b len,parts b len /\contained_word b len a) ->physical_account_query s hp tab key.
Proof.
intros(_ & _ & _ & Fits & Index & Lists) Cover.
exists parts,(framed_builder_value s parts(fun _ ad=>records ad));exact(conj Index(conj Fits Cover)).
Qed.

Theorem accounts_publish_physical_key {F}(s t:state 64 F) heap acc owns vals key ad ret:
accounts_state s heap acc owns vals ->(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n heap) ->
physical_account_query s heap acc key ->w2n key+20<=dimword 64 ->
heap_ptr_at s heap ->aligned 3 heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n acc ->
mapped s ->has_word s(strlit "t")acc ->has_word s(strlit "key")key ->has_word s(strlit "value")ad ->vals ad ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n heap<=w2n stop<=w2n heap_limit /\accounts_state t stop acc owns vals /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros State Bounds (Q & vs & Other & QB & Qry) Fit Hp Al Limit Base M T K V Own Run.
destruct(accounts_publish s t heap acc (fun b len=>owns b len \/Q b len) vals key ad ret
(accounts_with_both_regions s heap acc owns Q vals vs Base State Other)
ltac:(intros b len [I|I];[apply Bounds|apply QB];exact I)
ltac:(intros a W;destruct(Qry a W)as(b & n & I & C);exists b,n;exact(conj(or_intror I)C))
Fit Hp Al Limit Base M T K V Own Run)as(top & H & A & Span & Both & Keep).
exists top;refine(conj H(conj A(conj Span(conj _ (fun b n a I=>Keep b n a(or_introl I)))))).
exact(accounts_state_frame_extend t t top top acc _ owns vals vals Both(N.le_refl _)eq_refl eq_refl (fun b n I=>or_introl(or_introl I))(fun v I=>I)(fun a _=>eq_refl)).
Qed.
End Qa5J.

Module Qdfb.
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
Import Parameters.
Import QN QT QU Qcy Qfi QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Import QY9 Qcs QfG QaZ QXm.
Import QY Qaj Qci QJI Qc9.
Import Qah Qad Qae QaG Qam Qfu QyP Qpd QaeU.
Import QNY QOc.
Import QN6 Qafs Qo0 QN5.
Import alignment.
Import Qar Qb0 Qof QXP QAy QQN Qh4 QiX Qd1 Qef QaX QAA QfW Qh7.

Import Qfu Qo0 QKc.
Import Qqq QyP Qpd Qti Qdw Qba QVz Qafc Qadb Qbw.
Import Qe4 Qg5 Qej QcO Qj1 QkO Qi7 QcE Qe7.
Import QwB QcS QaD Qad5 Qaf QbA QG.
Import Qf0 QhE Qt1 QRb QaeG.

Import Qht.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaT.
Import Qat QaA Qer Qf3 QJ QaG Qam QbH QqN QN2 QCn Qcf.
Import QQA QmO Qb9 QmB QNY QaeV QN5 QOc QQE.
Import SourceSemantics.
Import extra.
Import Qht Qcs QCn Qf3 QaA QmB QN2 QqN.

Import Qej.
Import QaeW.
Import Qkq Qg2 QdS QaN QlK Qof.



Import QZI.

Import QaF QaO QqM Qj2 Qgz QdG Qm5 Qft QfY QaB Qkl Qa6.
Import Qaq QcP Qha Qji QgY Qi1 Qhf QjP Qpu QqK Qdt QlB.
Import Qsy QCd QFw Qa1 QgB Q0F QadS Qsk QiT QUu Qaas.
Import QUC Qh9 Qju QTs Qae8 QtQ Qf4 QlC QeN Qab4 QR0 Qra.
Import QT0 QBo QTJ QhM QVc QCy QUW QW5 QW6 QYH.
Import QD6 QTK QjW QRB QRs Q38 QkE Qjj Qadl Qab3 QXO.
Import QB2 Q1P QWw Qafl Qagc Qaha QsL QZk Qagw Qahb QagR.
Import QahP Qagb Qahf QJ5 QahR Qacl QahS QZQ QoY Q2F.
Import QahQ QahT QKg QGo Qpz QkD QJo QIM QJu.
Import Qp4 QJA Qtl QFh Qfp Qeb QHr QJk QJG QnZ QJw QKb.
Import QaH QJ4 QgW Qaw Qa2 QHu QKB QJN QuZ Qabs.
Import QOC Q5L QafQ Qagy Qagz QabQ Qacm Qahx QOq Qahy QafR.
Import Q46 Q0t QrC QMF QGj QRA QUK.
Import QMZ Qvj Qahg Qey Qjq Qaik QahC Q77 QBC QEW.
Import Q7N Q52 QIi QNN Qah3 Qagd QahB QMG QMH.
Import QKS QMY QNb QM2 Qlw Qwo QNV Qbi Q1A QagW.
Import Q5k Qb9 QaJ.

Import Qag Qcc QaM QbP QeZ Qdg QcD Qbs Qch Qjc Qai QbN.
Import Qgc QfE QbY Qaa QjC Qj9 Qka QjE Qg4 Qib.
Import QcF QhO Qg3 Qkb QjQ Qke Qgf QiK QjN Qkg.
Import Qkh QjS QcQ QkR Qlk Qrb Qbx QjB Qqh Qoc.
Import QiS.
Import Q1S QHJ.

Import Ql2.

Import QYI Qajs QakD QCW.
Import QvD.

Import Base.
Import Qi3 Qhz Qoq QDd QHv QLI QLV QIR QcL Qeu Qalz QaY.
Import Qcp QJb QLe QKH QMk QNI QaiT QIX QHe Qkc Qgt.
Import QeT QdK Qay Q9I Qan QbX QAg QGf Qa0 Qbm.
Import QalC QvD Ql2 Q1S.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qal8 Qab Qqa QQC Qd4 Qtj QbG Qbo ProtectedGlobal.
Import Qd0 Q4T Qao Qcv Q9p.
Import QaaS QTL Q3l Q8Z Qmx Qai9 Q0W Qaj8 Qbn.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qb9X QnG.
Import Qa5J.
Theorem storage_ensure_allocate_physical_key {F} X(s0 s t:state 64 F) heap rows R out acc key ptr:
xgroup_inv X s0 s heap rows R out ->accounts_inv s heap acc rows R X ->mapped s ->has_word s(strlit "addr")key ->
physical_account_query s heap acc key ->w2n key+20<=dimword 64 ->
evaluate(ensure_allocate,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists heap' rows', (exists r l,ptr=heap /\ rows' ptr r /\(forall p q,rows' p q ->rows p q \/(p=ptr /\q=r)) /\gas_cell t ptr 16=Word l /\
forall c k,instance_segments r c k ->w2n ptr+40<=w2n c /\w2n c+k<=w2n l) /\w2n heap<=w2n heap' /\(forall rec r,rows rec r ->rows' rec r) /\acc_vals rows' ptr /\
xgroup_inv X s0 t heap' rows' R out /\accounts_inv t heap' acc rows' R X.
Proof.
intros Inv(Acc & Base & AS) M K Q Fit Run.
pose proof Inv as(G & Reg);pose proof Reg as(Below & Data & Disj & Formed & Ro & Hp & Al & Limit).
pose proof(accounts_below s heap acc _ _ AS)as AccB.
destruct(Below out 96 Ro)as(O1 & _ & O3).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & u & Args & Look & CallA & Tail & ->).
cbn [extra.OPT_MMAP eval]in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of CallA with evaluate(_,?en)=_ => destruct(heap_alloc_return en z (n2w 40) val (proj1 M) eq_refl CallA)as(p & Ptr & Grow & Lim2 & -> & Mem & Gz) end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in Ptr;pose proof Hp as Hp';unfold heap_ptr_at in Hp';rewrite Hp' in Ptr;injection Ptr as <-.
set(tab1:=heap_next heap(n2w 40)) in *.
specialize(Grow Limit);change(w2n heap+40<=w2n tab1)in Grow.
lazymatch type of Tail with evaluate(_,?en)=_ => set(entry:=en)in * end.
assert(Me:mapped entry)by exact(mapped_preserved _ _ _ _ CallA M).
assert(He:heap_ptr_at entry tab1)by(change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord tab1));rewrite Gz,FLOOKUP_UPDATE;reflexivity).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord acc))by(change(FLOOKUP(globals z)(strlit "bal_accounts")=Some(ValWord acc));rewrite Gz,FLOOKUP_UPDATE;exact Acc).
assert(Ke:FLOOKUP(locals entry)(strlit "addr")=Some(ValWord key))by(unfold entry;rewrite local_after_set by discriminate;exact K).
destruct(evaluate_invariants _ _ _ _ CallA)as(DomZ & _ & BeZ & _).
destruct(ensure_account_publish_storage_extent entry u heap tab1 _ Me He ltac:(unfold sourceBase in *;lia) Lim2 ltac:(apply aligned_align)(bind_same _ _ _) Grow Tail)
as(caller & fin & tab2 & l1 & l2 & l3 & d1 & d2 & d3 & stop & Extent & HA & KA & At & Pub & FrU & Mc & AdC & Hc & Bd1 & Bd2 & Bd3 & Bd4 & Bd5 & Bd6 & Bd7 & (Bd8 & Bd9) & Before & Fresh).
assert(Kc:FLOOKUP(locals caller)(strlit "addr")=Some(ValWord key))by(rewrite KA;exact Ke).
destruct accounts_key_preserved as(Entries & Good).
assert(Ac:FLOOKUP(globals caller)(strlit "bal_accounts")=Some(ValWord acc))by(rewrite(proj2(reached_keeps_key _ _ Entries _ _ _ _ (proj1 Me) Good At));exact Te).
assert(DomC:memaddrs caller=memaddrs s)by(rewrite(proj2 Mc);exact(eq_sym(proj2 M))).
assert(BeC:be caller=be s)by(rewrite(reached_byte_order _ _ _ _ At);change(be z=be s);exact BeZ).
assert(MemKeep:forall a,w2n a+8<=w2n heap ->memory caller a=memory s a).
{ intros a Ba;rewrite(Before a Ba);change(memory z a=memory s a);rewrite Mem;reflexivity. }
pose proof(xgroup_state_step X s0 s caller heap heap rows R R G(N.le_refl _)DomC BeC(fun a _ B=>MemKeep a B)(fun b l H=>or_introl H)(fun l H=>H))as G1.
destruct(Fresh out ltac:(right;lia))as(T1 & _ & Lfirst & _).
destruct T1 as((Dom0 & Cell0) & T88 & Empty1).
destruct(empty_storage_row caller l1 tab1 R no_segments ltac:(unfold sourceBase in *;lia) (proj2(proj2 Extent))
ltac:(intros b0 n0 Rb;destruct(Below b0 n0 Rb);lia))as(ks & ns & ord & half & St & Segs).
assert(Upper:forall c k,instance_segments(fresh_row tab1 ks ns ord half)c k ->w2n c+k<=w2n l1).
{ intros c k S;exact(proj2(proj2(row_segment_bounds caller l1 _ c k (proj1(proj2 St)) S))). }
assert(StHigh:reusable_storage_state caller stop (fresh_row tab1 ks ns ord half) R).
{ destruct St as(Width & Ready & Apart & Own);exact(conj Width(conj(raise_row_bound caller l1 stop _ Ready ltac:(lia))(conj Apart Own))). }
set(rn:=fresh_row tab1 ks ns ord half) in *.
assert(Cell:memory caller heap=Word(table_address rn)).
{ unfold gas_cell in Cell0;rewrite(proj1 WORD_ADD_0)in Cell0;exact Cell0. }
assert(DomH:memaddrs caller heap)by(rewrite(proj1 WORD_ADD_0)in Dom0;exact Dom0).
pose proof(xgroup_add_row X s0 caller heap stop rows R heap rn G1(N.le_refl _) ltac:(lia) ltac:(change(w2n heap+40<=w2n tab1);lia) ltac:(lia)
Cell DomH StHigh ltac:(intros b0 n0 Rb;destruct(Below b0 n0 Rb);right;lia) Segs ltac:(intros b0 n0 Rb;exact(proj2(proj2(Below b0 n0 Rb)))) ltac:(lia))as G2.
set(rows':=fun rec q=>rows rec q \/(rec=heap /\q=rn)) in *.
pose proof(HA stop Hc)as AlC.
assert(RegC:storage_regions_inv caller stop R out).
{ apply(regions_kept s caller heap stop R out Reg Hc AlC ltac:(lia)).
intros b0 n0 a0 Rb Ca;apply MemKeep;destruct(Below b0 n0 Rb);unfold contained_word in Ca;lia. }
assert(InvC:xgroup_inv X s0 caller stop rows' R out)by exact(conj G2 RegC).
assert(ASc:accounts_state caller stop acc(prot_regions rows' R X)(acc_vals rows')).
{ apply(accounts_state_frame_extend s caller heap stop acc _ _ _ _ AS ltac:(lia) DomC BeC);[|intros v(r & H);exists r;left;exact H|exact MemKeep].
intros b0 n0[Rb|[Xb|(rec & r & [H|(-> & ->)] & [Seg|(-> & ->)])]].
- left;left;exact Rb.
- left;right;left;exact Xb.
- left;right;right;exists rec,r;split;[exact H|left;exact Seg].
- left;right;right;exists rec,r;split;[exact H|right;split;reflexivity].
- right;pose proof(Segs b0 n0 Seg);change(w2n tab1<=w2n b0)in H;lia.
- right;lia. }
unfold ensure_publish in Pub.
destruct(returning_sequence(Call(Some(None,None))(strlit "htab_set")_)_ _ _ _ eq_refl Pub)as(mid & CallP & Back).
destruct(call_none _ _ _ _ CallP)as(b2 & ls2 & rt2 & v2 & z2 & EntryP & BodyP & ->).
pose proof EntryP as(vs2 & Args2 & Look2 & _).
change(extra.OPT_MMAP(eval caller)[Var Global(strlit "bal_accounts");Var Local(strlit "addr");Var Local(strlit "ad")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ac,Kc,AdC in Args2;injection Args2 as <-.
unfold lookup_code in Look2;rewrite(proj1 Mc),set_decl in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- _|discriminate Look2].
lazymatch type of BodyP with evaluate(_,?x)=_=>set(en2:=x)in * end.
destruct(accounts_publish_physical_key en2 z2 stop acc(prot_regions rows' R X)(acc_vals rows')key heap v2 ASc(prot_bounds X s0 caller stop rows' R out InvC)
(physical_account_query_frame s caller heap stop acc key Q ltac:(lia) DomC BeC MemKeep) Fit Hc AlC Bd9 ltac:(lia) Mc
eq_refl eq_refl eq_refl ltac:(exists rn;right;split;reflexivity) BodyP)as(stop2 & Ht2 & At2 & Bound2 & AS2 & Keep2).
destruct(evaluate_invariants _ _ _ _ BodyP)as(Dom2 & _ & Be2 & _).
pose proof(return_var _ _ _ _ Back)as Rv;cbn[set_locals locals]in Rv;rewrite AdC in Rv;injection Rv as <-.
pose proof(run_keeps_key(strlit "bal_accounts")after_builder_name Entries(function_body guestFn_htab_set,en2)(proj1 Mc) setter_keeps_accounts _ _ BodyP)as GA.
assert(Fz:state_frame(set_locals(locals caller)z2)=state_frame z2)by reflexivity.
assert(FinalFrame:state_frame u=state_frame z2)by(rewrite FrU,(return_state _ _ _ _ Back);reflexivity).
exists stop2,rows';split.
{ exists rn,l1;split;[reflexivity|split;[right;split;reflexivity|split;[intros p q D;exact D|split]]].
- change(memory u (heap+n2w 16)%w=Word l1);rewrite(f_equal(fun st=>memory st (heap+n2w 16)%w)FinalFrame:memory u _=memory z2 _).
rewrite(Keep2 heap 24 _);[exact(proj1(proj2(proj1 Lfirst)))|right;right;exists heap,rn;split;[right;auto|right;auto]|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt tab1);lia);lia.
- intros c k In;pose proof(Segs c k In);split;[change(w2n tab1<=w2n c)in H;lia|exact(Upper c k In)]. }
split;[lia|split;[intros rec r H;left;exact H|split;[exists rn;right;split;reflexivity|]]].
assert(Fin:state_frame u=state_frame z2).
{ rewrite FrU,(return_state _ _ _ _ Back);reflexivity. }
split.
- apply(xinv_frame X s0 z2);[transitivity(state_frame u);[reflexivity|exact Fin]|].
split;[exact(xgroup_prot_frame X s0 caller z2 stop stop2 rows' R G2 ltac:(lia) Dom2 Be2 Keep2)|].
apply(regions_kept caller z2 stop stop2 R out RegC Ht2 At2 ltac:(lia)).
intros b0 n0 a0 Rb Ca;exact(Keep2 b0 n0 a0(or_introl Rb)Ca).
- assert(AI:accounts_inv z2 stop2 acc rows' R X)by(split;[rewrite GA;exact Ac|split;[exact Base|exact AS2]]).
lazymatch goal with |-accounts_inv ?T _ _ _ _ _=>change(accounts_inv(state_frame T)stop2 acc rows' R X);
replace(state_frame T)with(state_frame z2)by(rewrite <-Fin;reflexivity) end.
exact AI.
Qed.
End Qdfb.

Module Qa8v.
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
Import Parameters.
Import QN QT QU Qcy Qfi QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Import QY9 Qcs QfG QaZ QXm.
Import QY Qaj Qci QJI Qc9.
Import Qah Qad Qae QaG Qam Qfu QyP Qpd QaeU.
Import QNY QOc.
Import QN6 Qafs Qo0 QN5.
Import alignment.
Import Qar Qb0 Qof QXP QAy QQN Qh4 QiX Qd1 Qef QaX QAA QfW Qh7.

Import Qfu Qo0 QKc.
Import Qqq QyP Qpd Qti Qdw Qba QVz Qafc Qadb Qbw.
Import Qe4 Qg5 Qej QcO Qj1 QkO Qi7 QcE Qe7.
Import QwB QcS QaD Qad5 Qaf QbA QG.
Import Qf0 QhE Qt1 QRb QaeG.

Import Qht.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaT.
Import Qat QaA Qer Qf3 QJ QaG Qam QbH QqN QN2 QCn Qcf.
Import QQA QmO Qb9 QmB QNY QaeV QN5 QOc QQE.
Import SourceSemantics.
Import extra.
Import Qht Qcs QCn Qf3 QaA QmB QN2 QqN.

Import Qej.
Import QaeW.
Import Qkq Qg2 QdS QaN QlK Qof.



Import QZI.

Import QaF QaO QqM Qj2 Qgz QdG Qm5 Qft QfY QaB Qkl Qa6.
Import Qaq QcP Qha Qji QgY Qi1 Qhf QjP Qpu QqK Qdt QlB.
Import Qsy QCd QFw Qa1 QgB Q0F QadS Qsk QiT QUu Qaas.
Import QUC Qh9 Qju QTs Qae8 QtQ Qf4 QlC QeN Qab4 QR0 Qra.
Import QT0 QBo QTJ QhM QVc QCy QUW QW5 QW6 QYH.
Import QD6 QTK QjW QRB QRs Q38 QkE Qjj Qadl Qab3 QXO.
Import QB2 Q1P QWw Qafl Qagc Qaha QsL QZk Qagw Qahb QagR.
Import QahP Qagb Qahf QJ5 QahR Qacl QahS QZQ QoY Q2F.
Import QahQ QahT QKg QGo Qpz QkD QJo QIM QJu.
Import Qp4 QJA Qtl QFh Qfp Qeb QHr QJk QJG QnZ QJw QKb.
Import QaH QJ4 QgW Qaw Qa2 QHu QKB QJN QuZ Qabs.
Import QOC Q5L QafQ Qagy Qagz QabQ Qacm Qahx QOq Qahy QafR.
Import Q46 Q0t QrC QMF QGj QRA QUK.
Import QMZ Qvj Qahg Qey Qjq Qaik QahC Q77 QBC QEW.
Import Q7N Q52 QIi QNN Qah3 Qagd QahB QMG QMH.
Import QKS QMY QNb QM2 Qlw Qwo QNV Qbi Q1A QagW.
Import Q5k Qb9 QaJ.

Import Qag Qcc QaM QbP QeZ Qdg QcD Qbs Qch Qjc Qai QbN.
Import Qgc QfE QbY Qaa QjC Qj9 Qka QjE Qg4 Qib.
Import QcF QhO Qg3 Qkb QjQ Qke Qgf QiK QjN Qkg.
Import Qkh QjS QcQ QkR Qlk Qrb Qbx QjB Qqh Qoc.
Import QiS.
Import Q1S QHJ.

Import Ql2.

Import QYI Qajs QakD QCW.
Import QvD.

Import Base.
Import Qi3 Qhz Qoq QDd QHv QLI QLV QIR QcL Qeu Qalz QaY.
Import Qcp QJb QLe QKH QMk QNI QaiT QIX QHe Qkc Qgt.
Import QeT QdK Qay Q9I Qan QbX QAg QGf Qa0 Qbm.
Import QalC QvD Ql2 Q1S.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qal8 Qab Qqa QQC Qd4 Qtj QbG Qbo ProtectedGlobal.
Import Qd0 Q4T Qao Qcv Q9p.
Import QaaS QTL Q3l Q8Z Qmx Qai9 Q0W Qaj8 Qbn.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qb9X QnG.
Import Qdfb.
Import Qa5J.
Theorem storage_ensure_account_physical_key {F} X(s0 s t:state 64 F) heap rows R out acc key ptr:
xgroup_inv X s0 s heap rows R out ->accounts_inv s heap acc rows R X ->mapped s ->has_word s(strlit "addr")key ->
physical_account_query s heap acc key ->w2n key+20<=dimword 64 ->
evaluate(function_body guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists heap' rows',(forall p q,rows' p q ->rows p q \/exists l,p=ptr /\ptr=heap /\gas_cell t ptr 16=Word l /\forall c k,instance_segments q c k ->w2n ptr+40<=w2n c /\w2n c+k<=w2n l) /\w2n heap<=w2n heap' /\(forall rec r,rows rec r ->rows' rec r) /\(exists r,rows' ptr r /\ (rows ptr r \/ (exists l,ptr=heap /\gas_cell t ptr 16=Word l /\forall c k,instance_segments r c k ->w2n ptr+40<=w2n c /\w2n c+k<=w2n l))) /\
xgroup_inv X s0 t heap' rows' R out /\accounts_inv t heap' acc rows' R X.
Proof.
intros Inv AI M K Q Fit Run.
pose proof AI as(Acc & Base & AS).
rewrite ensure_body_exact in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z1 & u & Args & Look & Get & Tail & ->).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Acc,K in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Cen:code en=guest_table)by exact(proj1 M).
assert(Te:has_word en(strlit "t")acc)by reflexivity.
assert(Ke:has_word en(strlit "key")key)by reflexivity.
pose proof(accounts_outer s heap acc rows R X AS)as Outer.
pose proof(get_return_frame en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in *.
assert(F1:state_frame s1=state_frame s)by(transitivity(state_frame z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(state_frame s1));rewrite F1;exact M).
assert(I1:xgroup_inv X s0 s1 heap rows R out)by exact(xinv_frame X s0 s s1 heap rows R out F1 Inv).
assert(A1:accounts_inv s1 heap acc rows R X)by(change(accounts_inv(state_frame s1)heap acc rows R X);rewrite F1;exact AI).
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply local_at_set).
assert(K1:has_word s1(strlit "addr")key)by(unfold has_word,s1;rewrite local_after_set by discriminate;exact K).
clearbody s1.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(?g,s1)]=>set(guard:=g)in Tail end.
destruct(evaluate(guard,s1))as[[res|]u1]eqn:Gd in Tail.
- injection Tail as Eres Eu;subst u1 res.
unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(lookup_return_value en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
{ assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;discriminate Gd. }
assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
pose proof(return_value_eval _ _ _ _ Gd)as Ev;cbn[eval]in Ev;rewrite Ms,Hit in Ev;cbn in Ev;injection Ev as ->.
rewrite Hit in Get.
pose proof(outer_hit_owned en z1 acc key ptr _ Cen Te Ke Outer Get)as Own.
pose proof(return_frame _ _ _ _ Gd)as Fu.
exists heap,rows;split;[intros;left;assumption|];split;[lia|split;[intros rec r H;exact H|split;[destruct Own as(r & H);exists r;exact(conj H(or_introl H))|split]]].
+ apply(xinv_frame X s0 s1);[exact Fu|exact I1].
+ lazymatch goal with |-accounts_inv ?T _ _ _ _ _=>change(accounts_inv(state_frame T)heap acc rows R X);
replace(state_frame T)with(state_frame s1)by(rewrite <-Fu;reflexivity) end.
exact A1.
- unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(lookup_return_value en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
2:{ assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
exact(False_ind _(return_not_none _ _ _ Gd)). }
assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as <-.
assert(Q1:physical_account_query s1 heap acc key)by(change(physical_account_query(state_frame s1)heap acc key);rewrite F1;exact Q).
destruct(storage_ensure_allocate_physical_key X s0 s1 u heap rows R out acc key ptr I1 A1 M1 K1 Q1 Fit Tail)as(heap' & rows' & (r & l & Eq & Row & Class & Field & Bounds) & Le & Incl & Own & I2 & A2).
exists heap',rows';split;[intros p q Member;destruct(Class p q Member)as[Old|(-> & ->)];[now left|right;exists l;auto]|];split;[exact Le|split;[exact Incl|split;[exists r;split;[exact Row|right;exists l;exact(conj Eq(conj Field Bounds))]|split]]].
+ apply(xinv_frame X s0 u);[reflexivity|exact I2].
+ lazymatch goal with |-accounts_inv ?T _ _ _ _ _=>change(accounts_inv(state_frame T)heap' acc rows' R X);
replace(state_frame T)with(state_frame u)by reflexivity end.
exact A2.
Qed.

Theorem storage_ensure_account_registry {F} X(s0 s t:state 64 F) heap rows R out acc key ptr:
xgroup_inv X s0 s heap rows R out ->accounts_inv s heap acc rows R X ->mapped s ->has_word s(strlit "addr")key ->
(forall a,query_words key 20 a ->exists b n,X b n /\contained_word b n a) ->w2n key+20<=dimword 64 ->
evaluate(function_body guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists heap' rows',(forall p q,rows' p q ->rows p q \/exists l,p=ptr /\ptr=heap /\gas_cell t ptr 16=Word l /\forall c k,instance_segments q c k ->w2n ptr+40<=w2n c /\w2n c+k<=w2n l) /\w2n heap<=w2n heap' /\(forall rec r,rows rec r ->rows' rec r) /\(exists r,rows' ptr r /\ (rows ptr r \/ (exists l,ptr=heap /\gas_cell t ptr 16=Word l /\forall c k,instance_segments r c k ->w2n ptr+40<=w2n c /\w2n c+k<=w2n l))) /\
xgroup_inv X s0 t heap' rows' R out /\accounts_inv t heap' acc rows' R X.
Proof.
intros Group Accounts M Key Query Fit Run.
refine(storage_ensure_account_physical_key X s0 s t heap rows R out acc key ptr Group Accounts M Key _ Fit Run).
exists (prot_regions rows R X),(acc_vals rows);split;[exact(proj2(proj2 Accounts))|split].
- exact(prot_bounds X s0 s heap rows R out Group).
- intros a W;destruct(Query a W)as(b & n & I & C);exists b,n;exact(conj(or_intror(or_introl I))C).
Qed.
End Qa8v.

Module QaDg.
Import Base Classical.
Import words.
Import panSem.
Import Qcw QfF Qk8 Qtb Qam QY QaBG Qsb Qar Ql2 QnG QHJ Qb0.
Open Scope N_scope.

Theorem private_storage_after_ensure {F} X(origin s u:state 64 F)hp h rows nextrows R out tab parts records zones more rs zs ptr:
xgroup_inv X origin s hp rows R out ->catalog_directory s hp tab parts records zones ->
catalog_directory u h tab more rs zs ->directory_growth hp parts records zones more rs zs ->
private_catalog_creation u ptr records zones rs zs ->
(forall p r,nextrows p r ->rows p r \/exists l,p=ptr /\ptr=hp /\gas_cell u ptr 16=Word l /\
forall c k,instance_segments r c k ->w2n ptr+40<=w2n c /\w2n c+k<=w2n l) ->
private_storage_apart rows R records zones ->private_storage_apart nextrows R rs zs.
Proof.
intros Group Cat Dir (_ & GrowRecords & GrowZones) (Created & NewZones) Registry Apart c k Source.
destruct Cat as(_ & _ & _ & Bounds & _ & [Lists Recs Covers RA LA Limit]).
assert(Carry:w2n c+k<=w2n hp ->(R c k \/exists p r,rows p r /\instance_segments r c k) ->
(forall ad,rs ad ->segment_apart ad 40 c k) /\forall b len,catalog_regions rs zs b len ->segment_apart b len c k).
{ intros End Member;destruct(Apart c k Member)as(OldRec & OldZone);split.
- intros p Known;destruct(GrowRecords p Known);[apply OldRec;assumption|right;lia].
- intros b len Known;destruct(GrowZones b len Known);[apply OldZone;assumption|right;lia]. }
destruct Source as[L|(p & r & Member & Seg)].
- apply Carry;[exact(proj2(proj2(proj1(proj2 Group)c k L)))|auto].
- destruct(Registry p r Member)as[Was|(l & -> & -> & Field & Ext)].
+ apply Carry;[|right;exists p,r;auto].
destruct(proj1(proj1(proj1 Group))p r Was)as(_ & _ & (_ & Ready & _) & _).
exact(proj2(proj2(row_segment_bounds s hp r c k Ready Seg))).
+ destruct(Ext c k Seg)as(Low & High);split.
* intros ad Known;destruct(Created ad Known)as[Old| ->];[|left;exact Low].
destruct(Recs ad Old)as(b & n & O & Start & End);specialize(Bounds b n O);left;lia.
* intros b len Known;destruct(NewZones b len Known)as[(p & j & Old & Z)|(l' & Seen & Start)].
-- specialize(Limit p j b len Old Z);left;lia.
-- rewrite Field in Seen;injection Seen as <-;right;lia.
Qed.

Theorem private_storage_after_update {F}(s:state 64 F)hp tab parts records zones rows rows' R R':
catalog_directory s hp tab parts records zones ->private_storage_apart rows R records zones ->
(forall c k,R' c k -> R c k \/w2n hp<=w2n c) ->
(forall p r,rows' p r ->forall c k,instance_segments r c k ->
(exists old,rows p old /\instance_segments old c k) \/w2n hp<=w2n c) ->
private_storage_apart rows' R' records zones.
Proof.
intros(_ & _ & _ & Bounds & _ & [Lists Recs Covers RA LA Limit]) Apart Regions Registry c k Source.
assert(New:w2n hp<=w2n c ->(forall ad,records ad ->segment_apart ad 40 c k) /\
forall b len,catalog_regions records zones b len ->segment_apart b len c k).
{ intros Start;split.
- intros ad Old;destruct(Recs ad Old)as(b & n & O & B & E);specialize(Bounds b n O);left;lia.
- intros b len(p & j & Member & Z);specialize(Limit p j b len Member Z);left;lia. }
destruct Source as[L|(p & r & Member & Seg)].
- destruct(Regions c k L)as[Old|Above];[apply Apart;auto|exact(New Above)].
- destruct(Registry p r Member c k Seg)as[(old & O & Sg)|Above];[apply Apart;right;exists p,old;auto|exact(New Above)].
Qed.
End QaDg.

Module Qbai.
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
Import Parameters.
Import alignment.
Import QQE Ql2 QnG QU QN6 QQ Qab Qcv Qac QN QT QJ Qaf Qaa QbH Qam Qae Qad Qbc.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qayq QiB QtV QfF Qcw Qby QG Qeu.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QQE.loc "ad";Const(n2w 0)]))write_lookup).
Import Qar QY QaDf QaBG.
Import Qa8v QaDg Qsb.
Theorem storage_add_registered_directory_prefix {F} X(initial s0 s t:state 64 F)hp rows R out acc key ret segments records zones:
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial add_body s ->
xgroup_inv X s0 s hp rows R out ->accounts_inv s hp acc rows R X ->catalog_directory s hp acc segments records zones ->
has_word s(strlit "addr")key ->w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b n,X b n /\contained_word b n a) ->
(forall a,query_words key 20 a ->exists b n,segments b n /\contained_word b n a) ->
private_storage_apart rows R records zones ->evaluate(add_body,s)=(Some(panSem.Return ret),t) ->
exists u last ptr top nextrows more rs zs r,
reached add_body s after_ensure u /\evaluate(after_ensure,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last /\
has_word u(strlit "ad")ptr /\nextrows ptr r /\rs ptr /\ (rows ptr r \/exists l,ptr=hp /\gas_cell u ptr 16=Word l /\forall c k,instance_segments r c k ->w2n ptr+40<=w2n c /\w2n c+k<=w2n l) /\private_catalog_creation u ptr records zones rs zs /\private_storage_apart nextrows R rs zs /\
xgroup_inv X s0 u top nextrows R out /\ accounts_inv u top acc nextrows R X /\
directory_growth hp segments records zones more rs zs /\catalog_directory u top acc more rs zs /\
builder_segments_agree s u segments /\
w2n hp<=w2n top /\(forall k,k<>strlit "ad" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k).
Proof.
intros M Base Root Inv AI Cat K Fit QX QC Apart Run.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(reached_root add_body s)as At;rewrite write_body_shape in At,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)
as(vs & b & ls & rt & val & mid & last & Args & Look & Visit & Call1 & Post & Tail & Exit & Cl).
pose proof(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call1)as Sh.
cbn[ProofBatch0071.QQE.loc extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(function_body guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct val as[[ptr]|vs'|nm fs];try discriminate Sh.
lazymatch type of Call1 with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Ien:xgroup_inv X s0 en hp rows R out)by exact(xinv_frame X s0 s en hp rows R out eq_refl Inv).
assert(Aen:accounts_inv en hp acc rows R X)by(change(accounts_inv(state_frame en)hp acc rows R X);exact AI).
assert(Cen:catalog_directory en hp acc segments records zones)by exact(catalog_directory_same_frame s en hp acc segments records zones eq_refl Cat).
destruct(storage_ensure_account_registry X s0 en mid hp rows R out acc key ptr Ien Aen Ms eq_refl QX Fit Call1)as(top & nextrows & Class & Le & Inc & (r & Fresh & Origin) & Ig & Ag).
pose proof(proj2 Inv)as(_ & _ & _ & _ & _ & H & Al & Limit).
change(reached add_body s (function_body guestFn_bal_ensure_account) en)in Visit.
destruct(catalog_directory_ensure_private initial en mid hp acc segments records zones key ptr M Base(reached_trans _ _ _ _ _ _ Root Visit) Cen Al Limit eq_refl QC Fit Call1)
as(stop & more & rs & zs & AS & Span & Rec & Ext & Agree & Growth & Private & Final).
pose proof(proj1 Final)as Ptr;pose proof(proj2 Ig)as(_ & _ & _ & _ & _ & Ph & _);unfold heap_ptr_at in Ptr,Ph;rewrite Ptr in Ph;injection Ph as <-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(u:=x)in * end;exists u,last,ptr,stop,nextrows,more,rs,zs,r.
split;[exact Post|split;[exact Tail|split;[exact Exit|split;[apply local_at_set|split;[exact Fresh|split;[exact Rec|split;[exact Origin|split;[exact Private|split;[exact(private_storage_after_ensure X s0 s mid hp stop rows nextrows R out acc segments records zones more rs zs ptr Inv Cat Final Growth Private Class Apart)|]]]]]]]]].
split;[exact(xinv_frame X s0 mid u stop nextrows R out eq_refl Ig)|split;[change(accounts_inv(state_frame u)stop acc nextrows R X);exact Ag|split;[exact Growth|split;[exact(catalog_directory_same_frame mid u stop acc more rs zs eq_refl Final)|split;[exact Agree|split;[exact Le|intros name Other;unfold u;rewrite local_after_set by exact Other;reflexivity]]]]]].
Qed.
End Qbai.

Module Qdfc.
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
Import Parameters.
Import QN QT QU Qcy Qfi QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Import QY9 Qcs QfG QaZ QXm.
Import QY Qaj Qci QJI Qc9.
Import Qah Qad Qae QaG Qam Qfu QyP Qpd QaeU.
Import QNY QOc.
Import QN6 Qafs Qo0 QN5.
Import alignment.
Import Qar Qb0 Qof QXP QAy QQN Qh4 QiX Qd1 Qef QaX QAA QfW Qh7.

Import Qfu Qo0 QKc.
Import Qqq QyP Qpd Qti Qdw Qba QVz Qafc Qadb Qbw.
Import Qe4 Qg5 Qej QcO Qj1 QkO Qi7 QcE Qe7.
Import QwB QcS QaD Qad5 Qaf QbA QG.
Import Qf0 QhE Qt1 QRb QaeG.

Import Qht.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaT.
Import Qat QaA Qer Qf3 QJ QaG Qam QbH QqN QN2 QCn Qcf.
Import QQA QmO Qb9 QmB QNY QaeV QN5 QOc QQE.
Import SourceSemantics.
Import extra.
Import Qht Qcs QCn Qf3 QaA QmB QN2 QqN.

Import Qej.
Import QaeW.
Import Qkq Qg2 QdS QaN QlK Qof.



Import QZI.

Import QaF QaO QqM Qj2 Qgz QdG Qm5 Qft QfY QaB Qkl Qa6.
Import Qaq QcP Qha Qji QgY Qi1 Qhf QjP Qpu QqK Qdt QlB.
Import Qsy QCd QFw Qa1 QgB Q0F QadS Qsk QiT QUu Qaas.
Import QUC Qh9 Qju QTs Qae8 QtQ Qf4 QlC QeN Qab4 QR0 Qra.
Import QT0 QBo QTJ QhM QVc QCy QUW QW5 QW6 QYH.
Import QD6 QTK QjW QRB QRs Q38 QkE Qjj Qadl Qab3 QXO.
Import QB2 Q1P QWw Qafl Qagc Qaha QsL QZk Qagw Qahb QagR.
Import QahP Qagb Qahf QJ5 QahR Qacl QahS QZQ QoY Q2F.
Import QahQ QahT QKg QGo Qpz QkD QJo QIM QJu.
Import Qp4 QJA Qtl QFh Qfp Qeb QHr QJk QJG QnZ QJw QKb.
Import QaH QJ4 QgW Qaw Qa2 QHu QKB QJN QuZ Qabs.
Import QOC Q5L QafQ Qagy Qagz QabQ Qacm Qahx QOq Qahy QafR.
Import Q46 Q0t QrC QMF QGj QRA QUK.
Import QMZ Qvj Qahg Qey Qjq Qaik QahC Q77 QBC QEW.
Import Q7N Q52 QIi QNN Qah3 Qagd QahB QMG QMH.
Import QKS QMY QNb QM2 Qlw Qwo QNV Qbi Q1A QagW.
Import Q5k Qb9 QaJ.

Import Qag Qcc QaM QbP QeZ Qdg QcD Qbs Qch Qjc Qai QbN.
Import Qgc QfE QbY Qaa QjC Qj9 Qka QjE Qg4 Qib.
Import QcF QhO Qg3 Qkb QjQ Qke Qgf QiK QjN Qkg.
Import Qkh QjS QcQ QkR Qlk Qrb Qbx QjB Qqh Qoc.
Import QiS.
Import Q1S QHJ.

Import Ql2.

Import QYI Qajs QakD QCW.
Import QvD.

Import Base.
Import Qi3 Qhz Qoq QDd QHv QLI QLV QIR QcL Qeu Qalz QaY.
Import Qcp QJb QLe QKH QMk QNI QaiT QIX QHe Qkc Qgt.
Import QeT QdK Qay Q9I Qan QbX QAg QGf Qa0 Qbm.
Import QalC QvD Ql2 Q1S.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qal8 Qab Qqa QQC Qd4 Qtj QbG Qbo ProtectedGlobal.
Import Qd0 Q4T Qao Qcv Q9p.
Import QaaS QTL Q3l Q8Z Qmx Qai9 Q0W Qaj8 Qbn.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qb9X QnG.
Import Q5k Qjq.
Theorem storage_insert_region_origin {F} X(s0 s t:state 64 F) heap rows R out rec0 r0 key w ret:
let a0:=table_arrays_at r0 in
xgroup_inv X s0 s heap rows R out ->rows rec0 r0 ->
resident_table_query(table_address r0)heap(array_keys a0)(array_nodes a0)(array_order a0)(array_capacity a0)(Qar.table_stride r0)key 32 ->
mapped s ->has_word s(strlit "t")(table_address r0) ->has_word s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->R w 24 ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop r1,(forall c k,instance_segments r1 c k ->instance_segments r0 c k \/w2n heap<=w2n c) /\w2n heap<=w2n stop /\table_address r1=table_address r0 /\xgroup_inv X s0 t stop(replace_row rows rec0 r1)R out.
Proof.
intros a0(G & Reg) H0 Rel M T K V Rv Run.
pose proof G as((Rows & _) & _);destruct(Rows rec0 r0 H0)as(_ & _ & (B32 & Row & Apart & Owned) & _).
pose proof Reg as(Below & _ & _ & _ & _ & Hp & Al & Limit).
rewrite <-B32 in Rel,Owned.
destruct(valued_set_resident_key s t heap r0 key w ret(fun l=>R l 24)Row Hp Al Limit Rel M T K V Rv Owned Run)as(Rows' & Out).
pose proof(reusable_set_segment s t heap r0 key w ret(proj1 Row)Hp Limit M T K V Run)as Frame.
assert(Keep:forall b len x,R b len ->contained_word b len x ->memory t x=memory s x).
{ intros b len x Rb Cx;destruct(Below b len Rb)as(B1 & B2 & B3).
exact(Frame b len x B1 B2 B3(proj1(apart_as_segments R r0)Apart b len Rb)Cx). }
destruct(setter_keeps_frontier(w2n heap)s t _ M(ex_intro _ heap(conj Hp(conj(N.le_refl _)Limit)))Run Logic.I)as(stop & H & Grows & Fits).
destruct(setter_keeps_heap_alignment s t _ M(ex_intro _ heap(conj Hp Al))Run Logic.I)as(h & P & Ah).
rewrite H in P;injection P as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Reg':storage_regions_inv t stop R out)by exact(regions_kept s t heap stop R out Reg H Ah ltac:(lia) Keep).
destruct Rows' as[Same|(nodes & order & stop' & H' & _ & Grown)].
- exists stop,r0;split;[intros;left;assumption|];split;[exact Grows|split;[reflexivity|split;[|exact Reg']]].
apply(xgroup_table_step X s0 s t heap stop rows R rec0 r0 r0 G H0 Grows Dom Be Frame);[|reflexivity|intros c k S;left;exact S].
split;[exact B32|split;[exact(raise_row_bound t heap stop r0 Same Grows)|split;[exact Apart|rewrite <-B32;exact Out]]].
- unfold heap_ptr_at in H';rewrite H in H';injection H' as <-.
set(r1:=QlK.relocated_row r0 heap nodes order).
pose proof Grown as((_ & _ & _ & (_ & _ & _ & _ & _ & pos' & nx & lv & sl & Lay' & _)) & _).
unfold r1,QlK.relocated_row in Lay';cbn[table_arrays_at array_keys array_nodes array_order table_address]in Lay'.
pose proof Lay' as((_ & NR & _) & _ & KN & _).
assert(Segs:forall c k,instance_segments r1 c k ->instance_segments r0 c k \/w2n heap<=w2n c).
{ intros c k Seg;unfold instance_segments,array_segments,table_segment,r1,QlK.relocated_row in Seg;cbn[table_arrays_at array_keys array_nodes array_order table_address]in Seg.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;left;split;reflexivity|right;lia|right;lia|right;lia]. }
exists stop,r1;split;[exact Segs|];split;[exact Grows|split;[reflexivity|split;[|exact Reg']]].
apply(xgroup_table_step X s0 s t heap stop rows R rec0 r0 r1 G H0 Grows Dom Be Frame);[|reflexivity|exact Segs].
split;[exact B32|split;[exact Grown|split;[|rewrite <-B32;exact Out]]].
intros b n c k Rb Seg;destruct(Segs c k Seg)as[S0|High];[exact(Apart b n c k Rb S0)|].
destruct(Below b n Rb)as(_ & _ & B3);left;lia.
Qed.
End Qdfc.

Module Qdfd.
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
Import Parameters.
Import QN QT QU Qcy Qfi QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Import QY9 Qcs QfG QaZ QXm.
Import QY Qaj Qci QJI Qc9.
Import Qah Qad Qae QaG Qam Qfu QyP Qpd QaeU.
Import QNY QOc.
Import QN6 Qafs Qo0 QN5.
Import alignment.
Import Qar Qb0 Qof QXP QAy QQN Qh4 QiX Qd1 Qef QaX QAA QfW Qh7.

Import Qfu Qo0 QKc.
Import Qqq QyP Qpd Qti Qdw Qba QVz Qafc Qadb Qbw.
Import Qe4 Qg5 Qej QcO Qj1 QkO Qi7 QcE Qe7.
Import QwB QcS QaD Qad5 Qaf QbA QG.
Import Qf0 QhE Qt1 QRb QaeG.

Import Qht.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaT.
Import Qat QaA Qer Qf3 QJ QaG Qam QbH QqN QN2 QCn Qcf.
Import QQA QmO Qb9 QmB QNY QaeV QN5 QOc QQE.
Import SourceSemantics.
Import extra.
Import Qht Qcs QCn Qf3 QaA QmB QN2 QqN.

Import Qej.
Import QaeW.
Import QHJ Qg2 QdS QaN QlK Qof.



Import QZI.
Import Ql2 Q5k Qjq QcwC Qkq.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qdfc.
Theorem storage_miss_region_origin {F} X(s0 s u:state 64 F) rows rec0 r heap R out key:
let tab:=table_address r in
xgroup_inv X s0 s heap rows R out ->rows rec0 r ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "slot")key ->
resident_table_query tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(Qar.table_stride r)key 32 ->
evaluate(write_miss,s)=(None,u) ->
exists stop R1 r1,(forall c k,R1 c k ->R c k \/w2n heap<=w2n c) /\(forall c k,instance_segments r1 c k ->instance_segments r c k \/w2n heap<=w2n c) /\w2n heap<=w2n stop /\(forall b len,R b len ->R1 b len) /\table_address r1=tab /\xgroup_inv X s0 u stop(replace_row rows rec0 r1)R1 out /\
R1 heap 24 /\FLOOKUP(locals u)(strlit "l")=Some(ValWord heap) /\
forall k,k<>strlit "l" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros tab Inv H0 M T K Rel Run.
unfold write_miss in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Call _ (strlit "lst_new") _,s))as[[res0|] w]eqn:First in Run;[discriminate Run|].
destruct(assignment_call _ _ _ _ _ First)as(vs & pc & ls & sh & val & u4 & Args & Look & Body & ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),new_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(en1:=en)in * end.
assert(Me:mapped en1)by exact M.
assert(Ie:xgroup_inv X s0 en1 heap rows R out)by(apply(xinv_frame X s0 s);[reflexivity|exact Inv]).
destruct(storage_new_list_above X s0 en1 u4 rows heap R out val Ie Me(xinv_floor X s0 _ _ _ _ _ Inv) eq_refl eq_refl Body)
as(data & hp & DataAbove & -> & Grow & Inv1 & Rh & Incl1).
set(w:=set_var(strlit "l")(ValWord heap)(set_locals(locals s)u4))in *.
assert(Iw:xgroup_inv X s0 w hp rows(new_list_regions R heap data)out)by(apply(xinv_frame X s0 u4);[reflexivity|exact Inv1]).
assert(Tw:FLOOKUP(locals w)(strlit "t")=Some(ValWord tab))by(unfold w;rewrite local_after_set by discriminate;exact T).
assert(Kw:FLOOKUP(locals w)(strlit "slot")=Some(ValWord key))by(unfold w;rewrite local_after_set by discriminate;exact K).
assert(Lw:FLOOKUP(locals w)(strlit "l")=Some(ValWord heap))by(unfold w;apply local_at_set).
assert(Ow:forall k,k<>strlit "l" ->FLOOKUP(locals w)k=FLOOKUP(locals s)k)by(intros k Nk;unfold w;rewrite local_after_set by exact Nk;reflexivity).
destruct(evaluate_invariants _ _ _ _ Body)as(D4 & _ & _ & _ & _ & _ & C4 & _).
assert(Mw:mapped w)by(split;[change(code u4=guest_table);rewrite C4;exact(proj1 Me)|change(memaddrs u4=ordinaryDomain);rewrite D4;exact(proj2 Me)]).
clearbody w.
destruct(call_none _ _ _ _ Run)as(b & ls2 & rt & v & z & Entry & Body2 & ->).
pose proof Entry as(vs2 & Args2 & Look2 & Tick2).
change(extra.OPT_MMAP(eval w)[Var Local(strlit "t");Var Local(strlit "slot");Var Local(strlit "l")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;rewrite Tw,Kw,Lw in Args2;injection Args2 as <-.
unfold lookup_code in Look2;rewrite(proj1 Mw),set_decl in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- _|discriminate Look2].
lazymatch type of Body2 with evaluate(_,?en)=_=>set(en2:=en)in * end.
assert(Me2:mapped en2)by exact Mw.
assert(Ie2:xgroup_inv X s0 en2 hp rows(new_list_regions R heap data)out)by(apply(xinv_frame X s0 w);[reflexivity|exact Iw]).
destruct(storage_insert_region_origin X s0 en2 z hp rows(new_list_regions R heap data)out rec0 r key heap v Ie2 H0(resident_raise _ heap hp _ _ _ _ _ _ 32 Rel ltac:(lia))
Me2 eq_refl eq_refl eq_refl Rh Body2)as(stop & r1 & Regions & Grow2 & Addr & Inv2).
exists stop,(new_list_regions R heap data),r1;split;[intros b k [Old|[[-> _]|[-> _]]];auto;right;lia|split;[intros c k Seg;destruct(Regions c k Seg);[left;assumption|right;lia]|]]. split;[lia|split;[exact Incl1|split;[exact Addr|split;[|split;[exact Rh|split]]]]].
- apply(xinv_frame X s0 z);[reflexivity|exact Inv2].
- exact Lw.
- exact Ow.
Qed.
End Qdfd.

Module Qdfe.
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
Import Parameters.
Import QN QT QU Qcy Qfi QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Import QY9 Qcs QfG QaZ QXm.
Import QY Qaj Qci QJI Qc9.
Import Qah Qad Qae QaG Qam Qfu QyP Qpd QaeU.
Import QNY QOc.
Import QN6 Qafs Qo0 QN5.
Import alignment.
Import Qar Qb0 Qof QXP QAy QQN Qh4 QiX Qd1 Qef QaX QAA QfW Qh7.

Import Qfu Qo0 QKc.
Import Qqq QyP Qpd Qti Qdw Qba QVz Qafc Qadb Qbw.
Import Qe4 Qg5 Qej QcO Qj1 QkO Qi7 QcE Qe7.
Import QwB QcS QaD Qad5 Qaf QbA QG.
Import Qf0 QhE Qt1 QRb QaeG.

Import Qht.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaT.
Import Qat QaA Qer Qf3 QJ QaG Qam QbH QqN QN2 QCn Qcf.
Import QQA QmO Qb9 QmB QNY QaeV QN5 QOc QQE.
Import SourceSemantics.
Import extra.
Import Qht Qcs QCn Qf3 QaA QmB QN2 QqN.

Import Qej.
Import QaeW.
Import Qkq Qg2 QdS QaN QlK Qof.



Import QZI.

Import QaF QaO QqM Qj2 Qgz QdG Qm5 Qft QfY QaB Qkl Qa6.
Import Qaq QcP Qha Qji QgY Qi1 Qhf QjP Qpu QqK Qdt QlB.
Import Qsy QCd QFw Qa1 QgB Q0F QadS Qsk QiT QUu Qaas.
Import QUC Qh9 Qju QTs Qae8 QtQ Qf4 QlC QeN Qab4 QR0 Qra.
Import QT0 QBo QTJ QhM QVc QCy QUW QW5 QW6 QYH.
Import QD6 QTK QjW QRB QRs Q38 QkE Qjj Qadl Qab3 QXO.
Import QB2 Q1P QWw Qafl Qagc Qaha QsL QZk Qagw Qahb QagR.
Import QahP Qagb Qahf QJ5 QahR Qacl QahS QZQ QoY Q2F.
Import QahQ QahT QKg QGo Qpz QkD QJo QIM QJu.
Import Qp4 QJA Qtl QFh Qfp Qeb QHr QJk QJG QnZ QJw QKb.
Import QaH QJ4 QgW Qaw Qa2 QHu QKB QJN QuZ Qabs.
Import QOC Q5L QafQ Qagy Qagz QabQ Qacm Qahx QOq Qahy QafR.
Import Q46 Q0t QrC QMF QGj QRA QUK.
Import QMZ Qvj Qahg Qey Qjq Qaik QahC Q77 QBC QEW.
Import Q7N Q52 QIi QNN Qah3 Qagd QahB QMG QMH.
Import QKS QMY QNb QM2 Qlw Qwo QNV Qbi Q1A QagW.
Import Q5k Qb9 QaJ.

Import Qag Qcc QaM QbP QeZ Qdg QcD Qbs Qch Qjc Qai QbN.
Import Qgc QfE QbY Qaa QjC Qj9 Qka QjE Qg4 Qib.
Import QcF QhO Qg3 Qkb QjQ Qke Qgf QiK QjN Qkg.
Import Qkh QjS QcQ QkR Qlk Qrb Qbx QjB Qqh Qoc.
Import QiS.
Import Q1S QHJ.

Import Ql2.

Import QYI Qajs QakD QCW.
Import QvD.

Import Base.
Import Qi3 Qhz Qoq QDd QHv QLI QLV QIR QcL Qeu Qalz QaY.
Import Qcp QJb QLe QKH QMk QNI QaiT QIX QHe Qkc Qgt.
Import QeT QdK Qay Q9I Qan QbX QAg QGf Qa0 Qbm.
Import QalC QvD Ql2 Q1S.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qal8 Qab Qqa QQC Qd4 Qtj QbG Qbo ProtectedGlobal.
Import Qd0 Q4T Qao Qcv Q9p.
Import QaaS QTL Q3l Q8Z Qmx Qai9 Q0W Qaj8 Qbn.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qb9X QnG.
Import QadF Qei.
Theorem storage_upsert_region_origin {F} X(s0 s u:state 64 F) rows heap R out l idx nv ret:
xgroup_inv X s0 s heap rows R out ->mapped s ->R l 24 ->
FLOOKUP(locals s)(strlit "l")=Some(ValWord l) ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->
FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
evaluate(write_upsert,s)=(Some(panSem.Return ret),u) ->
exists stop R',(forall b k,R' b k ->R b k \/w2n heap<=w2n b) /\w2n heap<=w2n stop /\(forall b len,R b len ->R' b len) /\xgroup_inv X s0 u stop rows R' out.
Proof.
intros Inv M Rl L I V Shp Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z2 & u6 & Args & Look & Body & Tail & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "l");Const(n2w 40);Var Local(strlit "idx")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite L,I in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),upsert_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Me:mapped en)by exact M.
assert(Ie:xgroup_inv X s0 en heap rows R out)by(apply(xinv_frame X s0 s);[reflexivity|exact Inv]).
destruct(xgroup_inv_upsert X s0 en z2 rows heap R out l idx val Ie Rl Me eq_refl eq_refl eq_refl Body)
as(stop & base & slots & ptr & -> & Grow & Inv2 & Rb & Start & End & Slots & Incl).
set(s6:=set_var(strlit "e")(ValWord ptr)(set_locals(locals s)z2))in *.
assert(I6:xgroup_inv X s0 s6 stop rows(upsert_regions R heap base slots)out)by(apply(xinv_frame X s0 z2);[reflexivity|exact Inv2]).
assert(He:has_word s6(strlit "e")ptr)by(unfold has_word,s6;apply local_at_set).
assert(V6:FLOOKUP(locals s6)(strlit "new_value")=Some nv)by(unfold s6;rewrite local_after_set by discriminate;exact V).
clearbody s6.
destruct(returning_sequence(Store(Op asm.Add[Var Local(strlit "e");Const(n2w 8)])(Var Local(strlit "new_value")))(panLang.Return(Const(n2w 0))) _ _ _ eq_refl Tail)as(u7 & Store & Ret).
assert(A:eval s6(Op asm.Add[Var Local(strlit "e");Const(n2w 8)])=Some(ValWord(ptr+n2w 8)%w))by exact(increment_eval s6(strlit "e")ptr(n2w 8)He).
pose proof I6 as(_ & Below6 & _).
destruct(Below6 base(slots*40)Rb)as(_ & _ & B3).
pose proof(w2n_lt stop)as HS.
assert(Width:forall w,eval s6(Var Local(strlit "new_value"))=Some w ->8*N.of_nat(List.length(flatten w))<=32).
{ intros w Read;change(FLOOKUP(locals s6)(strlit "new_value")=Some w)in Read.
rewrite V6 in Read;injection Read as <-.
pose proof(length_flatten_eq_size_of_shape nv ltac:(rewrite Shp;reflexivity))as Size.
rewrite LENGTH_length in Size;rewrite Size,Shp;reflexivity. }
destruct(bounded_store_effect _ _ s6 u7 None(ptr+n2w 8)%w 32 A ltac:(rewrite frame_slot_offset by lia;lia) Width Store)as(GlobS & Other).
destruct(evaluate_invariants _ _ _ _ Store)as(Dom & _ & Endian & _).
pose proof(proj2(store_keeps_bindings _ _ _ _ Store))as Glob.
assert(P8:w2n(ptr+n2w 8)%w=w2n ptr+8)by(rewrite frame_slot_offset by lia;reflexivity).
pose proof(xgroup_inv_interval_write X s0 s6 u7 rows stop _ out base(slots*40)(w2n(ptr+n2w 8)%w)32 I6 Rb ltac:(lia) ltac:(lia) ltac:(lia) Dom Endian Glob Other)as I7.
rewrite(return_state _ _ _ _ Ret).
exists stop,(upsert_regions R heap base slots);split;[intros b k [P|[-> [_ Above]]];auto|]. split;[exact Grow|split;[exact Incl|]].
apply(xinv_frame X s0 u7);[reflexivity|exact I7].
Qed.
End Qdfe.
