From Candidate Require Import ProofBatch0000 ProofBatch0002 ProofBatch0003 ProofBatch0005 ProofBatch0010 ProofBatch0004 ProofBatch0009 ProofBatch0027 ProofBatch0011 ProofBatch0012 ProofBatch0028 ProofBatch0001 ProofBatch0006 ProofBatch0014 ProofBatch0024 ProofBatch0039 ProofBatch0043 ProofBatch0040 ProofBatch0036 ProofBatch0035 ProofBatch0025 ProofBatch0029 ProofBatch0026 ProofBatch0018 ProofBatch0021 ProofBatch0007 ProofBatch0023 ProofBatch0038 ProofBatch0013 ProofBatch0037 ProofBatch0032 ProofBatch0008 ProofBatch0020 ProofBatch0030 ProofBatch0033 ProofBatch0031 ProofBatch0041 ProofBatch0034 ProofBatch0022 ProofBatch0042 ProofBatch0017.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qz880.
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
Import Qz3 Qz1 Qz4d Qz49 Qz5 Qz60 Qza4 Qz14e Qz19 Qz2 Qz1b Qz46 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz15f Qz63 Qza6 Qz5f Qz131 Qz37b Qz93 Qz17e Qz17 Qz37e.
Import Qz37c Qz61 Qz4c.
Import Qza1 Qz199.
Import Qza0 Qz4b Qz8b.
Import Parameters.
Import alist.
Import Qz37f Qz380 Qz381 Qz46 Qza1 Qz63 Qz3c.
Import Qz382.
Import Qz7e Qz1 Qz2 Qz3e Qz4d Qz60 Qz1b Qz385.
Import Qz386 Qz51 Qz52 Qzdb Qz387.
Import Qz388 Qz389 Qzca.
Import Qz38a Qz19d.
Import Qz7a Qz78 Qz1d9 Qz7b Qz32 Qz30f Qz304 Qz301 Qz17 Qzc Qzb Qz303.
Import Parameters.
Import Qz38b Qz3d Qz58 Qz4d.
Import Qz62d.
Import Qz858 Qz628.
Import Qz39b Qz9a.
Import extra.

Import Qz86a Qz64 Qz37d.
Import Qzba Qz86b Qz6be Qz6bc.
Definition delete_key_index:exp 64:=LoadByte(Op Add [Var Local(strlit "key");Var Local(strlit "level")]).
Definition delete_index_binding:=Dec(strlit "idx") One delete_key_index (allocating_push false).
Fixpoint index_declarations(p:prog 64):list(prog 64):=
match p with
|Dec k _ _ b=>if bool_decide(k=strlit "idx") then p::index_declarations b else index_declarations b
|Seq a b|If _ a b=>index_declarations a++index_declarations b
|While _ b|DecCall _ _ _ _ b=>index_declarations b
|_=>[] end.


Lemma branch_inputs_from_key {F}(s:state 64 F) key level count node limit v:
has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "node")node ->
nibble_prefix s key count ->w2n level<count ->w2n node+176<=limit ->
eval s delete_key_index=Some v ->push_record_inputs (set_var(strlit "idx")v s) false limit.
Proof.
intros K L Nn Bytes Index Room Read.
destruct(small_nibble_index s _ (Bytes _ Index)) as(i & Small & Scalar).
rewrite(n2w_w2n level) in Scalar.
unfold delete_key_index in Read;cbn [eval extra.OPT_MMAP] in Read;rewrite K,L in Read.
change(eval s(LoadByte(panLang.Const (key+(level+n2w 0))%w))=Some v) in Read.
rewrite(proj1 WORD_ADD_0),Scalar in Read;injection Read as <-.
exists node;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nn|].
split;[exact Room|exists(n2w i);split].
- unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- rewrite w2n_n2w,N.mod_small;[exact Small|change(i<18446744073709551616);lia].
Qed.
End Qz880.

Module Qz881.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import lemmas.
Import asm.
Import Qz30a Qz37e Qzba.
Definition delete_match_guard:=Cmp Lower (Var Local(strlit "pl"))(Var Local(strlit "sl")):exp 64.
Definition extension_choice:=If delete_match_guard (Assign Local(strlit "res")(Var Local(strlit "node")))(allocating_push true).
Definition delete_prefix_binding:=DecCall(strlit "pl")One(strlit "common_prefix_length")insertion_prefix_args extension_choice.
Definition extension_push_mark(p:prog 64):=match p with DecCall k _ f [panLang.Const w] (Seq(panLang.Store _(Var Local src)) _)=>
bool_decide(k=strlit "fr") &&bool_decide(f=strlit "scratch_alloc") &&bool_decide(w=n2w 40) &&bool_decide(src=strlit "top")|_=>false end.
Example delete_extension_route:unique_route [binding_tail;conditional_no] extension_push_mark delete_prefix_binding (allocating_push true).
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem reached_extension_level {F}(start s:state 64 F) key level len seg sl:
code start=guest_table ->reached Qz1d.entry_call start(allocating_push true)s ->
has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "klen")len ->
has_word s(strlit "seg")seg ->has_word s(strlit "sl")sl ->w2n level<=w2n len ->
w2n level+w2n sl<=w2n len.
Proof.
intros C At K Le L Seg Sl Cap.
destruct(recover_route _ _ _ _ _ _ delete_extension_route C At) as(st & Site & Path).
pose proof(path_code _ _ C _ _ Site) as Cs.
destruct Path as(q & u & [= <-] & B & q2 & fin & [= <-] & Cond & _ & <-).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ delete_extension_route Cs B)
as(pc & ls & rt & val & z & Enter & Exec & ->).
inversion Cond;subst.
match goal with G:eval _ delete_match_guard=Some(ValWord ?b), H:(if negb _ then _ else _)=_ |- _=>
destruct(negb(bool_decide(b=n2w 0))) eqn:Side in H;[discriminate H|] end.
unfold has_word in K,Le,L,Seg,Sl;cbn [set_var set_locals locals] in K,Le,L,Seg,Sl;rewrite FLOOKUP_UPDATE in K,Le,L,Seg,Sl.
destruct(insertion_matched_prefix st z pc ls rt val seg sl key level len Cs Seg Sl K Le L Enter Exec)
as(pl & -> & Wsl & Wlen).
rewrite word_sub_w2n in Wlen by(apply WORD_LS;lia).
change(has_word st(strlit "sl")sl) in Sl.
match goal with G:eval _ delete_match_guard=_ |- _=>rename G into Guard end.
unfold delete_match_guard in Guard;cbn [eval set_var set_locals locals] in Guard;rewrite !FLOOKUP_UPDATE in Guard.
change((match FLOOKUP(locals st)(strlit "sl") with Some(panSem.Val(panSem.Word y))=>Some(ValWord(if (pl<+y)%w then n2w 1 else n2w 0))|_=>None end)=Some(ValWord w)) in Guard.
rewrite Sl in Guard;change(Some(ValWord(if (pl<+sl)%w then n2w 1 else n2w 0))=Some(ValWord w)) in Guard;rewrite word_lo_w2n in Guard;destruct(N.ltb_spec(w2n pl)(w2n sl));[injection Guard as <-;discriminate Side|lia].
Qed.
End Qz881.

Module Qz882.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz880 Qz37e Qz86b Qz46b Qz320 Qz30c Qz6be.
Definition index_marker(p:prog 64):=match p with Dec k _ (LoadByte _) (DecCall fr _ f _ _)=>
bool_decide(k=strlit "idx") &&bool_decide(fr=strlit "fr2") &&bool_decide(f=strlit "scratch_alloc")|_=>false end.
Definition terminal_choice:=Eval vm_compute in hd panLang.Skip (guest_sites(immediate_mark index_marker)Qz1d.entry_call).
Example delete_terminal_route:unique_route [conditional_no] index_marker terminal_choice delete_index_binding.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem reached_delete_index_room {F}(start s:state 64 F) level len:
code start=guest_table ->reached Qz1d.entry_call start delete_index_binding s ->
has_word s(strlit "level")level ->has_word s(strlit "klen")len ->
w2n level<=w2n len ->w2n level<w2n len.
Proof.
intros C At Lv Kl Cap;destruct(recover_route _ _ _ _ _ _ delete_terminal_route C At) as(st & Site & q & u & [= <-] & Edge & _ & <-).
inversion Edge;subst.
match goal with H:(if negb(bool_decide(?b=n2w 0)) then _ else _)=_ |- _=>destruct(negb(bool_decide(b=n2w 0))) eqn:Side in H;[discriminate H|] end.
pose proof(compare_locals _ _ _ _ _ Lv Kl) as G.
match goal with H:eval _ (Cmp _ _ _)=Some(ValWord _) |- _=>rewrite G in H;destruct(bool_decide(level=len)) eqn:Same;[injection H as <-;discriminate Side|] end.
assert(level<>len) by(intro Eq;subst;rewrite bool_decide_eq_true_2 in Same by reflexivity;discriminate).
assert(w2n level<>w2n len) by(intro Eq;apply H;rewrite <-(n2w_w2n level),<-(n2w_w2n len),Eq;reflexivity).
lia.
Qed.
End Qz882.

Module Qz883.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import lemmas.
Import Qz1b Qz37e Qz37d Qz3c Qz3e Qz60 Qz4d Qz31 Qz1 Qz881.
Definition ext_advance {F}(p:prog 64):=forall(s t:state 64 F) level sl,
has_word s(strlit "level")level ->has_word s(strlit "sl")sl ->
evaluate(p,s)=(None,t) ->has_word t(strlit "level")(level+sl)%w.
Lemma before_ext_advance {F} p q:framed(strlit "level")p=true ->framed(strlit "sl")p=true ->
@ext_advance F q ->@ext_advance F (Seq p q).
Proof.
intros Fl Fs Next s t level sl L S E;destruct(seq_done _ _ _ _ E) as(mid & First & Tail).
apply(Next mid t level sl);[unfold has_word;rewrite(framed_sound _ _ Fl _ _ _ First I);exact L|
unfold has_word;rewrite(framed_sound _ _ Fs _ _ _ First I);exact S|exact Tail].
Qed.
Lemma ext_push_suffix {F}:@ext_advance F (deletion_push_body(push_key true)).
Proof.
let p:=eval hnf in (deletion_push_body(push_key true)) in change(@ext_advance F p).
repeat first [apply before_ext_advance;[reflexivity|reflexivity|]].
intros s t level sl L S E;destruct(seq_done _ _ _ _ E) as(mid & Step & End).
destruct(assignment_state _ _ _ _ Step) as(v & Read & ->).
cbn [eval OPT_MMAP] in Read;rewrite L,S in Read.
change(Some(ValWord(level+(sl+n2w 0))%w)=Some v) in Read;rewrite(proj1 WORD_ADD_0) in Read;injection Read as <-.
unfold has_word;lazymatch type of End with evaluate(?p,_)=_=>rewrite(framed_sound (strlit "level") p eq_refl _ _ _ End I) end.
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem ext_push_level {F}:@ext_advance F (allocating_push true).
Proof.
intros s t level sl L S E;destruct(normal_bind _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & v & z & u & _ & _ & _ & Run & ->).
apply leave_word;[discriminate|].
lazymatch type of Run with evaluate(_,?en)=_=>apply(ext_push_suffix en u level sl) end;
try exact Run;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
Qed.
Theorem branch_push_level {F}(s t:state 64 F) level:
has_word s(strlit "level")level ->evaluate(allocating_push false,s)=(None,t) ->
has_word t(strlit "level")(level+n2w 1)%w.
Proof.
intros L E;pose proof(nested_stride_sound (strlit "level")(allocating_push false) 1 eq_refl s level L) as Step.
now rewrite E in Step.
Qed.
End Qz883.

Module Qz884.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Definition cursor_step {F}(start:state 64 F) keys (p:prog 64):=
forall s t key len level,reached Qz1d.entry_call start p s ->Qz3a3.word_locals keys s ->
has_word s(strlit "key")key ->has_word s(strlit "klen")len ->has_word s(strlit "level")level ->w2n level<=w2n len ->
evaluate(p,s)=(None,t) ->exists j,has_word t(strlit "level")j /\w2n j<=w2n len.
Lemma cursor_framed {F}(start:state 64 F) keys p:framed(strlit "level")p=true ->cursor_step start keys p.
Proof. intros Ok s t key len level At Words K L Lv B E;exists level;split;[unfold has_word;rewrite(framed_sound _ _ Ok _ _ _ E I);exact Lv|exact B]. Qed.
Lemma cursor_seq {F}(start:state 64 F) keys a b:
forallb(fun k=>framed k a)(strlit "key"::strlit "klen"::keys)=true ->
cursor_step start keys a ->cursor_step start keys b ->cursor_step start keys (Seq a b).
Proof.
intros Fr A B s t key len level At W K L Lv Room E;cbn [forallb] in Fr;apply Bool.andb_true_iff in Fr as(Fk & Fr);apply Bool.andb_true_iff in Fr as(Fl & Fw).
destruct(seq_done _ _ _ _ E) as(u & First & Last).
destruct(A s u key len level (reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)) W K L Lv Room First) as(j & J & Cap).
eapply(B u t key len j);[eapply reached_child;[exact At|apply seq_right_run;exact First]| | | |exact J|exact Cap|exact Last].
- intros k In;destruct(W k In) as(v & V);exists v;unfold has_word;rewrite(framed_sound k a (proj1(List.forallb_forall _ _) Fw k In) _ _ _ First I);exact V.
- unfold has_word;rewrite(framed_sound _ _ Fk _ _ _ First I);exact K.
- unfold has_word;rewrite(framed_sound _ _ Fl _ _ _ First I);exact L.
Qed.
Lemma cursor_if {F}(start:state 64 F) keys g a b:
cursor_step start keys a ->cursor_step start keys b ->cursor_step start keys (If g a b).
Proof.
intros A B s t key len level At W K L Lv Room E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s g) as[[[w]| |]|] eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ At(branch_run g a b s w G)) as Ch;destruct(negb _);
[exact(A _ _ _ _ _ Ch W K L Lv Room E)|exact(B _ _ _ _ _ Ch W K L Lv Room E)].
Qed.
Definition cursor_fresh k:=k<>strlit "key" /\k<>strlit "klen" /\k<>strlit "level".
Lemma cursor_decl {F}(start:state 64 F) keys k e p:cursor_fresh k ->
(forall(s:state 64 F) v,eval s e=Some v ->exists w,v=ValWord w) ->
cursor_step start (k::keys)p ->cursor_step start keys (Dec k One e p).
Proof.
intros(Dk & Dl & Dj) Scalar Next s t key len level At W K L Lv Cap E.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E) as(v & u & Read & Ch & Run & ->).
destruct(Scalar s v Read) as(w & ->).
destruct(Next _ _ key len level Ch (word_locals_bind keys s k w W)
(bind_other _ _ _ _ _ Dk K)(bind_other _ _ _ _ _ Dl L)(bind_other _ _ _ _ _ Dj Lv) Cap Run) as(j & J & Bound).
exists j;split;[exact(leave_word s u k _ _ Dj J)|exact Bound].
Qed.
Lemma cursor_binding {F}(start:state 64 F) keys k f args p:cursor_fresh k ->
cursor_step start (k::keys)p ->cursor_step start keys (DecCall k One f args p).
Proof.
intros(Dk & Dl & Dj) Next s t key len level At W K L Lv Cap E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate E];destruct(lookup_code _ _ _) as[[pc[ls rt]]|] eqn:Look;[|discriminate E].
destruct(clock s=?0) eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as[[r|]z] eqn:Run;[destruct r|];try discriminate E.
destruct(_ && _)%bool eqn:Test;[|discriminate E];apply Bool.andb_true_iff in Test as(Sh & Rt);apply bool_decide_spec in Sh,Rt.
destruct(evaluate(p,_)) as[o u] eqn:Tail;injection E as -> <-.
assert(Enter:Qz7e.entry_call s f args pc ls rt) by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ s _ _ _ _ _ Enter Run Sh Rt)) as Ch.
destruct(shaped_one _ Sh) as(w & ->);set(saved:=set_locals(locals s)z) in *.
destruct(Next _ _ key len level Ch (word_locals_bind keys saved k w W)
(bind_other saved _ _ _ _ Dk K)(bind_other saved _ _ _ _ Dl L)(bind_other saved _ _ _ _ Dj Lv) Cap Tail) as(j & J & Bound).
exists j;split;[exact(leave_word s u k _ _ Dj J)|exact Bound].
Qed.
End Qz884.

Module Qz885.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz25b Qz2b9 Qz33c Qz191 Qz7e Qz5 Qz1 Qz3 Qz7f Qz4c Qze5 Qz64 Qz49 Qz46 Qz4d Qz3c Qz342.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition resume_path {F} (caller:state 64 F):=caller_path frame_start_mark frame_start_leaf caller.
Lemma resume_store_frame {F} fields (caller s:state 64 F) rec (child:word 64):
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n child ->
(forall off key,List.In (off,key) fields ->off<104 /\exists w,has_word s key w) ->
resume_path caller (fill_resume fields) s ->
globals caller=globals s /\forall a,w2n child<=w2n a ->memory caller a=memory s a.
Proof.
revert s;induction fields as [|[off key] fields IH];intros s Rec Sep Keys P.
- pose proof(marked_state frame_start_mark frame_start_leaf caller s eq_refl P) as ->;auto.
- destruct(follow_sequence frame_start_mark frame_start_leaf caller s (Store (gas_addr(strlit "cur_cont") off) (Var Local key)) (fill_resume fields) eq_refl P) as (u & Put & Tail).
destruct(Keys off key (or_introl eq_refl)) as (Bound & w & W).
destruct(stored_word s u _ (Var Local key) _ w (gas_address_eval _ _ _ _ Rec) W Put) as (_ & _ & Other).
destruct(store_keeps_bindings _ _ _ _ Put) as (L & G).
destruct(IH u ltac:(rewrite G;exact Rec) Sep ltac:(intros i k I;destruct(Keys i k (or_intror I)) as [B [v V]];split;[exact B|exists v;unfold has_word;rewrite L;exact V]) Tail) as [Global Mem].
split;[exact(eq_trans Global G)|intros a Hi;rewrite Mem by exact Hi;apply Other].
intro Eq;subst a;rewrite frame_slot_offset in Hi by (pose proof(w2n_lt child);lia);lia.
Qed.

Lemma skip_resume_path {F} (caller s:state 64 F) q:
resume_path caller (Seq panLang.Skip q) s ->resume_path caller q s.
Proof.
intro P;destruct(follow_sequence frame_start_mark frame_start_leaf caller s panLang.Skip q eq_refl P) as (u & E & Rest).
rewrite evaluate_eqn in E;injection E as <-;exact Rest.
Qed.
Lemma resume_binding {F} (caller s:state 64 F) k sh f args q:
resume_path caller (DecCall k sh f args q) s ->
exists pc ls rt v mid,entry_call s f args pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\shape_of v=sh /\
resume_path caller q (set_var k v(set_locals(locals s)mid)).
Proof. intros P;inversion P;subst;try discriminate;eauto 10. Qed.

Lemma return_state {F} (s t:state 64 F) e ret:
evaluate(panLang.Return e,s)=(Some(panSem.Return ret),t) ->t=empty_locals s.
Proof. rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval s e) in |- *;[destruct(_<=?_)|];congruence. Qed.
Lemma setup_caller_frame {F} (caller s:state 64 F) rec (child:word 64):
code s=guest_table ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
w2n rec+104<=w2n child ->scalar_locals s (strlit "csnap"::resume_args) ->
resume_path caller after_open s ->
globals caller=globals s /\forall a,w2n child<=w2n a ->memory caller a=memory s a.
Proof.
intros C Rec Sep Keys P.
pose proof(skip_resume_path caller s _ (skip_resume_path caller s _ P)) as Snap.
destruct(resume_binding caller s (strlit "snapshot") One (strlit "state_snapshot") [] (fill_resume resume_fields) Snap) as (pc & ls & rt & v & mid & (vs & Args & Look & Clock) & Run & Sh & Path).
injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One))) by (vm_compute;reflexivity).
assert(Fn:lookup_code guest_table (strlit "state_snapshot") (@nil(panSem.v 64))=Some(panLang.Return(Var Global(strlit "journal_n")),(FEMPTY,One))).
{ unfold lookup_code;rewrite D;lazymatch goal with |-context[bool_decide ?P] => assert(T:bool_decide P=true) by (apply bool_decide_spec;constructor);rewrite T;reflexivity end. }
rewrite C,Fn in Look;injection Look as <- <- <-.
pose proof(return_state _ _ _ _ Run) as End;subst mid.
destruct v as [[w]|fs|ty fs];try discriminate Sh.
match type of Path with resume_path _ _ ?st=>set(u:=st) in * end.
refine(resume_store_frame resume_fields caller u rec child Rec Sep _ Path).
intros off key In;cbn [resume_fields List.In] in In.
repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-;split;try (vm_compute;reflexivity).
all:try solve [exists w;unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all: lazymatch goal with |-exists _,has_word _ ?k _ =>destruct(Keys k ltac:(cbn [resume_args List.map List.In];intuition)) as (x & X);exists x end;
unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
Qed.
End Qz885.

Module Qz886.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition setter_body:=function_body guestFn_mpt_set.
Definition delete_args:list(exp 64):=[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));Const(n2w 0)].
Definition setter_delete:prog 64:=panLang.Call(Some(Some(Local,strlit "root"),None))(strlit "_mpt_delete_node")delete_args.
Definition calls_named f(p:prog 64):=match p with panLang.Call _ n _=>bool_decide(n=f)|_=>false end.
Definition delete_arm_path:=[binding_tail;declaration_tail;seq_first;conditional_yes].
Example delete_arm_origin:unique_route delete_arm_path (calls_named(strlit "_mpt_delete_node")) setter_body setter_delete.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition conversion_start {F}(s:state 64 F):=exists hp n,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=w2n heap_limit /\
has_word s(strlit "klen")n /\2*w2n n+4<dimword 64.
Definition setter_encoded_key {F}(s:state 64 F):=exists key len floor,
FLOOKUP(locals s)(strlit "nk")=Some(panSem.RStruct[ValWord key;ValWord len]) /\nibble_slice s key len floor /\floor<=w2n heap_limit.

Theorem delete_arm_encoded_key {F}(start s:state 64 F):
code start=guest_table ->(forall st,reached Qz1d.entry_call start setter_body st ->conversion_start st) ->
reached Qz1d.entry_call start setter_delete s ->setter_encoded_key s.
Proof.
intros C Input At.
destruct(recover_route _ _ _ _ _ _ delete_arm_origin C At) as(st & Site & Path).
destruct(Input st Site) as(hp & n & Hp & Lim & K & Fit).
pose proof(path_code _ _ C _ _ Site) as Cs.
destruct Path as(p1 & st1 & [= <-] & Bind & p2 & st2 & [= <-] & Decl & p3 & st3 & [= <-] & SeqEdge & p4 & st4 & [= <-] & Cond & _ & <-).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ delete_arm_origin Cs Bind)
as(pc & ls & rt & val & z & (vs & Args & Look & Tick) & Exec & ->).
cbn [OPT_MMAP eval] in Args;rewrite K in Args.
destruct(FLOOKUP(locals st)(strlit "m")) as[m|];[|discriminate Args].
destruct(FLOOKUP(locals st)(strlit "key")) as[k|];[|discriminate Args].
injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(function_body guestFn_mpt_nibble_key,Comb [One;One]))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cs,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(En:has_word entry(strlit "klen")n) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(trie_key_encoding entry z hp n val Cs Hp Lim En Fit Exec) as(mode & _ & Eq & _).
destruct Eq as(-> & _ & Cap & Slice).
inversion Decl;subst;inversion SeqEdge;subst;inversion Cond;subst.
all: try match goal with H: (if ?b then _ else _)=_ |- _=>destruct b in H;[|discriminate H] end.
all: eexists;eexists;eexists;split;[cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact(conj Slice Cap)].
Qed.
End Qz886.

Module Qz887.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz320 Qz34f Qz46b Qz2f4 Qz31f.
Definition invokes_name f(p:prog 64):=match p with panLang.Call _ n _|DecCall _ _ n _ _=>bool_decide(n=f)|_=>false end.
Definition called_once marker f site:=
origins_checked marker no_origin (fun n=>bool_decide(n=f)) /\
excludes_site(disallowed_parent marker no_origin)(fun _=>true)Qz1d.entry_call=true /\
marker Qz1d.entry_call=false /\guest_sites(invokes_name f)Qz1d.entry_call=[site].
Lemma unique_guest_call {F} marker f site body(start en:state 64 F):
called_once marker f site ->marker body=true ->code start=guest_table ->
reached Qz1d.entry_call start body en ->
exists caller args ls rt,reached Qz1d.entry_call start site caller /\
calls_here site f args /\Qz7e.entry_call caller f args body ls rt /\en=set_locals ls(dec_clock caller).
Proof.
intros((D & Parents) & Allowed & Off & Sites) Mark C At.
destruct(reached_incoming _ _ _ D Parents Qz1d.entry_call start en body C Allowed Off At Mark)
as(p & s & Seen & _ & [Bad|(n & args & ls & rt & Name & Call & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst n.
assert(Inv:invokes_name f p=true) by(destruct p;cbn [calls_here] in Call;try contradiction;destruct Call as[-> _];apply bool_decide_spec;reflexivity).
pose proof(reached_selected _ _ _ _ _ C Seen Inv) as Only;rewrite Sites in Only;destruct Only as[<-|[]];eauto 8.
Qed.
Definition delete_wrapper:=function_body guestFn__mpt_delete_node.
Definition delete_body_call:=match delete_wrapper with DecCall _ _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq p _)))=>p|_=>panLang.Skip end.
Definition wrapper_edges:=[binding_tail;declaration_tail;declaration_tail;seq_first].
Definition wrapper_marker:=path_mark wrapper_edges(invokes_name(strlit "_mpt_delete_node_body")).
Definition inner_marker(p:prog 64):=match p with Dec a _ _ (Dec b _ _ (Dec c _ _ (Seq (While _ _) _)))=>
bool_decide(a=strlit "top") &&bool_decide(b=strlit "res") &&bool_decide(c=strlit "go")|_=>false end.
Definition delete_wrapper_call:=match function_body guestFn_mpt_set with DecCall _ _ _ _ (Dec _ _ _ (Seq(If _ p _) _))=>p|_=>panLang.Skip end.
Example wrapper_single_call:called_once wrapper_marker (strlit "_mpt_delete_node") delete_wrapper_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example body_single_call:called_once inner_marker (strlit "_mpt_delete_node_body") delete_body_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example body_call_route:unique_route wrapper_edges(invokes_name(strlit "_mpt_delete_node_body")) delete_wrapper delete_body_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz887.

Module Qz888.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz885 Qz886 Qz887 Qz3e Qz17.
Definition delete_entry_key {F}(s:state 64 F):=exists key len floor,
has_word s(strlit "key")key /\has_word s(strlit "klen")len /\has_word s(strlit "level")(n2w 0) /\nibble_slice s key len floor /\floor<=w2n heap_limit.
Definition delete_formals:=List.map(fun k=>(strlit k,One))["node";"key";"klen";"level"].
Example delete_wrapper_decl:FLOOKUP guest_table(strlit "_mpt_delete_node")=Some(delete_formals,(delete_wrapper,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma setter_passes_key {F}(s:state 64 F) ls rt:
code s=guest_table ->setter_encoded_key s ->
Qz7e.entry_call s(strlit "_mpt_delete_node")delete_args delete_wrapper ls rt ->
delete_entry_key(set_locals ls(dec_clock s)).
Proof.
intros C (key & len & floor & Pair & Slice) (vs & Args & Look & Tick).
cbn [delete_args OPT_MMAP eval] in Args;rewrite Pair in Args.
destruct(FLOOKUP(locals s)(strlit "root")) as[v|];[|discriminate Args].
change(Some [v;ValWord key;ValWord len;ValWord(n2w 0)]=Some vs) in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,delete_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
exists key,len,floor;unfold has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|exact Slice]]].
Qed.

Theorem reached_wrapper_key {F}(start en:state 64 F):code start=guest_table ->
(forall s,reached Qz1d.entry_call start setter_delete s ->setter_encoded_key s) ->
reached Qz1d.entry_call start delete_wrapper en ->delete_entry_key en.
Proof.
intros C Enc At;destruct(unique_guest_call _ _ _ delete_wrapper start en wrapper_single_call eq_refl C At)
as(s & args & ls & rt & Site & (_ & A) & Enter & ->).
change(delete_args=args) in A;subst args.
exact(setter_passes_key s ls rt (path_code _ _ C _ _ Site)(Enc s Site) Enter).
Qed.

Lemma wrapper_passes_mark {F}(s t:state 64 F):
code s=guest_table ->delete_entry_key s ->
follows_route wrapper_edges delete_wrapper s delete_body_call t ->delete_entry_key t.
Proof.
intros C (key & len & floor & K & L & Le & Slice) Path.
destruct Path as(p1 & st1 & [= <-] & Bind & p2 & st2 & [= <-] & D1 & p3 & st3 & [= <-] & D2 & p4 & st4 & [= <-] & SeqEdge & _ & <-).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ body_call_route C Bind)
as(pc & ls & rt & val & z & (vs & Args & Look & Tick) & Exec & ->).
injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "scratch_mark")=Some([],(function_body guestFn_scratch_mark,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
lazymatch type of Exec with evaluate(_,?en)=_=>change(evaluate(panLang.Return(Var Global(strlit "scratch_ptr")),en)=(Some(panSem.Return val),z)) in Exec end.
apply return_state in Exec;subst z.
inversion D1;subst;inversion D2;subst;inversion SeqEdge;subst.
all:exists key,len,floor;split;[|split;[|split]];try exact Slice;unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption.
Qed.
End Qz888.

Module Qz889.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz681 Qz69c Qz69a Qz68e Qz696.
Import Qz69d Qz684 Qz5d1 Qz685 Qz69e Qz682.
Import Qz6af Qzdb Qz183.
Import Qz6b0.
Import Qz2a0 Qz7f Qz6b1 Qz2f5 Qz6ad Qz6ae.
Import Qz6b2.
Import Qz6b3 Qz3a8 Qz5f Qza6.
Definition tx_rows:list record_table:=[
Build_record_table 8 20 24 32; Build_record_table 16 20 24 32;
Build_record_table 24 52 56 32; Build_record_table 32 20 24 8;
Build_record_table 40 52 56 8; Build_record_table 48 32 32 8;
Build_record_table 56 20 24 8; Build_record_table 64 52 56 8].
Definition reset_journal:prog 64:=Seq(Assign Global(strlit "journal_n")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0))).
Definition tx_record_init:=match tx_rows with []=>reset_journal|r::rs=>record_bind (strlit "ts")r (fold_right(record_chain(strlit "ts"))reset_journal rs) end.
Example tx_initializer_shape: fresh_tail=Seq(panLang.Store(global_field(strlit "ts")(n2w 0))(Var Global(strlit "bs")))tx_record_init.
Proof. reflexivity. Qed.
Lemma reset_journal_records {F}:@record_tail_contract F(strlit "ts")72 [] reset_journal.
Proof.
intros s t base hp ret M Ts Ptr Al Low Base Limit Run.
destruct(returning_sequence (Assign Global(strlit "journal_n")(panLang.Const(n2w 0))) _ s t ret eq_refl Run) as(u & A & B).
rewrite evaluate_eqn in A;cbn [evaluate_body eval] in A;destruct(is_valid_value _ _ _ _) in A;[injection A as <-|discriminate A].
rewrite evaluate_eqn in B;cbn [evaluate_body eval] in B;injection B as _ <-.
exists hp;split;[change(FLOOKUP ((globals s)|+(strlit "journal_n",ValWord(n2w 0))) (strlit "heap_ptr")=Some(ValWord hp));rewrite FLOOKUP_UPDATE;exact Ptr|].
split;[exact Al|split;[lia|split;[change(w2n hp<=w2n hp);lia|reflexivity]]].
Qed.
Theorem checked_tx_rows {F}:@record_tail_contract F(strlit "ts")72 tx_rows tx_record_init.
Proof.
assert(C:plan_fields_ok 72 tx_rows=true) by(vm_compute;reflexivity).
unfold tx_rows,tx_record_init;cbv iota beta zeta.
apply record_bind_sound;[now left|vm_compute;reflexivity|exact(planned_offsets 72 tx_rows C)|
exact(proj1(proj2(proj2(plan_head _ _ _ C))))|].
apply checked_record_chain;[now left|vm_compute;reflexivity|apply reset_journal_records].
Qed.
End Qz889.

Module Qz88a.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz681 Qz69c Qz69a Qz68e Qz696.
Import Qz69d Qz684 Qz5d1 Qz685 Qz69e Qz682.
Import Qz6af Qzdb Qz183.
Import Qz6b0.
Import Qz2a0 Qz7f Qz6b1 Qz2f5 Qz6ad Qz6ae.
Import Qz6b2.
Import Qz6b3 Qz5f Qza6.
Import Qz889 Qz3a8 Qz4d Qz8c.
Import Parameters.
Theorem heap_transaction_record_tables {F}(s t:state 64 F) hp ret:
mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_state_fresh_tx,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "ts")=Some(ValWord hp) /\exists stop,
heap_ptr_at t stop /\aligned 3 stop /\w2n hp+72<=w2n stop<=w2n heap_limit /\
records_in_order t hp (heap_next hp(n2w 72)) stop tx_rows.
Proof.
intros M Ptr [Low Fit] E;set(first:=Call(Some(Some(Global,ts_key),None))(strlit "alloc")[Const(n2w 72:word 64)]).
change(evaluate(Seq first fresh_tail,s)=(Some(panSem.Return ret),t)) in E.
destruct(returning_sequence first fresh_tail s t ret eq_refl E) as (u & Allocate & Finish).
unfold first in Allocate;rewrite evaluate_eqn in Allocate;cbn [evaluate_body OPT_MMAP eval option.OPTION_BIND] in Allocate.
destruct(lookup_code(code s)(strlit "alloc")[ValWord(n2w 72:word 64)]) as [[pc [ls sh]]|] eqn:L;[|discriminate Allocate];destruct(clock s=?0) in Allocate;[discriminate Allocate|];rewrite fix_clock_evaluate in Allocate.
destruct(evaluate(pc,set_locals ls(dec_clock s))) as [[r|] z] eqn:Call;[destruct r|];try discriminate Allocate.
destruct(negb _) in Allocate;[discriminate Allocate|];destruct(is_valid_value _ _ _ _) in Allocate;[injection Allocate as <-|discriminate Allocate].
rewrite(proj1 M) in L;destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L) as(w & Args & Arg & ->).
injection Args as <-.
destruct(heap_alloc_return (set_locals ls(dec_clock s)) z (n2w 72) v (proj1 M) Arg Call)
as(base & At & Room & Limit & -> & Mem & Glob).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in At.
unfold heap_ptr_at in Ptr;rewrite Ptr in At;injection At as <-;specialize(Room Fit).
lazymatch type of Finish with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Mb:mapped bound) by exact(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Call M).
assert(Ts:FLOOKUP(globals bound)ts_key=Some(ValWord hp)) by (unfold bound;cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Heap:heap_ptr_at bound (heap_next hp(n2w 72))).
{ unfold heap_ptr_at,bound;cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 72))));rewrite Glob,FLOOKUP_UPDATE;reflexivity. }
assert(A:aligned 3 (heap_next hp(n2w 72))) by apply aligned_align.
change(w2n(n2w 72:word 64)) with 72 in Room.
assert(Binding:FLOOKUP(globals t)(strlit "ts")=Some(ValWord hp)).
{ rewrite(run_keeps_key (strlit "ts") field_constructors (record_constructors_closed _ (or_introl eq_refl)) (fresh_tail,bound)
(proj1 Mb) ltac:(vm_compute;reflexivity) _ _ Finish);exact Ts. }
split;[exact Binding|].
rewrite tx_initializer_shape in Finish.
destruct(return_after_store _ _ _ _ _ _ Finish) as(mid & Store & Tail).
destruct(store_keeps_bindings _ _ _ _ Store) as(_ & G).
unfold heap_ptr_at in Heap.
destruct(checked_tx_rows mid t hp (heap_next hp(n2w 72)) ret (mapped_preserved _ _ _ _ Store Mb)
ltac:(rewrite G;exact Ts) ltac:(unfold heap_ptr_at;rewrite G;exact Heap) A ltac:(lia) Room Limit Tail)
as(stop & H & Al & End & Rows & _).
exists stop;split;[exact H|split;[exact Al|split;[lia|exact Rows]]].
Qed.

(* The transaction read-set and overlay both use capacity 64 (record_half is 32). *)
End Qz88a.

Module Qz88b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Local Opaque evaluate.
Import Qz387 Qz8c Qz249.
Import Ast.
Import Qzd7 Qze6 Qz3b6.
Import lemmas.
Import Qz3e.
Import alist.
Import panProps.
Import Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Import asm.
Import Qz3b7 Qz7f Qz4c Qze5 Qza4.
Import Qz3b8 Qz3b9.
Import Qz123 Qz1b Qz7 Qz77 Qz31 Qz29f Qz3ae Qz51 Qz33d.
Import Qz64 Qz46.
Import Qzca Qz3bc Qz75 Qz3bb.
Import Parameters.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Local Opaque guest_table.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Local Opaque guest_table.
Import Qz3c7 Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz31c Qz319 Qz31a.
Import Qz43d Qz43c Qz4cb Qz3a5.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz2f5 Qz319.
Import Parameters.
Import Qz31a Qz31b Qz31c Qz31d Qz31e.
Import Qz31f Qz316 Qz317 Qz318 Qz2f4.
Import Qz1a3 Qz162 Qz4b Qz5d4 Qz5d5 Qz5e0 Qz5dd Qz5df Qz5d3.
Import alignment.
Import Qz2ff Qz88a Qz6b0 Qz889 Qz6b1 Qz6b3 Qz8c.
Import Qz886 Qz887 Qz34f Qz320 Qz724.
Definition setter_site(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "nk") &&bool_decide(f=strlit "mpt_nibble_key")|_=>false end.
Example setter_writers_exclusion:forallb(excluded_entry setter_site writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example setter_init_exclusion:forallb(excluded_entry setter_site init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem setter_site_heap {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
setter_site p=true ->reached Qz1d.entry_call s p u ->heap_in_range u.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq first_initializer after_mem_init)x p u) in Tail end.
destruct(reach_first _ _ _ _ Tail) as [(<- & <-)|(q & t & Edge2 & More)];[discriminate|].
inversion Edge2;subst.
- pose proof(excluded_reach setter_site init_only setter_init_exclusion first_initializer (set_locals ls(dec_clock s)) p u (proj1 M) eq_refl More);congruence.
- lazymatch goal with Init:evaluate(first_initializer,?st)=(None,?a) |- _=>
pose proof(first_initializer_arenas st a M Base Init) as (hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init) as (_ & _ & _ & _ & BaseA & _);
assert(InitRange:heap_in_range a) by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase) by(exact(eq_trans BaseA Base));
assert(Rel:releases_in_range_from after_mem_init a 0) by
(apply(all_release_values_valid after_mem_init a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(reached_heap_observer after_mem_init a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(generic_heap_observer after_mem_init a 0 C B Rel setter_site setter_writers_exclusion InitRange post_init_heap_frame p u More Mark (N.le_0_l _)) end.
Qed.

Example setter_call_origins:origins_checked (Qz4be.path_mark delete_arm_path (calls_named(strlit "_mpt_delete_node"))) no_origin(fun f=>bool_decide(f=strlit "mpt_set")).
Proof. vm_compute;split;reflexivity. Qed.
Example setters_are_statements:forallb(excluded_entry(fun p=>match p with DecCall _ _ f _ _=>bool_decide(f=strlit "mpt_set")|_=>false end)(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem reached_setter_conversion {F}(start st:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start setter_body st ->conversion_start st.
Proof.
intros M Base Site;destruct(setter_site_heap start st setter_body M Base eq_refl Site) as(hp & Hp & Low & High & Al).
destruct setter_call_origins as(D & Parents).
destruct(reached_incoming _ _ _ D Parents Qz1d.entry_call start st setter_body (proj1 M) eq_refl eq_refl Site eq_refl)
as(p & u & Seen & _ & [Bad|(f & args & ls & rt & Name & Call & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof(excluded_reach _ _ setters_are_statements Qz1d.entry_call start p u (proj1 M) eq_refl Seen) as No.
destruct p;cbn [calls_here] in Call;try contradiction;destruct Call as[-> ->].
- match type of Seen with reached _ _ (panLang.Call ?kind _ ?args) _=>
destruct(installed_setter_arguments start u kind args setter_body ls rt (proj1 M) Seen Enter) as(n & K & Bound) end.
exists hp,n;split;[exact Hp|split;[exact High|split;[exact K|change(2*w2n n+4<18446744073709551616);lia]]].
- discriminate No.
Qed.
Theorem reached_delete_key_pair {F}(start s:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start setter_delete s ->setter_encoded_key s.
Proof. intros M B;apply(delete_arm_encoded_key start s (proj1 M));intros;now apply(reached_setter_conversion start). Qed.
End Qz88b.

Module Qz88c.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz31f Qz887 Qz888 Qz88b Qz17.
Import Parameters.
Lemma inner_delete_arguments {F}(s:state 64 F) args ls rt:
calls_here delete_body_call(strlit "_mpt_delete_node_body")args ->
code s=guest_table ->delete_entry_key s ->
Qz7e.entry_call s(strlit "_mpt_delete_node_body")args(function_body guestFn__mpt_delete_node_body)ls rt ->
delete_entry_key(set_locals ls(dec_clock s)).
Proof.
intros (_ & <-) C (key & len & floor & K & L & Lv & Slice) (vs & Args & Look & Tick).
cbn [OPT_MMAP eval] in Args;rewrite K,L,Lv in Args.
destruct(FLOOKUP(locals s)(strlit "node")) as[node|];[|discriminate Args].
injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "_mpt_delete_node_body")=Some(delete_formals,(function_body guestFn__mpt_delete_node_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
exists key,len,floor;unfold has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|exact Slice]]].
Qed.

Theorem reached_delete_entry_key {F}(start en:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start(function_body guestFn__mpt_delete_node_body)en ->delete_entry_key en.
Proof.
intros M Base At.
destruct(unique_guest_call _ _ _ (function_body guestFn__mpt_delete_node_body) start en body_single_call eq_refl (proj1 M) At)
as(s & args & ls & rt & Site & Call & Enter & ->).
destruct(recover_route _ _ _ _ _ _ body_call_route (proj1 M) Site) as(w & Wrapper & Route).
pose proof(reached_wrapper_key start w (proj1 M) (fun s=>reached_delete_key_pair start s M Base) Wrapper) as Key.
exact(inner_delete_arguments _ _ _ _ Call (path_code _ _ (proj1 M) _ _ Site)
(wrapper_passes_mark _ _ (path_code _ _ (proj1 M) _ _ Wrapper) Key Route) Enter).
Qed.
End Qz88c.

Module Qz88d.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz18 Qz78 Qz29f Qz46 Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Lemma cursor_ext_push {F}(start:state 64 F) keys:
code start=guest_table ->List.In(strlit "seg")keys ->List.In(strlit "sl")keys ->
cursor_step start keys (allocating_push true).
Proof.
intros C Is Il s t key len level At W K L Lv Cap E;destruct(W _ Is) as(seg & S);destruct(W _ Il) as(sl & Sl).
pose proof(reached_extension_level start s key level len seg sl C At K Lv L S Sl Cap) as Fits.
exists(level+sl)%w;split;[exact(ext_push_level s t level sl Lv Sl E)|].
unfold word_add;rewrite w2n_n2w,N.mod_small;[exact Fits|pose proof(w2n_lt len);lia].
Qed.
Lemma cursor_branch_read {F}(start:state 64 F) keys:
code start=guest_table ->cursor_step start keys delete_index_binding.
Proof.
intros C s t key len level At W K L Lv Cap E.
pose proof(reached_delete_index_room start s level len C At Lv L Cap) as Fit.
destruct(normal_decl _ _ _ _ _ _ E) as(v & u & Read & Run & ->).
exists(level+n2w 1)%w;split.
- apply(leave_word s u (strlit "idx")(strlit "level") _ ltac:(discriminate));exact(branch_push_level _ u level (bind_other s (strlit "idx") v (strlit "level") level ltac:(discriminate) Lv) Run).
- rewrite frame_slot_offset by(pose proof(w2n_lt len);lia);lia.
Qed.
Theorem delete_row_cursor {F}(start:state 64 F):code start=guest_table ->cursor_step start [] erase_step.
Proof.
intros C;unfold erase_step,outer_step;cbn [first_loop function_body guestFn__mpt_delete_node_body body].
repeat first
[apply cursor_framed;reflexivity
|apply cursor_ext_push;[exact C|cbn;tauto|cbn;tauto]
|apply cursor_branch_read;exact C
|apply cursor_seq;[reflexivity| |]
|apply cursor_if
|apply cursor_decl;[unfold cursor_fresh;repeat split;discriminate|intros;eapply scalar_load_word;eassumption|]
|apply cursor_binding;[unfold cursor_fresh;repeat split;discriminate|]].
Qed.
End Qz88d.

Module Qz88e.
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
Import alignment.
Import Qz3 Qz5 Qz162 Qz4b Qz400 Qz2a0 Qz17.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Fixpoint allocation_prefix (xs:list (mlstring*N))(tail:prog 64):prog 64:=
match xs with []=>tail |(key,n)::more=>Seq(allocate_global_bytes key n)(allocation_prefix more tail) end.
Fixpoint allocation_result (xs:list (mlstring*N))(hp:word 64)(gs:fmap varname(v 64)):word 64*fmap varname(v 64):=
match xs with []=>(hp,gs) |(key,n)::more=>
let next:=heap_next hp(n2w n) in allocation_result more next ((gs |+ (strlit "heap_ptr",ValWord next)) |+ (key,ValWord hp)) end.
Definition allocation_valid (x:mlstring*N):=negb(bool_decide(fst x=strlit "heap_ptr")) && (snd x <? dimword 64).
Theorem returned_allocation_prefix {F} xs tail (s t:state 64 F) hp ret:
List.forallb allocation_valid xs=true ->code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(allocation_prefix xs tail,s)=(Some(panSem.Return ret),t) ->
let '(last,gs):=allocation_result xs hp(globals s) in
exists u,globals u=gs /\heap_ptr_at u last /\w2n hp<=w2n last<=w2n heap_limit /\code u=guest_table /\evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
revert s hp;induction xs as[|[key n] xs IH];intros s hp Valid C H Hi E.
- cbn [allocation_result];exists s;repeat apply conj;assumption || reflexivity.
- cbn [List.forallb] in Valid;apply andb_true_iff in Valid as(A & More).
unfold allocation_valid in A;apply andb_true_iff in A as(K & Nn);apply Bool.negb_true_iff in K;apply N.ltb_lt in Nn.
assert(Ne:key<>strlit "heap_ptr") by(intro Eq;subst key;discriminate K);change(n<dimword 64) in Nn.
destruct(returning_sequence (allocate_global_bytes key n) (allocation_prefix xs tail) s t ret eq_refl E) as(b & Alloc & Rest).
destruct(allocate_global_layout s b key n hp C H Hi Nn Alloc) as(Room & High & Al & G).
set(next:=heap_next hp(n2w n)) in *.
assert(Hb:heap_ptr_at b next).
{ unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
pose proof(IH b next More (eq_trans(evaluate_code_invariant _ _ _ _ Alloc) C) Hb High Rest) as Suf.
cbn [allocation_result];fold next;rewrite <-G;destruct(allocation_result xs next(globals b)) as[last gs].
destruct Suf as(u & Gu & Ptr & Range & Code & End);exists u;repeat apply conj;assumption || lia.
Qed.
End Qz88e.

Module Qz88f.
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
Import alignment.
Import Qz3 Qz5 Qz162 Qz4b Qz400 Qz2a0 Qz17.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz88e Qz2a5 Qz7.
Definition mpt_first_allocations:=[(strlit "empty_trie_root",32);(strlit "empty_code_hash",32);(strlit "mpt_nib_scratch",64)].
Definition mpt_after_allocations:=match function_body guestFn_mpt_init with Seq _ (Seq _ (Seq _ (Seq _ (Seq _ p))))=>p|_=>panLang.Skip end.
Definition mpt_hash_allocation:=allocate_global_bytes(strlit "mpt_hash_scratch")40.
Definition mpt_key_allocation:=allocate_global_bytes(strlit "mpt_key_scratch")16.
Example mpt_init_phrases:function_body guestFn_mpt_init=allocation_prefix mpt_first_allocations(Seq mpt_hash_allocation(Seq mpt_key_allocation mpt_after_allocations)).
Proof. reflexivity. Qed.
Theorem mpt_initializer_scratch {F}(s t:state 64 F)hp ret:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->
exists out last,FLOOKUP(globals t)(strlit "mpt_hash_scratch")=Some(ValWord out) /\heap_ptr_at t last /\
w2n hp<=w2n out /\w2n out+40<=w2n last<=w2n heap_limit.
Proof.
intros C H Hi E;rewrite mpt_init_phrases in E.
pose proof(returned_allocation_prefix mpt_first_allocations _ s t hp ret eq_refl C H Hi E) as Prefix.
destruct(allocation_result mpt_first_allocations hp(globals s)) as[out gs].
destruct Prefix as(u & Gu & Ptr & (Low & Upper) & Cu & Tail).
destruct(returning_sequence mpt_hash_allocation _ u t ret eq_refl Tail) as(b & Alloc & Next).
destruct(allocate_global_layout u b _ 40 out Cu Ptr Upper eq_refl Alloc) as(Room & High & Al & Gb).
set(after_hash:=heap_next out(n2w 40)) in *.
assert(Hb:heap_ptr_at b after_hash) by(unfold heap_ptr_at;rewrite Gb,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc) Cu) as Cb.
destruct(returning_sequence mpt_key_allocation _ b t ret eq_refl Next) as(z & Key & End).
destruct(allocate_global_layout b z _ 16 after_hash Cb Hb High eq_refl Key) as(Room2 & High2 & Al2 & Gz).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Key) Cb) as Cz.
assert(G:forall k,call_global_check k(preserves_key k 6)mpt_after_allocations=true ->FLOOKUP(globals t)k=FLOOKUP(globals z)k).
{ intros k Q;exact(full_globals_sound k _ (preserves_key_sound k 6) _ Q z t _ Cz End). }
exists out,(heap_next after_hash(n2w 16));split;[rewrite(G _ eq_refl),Gz,Gb,!FLOOKUP_UPDATE;reflexivity|].
split;[unfold heap_ptr_at;rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|lia].
Qed.
End Qz88f.

Module Qz890.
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
Import alignment.
Import Qz3 Qz5 Qz162 Qz4b Qz400 Qz2a0 Qz17.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz88e Qz2a5 Qz7.
Import list.
Import Qz88f Qz7e Qz2f5 Qz435 Qz2f4 Qz5dc Qz5da Qz31a Qz31b Qz319 Qz40a Qz316 Qz1ad Qz31f Qz1a2 ProtectedGlobal Qz2b7 Qz191 Qz8c.
Definition mpt_start:=discard "mpt_init" [].
Definition after_mpt_startup:=match after_sponge_startup with Seq _ (Seq _ p)=>p|_=>panLang.Skip end.
Definition after_mpt_calls(f:funname):=negb(bool_decide(f=strlit "main")||bool_decide(f=strlit "mpt_init")).
Definition no_main_calls(f:funname):=negb(bool_decide(f=strlit "main")).
Definition calls_mem_init(p:prog 64):=match p with
|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "mem_init")|_=>false end.
Example mpt_scratch_checks:
List.forallb(entry_ok(strlit "mpt_hash_scratch")after_mpt_calls)(functions guestAst)=true /\
keeps_key(strlit "mpt_hash_scratch")after_mpt_calls after_mpt_startup=true /\
List.forallb(excluded_entry calls_mem_init no_main_calls)(functions guestAst)=true /\
excludes_site calls_mem_init no_main_calls after_mpt_startup=true /\
check_marks [] after_mpt_startup=true /\writes_other_heap after_mpt_startup=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem runtime_mpt_scratch {F}(s t:state 64 F) hp:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(mpt_start,s)=(None,t) ->
exists out,w2n hp<=w2n out /\forall observer,
List.forallb(excluded_entry observer writer_family)(functions guestAst)=true ->
forall p u,reached after_mpt_startup t p u ->observer p=true ->
FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\allocated_through(w2n out+40)(globals u).
Proof.
intros C Ptr Hi Run;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run) C) as Ct.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & sh & val & z & Args & Look & Eval & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "mpt_init")=Some([],(function_body guestFn_mpt_init,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look) as ->.
destruct(mpt_initializer_scratch (set_locals ls(dec_clock s)) z hp val C Ptr Hi Eval) as(out & last & Out & Last & Lo & End).
exists out;split;[exact Lo|];intros observer Obs p u Site Mark.
destruct mpt_scratch_checks as(Closed & Safe & Ex & Pure & Marks & Writes).
split;[rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Ct Safe Site));exact Out|].
refine(runtime_heap_floor after_mpt_startup _ (w2n out+40) Ct _ observer Obs Marks Writes _ p u Site Mark).
- intros q y args Visit Here;pose proof(excluded_reach _ _ Ex _ _ _ _ Ct Pure Visit) as No.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate No.
- exists last;split;[exact Last|exact End].
Qed.
End Qz890.

Module Qz891.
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
Import alignment.
Import Qz3 Qz5 Qz162 Qz4b Qz400 Qz2a0 Qz17.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz88e Qz2a5 Qz7.
Import list.
Import Qz88f Qz7e Qz2f5 Qz435 Qz2f4 Qz5dc Qz5da Qz31a Qz31b Qz319 Qz40a Qz316 Qz1ad Qz31f Qz1a2 ProtectedGlobal Qz2b7 Qz191 Qz8c.
Import extra.
Import Parameters.
Import Qz890 Qz434 Qz432 Qz72 Qz5f Qz433 Qz431 Qz1d Qz7 Qza Qz1a2.
Definition mpt_ssz_start:=discard "ssz_init" [].
Import Qz74c.
Definition witness_observer(p:prog 64):=transaction_array_mark p || match p with
|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "decode_host_input")||bool_decide(f=strlit "nodedb_build")|_=>false end.
Definition before_database_calls(f:funname):=List.existsb(fun k=>bool_decide(f=k))(List.map strlit
["mem_init";"sha256_init";"keccak_init";"ssz_init";"alloc";"trap_with";"mpt_init";"memzero";"memcpy";"keccak256";"keccak_absorb_block";"keccak_f1600"]).
Example witness_observer_checked:
List.forallb(excluded_entry witness_observer before_database_calls)(functions guestAst)=true /\
List.forallb(excluded_entry witness_observer writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma before_witness_site {F} a b(s u:state 64 F)p:code s=guest_table ->excludes_site witness_observer before_database_calls a=true ->
witness_observer p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C A Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Rest)];[discriminate|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 witness_observer_checked) _ _ _ _ C A Rest);congruence|eauto].
Qed.
Definition startup_mpt_state {F}(start:state 64 F):=
List.fold_left(fun s p=>snd(evaluate(p,s)))[first_initializer;sha_start;sponge_start;mpt_ssz_start;mpt_start]
(set_locals FEMPTY(dec_clock start)).
Theorem installed_mpt_scratch {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->witness_observer p=true ->reached Qz1d.entry_call start p u ->
exists out,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ allocated_through(w2n out+40)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry p u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_witness_site first_initializer _ entry u p (proj1 M0) eq_refl Mark Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_witness_site sha_start _ a u p (proj1 Ma) eq_refl Mark T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_witness_site sponge_start _ b u p (proj1 Mb) eq_refl Mark T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_witness_site mpt_ssz_start _ c u p (proj1 Mc) eq_refl Mark T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_witness_site mpt_start _ d u p (proj1 Md) eq_refl Mark T4) as(e & Mpt & T5).
assert(Arenas:forall ph (x y:state 64 F),arena_check checkpoint_env ph=true ->mapped x ->guest_arenas x ->evaluate(ph,x)=(None,y) ->guest_arenas y).
{ intros ph x y Q Map A Run;exact(arena_check_sound _ checkpoint_env_sound ph Q x y None Map A Run Logic.I). }
pose proof(Arenas sha_start a b ltac:(vm_compute;reflexivity) Ma Aa Sha) as Ab.
pose proof(Arenas sponge_start b c ltac:(vm_compute;reflexivity) Mb Ab Sponge) as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity) Mc Ac SSZ) as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
destruct(runtime_mpt_scratch d e hp (proj1 Md) Ptr Hi Mpt) as(out & _ & Stable).
destruct(Stable witness_observer (proj2 witness_observer_checked) p u T5 Mark) as(Val & Span).
exists out;split;[|auto].
unfold startup_mpt_state;cbn [List.fold_left];fold entry;rewrite Mem;cbn [snd];rewrite Sha;cbn [snd];rewrite Sponge;cbn [snd];rewrite SSZ;cbn [snd];rewrite Mpt;cbn [snd].
destruct mpt_scratch_checks as(Closed & Safe & _).
rewrite <-(proj2(reached_keeps_key _ _ Closed _ _ _ _ (proj1(mapped_preserved _ _ _ _ Mpt Md)) Safe T5));exact Val.
Qed.
End Qz891.

Module Qz892.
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
Import alignment.
Import Qz3 Qz5 Qz162 Qz4b Qz400 Qz2a0 Qz17.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz88e Qz2a5 Qz7.
Import list.
Import Qz88f Qz7e Qz2f5 Qz435 Qz2f4 Qz5dc Qz5da Qz31a Qz31b Qz319 Qz40a Qz316 Qz1ad Qz31f Qz1a2 ProtectedGlobal Qz2b7 Qz191 Qz8c.
Import extra.
Import Parameters.
Import Qz890 Qz434 Qz432 Qz72 Qz5f Qz433 Qz431 Qz1d Qz7 Qza Qz1a2.
Import Qz891 Qz88b Qz436 Qz400.
Example setter_scratch_checks:
List.forallb(excluded_entry setter_site before_database_calls)(functions guestAst)=true /\
List.forallb(excluded_entry setter_site writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma before_setter_site {F} a b(s u:state 64 F)p:code s=guest_table ->excludes_site setter_site before_database_calls a=true ->
setter_site p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C A Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Rest)];[discriminate|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 setter_scratch_checks) _ _ _ _ C A Rest);congruence|eauto].
Qed.
Theorem setter_scratch_workspace {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->setter_site p=true ->reached Qz1d.entry_call start p u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier /\exists out,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ allocated_through(w2n out+40)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry p u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_setter_site first_initializer _ entry u p (proj1 M0) eq_refl Mark Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_setter_site sha_start _ a u p (proj1 Ma) eq_refl Mark T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_setter_site sponge_start _ b u p (proj1 Mb) eq_refl Mark T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_setter_site mpt_ssz_start _ c u p (proj1 Mc) eq_refl Mark T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_setter_site mpt_start _ d u p (proj1 Md) eq_refl Mark T4) as(e & Mpt & T5).
assert(Arenas:forall ph (x y:state 64 F),arena_check checkpoint_env ph=true ->mapped x ->guest_arenas x ->evaluate(ph,x)=(None,y) ->guest_arenas y).
{ intros ph x y Q Map A Run;exact(arena_check_sound _ checkpoint_env_sound ph Q x y None Map A Run Logic.I). }
pose proof(Arenas sha_start a b ltac:(vm_compute;reflexivity) Ma Aa Sha) as Ab.
pose proof(Arenas sponge_start b c ltac:(vm_compute;reflexivity) Mb Ab Sponge) as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity) Mc Ac SSZ) as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
destruct(runtime_mpt_scratch d e hp (proj1 Md) Ptr Hi Mpt) as(out & _ & Stable).
destruct(Stable setter_site (proj2 setter_scratch_checks) p u T5 Mark) as(Val & Span).
split;[exact(fixed_runtime_scratch_layout entry a b c M0 Base Mem Sha Sponge p u T3)|exists out;split;[|auto]].
unfold startup_mpt_state;cbn [List.fold_left];fold entry;rewrite Mem;cbn [snd];rewrite Sha;cbn [snd];rewrite Sponge;cbn [snd];rewrite SSZ;cbn [snd];rewrite Mpt;cbn [snd].
destruct mpt_scratch_checks as(Closed & Safe & _).
rewrite <-(proj2(reached_keeps_key _ _ Closed _ _ _ _ (proj1(mapped_preserved _ _ _ _ Mpt Md)) Safe T5));exact Val.
Qed.
End Qz892.

Module Qz893.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Local Opaque evaluate.
Import Qz387 Qz8c Qz249.
Import Ast.
Import Qzd7 Qze6 Qz3b6.
Import lemmas.
Import Qz3e.
Import alist.
Import panProps.
Import Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Import asm.
Import Qz3b7 Qz7f Qz4c Qze5 Qza4.
Import Qz3b8 Qz3b9.
Import Qz123 Qz1b Qz7 Qz77 Qz31 Qz29f Qz3ae Qz51 Qz33d.
Import Qz64 Qz46.
Import Qzca Qz3bc Qz75 Qz3bb.
Import Parameters.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Local Opaque guest_table.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Local Opaque guest_table.
Import Qz3c7 ProtectedGlobal Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import alignment.
Import Qz423 Qz425 Qz39b Qz3fa Qz408.
Import HostMemory.
Import SourceSemantics.
Import Qz3f2 Qz40a Qz357 Qz618 Qz619 Qz621 Qz622 Qz61e Qz61f Qz623 Qz40d.
Import Qz624 Qz3f3 Qz620 Qz3cd.

Import Qz5e1 Qz40c Qz412 Qz411 Qz408 Qz407.

Import Qz625.
Import list.
Import Qz626 Qz5e1 Qz618 Qz425.
Import Qz871 Qz40c Qz407.
Import Qz872 Qz874.

Import Qz875 Qz4ef.
Import Qz876 Qz877 Qz436 Qz5e2.
Import Qz878 Qz6be Qz879 Qz6bc Qz87b.
Import Qz87c Qza4 Qz4b.
Import Qz2a0 Qz720.
Import Qz87e Qz87d Qz885.
Lemma converted_output_footprint {F} (s t:state 64 F) src size dest n dst floor:
code s=guest_table ->eval s size=Some(ValWord n) ->eval s dest=Some(ValWord dst) ->
w2n n+4<dimword 64 ->w2n dst+2*w2n n<=floor ->floor<dimword 64 ->
evaluate(nibble_output_call src size dest,s)=(None,t) ->
unchanged_around_bytes s t (w2n dst)(2*w2n n).
Proof.
intros C N D Fit Room Limit Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as (vs & pc & ls & sh & ret & z & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite N,D in Args;destruct(eval s src) as [v|] eqn:Read;[injection Args as <-|discriminate].
assert(Decl:FLOOKUP guest_table(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_key_to_nibbles,One))) by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "key_to_nibbles")[v;ValWord n;ValWord dst]=Some(pc,(ls,sh))) in Look.
rewrite C in Look;unfold lookup_code in Look;rewrite Decl in Look. destruct(_ && _)%bool in Look. 2:discriminate Look. injection Look as E1 E2 E3. subst pc ls sh.
lazymatch type of Body with evaluate(_,?x)=_=>set(entry:=x) in Body end.
assert(Keys:has_word entry(strlit "out")dst /\has_word entry(strlit "n")n).
{ unfold entry,has_word;cbn [set_locals locals ZIP MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
destruct Keys as(Out & Count);exact(proj2(nibble_output_range entry z dst n ret Out Count Fit ltac:(lia) Body)).
Qed.
Theorem encode_buffer_footprint {F} (s t:state 64 F) hp n hashed key src ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "klen")n ->key<>strlit "klen" ->2*key_words hashed n+4<dimword 64 ->
evaluate(encode_buffer hashed key src,s)=(Some(panSem.Return ret),t) ->unchanged_around_bytes s t (w2n hp)(2*key_words hashed n).
Proof.
intros C Hp Lim L Diff Bound Run;set(count:=key_words hashed n) in *;set(bytes:=2*count) in *.
destruct(key_size_eval s hashed n L) as (_ & Size);destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & rv & z & u & Args & Look & Alloc & Tail & ->).
cbn [extra.OPT_MMAP] in Args;rewrite Size in Args;injection Args as <-.
pose proof(evaluate_code_invariant _ _ _ _ Alloc) as Cz.
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w bytes)]=Some(pc,(ls,sh))) in Look.
rewrite C in Look;unfold lookup_code in Look;rewrite alloc_lookup_fields in Look. destruct(_ && _)%bool in Look. 2:discriminate Look. injection Look as E1 E2 E3. subst pc ls sh.
apply(heap_alloc_return _ _ (n2w bytes) _) in Alloc;[|exact C|unfold has_word;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w bytes:word64)))(strlit "n")=Some(ValWord(n2w bytes)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as (base & Old & Room & Cap & -> & AllocMem & G);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in Old;rewrite Hp in Old;injection Old as <-.
specialize(Room Lim);rewrite w2n_n2w,N.mod_small in Room by lia.
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st) in Tail end.
assert(Keys:has_word entry key hp /\has_word entry(strlit "klen")n).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as (K & Le);destruct(key_size_eval entry hashed n Le) as (Count & _).
destruct(returning_sequence (nibble_output_call src(key_count hashed)(Var Local key)) _ entry u ret eq_refl Tail) as (y & Call & End).
assert(W:w2n(n2w count:word64)=count) by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold bytes in Bound;lia]).
pose proof(converted_output_footprint entry y src _ (Var Local key)(n2w count)hp (w2n(heap_next hp(n2w bytes))) (eq_trans Cz C) Count K ltac:(rewrite W;unfold bytes in Bound;lia) ltac:(rewrite W;exact Room) (w2n_lt _) Call) as DiffMem.
apply return_state in End;subst u;intros a Outside;change(memory y a=memory s a);rewrite DiffMem.
- change(memory z a=memory s a);rewrite AllocMem;reflexivity.
- rewrite W;exact Outside.
Qed.
End Qz893.

Module Qz894.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Local Opaque evaluate.
Import Qz387 Qz8c Qz249.
Import Ast.
Import Qzd7 Qze6 Qz3b6.
Import lemmas.
Import Qz3e.
Import alist.
Import panProps.
Import Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Import asm.
Import Qz3b7 Qz7f Qz4c Qze5 Qza4.
Import Qz3b8 Qz3b9.
Import Qz123 Qz1b Qz7 Qz77 Qz31 Qz29f Qz3ae Qz51 Qz33d.
Import Qz64 Qz46.
Import Qzca Qz3bc Qz75 Qz3bb.
Import Parameters.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Local Opaque guest_table.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Local Opaque guest_table.
Import Qz3c7 ProtectedGlobal Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import alignment.
Import Qz423 Qz425 Qz39b Qz3fa Qz408.
Import HostMemory.
Import SourceSemantics.
Import Qz3f2 Qz40a Qz357 Qz618 Qz619 Qz621 Qz622 Qz61e Qz61f Qz623 Qz40d.
Import Qz624 Qz3f3 Qz620 Qz3cd.

Import Qz5e1 Qz40c Qz412 Qz411 Qz408 Qz407.

Import Qz625.
Import list.
Import Qz626 Qz5e1 Qz618 Qz425.
Import Qz871 Qz40c Qz407.
Import Qz872 Qz874.

Import Qz875 Qz4ef.
Import Qz876 Qz877 Qz436 Qz5e2.
Import Qz878 Qz6be Qz879 Qz6bc Qz87b.
Import Qz87c Qza4 Qz4b.
Import Qz2a0 Qz87d Qz720.
Import Qz87e ProtectedGlobal Qz2a5 Qz625.
Import Qz87f Qz893 Qz39b Qz6a3 Qz3fc Qz400 Qz3fa.
Theorem key_conversion_frame {F}(s t:state 64 F) hp n ret st pad frontier out frame:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "klen")n ->2*w2n n+4<dimword 64 ->
keccak_scratch_layout s st pad frontier ->FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->
w2n out+32<=dimword 64 ->(forall a,cells frame a ->w2n a+8<=w2n hp) ->
hash_permissions frame st pad out ->holds frame(memory s) ->
evaluate(function_body guestFn_mpt_nibble_key,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros Code Hp Lim N Fit (St & Pad & As & Ap & Rst & Rpad) Output Room Protect HashOK Own Run;rewrite key_conversion_cases in Run.
rewrite(evaluate_eqn(Seq _ _)) in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _)) in Run;cbn [evaluate_body] in Run;destruct(eval s secure_key_guard) as [[[cond]| | ]|] eqn:Guard;try discriminate Run.
destruct(negb(bool_decide(cond=n2w 0))) eqn:Mode.
- destruct(evaluate(Seq key_hash_call encode_hash_key,s)) as [[r|] u] eqn:Secure.
2:{ destruct(seq_done _ _ _ _ Secure) as (z & Hash & Rest);exfalso;exact(encode_cannot_fall z u _ _ _ Rest). }
injection Run as -> ->;destruct(returning_sequence key_hash_call _ s t ret eq_refl Secure) as (z & Hash & Enc).
pose proof(full_globals_sound _ _ (preserves_key_sound _ 16) key_hash_call key_hash_preserves_heap s z None Code Hash) as GH.
assert(K:has_word z(strlit "klen")n) by(unfold has_word;rewrite(framed_sound _ key_hash_call eq_refl s z None Hash Logic.I);exact N).
assert(OwnZ:holds frame(memory z)).
{ apply(word_keccak_call_frame s z (Var Local(strlit "key"))(Var Local(strlit "klen"))(Var Global(strlit "mpt_hash_scratch")) st pad out n Code St Pad Output N As Ap ltac:(pose proof(w2n_lt pad);lia) ltac:(pose proof(w2n_lt frontier);lia) Room Hash);assumption. }
pose proof(encode_buffer_footprint z t hp n true (strlit "nb")(Var Global(strlit "mpt_hash_scratch"))ret (eq_trans(evaluate_code_invariant _ _ _ _ Hash)Code) (eq_trans GH Hp) Lim K ltac:(discriminate) ltac:(vm_compute;reflexivity) Enc) as Diff.
apply(frame_byte_range z t _ _ Diff frame);[intros a In (? & ?);specialize(Protect a In);lia|exact OwnZ].
- rewrite(evaluate_eqn panLang.Skip) in Run;cbn [evaluate_body] in Run.
pose proof(encode_buffer_footprint s t hp n false (strlit "nb2")(Var Local(strlit "key"))ret Code Hp Lim N ltac:(discriminate) Fit Run) as Diff.
apply(frame_byte_range s t _ _ Diff frame);[intros a In (? & ?);specialize(Protect a In);lia|exact Own].
Qed.
End Qz894.

Module Qz895.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz39b Qz6be Qz6bc Qz54c.
Import lemmas.
Import asm.
Import alignment.
Import Qz46.
Definition nibble_cells (key:word 64)(count:N):footprint:=
fun a=>exists i,i<count /\a=byte_align(key+n2w i)%w.
Definition nibble_assertion (domain:word 64->Prop)(endian:bool)(key:word 64)(count:N):heap_assertion.
Proof.
refine {|cells:=nibble_cells key count;holds:=fun m=>forall i,i<count ->exists w,
mem_load_byte m domain endian (key+n2w i)%w=Some w /\w2n w<16|}.
intros m m' Same Bytes i In;destruct(Bytes i In) as(w & Word & Small).
exists w;split;[unfold mem_load_byte;rewrite(Same _ (ex_intro _ i(conj In eq_refl)));exact Word|exact Small].
Defined.
Theorem frame_key_slice {F}(s t:state 64 F) p out key len floor writes:
evaluate(p,s)=(out,t) ->nibble_slice s key len floor ->
writes_within writes(memory s)(memory t) ->disjoint_cells(nibble_cells key(w2n len))writes ->
nibble_slice t key len floor.
Proof.
intros E (Fit & Bytes) Stores Sep;split;[exact Fit|].
pose proof(heap_frame (nibble_assertion(memaddrs s)(be s)key(w2n len)) writes (memory s)(memory t) Stores Sep Bytes) as Framed.
destruct(evaluate_invariants _ _ _ _ E) as(Dom & _ & Be & _).
intros i In;destruct(Framed i In) as(w & Word & Small);exists w;split;[unfold loaded_byte;rewrite Dom,Be;exact Word|exact Small].
Qed.
Lemma nibble_cells_below (key len:word 64) floor a:w2n key+w2n len<=floor ->floor<dimword 64 ->
nibble_cells key(w2n len)a ->w2n a<floor.
Proof.
intros Fit Cap (i & B & ->);unfold byte_align;rewrite w2n_align;change(w2n(key+n2w i)%w/8*8<floor).
rewrite frame_slot_offset by lia;pose proof(N.mul_div_le (w2n key+i) 8 ltac:(lia));nia.
Qed.
End Qz895.

Module Qz896.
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
Import Qz3 Qz1 Qz4d Qz49 Qz5 Qz60 Qza4 Qz14e Qz19 Qz2 Qz1b Qz46 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz15f Qz63 Qza6 Qz5f Qz131 Qz37b Qz93 Qz17e Qz17 Qz37e.
Import Qz37c Qz61 Qz4c.
Import Qza1 Qz199.
Import Qza0 Qz4b Qz8b.
Import Parameters.
Import alist.
Import Qz37f Qz380 Qz381 Qz46 Qza1 Qz63 Qz3c.
Import Qz382.
Import Qz7e Qz1 Qz2 Qz3e Qz4d Qz60 Qz1b Qz385.
Import Qz386 Qz51 Qz52 Qzdb Qz387.
Import Qz388 Qz389 Qzca.
Import Qz38a Qz19d.
Import Qz7a Qz78 Qz1d9 Qz7b Qz32 Qz30f Qz304 Qz301 Qz17 Qzc Qzb Qz303.
Import Parameters.
Import Qz38b Qz3d Qz58 Qz4d.
Import Qz62d.
Import Qz858 Qz628.
Import Qz39b Qz9a.
Import extra.

Import Qz86a Qz64 Qz37d.
Import Qz86b Qz4a.
Import Qz895 Qz87c.
Theorem delete_push_scratch_writes {F} ext(s t:state 64 F) fp sp parent:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
has_word s top_key parent ->push_locals s ext ->evaluate(allocating_push ext,s)=(None,t) ->
writes_within(fun a=>w2n fp<=w2n a)(memory s)(memory t).
Proof.
intros C Sp Fp Range Top Fields E.
destruct(normal_bind _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & v & z & u & [= <-] & Look & Alloc & Fill & ->).
unfold lookup_code in Look;rewrite C,scratch_lookup_sized in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
apply(scratch_sized_return (n2w 40) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as(p & low & P & F0 & Above & Room & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p)) in P;rewrite Sp in P;injection P as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low)) in F0;rewrite Fp in F0;injection F0 as <-.
set(q:=scratch_base(n2w 40)sp) in *;specialize(Room Range);change(w2n q+40<=w2n sp) in Room.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Q:has_word entry(push_key ext)q) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Other:forall key w,push_key ext<>key ->has_word s key w ->has_word entry key w)
by(intros key w Diff W;unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact W).
assert(Par:has_word entry top_key parent) by(apply Other;[destruct ext;discriminate|exact Top]).
assert(Inputs:push_locals entry ext).
{ destruct Fields as [[n N] Fs];split;[exists n;apply Other;[destruct ext;discriminate|exact N]|].
destruct ext;[destruct Fs as(seg & len & S & L);exists seg,len;split|destruct Fs as[idx I0];exists idx].
all:apply Other;[discriminate|assumption]. }
destruct(initializes_stack ext entry u q parent Q Par Inputs Fill) as(ws & (_ & _ & _ & Effect) & Off).
intros a Below;change(memory u a=memory s a);rewrite Effect.
assert(Old:memory entry a=memory s a) by(change(memory z a=memory s a);rewrite Mem;reflexivity).
clear Effect;rewrite Old;generalize(memory s a);induction Off as[|[i w] rest Bound Others IH];intros old;[reflexivity|].
cbn [written_value];rewrite IH;destruct(decide _) as[Eq|];[|reflexivity].
subst a;cbn [fst] in Bound;rewrite frame_slot_offset in Below by(pose proof(w2n_lt sp);lia);lia.
Qed.

Theorem delete_push_frames_key {F} ext(s t:state 64 F) fp sp parent key len floor:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
has_word s top_key parent ->push_locals s ext ->evaluate(allocating_push ext,s)=(None,t) ->
floor<=w2n fp ->nibble_slice s key len floor ->nibble_slice t key len floor.
Proof.
intros C Sp Fp Order Top Inputs E Ceiling Slice.
eapply(frame_key_slice s t _ _ key len floor _ E Slice (delete_push_scratch_writes ext s t fp sp parent C Sp Fp Order Top Inputs E)).
intros a Read;pose proof(nibble_cells_below key len floor a (proj1 Slice) ltac:(pose proof(w2n_lt fp);lia) Read);lia.
Qed.
End Qz896.

Module Qz897.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz39b Qz6be Qz6bc Qz54c.
Import lemmas.
Import asm.
Import alignment.
Import Qz46.
Import Qz61 Qz4a Qz3c Qz94 Qz1 Qz37c Qz895 Qz896 Qz37e Qz37d Qz40c Qz427 Qz883 Qz7f Qz60 Qz4d Qz1b Qz49 Qz3e.
Definition descent_slot_expr : exp 64:=panLang.Load One(Op asm.Add [Var Local(strlit "node");panLang.Const(n2w 32);
Panop Mul[Var Local(strlit "idx");panLang.Const(n2w 8)]]).
Lemma selected_slot_value {F}(s:state 64 F) node idx v:
has_word s(strlit "node")node ->has_word s(strlit "idx")idx ->eval s descent_slot_expr=Some v ->
v=ValWord(slot_at(memory s)node(w2n idx)).
Proof.
intros Nn Ix;set(addr:=Op asm.Add [Var Local(strlit "node");panLang.Const(n2w 32);Panop Mul[Var Local(strlit "idx");panLang.Const(n2w 8)]]:exp 64).
assert(A:eval s addr=Some(ValWord(Qz40c.slot_address node(w2n idx)))).
{ unfold addr;cbn [eval extra.OPT_MMAP];rewrite Nn,Ix.
change(Some(ValWord(node+(n2w 32+((idx*n2w 8)+n2w 0)))%w)=Some(ValWord(Qz40c.slot_address node (w2n idx)))).
rewrite(proj1 WORD_ADD_0);replace idx with (n2w(w2n idx):word 64) at 1 by apply n2w_w2n.
rewrite word_mul_n2w,word_add_n2w;reflexivity. }
change(eval s(panLang.Load One addr)=Some v ->v=ValWord(slot_at(memory s)node(w2n idx)));cbn [eval];rewrite A;unfold slot_at.
cbn [ValWord mem_load mem_load_f];destruct(classical_dec _);try discriminate.
destruct(memory s _);intros[= <-];reflexivity.
Qed.
Lemma branch_child_at_exit {F}(s t:state 64 F) q parent node idx:
has_word s(strlit "fr2")q ->has_word s top_key parent ->has_word s(strlit "node")node ->
has_word s(strlit "idx")idx ->evaluate(deletion_push_body(strlit "fr2"),s)=(None,t) ->
has_word t(strlit "node")(slot_at(memory t)node(w2n idx)).
Proof.
intros Q Par Nn Ix Run.
destruct(init_fields_run s q _ _ s t (branch_push_trace s q parent node idx Q Par Nn Ix) eq_refl Run)
as(u & Loc & _ & _ & Tail).
lazymatch type of Tail with evaluate(?whole,u)=_=>let body:=eval hnf in whole in change(evaluate(body,u)=(None,t)) in Tail end.
destruct(seq_done _ _ _ _ Tail) as(m & Top & More);destruct(seq_done _ _ _ _ More) as(z & AssignNode & Rest).
destruct(assignment_state _ _ _ _ Top) as(top & ReadTop & ->).
destruct(assignment_state _ _ _ _ AssignNode) as(v & Read & ->).
assert(N':has_word(set_var top_key top u)(strlit "node")node) by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(FLOOKUP(locals u)(strlit "node")=Some(ValWord node));rewrite Loc;exact Nn).
assert(I':has_word(set_var top_key top u)(strlit "idx")idx) by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(FLOOKUP(locals u)(strlit "idx")=Some(ValWord idx));rewrite Loc;exact Ix).
pose proof(selected_slot_value _ _ _ _ N' I' Read) as ->.
lazymatch type of Rest with evaluate(?p,?st)=_=>pose proof(assignments_keep_memory p eq_refl st t Rest) as Obs;
unfold has_word;rewrite(framed_sound (strlit "node") p eq_refl _ _ _ Rest I) end.
rewrite (proj1 Obs);cbn [set_var set_locals locals memory];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem allocated_branch_selects_child {F}(s t:state 64 F) node idx parent sp fp:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
has_word s top_key parent ->has_word s(strlit "node")node ->has_word s(strlit "idx")idx ->
w2n idx<16 ->w2n node+176<=w2n fp ->evaluate(allocating_push false,s)=(None,t) ->
has_word t(strlit "node")(slot_at(memory s)node(w2n idx)).
Proof.
intros C Sp Fp Order Top Nn Ix I16 Room E.
assert(Fields:Qz37e.push_locals s false) by(split;[exists node|exists idx];assumption).
pose proof(delete_push_scratch_writes false s t fp sp parent C Sp Fp Order Top Fields E) as Frame.
assert(Below:w2n(Qz40c.slot_address node(w2n idx))<w2n fp).
{ unfold Qz40c.slot_address;rewrite frame_slot_offset by(pose proof(w2n_lt fp);lia);lia. }
assert(Cell:slot_at(memory t)node(w2n idx)=slot_at(memory s)node(w2n idx))
by(unfold slot_at;rewrite Frame by lia;reflexivity).
rewrite <-Cell.
destruct(normal_bind _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & v & z & u & [= <-] & Look & Alloc & Fill & ->).
unfold lookup_code in Look;rewrite C,scratch_lookup_sized in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
apply(scratch_sized_return (n2w 40) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as(p & low & P & F0 & Above & Space & -> & Mem & Gl).
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st) in * end.
apply leave_word;[discriminate|].
eapply(branch_child_at_exit entry u (scratch_base(n2w 40)p) parent node idx);[| | | |exact Fill];
unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;first[reflexivity|exact Top|exact Nn|exact Ix].
Qed.
End Qz897.

Module Qz898.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Local Opaque evaluate.
Import Qz387 Qz8c Qz249.
Import Ast.
Import Qzd7 Qze6 Qz3b6.
Import lemmas.
Import Qz3e.
Import alist.
Import panProps.
Import Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Import asm.
Import Qz3b7 Qz7f Qz4c Qze5 Qza4.
Import Qz3b8 Qz3b9.
Import Qz123 Qz1b Qz7 Qz77 Qz31 Qz29f Qz3ae Qz51 Qz33d.
Import Qz64 Qz46.
Import Qzca Qz3bc Qz75 Qz3bb.
Import Parameters.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Local Opaque guest_table.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Local Opaque guest_table.
Import Qz3c7 ProtectedGlobal Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Definition ext_fields:list(word64*field_source):=
[(n2w 0,field_literal(n2w 2));(n2w 8,field_literal(n2w 0));(n2w 16,field_literal(n2w 0));(n2w 24,field_literal(n2w 0));
(n2w 32,field_local(strlit "nib"));(n2w 40,field_local(strlit "nlen"));(n2w 48,field_local(strlit "child"))].
Lemma ext_tail_exact {F} (s t:state 64 F) base nib nlen child ret:
has_word s(strlit "nd")base ->has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->
has_word s(strlit "child")child ->
evaluate(node_tail guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
memory t base=panSem.Word(n2w 2) /\ memory t(base+n2w 48)%w=panSem.Word child.
Proof.
intros Base Nib Nlen Ch Run.
assert(V:forall off f,In(off,f)ext_fields ->exists v,field_value s f=Some(Val v)).
{ intros off f H;repeat destruct H as [H|H];try contradiction;injection H as E1 E2;subst off f;cbn [field_value];eauto; eexists;eassumption || reflexivity. }
pose proof(constructor_word_sound (strlit "nd") ext_fields s t base ret Base V Run) as W.
unfold has_word in *.
split;[rewrite <-(proj1 WORD_ADD_0 base) at 1|];
match goal with |-memory t ?a=_=>specialize(W a);cbn [ext_fields constructor_word field_value] in W;rewrite Nib,Nlen,Ch in W;
repeat match type of W with context[if decide ?P then _ else _]=>destruct(decide P) as [Eq|Neq];[try solve[apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];clear Eq|try solve[exfalso;apply Neq;reflexivity];clear Neq] end;now injection W end.
Qed.
Import alignment.
Import Qz618 Qz425 Qz408.
Import SourceSemantics.
End Qz898.

Module Qz899.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Local Opaque evaluate.
Import Qz387 Qz8c Qz249.
Import Ast.
Import Qzd7 Qze6 Qz3b6.
Import lemmas.
Import Qz3e.
Import alist.
Import panProps.
Import Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Import asm.
Import Qz3b7 Qz7f Qz4c Qze5 Qza4.
Import Qz3b8 Qz3b9.
Import Qz123 Qz1b Qz7 Qz77 Qz31 Qz29f Qz3ae Qz51 Qz33d.
Import Qz64 Qz46.
Import Qzca Qz3bc Qz75 Qz3bb.
Import Parameters.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Local Opaque guest_table.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Local Opaque guest_table.
Import Qz3c7 Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz31c Qz319 Qz31a.
Import Qz43d Qz43c Qz4cb Qz3a5.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz2f5 Qz319.
Import Parameters.
Import Qz31a Qz31b Qz31c Qz31d Qz31e.
Import Qz31f Qz316 Qz317 Qz318 Qz2f4.
Import Qz1a3 Qz162 Qz4b Qz5d4 Qz5d5 Qz5e0 Qz5dd Qz5df Qz5d3.
Import alignment.
Import Qz2ff Qz88a Qz6b0 Qz889 Qz6b1 Qz6b3 Qz8c.
Import Qz886 Qz887 Qz34f Qz320 Qz724.
Definition node_alloc_site(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "nd") &&bool_decide(f=strlit "alloc")|_=>false end.
Example node_alloc_writers_exclusion:forallb(excluded_entry node_alloc_site writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example node_alloc_init_exclusion:forallb(excluded_entry node_alloc_site init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem node_alloc_site_heap {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
node_alloc_site p=true ->reached Qz1d.entry_call s p u ->heap_in_range u.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq first_initializer after_mem_init)x p u) in Tail end.
destruct(reach_first _ _ _ _ Tail) as [(<- & <-)|(q & t & Edge2 & More)];[discriminate|].
inversion Edge2;subst.
- pose proof(excluded_reach node_alloc_site init_only node_alloc_init_exclusion first_initializer (set_locals ls(dec_clock s)) p u (proj1 M) eq_refl More);congruence.
- lazymatch goal with Init:evaluate(first_initializer,?st)=(None,?a) |- _=>
pose proof(first_initializer_arenas st a M Base Init) as (hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init) as (_ & _ & _ & _ & BaseA & _);
assert(InitRange:heap_in_range a) by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase) by(exact(eq_trans BaseA Base));
assert(Rel:releases_in_range_from after_mem_init a 0) by
(apply(all_release_values_valid after_mem_init a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(reached_heap_observer after_mem_init a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(generic_heap_observer after_mem_init a 0 C B Rel node_alloc_site node_alloc_writers_exclusion InitRange post_init_heap_frame p u More Mark (N.le_0_l _)) end.
Qed.

Import Qza8 Qz87a Qz898.
End Qz899.

Module Qz89a.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz39b Qz6be Qz6bc Qz54c.
Import lemmas.
Import asm.
Import alignment.
Import Qz46.
Import Qz61 Qz4a Qz3c Qz94 Qz1 Qz37c Qz895 Qz896 Qz37e Qz37d Qz40c Qz427 Qz883 Qz7f Qz60 Qz4d Qz1b Qz49 Qz3e.
Import Qz897 Qz899 Qz626 Qz625 Qz17.
Import Parameters.
Definition live_child (live:word 64->Prop)(x:word 64):=x=n2w 0 \/live x.
Definition delete_nodes_below (limit:N)(m:word 64->word_lab 64)(live:word 64->Prop):=forall node,live node ->
let tag:=theWord(m node) in w2n node+32<=limit /\
(tag=n2w 2 ->w2n node+56<=limit /\live_child live(theWord(m(node+n2w 48)%w))) /\
(tag<>n2w 0 ->tag<>n2w 1 ->tag<>n2w 2 ->w2n node+176<=limit /\
forall i,i<16 ->live_child live(slot_at m node i)).
Definition delete_nodes_closed:=delete_nodes_below scratchStart.
Lemma delete_nodes_raise m live lo hi:lo<=hi ->delete_nodes_below lo m live ->delete_nodes_below hi m live.
Proof.
intros Le Old node In;destruct(Old _ In) as(Header & Ext & Branch);split;[lia|split].
- intro Tag;destruct(Ext Tag) as(R & Ch);split;[lia|exact Ch].
- intros A B C;destruct(Branch A B C) as(R & Ch);split;[lia|exact Ch].
Qed.
Definition heap_zero_or_same (m m':word 64->word_lab 64):=forall a,w2n a<scratchStart ->
m' a=m a \/m' a=panSem.Word(n2w 0).
Lemma cleared_child_cell (m m':word 64->word_lab 64) live a:heap_zero_or_same m m' ->
w2n a<scratchStart ->live_child live(theWord(m a)) ->live_child live(theWord(m' a)).
Proof. intros Changes Low Valid;destruct(Changes a Low) as[->| ->];[exact Valid|left;reflexivity]. Qed.
Lemma delete_nodes_after_clears m m' live:heap_zero_or_same m m' ->delete_nodes_closed m live ->delete_nodes_closed m' live.
Proof.
intros Ch Old node In;destruct(Old node In) as(Room & Ext & Branch);split;[exact Room|].
destruct(Ch node ltac:(lia)) as[Tag|Zero].
- rewrite Tag;split.
+ intro E;destruct(Ext E) as(B & Child);split;[exact B|].
apply(cleared_child_cell m m' _ _ Ch);[assert(To:scratchStart<dimword 64) by (vm_compute;reflexivity);rewrite frame_slot_offset by lia;lia|exact Child].
+ intros N0 N1 N2;destruct(Branch N0 N1 N2) as(B & Kids);split;[exact B|intros i I16].
unfold slot_at;apply(cleared_child_cell m m' _ _ Ch);[|exact(Kids i I16)].
unfold Qz40c.slot_address;assert(To:scratchStart<dimword 64) by (vm_compute;reflexivity).
rewrite frame_slot_offset by lia;lia.
- rewrite Zero;cbn [theWord];split;[discriminate|intro Bad;contradiction].
Qed.


Theorem closed_branch_push {F}(s t:state 64 F) live node idx parent sp fp:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp<=w2n sp ->
has_word s top_key parent ->has_word s(strlit "node")node ->has_word s(strlit "idx")idx ->w2n idx<16 ->
delete_nodes_closed(memory s)live ->live node ->
let tag:=theWord(memory s node) in tag<>n2w 0 ->tag<>n2w 1 ->tag<>n2w 2 ->
evaluate(allocating_push false,s)=(None,t) ->delete_nodes_closed(memory t)live /\
exists child,has_word t(strlit "node")child /\live_child live child.
Proof.
intros C Sp Fp (Base & Order) Top Nn Ix I16 Closed Live tag N0 N1 N2 Run.
destruct(Closed node Live) as(_ & _ & Branch);destruct(Branch N0 N1 N2) as(Room & Children).
assert(Fields:Qz37e.push_locals s false) by(split;[exists node|exists idx];assumption).
pose proof(delete_push_scratch_writes false s t fp sp parent C Sp Fp Order Top Fields Run) as Frame.
split;[eapply delete_nodes_after_clears;[|exact Closed]|exists(slot_at(memory s)node(w2n idx));split].
- intros a Low;left;apply Frame;lia.
- exact(allocated_branch_selects_child s t node idx parent sp fp C Sp Fp Order Top Nn Ix I16 ltac:(lia) Run).
- exact(Children _ I16).
Qed.
End Qz89a.

Module Qz89b.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz39b Qz6be Qz6bc Qz54c.
Import lemmas.
Import asm.
Import alignment.
Import Qz46.
Import Qz61 Qz4a Qz3c Qz94 Qz1 Qz37c Qz895 Qz896 Qz37e Qz37d Qz40c Qz427 Qz883 Qz7f Qz60 Qz4d Qz1b Qz49 Qz3e.
Import Qz897 Qz899 Qz626 Qz625 Qz17.
Import Parameters.
Import Qz2ff Qz89a Qza8 Qz87a Qz63 Qz898.
Lemma old_child_published live (fresh x:word 64):live_child live x ->live_child (fun a=>live a \/a=fresh) x.
Proof. unfold live_child;tauto. Qed.
End Qz89b.

Module Qz89c.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz39b Qz6be Qz6bc Qz54c.
Import lemmas.
Import asm.
Import alignment.
Import Qz46.
Import Qz61 Qz4a Qz3c Qz94 Qz1 Qz37c Qz895 Qz896 Qz37e Qz37d Qz40c Qz427 Qz883 Qz7f Qz60 Qz4d Qz1b Qz49 Qz3e.
Import Qz897 Qz899 Qz626 Qz625 Qz17.
Import Parameters.
Import Qz89a Qza8 Qz87a Qz898.
Import Qz2ff Qz89b Qz63 Qz51.
Import Qz42f Qz39b.
Definition handle_fields:list(word64*field_source):=[(n2w 0,field_local(strlit "root_node"));(n2w 8,field_local(strlit "secured"))].
Definition trie_handle (base root secured:word64):heap_assertion.
Proof.
refine {| cells:=fun a=>a=base \/a=(base+n2w 8)%w;
holds:=fun m=>m base=panSem.Word root /\m(base+n2w 8)%w=panSem.Word secured|}.
intros m m' Same (R & S);rewrite(Same _ (or_introl eq_refl)),(Same _ (or_intror eq_refl));auto.
Defined.
Lemma handle_tail {F}(s t:state 64 F) base root sec ret:
has_word s(strlit "m")base ->has_word s(strlit "root_node")root ->has_word s(strlit "secured")sec ->
evaluate(node_tail guestFn_mpt_new,s)=(Some(panSem.Return ret),t) ->holds(trie_handle base root sec)(memory t).
Proof.
intros M R S Run.
assert(V:forall off f,List.In(off,f)handle_fields ->exists v,field_value s f=Some(Val v)).
{ intros off f [H|[H|[]]];injection H as <- <-;cbn [field_value];eexists;eassumption. }
pose proof(constructor_word_sound (strlit "m") handle_fields s t base ret M V Run) as W.
unfold has_word in R,S;split;[rewrite <-(proj1 WORD_ADD_0 base) at 1|];
match goal with |-memory t ?a=_=>specialize(W a);cbn [handle_fields constructor_word field_value] in W;rewrite R,S in W;
repeat match type of W with context[if decide ?P then _ else _]=>destruct(decide P) as [Eq|Neq];[try solve[apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];clear Eq|try solve[exfalso;apply Neq;reflexivity];clear Neq] end;now injection W end.
Qed.
Theorem mpt_new_publishes_root {F}(s t:state 64 F) base root sec ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->w2n base<=w2n heap_limit ->
has_word s(strlit "root_node")root ->has_word s(strlit "secured")sec ->
evaluate(function_body guestFn_mpt_new,s)=(Some(panSem.Return ret),t) ->
fresh_node s t base 16 ret /\holds(trie_handle base root sec)(memory t).
Proof.
intros C Hp Lim Root Sec Run;split.
- apply(fresh_fields (strlit "m")[strlit "root_node";strlit "secured"] 16(node_tail guestFn_mpt_new));
[cbn;intuition discriminate|vm_compute;reflexivity|reflexivity|exact C|exact Hp|exact Lim|intros k [<-|[<-|[]]];eexists;eassumption|exact Run].
- destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & v & z & u & [= <-] & Look & Alloc & Tail & ->).
unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
apply(heap_alloc_return _ _ (n2w 16) _) in Alloc;[|exact C|unfold has_word;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 16:word64)))(strlit "n")=Some(ValWord(n2w 16:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as (ptr & Old & _ & _ & -> & _);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord ptr)) in Old;rewrite Hp in Old;injection Old as <-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x) in Tail end.
apply(handle_tail entry u base root sec ret);[| | |exact Tail];unfold entry,has_word;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;auto.
Qed.
End Qz89c.

Module Qz89d.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz39b Qz6be Qz6bc Qz54c.
Import lemmas.
Import asm.
Import alignment.
Import Qz46.
Import Qz61 Qz4a Qz3c Qz94 Qz1 Qz37c Qz895 Qz896 Qz37e Qz37d Qz40c Qz427 Qz883 Qz7f Qz60 Qz4d Qz1b Qz49 Qz3e.
Import Qz897 Qz899 Qz626 Qz625 Qz17.
Import Parameters.
Import Qz89a Qza8 Qz87a Qz898.
Import Qz2ff Qz89b Qz63 Qz51.
Import Qz42f Qz39b.
Import Qz89c.
Definition delete_tree_reads (base:word 64)(live:word 64->Prop)(a:word 64):=
w2n a+8<=w2n base /\exists node,live node /\(a=node \/a=(node+n2w 48)%w \/exists i,i<16 /\a=Qz40c.slot_address node i).
Definition delete_tree_assertion (base:word 64)(live:word 64->Prop):heap_assertion.
Proof.
refine {|cells:=delete_tree_reads base live;holds:=fun m=>delete_nodes_below(w2n base)m live|}.
intros m m' Same Closed node In;destruct(Closed node In) as(Room & Ext & Branch).
assert(Tag:m' node=m node) by(apply Same;split;[lia|exists node;tauto]).
rewrite Tag;split;[exact Room|split].
- intro Kind;destruct(Ext Kind) as(Fit & Child);split;[exact Fit|].
assert(S:m'(node+n2w 48)%w=m(node+n2w 48)%w).
{ apply Same;split;[rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia|exists node;tauto]. } now rewrite S.
- intros N0 N1 N2;destruct(Branch N0 N1 N2) as(Fit & Children);split;[exact Fit|intros i I16].
unfold slot_at;rewrite Same;[exact(Children i I16)|split].
+ unfold Qz40c.slot_address;rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia.
+ exists node;split;[exact In|right;right;exists i;auto].
Defined.
End Qz89d.

Module Qz89e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Definition setter_root_site:=match setter_body with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition root_expr:=match setter_root_site with Dec _ _ e _=>e|_=>Const(n2w 0) end.
Lemma setter_root_read {F}(s:state 64 F) v:eval s root_expr=Some v ->exists handle root,
has_word s(strlit "m")handle /\memory s handle=Word root /\v=ValWord root.
Proof.
cbn [root_expr setter_root_site setter_body function_body guestFn_mpt_set body eval OPT_MMAP].
destruct(FLOOKUP(locals s)(strlit "m")) as[[[m]| |]|] eqn:M;try discriminate.
change((if classical_dec(memaddrs s(m+(n2w 0+n2w 0))%w) then Some(Val(memory s(m+(n2w 0+n2w 0))%w)) else None)=Some v ->exists handle root,has_word s(strlit "m")handle /\memory s handle=Word root /\v=ValWord root).
rewrite !(proj1 WORD_ADD_0);destruct(classical_dec _);try discriminate;destruct(memory s m) as[root] eqn:R.
intros[= <-];exists m,root;unfold has_word;auto.
Qed.
Lemma setter_arm_root {F}(start s:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start setter_delete s ->
exists before handle root,reached Qz1d.entry_call start setter_root_site before /\
has_word before(strlit "m")handle /\memory before handle=Word root /\memory s=memory before /\has_word s(strlit "root")root.
Proof.
intros C At;assert(Route:unique_route [declaration_tail;seq_first;conditional_yes](calls_named(strlit "_mpt_delete_node"))setter_root_site setter_delete) by(exact(proj2 delete_arm_origin)).
destruct(recover_route _ _ _ _ _ _ Route C At) as(st & Seen & p & st1 & [= <-] & Decl & p2 & st2 & [= <-] & SeqEdge & p3 & st3 & [= <-] & Cond & _ & <-).
inversion Decl;subst;inversion SeqEdge;subst;inversion Cond;subst.
all:match goal with Read:eval ?before (panLang.Load _ _)=Some ?v |- _=>destruct(setter_root_read before v Read) as(handle & root & Handle & Rd & ->) end.
all:eexists;exists handle,root;split;[exact Seen|split;[exact Handle|split;[exact Rd|split;[reflexivity|]]]];
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz89e.

Module Qz89f.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Definition key_workspace_end (out:word 64):=N.max (w2n sponge_frontier)(w2n out+40).
Lemma above_key_workspace frame out:
(forall a,cells frame a ->key_workspace_end out<=w2n a) ->
hash_permissions frame sponge_state_address sponge_pad_address out.
Proof.
intros Above;unfold hash_permissions,disjoint_cells,overlaps_bytes;repeat split;intros a Read [Touch _];specialize(Above a Read);unfold key_workspace_end in Above;
change(w2n sponge_frontier) with 2701132496 in Above;
change(w2n sponge_state_address) with 2701132160 in *;
change(w2n sponge_pad_address) with 2701132360 in *;lia.
Qed.
Lemma setter_handle_footprint handle root sec hp out:
w2n handle+16<=w2n hp ->key_workspace_end out<=w2n handle ->
owned_below(trie_handle handle root sec)hp /\hash_permissions(trie_handle handle root sec)sponge_state_address sponge_pad_address out.
Proof.
intros Fit Low;pose proof(w2n_lt hp) as Cap;split.
- intros a [->| ->];[lia|rewrite frame_slot_offset by lia;lia].
- apply above_key_workspace;intros a [->| ->];[lia|rewrite frame_slot_offset by lia;lia].
Qed.
Lemma setter_tree_footprint {F}(s:state 64 F) hp live out:
w2n hp<=w2n heap_limit ->delete_nodes_below(w2n hp)(memory s)live ->
(forall n,live n ->key_workspace_end out<=w2n n) ->
owned_below(delete_tree_assertion hp live)hp /\hash_permissions(delete_tree_assertion hp live)sponge_state_address sponge_pad_address out.
Proof.
intros Lim Closed Above;split;[intros a [B _];exact B|apply above_key_workspace].
intros a (End & node & In & [->|[->|(i & I & ->)]]);specialize(Above node In);try exact Above;
destruct(Closed node In) as(Header & _);assert(Cap:w2n heap_limit+176<dimword 64) by(vm_compute;reflexivity).
- rewrite frame_slot_offset by lia;lia.
- unfold Qz40c.slot_address;rewrite frame_slot_offset by lia;lia.
Qed.
End Qz89f.

Module Qz8a0.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz89e.
Lemma setter_passes_root {F}(s:state 64 F) ls rt root:
code s=guest_table ->setter_encoded_key s ->has_word s(strlit "root")root ->
Qz7e.entry_call s(strlit "_mpt_delete_node")delete_args delete_wrapper ls rt ->
has_word(set_locals ls(dec_clock s))(strlit "node")root.
Proof.
intros C (key & len & floor & Pair & Slice) Root (vs & Args & Look & Tick).
cbn [delete_args OPT_MMAP eval] in Args;rewrite Pair in Args.
rewrite Root in Args.
change(Some [ValWord root;ValWord key;ValWord len;ValWord(n2w 0)]=Some vs) in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,delete_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
unfold has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma mark_preserves_root {F}(s t:state 64 F) root:
code s=guest_table ->has_word s(strlit "node")root ->follows_route wrapper_edges delete_wrapper s delete_body_call t ->
memory t=memory s /\has_word t(strlit "node")root.
Proof.
intros C Root Path.
destruct Path as(p1 & st1 & [= <-] & Bind & p2 & st2 & [= <-] & D1 & p3 & st3 & [= <-] & D2 & p4 & st4 & [= <-] & SeqEdge & _ & <-).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ body_call_route C Bind)
as(pc & ls & rt & val & z & (vs & Args & Look & Tick) & Exec & ->).
injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "scratch_mark")=Some([],(function_body guestFn_scratch_mark,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
lazymatch type of Exec with evaluate(_,?en)=_=>change(evaluate(panLang.Return(Var Global(strlit "scratch_ptr")),en)=(Some(panSem.Return val),z)) in Exec end.
apply return_state in Exec;subst z.
inversion D1;subst;inversion D2;subst;inversion SeqEdge;subst.
all:split;[reflexivity|unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Root].
Qed.
Lemma body_passes_root {F}(s:state 64 F) args ls rt root:
calls_here delete_body_call(strlit "_mpt_delete_node_body")args ->code s=guest_table ->delete_entry_key s ->
has_word s(strlit "node")root ->
Qz7e.entry_call s(strlit "_mpt_delete_node_body")args(function_body guestFn__mpt_delete_node_body)ls rt ->
has_word(set_locals ls(dec_clock s))(strlit "node")root.
Proof.
intros (_ & <-) C (key & len & floor & K & L & Lv & Slice) Root (vs & Args & Look & Tick).
cbn [OPT_MMAP eval] in Args;rewrite K,L,Lv in Args.
rewrite Root in Args.
injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "_mpt_delete_node_body")=Some(delete_formals,(function_body guestFn__mpt_delete_node_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
unfold has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem reached_delete_root_origin {F}(start en:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start(function_body guestFn__mpt_delete_node_body)en ->
exists before handle root,reached Qz1d.entry_call start setter_root_site before /\
has_word before(strlit "m")handle /\memory before handle=Word root /\memory en=memory before /\has_word en(strlit "node")root.
Proof.
intros M Base At;pose proof(proj1 M) as C.
destruct(unique_guest_call _ _ _ (function_body guestFn__mpt_delete_node_body) start en body_single_call eq_refl C At)
as(s & args & ls & rt & Site & Call & Enter & ->).
destruct(recover_route _ _ _ _ _ _ body_call_route C Site) as(w & Wrapper & Route).
pose proof(path_code _ _ C _ _ Wrapper) as Cw.
pose proof(reached_wrapper_key start w C (fun st=>reached_delete_key_pair start st M Base) Wrapper) as Key.
destruct(unique_guest_call _ _ _ delete_wrapper start w wrapper_single_call eq_refl C Wrapper)
as(st & ar & ls0 & rt0 & Del & (_ & A) & Pass & ->).
change(delete_args=ar) in A;subst ar.
destruct(setter_arm_root start st C Del) as(before & handle & root & Seen & H & Cell & Mem & R).
pose proof(setter_passes_root st ls0 rt0 root (path_code _ _ C _ _ Del)(reached_delete_key_pair start st M Base Del) R Pass) as W.
destruct(mark_preserves_root _ _ root Cw W Route) as(Ms & Nn).
exists before,handle,root;split;[exact Seen|split;[exact H|split;[exact Cell|split]]].
- change(memory s=memory before);rewrite Ms;exact Mem.
- exact(body_passes_root _ _ _ _ root Call (path_code _ _ C _ _ Site)(wrapper_passes_mark _ _ Cw Key Route) Nn Enter).
Qed.
End Qz8a0.

Module Qz8a1.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz89f Qz8a0.
Definition setter_published_tree {F}(s:state 64 F):=exists hp handle root sec live out,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\has_word s(strlit "m")handle /\
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
w2n handle+16<=w2n hp /\key_workspace_end out<=w2n handle /\
(forall n,live n ->key_workspace_end out<=w2n n) /\holds(trie_handle handle root sec)(memory s) /\
delete_nodes_below(w2n hp)(memory s)live /\live_child live root.
Definition root_site_mark:=path_mark [declaration_tail;seq_first;conditional_yes](calls_named(strlit "_mpt_delete_node")).
Example setter_binding_path:unique_route [binding_tail] root_site_mark setter_body setter_root_site.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma reached_loaded_trie {F}(start before:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
(forall st,reached Qz1d.entry_call start setter_body st ->setter_published_tree st) ->
reached Qz1d.entry_call start setter_root_site before ->
exists handle root live,has_word before(strlit "m")handle /\memory before handle=Word root /\
delete_nodes_closed(memory before)live /\live_child live root.
Proof.
intros M B Input At;destruct(recover_route _ _ _ _ _ _ setter_binding_path (proj1 M) At) as(st & Site & p & u & [= <-] & Edge & _ & <-).
destruct(Input st Site) as(hp & handle & root & sec & live & out & Hp & Hm & Out & Room & Low & Nodes & Handle & Closed & Valid).
destruct(reached_setter_conversion start st M B Site) as(h & n & Ptr & Lim & K & Fit);rewrite Hp in Ptr;injection Ptr as <-.
destruct(setter_scratch_workspace start st setter_body M B eq_refl Site) as(Layout & o & _ & Output & x & X & Span).
rewrite Out in Output;injection Output as <-;rewrite Hp in X;injection X as <-.
pose proof(path_code _ _ (proj1 M) _ _ Site) as C.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)
as(pc & ls & rt & val & z & (vs & Args & Look & Tick) & Exec & ->).
cbn [OPT_MMAP eval] in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key")) as[k|];[|discriminate Args].
injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(function_body guestFn_mpt_nibble_key,Comb [One;One]))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(En:has_word entry(strlit "klen")n) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(OutBound:w2n out+32<=dimword 64) by(pose proof(w2n_lt hp);lia).
pose proof(key_conversion_frame entry z hp n val sponge_state_address sponge_pad_address sponge_frontier out) as Transfer.
destruct(setter_handle_footprint handle root sec hp out Room Low) as(Fh & Ph).
destruct(setter_tree_footprint st hp live out Lim Closed Nodes) as(Ft & Pt).
pose proof(Transfer _ C Hp Lim En Fit Layout Out OutBound Fh Ph Handle Exec) as HandZ.
pose proof(Transfer _ C Hp Lim En Fit Layout Out OutBound Ft Pt Closed Exec) as TreeZ.
exists handle,root,live;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm|].
split;[exact(proj1 HandZ)|split;[apply(delete_nodes_raise _ _ (w2n hp) scratchStart Lim TreeZ)|exact Valid]].
Qed.
Theorem reached_delete_live_root {F}(start en:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
(forall st,reached Qz1d.entry_call start setter_body st ->setter_published_tree st) ->
reached Qz1d.entry_call start(function_body guestFn__mpt_delete_node_body)en ->
exists root live,has_word en(strlit "node")root /\delete_nodes_closed(memory en)live /\live_child live root.
Proof.
intros M B Input At;destruct(reached_delete_root_origin start en M B At) as(st & h & root & Site & H & Cell & Mem & Node).
destruct(reached_loaded_trie start st M B Input Site) as(handle & r & live & H0 & Cell0 & Closed & Valid).
unfold has_word in H0;rewrite H in H0;injection H0 as <-;rewrite Cell in Cell0;injection Cell0 as <-.
exists root,live;rewrite Mem;auto.
Qed.
End Qz8a1.

Module Qz8a2.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz39b Qz6be Qz6bc Qz54c.
Import lemmas.
Import asm.
Import alignment.
Import Qz46.
Import Qz61 Qz4a Qz3c Qz94 Qz1 Qz37c Qz895 Qz896 Qz37e Qz37d Qz40c Qz427 Qz883 Qz7f Qz60 Qz4d Qz1b Qz49 Qz3e.
Definition descent_ext_child : exp 64:=panLang.Load One(Op asm.Add [Var Local(strlit "node");panLang.Const(n2w 48)]).
Lemma ext_child_value {F}(s:state 64 F) node v:has_word s(strlit "node")node ->
eval s descent_ext_child=Some v ->v=ValWord(theWord(memory s(node+n2w 48)%w)).
Proof.
intro Nn;unfold descent_ext_child;cbn [eval extra.OPT_MMAP];rewrite Nn.
change((if classical_dec (memaddrs s (node+(n2w 48+n2w 0))%w) then Some(Val(memory s(node+(n2w 48+n2w 0))%w)) else None)=Some v ->v=ValWord(theWord(memory s(node+n2w 48)%w))).
rewrite(proj1 WORD_ADD_0);destruct(classical_dec _);try discriminate.
destruct(memory s _);intros[= <-];reflexivity.
Qed.
Lemma ext_child_at_exit {F}(s t:state 64 F) q parent node seg len:
has_word s(strlit "fr")q ->has_word s top_key parent ->has_word s(strlit "node")node ->
has_word s(strlit "seg")seg ->has_word s(strlit "sl")len ->evaluate(deletion_push_body(strlit "fr"),s)=(None,t) ->
has_word t(strlit "node")(theWord(memory t(node+n2w 48)%w)).
Proof.
intros Q Par Nn Seg Len Run.
destruct(init_fields_run s q _ _ s t (ext_push_trace s q parent node seg len Q Par Nn Seg Len) eq_refl Run)
as(u & Loc & _ & _ & Tail).
lazymatch type of Tail with evaluate(?whole,u)=_=>let body:=eval hnf in whole in change(evaluate(body,u)=(None,t)) in Tail end.
destruct(seq_done _ _ _ _ Tail) as(m & Top & More);destruct(seq_done _ _ _ _ More) as(z & AssignNode & Rest).
destruct(assignment_state _ _ _ _ Top) as(top & ReadTop & ->).
destruct(assignment_state _ _ _ _ AssignNode) as(v & Read & ->).
assert(N':has_word(set_var top_key top u)(strlit "node")node) by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(FLOOKUP(locals u)(strlit "node")=Some(ValWord node));rewrite Loc;exact Nn).
pose proof(ext_child_value _ _ _ N' Read) as ->.
lazymatch type of Rest with evaluate(?p,?st)=_=>pose proof(assignments_keep_memory p eq_refl st t Rest) as Obs;
unfold has_word;rewrite(framed_sound (strlit "node") p eq_refl _ _ _ Rest I) end.
rewrite (proj1 Obs);cbn [set_var set_locals locals memory];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem allocated_ext_selects_child {F}(s t:state 64 F) node seg len parent sp fp:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
has_word s top_key parent ->has_word s(strlit "node")node ->has_word s(strlit "seg")seg ->has_word s(strlit "sl")len ->
w2n node+56<=w2n fp ->evaluate(allocating_push true,s)=(None,t) ->
has_word t(strlit "node")(theWord(memory s(node+n2w 48)%w)).
Proof.
intros C Sp Fp Order Top Nn Seg Len Room E.
assert(Fields:Qz37e.push_locals s true) by(split;[exists node;exact Nn|exists seg,len;auto]).
pose proof(delete_push_scratch_writes true s t fp sp parent C Sp Fp Order Top Fields E) as Frame.
assert(Below:w2n(node+n2w 48)%w<w2n fp).
{ rewrite frame_slot_offset by(pose proof(w2n_lt fp);lia);lia. }
assert(Cell:theWord(memory t(node+n2w 48)%w)=theWord(memory s(node+n2w 48)%w))
by(rewrite Frame by lia;reflexivity).
rewrite <-Cell.
destruct(normal_bind _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & v & z & u & [= <-] & Look & Alloc & Fill & ->).
unfold lookup_code in Look;rewrite C,scratch_lookup_sized in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
apply(scratch_sized_return (n2w 40) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as(p & low & P & F0 & Above & Space & -> & Mem & Gl).
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st) in * end.
apply leave_word;[discriminate|].
eapply(ext_child_at_exit entry u (scratch_base(n2w 40)p) parent node seg len);[| | | | |exact Fill];
unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;first[reflexivity|exact Top|exact Nn|exact Seg|exact Len].
Qed.
End Qz8a2.

Module Qz8a3.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz39b Qz6be Qz6bc Qz54c.
Import lemmas.
Import asm.
Import alignment.
Import Qz46.
Import byte.
Import Qz626 Qz625.
Lemma zero_byte_lane (addr:word 64) big:get_byte addr (n2w 0) big=n2w 0.
Proof.
unfold get_byte,byte_index;change(dimindex 64 / 8) with 8.
assert(B:w2n addr mod 8<8) by(apply N.mod_lt;lia).
remember(w2n addr mod 8) as j;assert(E:j=0 \/j=1 \/j=2 \/j=3 \/j=4 \/j=5 \/j=6 \/j=7) by lia.
destruct E as[->|[->|[->|[->|[->|[->|[->| ->]]]]]]];destruct big;reflexivity.
Qed.
Theorem cleared_key_slice {F}(s t:state 64 F)p out key len floor:
evaluate(p,s)=(out,t) ->(forall a,memory t a=memory s a \/memory t a=Word(n2w 0)) ->
nibble_slice s key len floor ->nibble_slice t key len floor.
Proof.
intros E Change (Fit & Bytes);split;[exact Fit|];intros i In.
destruct(Bytes i In) as(w & Read & Small).
destruct(evaluate_invariants _ _ _ _ E) as(Dom & _ & End & _).
unfold small_byte_at,loaded_byte,mem_load_byte in *;rewrite Dom,End.
set(addr:=(key+n2w i)%w) in *;destruct(Change(byte_align addr)) as[->| ->].
- exists w;auto.
- destruct(memory s(byte_align addr));destruct(classical_dec _) eqn:Check;try discriminate Read.
rewrite zero_byte_lane;exists(n2w 0);split;[reflexivity|vm_compute;reflexivity].
Qed.
Theorem invalidate_key_slice {F}(s t:state 64 F) node key len floor:
code s=guest_table ->has_word s(strlit "node")node ->evaluate(invalidate_site,s)=(None,t) ->
nibble_slice s key len floor ->nibble_slice t key len floor.
Proof.
intros C Nn E Slice;destruct(invalidate_call_words _ _ _ C Nn E) as(_ & Effect).
apply(cleared_key_slice s t _ _ key len floor E);[intro a;rewrite Effect;destruct(decide _);auto|exact Slice].
Qed.
End Qz8a3.

Module Qz8a4.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz39b Qz6be Qz6bc Qz54c.
Import lemmas.
Import asm.
Import alignment.
Import Qz46.
Import Qz61 Qz4a Qz3c Qz94 Qz1 Qz37c Qz895 Qz896 Qz37e Qz37d Qz40c Qz427 Qz883 Qz7f Qz60 Qz4d Qz1b Qz49 Qz3e.
Import Qz897 Qz899 Qz626 Qz625 Qz17.
Import Parameters.
Import Qz89a Qz8a2 Qz8a3.
Theorem invalidated_closed_nodes {F}(s t:state 64 F) live node:code s=guest_table ->has_word s(strlit "node")node ->
evaluate(invalidate_site,s)=(None,t) ->delete_nodes_closed(memory s)live ->delete_nodes_closed(memory t)live.
Proof.
intros C Nn Run Closed;eapply delete_nodes_after_clears;[|exact Closed].
destruct(invalidate_call_words _ _ _ C Nn Run) as(_ & Changes);intros a Low;rewrite Changes;destruct(decide _);auto.
Qed.
Theorem closed_ext_push {F}(s t:state 64 F) live node seg len parent sp fp:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp<=w2n sp ->
has_word s top_key parent ->has_word s(strlit "node")node ->has_word s(strlit "seg")seg ->has_word s(strlit "sl")len ->
delete_nodes_closed(memory s)live ->live node ->theWord(memory s node)=n2w 2 ->
evaluate(allocating_push true,s)=(None,t) ->delete_nodes_closed(memory t)live /\
exists child,has_word t(strlit "node")child /\live_child live child.
Proof.
intros C Sp Fp (Base & Order) Top Nn Seg Len Closed Live Tag Run.
destruct(Closed node Live) as(_ & Ext & _);destruct(Ext Tag) as(Room & Child).
assert(Fields:Qz37e.push_locals s true) by(split;[exists node;exact Nn|exists seg,len;auto]).
pose proof(delete_push_scratch_writes true s t fp sp parent C Sp Fp Order Top Fields Run) as Frame.
split;[eapply delete_nodes_after_clears;[|exact Closed]|exists(theWord(memory s(node+n2w 48)%w));split].
- intros a Low;left;apply Frame;lia.
- exact(allocated_ext_selects_child s t node seg len parent sp fp C Sp Fp Order Top Nn Seg Len ltac:(lia) Run).
- exact Child.
Qed.
End Qz8a4.

Module Qz8a5.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qz887 Qzba Qz31f Qz888.
Definition erase_loop:=While descent_guard erase_step.
Definition erase_spine:=match function_body guestFn__mpt_delete_node_body with Dec _ _ _ (Dec _ _ _ (Dec _ _ _ p))=>p|_=>panLang.Skip end.
Definition erase_row_marker(p:prog 64):=match p with Seq(Assign Local k _) (If _ (Assign Local r _) (Dec name _ _ _))=>
bool_decide(k=strlit "go") &&bool_decide(r=strlit "res") &&bool_decide(name=strlit "k")|_=>false end.
Definition erase_loop_marker(p:prog 64):=match p with While _ b=>erase_row_marker b|_=>false end.
Definition erase_spine_marker(p:prog 64):=match p with Seq a _=>erase_loop_marker a|_=>false end.
Example erase_loop_origins:
origins_checked erase_loop_marker(immediate_mark erase_loop_marker)no_origin /\
guest_sites(immediate_mark erase_loop_marker)Qz1d.entry_call=[erase_spine;erase_loop] /\
unique_route [declaration_tail;declaration_tail;declaration_tail] erase_spine_marker (function_body guestFn__mpt_delete_node_body)erase_spine.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition bounded_delete_cursor {F}(s:state 64 F):=exists key len level,
has_word s(strlit "key")key /\has_word s(strlit "klen")len /\has_word s(strlit "level")level /\w2n level<=w2n len.
Theorem reached_delete_loop_cursor {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start erase_loop s ->bounded_delete_cursor s.
Proof.
intros M Base Site;remember(clock start-clock s) as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH] using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct erase_loop_origins as((D & P) & Sites & Route).
destruct(reached_incoming _ _ _ D P Qz1d.entry_call start s erase_loop (proj1 M) eq_refl eq_refl Site eq_refl)
as(p & before & At & Edge & [Marked|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ (proj1 M) At Marked) as Member;rewrite Sites in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before) by(inversion Edge;subst;reflexivity);subst s.
destruct(recover_route _ _ _ _ _ _ Route (proj1 M) At) as(en & Entry & Path).
destruct(reached_delete_entry_key start en M Base Entry) as(key & len & floor & K & L & Lv & _).
destruct Path as(p & u & [= <-] & E1 & p2 & u2 & [= <-] & E2 & p3 & u3 & [= <-] & E3 & _ & <-).
inversion E1;subst;inversion E2;subst;inversion E3;subst.
exists key,len,(n2w 0);unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact K|split;[exact L|split;[exact Lv|apply N.le_0_l]]].
- inversion Edge;subst.
assert(Run:evaluate(erase_step,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _ (no_continue_checked erase_step eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run) as Drop;change(clock s<=clock before-1) in Drop.
pose proof(path_clock_bound _ _ _ _ At) as Time.
destruct(IH (clock start-clock before) ltac:(lia) before At eq_refl) as(key & len & level & K & L & Lv & Bound).
assert(Row:reached Qz1d.entry_call start erase_step(dec_clock before)) by(eapply reached_child;[exact At|apply while_body_run with(w:=w);assumption]).
destruct(delete_row_cursor start (proj1 M) (dec_clock before) s key len level Row ltac:(intros j H;contradiction) K L Lv Bound Run) as(j & J & Cap).
exists key,len,j;split;[unfold has_word;rewrite(framed_sound (strlit "key") erase_step eq_refl _ _ _ Run I);exact K|].
split;[unfold has_word;rewrite(framed_sound (strlit "klen") erase_step eq_refl _ _ _ Run I);exact L|exact(conj J Cap)].
Qed.
End Qz8a5.

Module Qz8a6.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz37e Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import ProtectedGlobal Qz2a5 Qz49 Qz4a.
Import alignment.
Definition descent_stack {F}(s:state 64 F) fs:=exists hp fp sp res,
arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\has_word s top_key(parent_of fs) /\has_word s(strlit "res")res /\
deletion_stack(memory s)(w2n sp)fs /\layout_stack(memory s)scratchStart fs.
Lemma descent_ready {F}(s:state 64 F) fs:descent_stack s fs ->ready_unwind s fs scratchStart.
Proof.
intros(hp & fp & sp & res & P & O & T & R & Chain & Layout);exists hp,fp,sp,(w2n sp),res.
split;[exact P|split;[exact O|]];destruct O as(_ & _ & Lo & Ord & _);auto 8.
Qed.
Lemma initial_descent_stack {F}(s:state 64 F):guest_arenas s ->descent_stack(delete_start s)[].
Proof.
intros(hp & fp & sp & P & O);exists hp,fp,sp,(n2w 0);split;[exact P|split;[exact O|]].
split;[reflexivity|split;[reflexivity|split;[exact Logic.I|constructor]]].
Qed.
Lemma allocated_scratch_alignment {F} ext(s t:state 64 F) sp q:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord q) ->evaluate(allocating_push ext,s)=(None,t) ->aligned 3 q.
Proof.
intros C Sp Final Run;destruct(normal_bind _ _ _ _ _ _ _ Run) as(vs & pc & ls & sh & rv & z & u & [= <-] & Look & Alloc & Fill & ->).
unfold lookup_code in Look;rewrite C,scratch_lookup_sized in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
pose proof(evaluate_code_invariant _ _ _ _ Alloc) as Cz.
apply(scratch_sized_return(n2w 40) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as(p & low & P & Fr & Above & Room & -> & Mem & G).
lazymatch type of Fill with evaluate(?b,?entry)=_=>pose proof(full_globals_sound _ _ (preserves_key_sound (strlit "scratch_ptr") 0) b ltac:(destruct ext;reflexivity) entry u None (eq_trans Cz C) Fill) as Same end.
change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord q)) in Final.
rewrite Same in Final;change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord q)) in Final.
rewrite G,FLOOKUP_UPDATE in Final;injection Final as <-.
unfold scratch_base;change(n2w 0-n2w 8:word 64)%w with ((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align.
Qed.
Lemma descent_stack_push {F} ext(s t:state 64 F) fs:mapped s ->descent_stack s fs ->
push_record_inputs s ext scratchStart ->evaluate(allocating_push ext,s)=(None,t) ->
exists q,descent_stack t(q::fs).
Proof.
intros M (hp & fp & sp & res & P & O & Top & Res & Chain & Layout) Input Run.
assert(A:guest_arenas s) by(exists hp,fp,sp;auto).
destruct P as(Hp & Fp & Sp);pose proof O as(_ & _ & Lower & Order & _).
assert(Positive:0<w2n fp) by(change(2952790016<=w2n fp) in Lower;lia).
destruct(allocated_record_layout ext s t sp fp fs scratchStart (proj1 M) Sp Fp ltac:(lia) Top Chain Layout Input Run)
as(q & T & G & B & Room & Ch & La).
assert(Al:aligned 3 q) by(eapply(allocated_scratch_alignment ext s t sp q (proj1 M) Sp);[rewrite G,FLOOKUP_UPDATE;reflexivity|exact Run]).
assert(NewOrder:ordered_arenas hp fp q).
{ destruct O as(Lo & Hi & Floor & Le & Cap & Ah & Af & As);unfold ordered_arenas;repeat split;try assumption;lia. }
exists q,hp,fp,q,res;split;[unfold arena_pointers;rewrite G,!FLOOKUP_UPDATE;auto|split;[exact NewOrder|split;[exact T|split;[|exact(conj Ch La)]]]].
unfold has_word;rewrite(framed_sound (strlit "res")(allocating_push ext) ltac:(destruct ext;reflexivity) _ _ _ Run I);exact Res.
Qed.
End Qz8a6.

Module Qz8a7.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz4d Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.
Lemma frame_descent_stack {F}(s t:state 64 F) fs:descent_stack s fs ->
globals t=globals s ->FLOOKUP(locals t)top_key=FLOOKUP(locals s)top_key ->
FLOOKUP(locals t)(strlit "res")=FLOOKUP(locals s)(strlit "res") ->
(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->descent_stack t fs.
Proof.
intros(hp & fp & sp & res & P & O & Top & Res & Ch & La) Gl T R High.
pose proof O as(_ & _ & Floor & Ord & _);exists hp,fp,sp,res;split;[unfold arena_pointers;rewrite Gl;exact P|split;[exact O|]].
unfold has_word;rewrite T,R;split;[exact Top|split;[exact Res|split]].
- apply(stack_above _ _ _ _ Ch);intros;apply High;lia.
- apply(layout_stack_above _ _ _ _ _ Ch La);intros;apply High;lia.
Qed.
Lemma invalidate_descent_stack {F}(s t:state 64 F) fs node:code s=guest_table ->
has_word s(strlit "node")node ->w2n node+32<=scratchStart ->descent_stack s fs ->
evaluate(invalidate_site,s)=(None,t) ->descent_stack t fs.
Proof.
intros C Nn Room Stack Run;destruct(invalidate_footprint s t node C Nn Run) as(Loc & _).
destruct(invalidate_call_words s t node C Nn Run) as(Gl & Effect).
apply(frame_descent_stack s t fs Stack Gl);try now rewrite Loc.
intros a High;rewrite Effect;destruct(decide _) as[Hit|];[|reflexivity].
destruct Hit as[Eq|[Eq|[Eq|[]]]];subst a;rewrite frame_slot_offset in High by(assert(scratchStart<dimword 64) by(vm_compute;reflexivity);lia);lia.
Qed.
Lemma store_descent_stack {F}(s t:state 64 F) fs addr rhs a w:descent_stack s fs ->
eval s addr=Some(ValWord a) ->eval s rhs=Some(ValWord w) ->w2n a<scratchStart ->
evaluate(panLang.Store addr rhs,s)=(None,t) ->descent_stack t fs.
Proof.
intros Stack A V Low Run;destruct(stored_word s t addr rhs a w A V Run) as(_ & _ & Other).
destruct(store_keeps_bindings _ _ _ _ Run) as(L & G).
apply(frame_descent_stack s t fs Stack G);[rewrite L;reflexivity|rewrite L;reflexivity|intros x High;apply Other;intro Eq;subst;lia].
Qed.
Theorem collapse_descent_stack {F}(s t:state 64 F) fs:mapped s ->descent_stack s fs ->
evaluate(collapse_delete_site,s)=(None,t) ->descent_stack t fs.
Proof.
intros M (hp & fp & sp & res & P & O & T & R & Ch & La) E.
assert(D:FLOOKUP guest_table(strlit "_collapse_branch")=Some([(strlit "node",One)],(function_body guestFn__collapse_branch,One))) by(vm_compute;reflexivity).
assert(Result:exists w,has_word t(strlit "res")w) by(eapply scalar_result_call;[rewrite(proj1 M);exact D|exact E]).
destruct Result as(w & W).
destruct(assignment_call _ _ _ _ _ E) as(args & pc & ls & sh & v & z & Args & Look & Run & ->).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
destruct(mapped_branch_frame entry z hp fp sp v M P O Run) as(next & Rise & P' & O' & High).
exists next,fp,sp,w;split;[exact P'|split;[exact O'|split;[|split;[exact W|split]]]].
- unfold has_word;cbn [set_var set_kvar set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
- change(deletion_stack(memory z)(w2n sp)fs);apply(stack_above _ _ _ _ Ch);intros;apply High;destruct O as(_ & _ & _ & Ord & _);lia.
- change(layout_stack(memory z)scratchStart fs);apply(layout_stack_above _ _ _ _ _ Ch La);intros;apply High;destruct O as(_ & _ & _ & Ord & _);lia.
Qed.
End Qz8a7.

Module Qz8a8.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.
Import Qz8a7 Qz4d Qz96 Qz62b Qz51 Qz359 Qz3a3 Qz7e Qz1b Qzf Qz78 Qz18 Qz29f Qz7f Qz465 Qz884.
Definition layout_step {F} root(start:state 64 F) keys p:=forall s t fs,
reached root start p s ->mapped s ->word_locals keys s ->descent_stack s fs ->evaluate(p,s)=(None,t) ->
exists gs,descent_stack t gs.
Lemma layout_bind {F}(s:state 64 F) fs k v:k<>top_key ->k<>strlit "res" ->descent_stack s fs ->descent_stack(set_var k v s)fs.
Proof.
intros A B Stack;apply(frame_descent_stack s _ fs Stack);try reflexivity;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma layout_leave {F}(s t:state 64 F) fs k:k<>top_key ->k<>strlit "res" ->descent_stack t fs ->descent_stack(leave_local s t k)fs.
Proof.
intros A B Stack;apply(frame_descent_stack t _ fs Stack);try reflexivity;unfold leave_local;cbn [set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _);congruence.
Qed.
Lemma layout_seq {F} root(start:state 64 F)keys a b:
forallb(fun k=>Qz3e.framed k a)keys=true ->layout_step root start keys a ->layout_step root start keys b ->layout_step root start keys(Seq a b).
Proof.
intros Fr A B s t fs At M W Stack Run;destruct(seq_done _ _ _ _ Run) as(u & First & Next).
destruct(A s u fs (reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)) M W Stack First) as(gs & St).
eapply(B u t gs);[eapply reached_child;[exact At|apply seq_right_run,First]|exact(mapped_preserved _ _ _ _ First M)| |exact St|exact Next].
intros k In;destruct(W k In) as(w & H);exists w;unfold has_word;rewrite(framed_sound _ _ (proj1(List.forallb_forall _ _) Fr k In) _ _ _ First I);exact H.
Qed.
Lemma layout_if {F} root(start:state 64 F)keys g a b:layout_step root start keys a ->layout_step root start keys b ->layout_step root start keys(If g a b).
Proof.
intros A B s t fs At M W St E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as [[[w]| |]|] eqn:G;try discriminate.
pose proof(reached_child _ _ _ _ _ _ At(branch_run g a b s w G)) as R;destruct(negb _);[exact(A _ _ _ R M W St E)|exact(B _ _ _ R M W St E)].
Qed.
Lemma layout_decl {F} root(start:state 64 F) keys k sh e q:k<>top_key ->k<>strlit "res" ->
(forall(s:state 64 F)v,eval s e=Some v ->exists w,v=ValWord w) ->layout_step root start(k::keys)q ->layout_step root start keys(Dec k sh e q).
Proof.
intros Ne Nr Word Tail s t fs At M Keys St E;destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E) as(v & z & Read & R & Run & ->).
destruct(Word s v Read) as(w & ->);destruct(Tail _ _ fs R M (word_locals_bind _ _ _ _ Keys)(layout_bind _ fs _ _ Ne Nr St) Run) as(gs & Next).
exists gs;now apply layout_leave.
Qed.
Lemma layout_read_binding {F} root(start:state 64 F) keys k f args q:
k<>top_key ->k<>strlit "res" ->erase_read_env f=true ->layout_step root start (k::keys) q ->
layout_step root start keys(DecCall k One f args q).
Proof.
intros Ne Nr Allowed Tail s t fs At M W Stack E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate].
destruct(lookup_code _ _ _) as[[pc [ls rt]]|] eqn:L;[|discriminate].
destruct(clock s=?0) eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as[[res|] z] eqn:Run;[destruct res|];try discriminate E.
destruct(_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_)) as[r last] eqn:Body;injection E as -> <-.
assert(Enter:entry_call s f args pc ls rt) by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ s _ _ _ _ _ Enter Run S T)) as Cont.
destruct(shaped_one _ S) as[w ->].
rewrite(proj1 M) in L;pose proof(erase_reads_sound f Allowed vs pc ls rt L (set_locals ls(dec_clock s)) z _ (proj1 M) Run) as Obs.
set(saved:=set_locals(locals s)z).
assert(Chain:descent_stack saved fs) by(apply(frame_descent_stack s saved fs Stack);[exact(f_equal snd Obs)|reflexivity|reflexivity|intros;exact(f_equal(fun m=>fst m a) Obs)]).
destruct(Tail _ _ fs Cont (mapped_preserved _ _ _ _ Run M) (word_locals_bind _ _ _ _ W) (layout_bind saved fs _ _ Ne Nr Chain) Body) as(gs & Next).
exists gs;now apply layout_leave.
Qed.
End Qz8a8.

Module Qz8a9.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz38a Qzca.
Import Qz8a7 Qz96 Qz51 Qz359 Qz3a3 Qz7e Qz1b Qzf Qz78 Qz18 Qz29f Qz7f Qz465 Qz884.
Import Qz60 Qz8a8 Qzba Qz62c Qz62b Qz870 Qz4c Qz4d.
Definition descent_site_bounds {F} root(start:state 64 F):=
(forall ext s,reached root start(allocating_push ext)s ->push_record_inputs s ext scratchStart) /\
(forall s node,reached root start invalidate_site s ->has_word s(strlit "node")node ->w2n node+32<=scratchStart) /\
(forall off s node,List.In off [160;168] ->reached root start(panLang.Store(increment(strlit "node")(n2w off))(Const(n2w 0)))s ->
has_word s(strlit "node")node ->w2n node+176<=scratchStart).
Lemma layout_read_only {F} root(start:state 64 F)keys p:read_only erase_read_env p=true ->
Qz3e.framed top_key p=true ->Qz3e.framed(strlit "res")p=true ->layout_step root start keys p.
Proof.
intros Check T R s t fs At M W St E;pose proof(read_only_sound _ (@erase_reads_sound F) _ Check _ _ _ (proj1 M) E) as Obs.
exists fs;apply(frame_descent_stack s t fs St);[exact(f_equal snd Obs)|exact(framed_sound _ _ T _ _ _ E I)|exact(framed_sound _ _ R _ _ _ E I)|intros a _;exact(f_equal(fun m=>fst m a)Obs)].
Qed.
Lemma layout_res_assignment {F} root(start:state 64 F)keys e:
(forall(s:state 64 F)v,word_locals keys s ->eval s e=Some v ->exists w,v=ValWord w) ->
layout_step root start keys(Assign Local(strlit "res")e).
Proof.
intros Word s t fs At M W (hp & fp & sp & res & P & O & Top & R & Ch & La) E.
destruct(assignment_state _ _ _ _ E) as(v & Read & ->);destruct(Word s v W Read) as(w & ->).
exists fs,hp,fp,sp,w;split;[exact P|split;[exact O|split;[|split;[|exact(conj Ch La)]]]];unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact Top|reflexivity].
Qed.
Lemma layout_zero_field {F} root(start:state 64 F)keys off:List.In off [160;168] ->List.In(strlit "node")keys ->
descent_site_bounds root start ->layout_step root start keys(panLang.Store(increment(strlit "node")(n2w off))(Const(n2w 0))).
Proof.
intros Field Key (_ & _ & Bounds) s t fs At M W St E;destruct(W _ Key) as(node & Nn).
pose proof(Bounds off s node Field At Nn) as Room;exists fs.
apply(store_descent_stack s t fs _ (Const(n2w 0)) (node+n2w off)%w (n2w 0) St (increment_eval _ _ _ _ Nn) eq_refl);[|exact E].
destruct Field as[<-|[<-|[]]];rewrite frame_slot_offset by(assert(scratchStart<dimword 64) by(vm_compute;reflexivity);lia);lia.
Qed.
Theorem installed_layout_row {F}root(start:state 64 F):descent_site_bounds root start ->layout_step root start [strlit "node"] erase_step.
Proof.
intros Bound;unfold erase_step,outer_step;cbn [first_loop function_body guestFn__mpt_delete_node_body body].
repeat first
[lazymatch goal with |-layout_step _ _ _ (DecCall _ _ (strlit "scratch_alloc") _ _)=>
intros s t fs At M W St E;first[destruct(descent_stack_push true s t fs M St (proj1 Bound true s At) E) as(q & New)|destruct(descent_stack_push false s t fs M St (proj1 Bound false s At) E) as(q & New)];exists(q::fs);exact New end
|lazymatch goal with |-layout_step _ _ _ (panLang.Call _ (strlit "node_invalidate") _)=>
intros s t fs At M W St E;destruct(W (strlit "node") ltac:(cbn;tauto)) as(node & Nn);exists fs;apply(invalidate_descent_stack s t fs node (proj1 M) Nn (proj1(proj2 Bound) s node At Nn) St E) end
|lazymatch goal with |-layout_step _ _ _ (panLang.Call _ (strlit "_collapse_branch") _)=>
intros s t fs At M W St E;exists fs;exact(collapse_descent_stack s t fs M St E) end
|apply (layout_zero_field _ _ _ 160);[cbn;tauto|cbn;tauto|exact Bound]
|apply (layout_zero_field _ _ _ 168);[cbn;tauto|cbn;tauto|exact Bound]
|apply layout_read_only;[vm_compute;reflexivity|reflexivity|reflexivity]
|apply layout_res_assignment;intros s v W Read;first[injection Read as <-;eexists;reflexivity|destruct(W (strlit "node") ltac:(cbn;tauto)) as(w & Word);change(FLOOKUP(locals s)(strlit "node")=Some v) in Read;rewrite Word in Read;injection Read as <-;eexists;reflexivity]
|apply layout_seq;[reflexivity| |]
|apply layout_if
|apply layout_decl;[discriminate|discriminate|intros;first[eapply scalar_load_word;eassumption|eapply delete_byte_word;eassumption]|]
|apply layout_read_binding;[discriminate|discriminate|vm_compute;reflexivity|]].
Qed.
End Qz8a9.

Module Qz8aa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Local Opaque evaluate.
Import Qz387 Qz8c Qz249.
Import Ast.
Import Qzd7 Qze6 Qz3b6.
Import lemmas.
Import Qz3e.
Import alist.
Import panProps.
Import Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Import asm.
Import Qz3b7 Qz7f Qz4c Qze5 Qza4.
Import Qz3b8 Qz3b9.
Import Qz123 Qz1b Qz7 Qz77 Qz31 Qz29f Qz3ae Qz51 Qz33d.
Import Qz64 Qz46.
Import Qzca Qz3bc Qz75 Qz3bb.
Import Parameters.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Local Opaque guest_table.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Local Opaque guest_table.
Import Qz3c7 ProtectedGlobal Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz319 Qz31a.
Import Qz1a3 Qz43d Qz43e Qz440 Qz441 Qz346 Qz327 Qz323 Qz2f7 Qz2f9 Qz2f6 Qz2f5.
Import Qz442 Qz443 Qz447 Qz444 Qz31c Qz43c.
Import Qz19d Qz1c5 Qz1c6.
Import Qz611 Qz60f Qz5ef Qz5f2.
Import Qz62f Qz887 Qz865 Qz869.
Example delete_body_excludes_writers:forallb(excluded_entry inner_marker arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example delete_body_excludes_initializers:forallb(excluded_entry inner_marker init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem delete_entry_arena_observer {F}(s u:state 64 F) p lower:
mapped s ->base_addr s=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call s lower ->
saved_pair_words Qz1d.entry_call s lower ->
inner_marker p=true ->reached Qz1d.entry_call s p u ->lower<=clock u ->guest_arenas u.
Proof.
apply(paired_source_arena inner_marker s u p lower delete_body_excludes_writers delete_body_excludes_initializers).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;destruct tail;reflexivity.
Qed.
Theorem live_delete_entry_arenas {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
checked_live_saved_pairs start ->reached Qz1d.entry_call start(function_body guestFn__mpt_delete_node_body)s ->guest_arenas s.
Proof.
intros M B Sites At;destruct(checked_pair_order _ M B (live_saved_pairs_sound _ (proj1 M) Sites)) as(Standalone & Pairs).
eapply(delete_entry_arena_observer start s (function_body guestFn__mpt_delete_node_body) 0 M B Standalone Pairs eq_refl At);apply N.le_0_l.
Qed.
End Qz8aa.

Module Qz8ab.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz89a Qz8a4 Qz8a5 Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.
Import Qz8a7 Qz4d Qz96 Qz62b Qz51 Qz359 Qz3a3 Qz7e Qz1b Qzf Qz78 Qz18 Qz29f Qz7f Qz465 Qz884.
Import Qz8a9 Qz870 Qzba Qz86f Qz196 Qz62c Qz387 Qz8aa Qz869.
Theorem typed_delete_descent {F}root(start:state 64 F) g s t:
descent_site_bounds root start ->reached root start (While g erase_step)s ->mapped s ->
(exists fs,descent_stack s fs) ->evaluate(While g erase_step,s)=(None,t) ->exists fs,descent_stack t fs.
Proof.
intros Bound;revert t;remember(clock s) as fuel;revert s Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> t At M Chain E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(eval s g) as[[[w]| | ]|] eqn:G;try discriminate E.
destruct(negb _) eqn:On;[|injection E as <-;exact Chain].
destruct(clock s=?0) eqn:Tick;[discriminate E|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0) by(intro Eq;subst w;discriminate On).
assert(Visit:reached root start erase_step(dec_clock s)) by(exact(reached_child _ _ _ _ _ _ At (while_body_run _ _ _ _ G Nz Tick))).
destruct(evaluate(erase_step,dec_clock s)) as[[v|]u] eqn:Run.
- pose proof(byte_flow_sound erase_step eq_refl _ _ _ Run) as Ord;destruct v;try contradiction;discriminate E.
- assert(L:clock u<clock s) by(pose proof(evaluate_clock _ _ _ _ Run);cbn [clock dec_clock set_clock] in *;lia).
destruct(erase_row_node _ _ Run) as(node & Nn);destruct Chain as(fs & Stack).
assert(Next:exists gs,descent_stack u gs).
{ eapply(installed_layout_row root start Bound _ _ fs Visit M);[intros k [<-|[]];exists node;exact Nn|exact Stack|exact Run]. }
exact(IH (clock u) L u eq_refl t (reached_child _ _ _ _ _ _ At (while_next_run _ _ _ _ _ _ G Nz Tick Run (or_introl eq_refl))) (mapped_preserved _ _ _ _ Run M) Next E).
Qed.
Definition delete_body_site_bounds {F}(start:state 64 F):=forall s,
reached Qz1d.entry_call start(function_body guestFn__mpt_delete_node_body)s ->
descent_site_bounds (While descent_guard erase_step)(delete_start s).
Theorem produced_descent_layout {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
checked_live_saved_pairs start ->delete_body_site_bounds start ->descent_record_layout Qz1d.entry_call start.
Proof.
intros M B P Sites s mid At Ms Run Active.
pose proof(live_delete_entry_arenas start s M B P At) as A.
destruct(typed_delete_descent _ _ descent_guard (delete_start s) mid (Sites _ At)(reached_root _ _) Ms
(ex_intro _ [] (initial_descent_stack s A)) Run) as(fs & St).
exists fs;apply descent_ready,St.
Qed.
End Qz8ab.

Module Qz8ac.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.
Import Qzba Qz4be Qz30c Qza1 Qz60 Qz62b.
Import asm.
Definition kind_guard:=Cmp asm.Equal(Var Local(strlit "k"))(panLang.Const(n2w 0)):exp 64.
Definition reject_hash:=If kind_guard (panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 2)]) panLang.Skip.
Lemma reject_hash_normal {F}(s t:state 64 F) tag:code s=guest_table ->has_word s(strlit "k")tag ->
evaluate(reject_hash,s)=(None,t) ->tag<>n2w 0 /\t=s.
Proof.
intros C K Run;assert(Q:eval s kind_guard=Some(ValWord(if bool_decide(tag=n2w 0) then n2w 1 else n2w 0))) by(unfold kind_guard;cbn [eval];rewrite K;reflexivity).
unfold reject_hash in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite Q in Run.
destruct(bool_decide(tag=n2w 0)) eqn:B;cbn [bool_decide negb] in Run.
- exfalso;exact(mpt_fail_cannot_finish _ _ _ _ C Run I).
- rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;injection Run as <-;split;[intro E;subst;discriminate B|reflexivity].
Qed.
Definition dispatch_path:=[seq_second;conditional_no;declaration_tail;seq_second;seq_second].
Definition kind_dispatch:=match erase_step with Seq _ (If _ _ (Dec _ _ _ (Seq _ (Seq _ tail))))=>tail|_=>panLang.Skip end.
Definition dispatch_marker(p:prog 64):=match p with If(Cmp asm.Equal(Var Local k)(panLang.Const _))(Seq(Assign Local r (Var Local n))_) (If _ _ _) =>
bool_decide(k=strlit "k") &&bool_decide(r=strlit "res") &&bool_decide(n=strlit "node")|_=>false end.
Example installed_dispatch_path:unique_route dispatch_path dispatch_marker erase_step kind_dispatch.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma second_statement_edge {F}a b(s t:state 64 F):a<>b ->child_run(Seq a b)s b t ->evaluate(a,s)=(None,t).
Proof. intros Ne Edge;inversion Edge;subst;congruence || assumption. Qed.
Lemma else_edge {F}g a b(s t:state 64 F):a<>b ->child_run(If g a b)s b t ->t=s /\eval s g=Some(ValWord(n2w 0)).
Proof.
intros Ne Edge;inversion Edge;subst;split;[reflexivity|].
match goal with E:(if negb(bool_decide(?w=n2w 0)) then _ else _)=_ |- _=>
destruct(bool_decide(w=n2w 0)) eqn:B in E;[apply bool_decide_spec in B;subst;assumption|cbn in E;contradiction] end.
Qed.
Definition dispatch_locals {F}(s:state 64 F) tag:=set_var(strlit "k")(ValWord tag)(set_var(strlit "go")(ValWord(n2w 0))s).
Theorem dispatch_trace {F}(s t:state 64 F) node:code s=guest_table ->has_word s(strlit "node")node ->
follows_route dispatch_path erase_step s kind_dispatch t ->
let tag:=theWord(memory s node) in node<>n2w 0 /\tag<>n2w 0 /\evaluate(invalidate_site,dispatch_locals s tag)=(None,t).
Proof.
intros C Nn Path tag;destruct Path as(p & u & [= <-] & E1 & p2 & u2 & [= <-] & E2 & p3 & u3 & [= <-] & E3 & p4 & u4 & [= <-] & E4 & p5 & u5 & [= <-] & E5 & _ & <-).
apply second_statement_edge in E1;[|discriminate];destruct(assignment_state _ _ _ _ E1) as(v & [= <-] & ->).
apply else_edge in E2;[|discriminate];destruct E2 as(-> & Non).
assert(Ne:node<>n2w 0).
{ intro Z;subst node;cbn [eval] in Non.
change(FLOOKUP(locals(set_var(strlit "go")(ValWord(n2w 0))s))(strlit "node")=Some(ValWord(n2w 0))) in Nn;rewrite Nn in Non;discriminate. }
apply second_statement_edge in E4;[|discriminate];apply second_statement_edge in E5;[|discriminate].
inversion E3;subst.
set(before:=set_var(strlit "go")(ValWord(n2w 0))s) in *.
assert(N0:has_word before(strlit "node")node) by exact Nn.
assert(Cell:memory before(node+n2w 0)%w=Word tag).
{ rewrite(proj1 WORD_ADD_0);change(memory s node=Word(theWord(memory s node)));destruct(memory s node);reflexivity. }
pose proof(node_field_value before node 0 tag val N0 Cell H5) as ->.
change(evaluate(reject_hash,dispatch_locals s tag)=(None,u4)) in E4.
destruct(reject_hash_normal (dispatch_locals s tag) u4 tag C ltac:(reflexivity) E4) as(Nonzero & ->);auto.
Qed.
End Qz8ac.

Module Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.
Import Qz8ac Qz8a3 Qz8a4.
Lemma dispatch_word_local {F}(s:state 64 F) tag k w:k<>strlit "k" ->k<>strlit "go" ->
has_word s k w ->has_word(dispatch_locals s tag)k w.
Proof. intros A B W;unfold dispatch_locals,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence || exact W. Qed.
Theorem live_dispatch_data {F}(s t:state 64 F) live node key len floor:
code s=guest_table ->has_word s(strlit "node")node ->live_child live node ->delete_nodes_closed(memory s)live ->
nibble_slice s key len floor ->follows_route dispatch_path erase_step s kind_dispatch t ->
let tag:=theWord(memory s node) in live node /\tag<>n2w 0 /\has_word t(strlit "node")node /\has_word t(strlit "k")tag /\
theWord(memory t node)=tag /\delete_nodes_closed(memory t)live /\nibble_slice t key len floor /\globals t=globals s /\
(forall k w,k<>strlit "k" ->k<>strlit "go" ->has_word s k w ->has_word t k w).
Proof.
intros C Nn Live Closed Slice Path tag;destruct(dispatch_trace _ _ _ C Nn Path) as(Non & Good & Run).
set(pre:=dispatch_locals s tag) in *.
assert(Node:has_word pre(strlit "node")node) by exact Nn.
destruct(invalidate_footprint pre t node C Node Run) as(Loc & _).
destruct(invalidate_call_words pre t node C Node Run) as(Gl & Changes).
assert(Same:memory t node=memory pre node).
{ rewrite Changes;destruct(decide _) as[Hit|];[|reflexivity].
destruct Hit as[Eq|[Eq|[Eq|[]]]];rewrite <-(proj1 WORD_ADD_0 node) in Eq at 2;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate. }
destruct Live as[Z|Live];[contradiction|];split;[exact Live|split;[exact Good|split;[unfold has_word;rewrite Loc;exact Node|split;[unfold has_word;rewrite Loc;reflexivity|]]]].
split;[rewrite Same;reflexivity|split;[exact(invalidated_closed_nodes pre t live node C Node Run Closed)|split;[exact(invalidate_key_slice pre t node key len floor C Node Run Slice)|split;[exact Gl|]]]].
intros k w A B W;unfold has_word;rewrite Loc;exact(dispatch_word_local s tag k w A B W).
Qed.
End Qz8ad.

Module Qz8ae.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qz887 Qzba Qz31f Qz888.
Import Qz8a5.
Fixpoint branch_framed (key:mlstring) ds (p:prog 64):bool:=match ds,p with
|[],_=>true
|seq_second::rest,Seq a b=>framed key a &&branch_framed key rest b
|declaration_tail::rest,Dec k _ _ b=>negb(bool_decide(key=k)) &&branch_framed key rest b
|conditional_no::rest,If _ _ b=>branch_framed key rest b
|_,_=>false end.
Lemma branch_local {F} ds p goal key(s t:state 64 F):branch_framed key ds p=true ->
follows_route ds p s goal t ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Safe Path.
- destruct Path as(_ & <-);reflexivity.
- destruct Path as(b & u & Child & Edge & Steps).
destruct d,p;try discriminate Safe;injection Child as <-;
try (apply andb_true_iff in Safe as(Keep & Safe));rewrite(IH _ _ Safe Steps);
inversion Edge;subst;try reflexivity.
+ eapply(framed_sound _ _ Keep);[eassumption|exact Logic.I].
+ cbn [set_var set_locals locals];apply slot_update_unequal;exact Keep.
Qed.
Definition branch_route:=[seq_second;conditional_no;declaration_tail;seq_second;seq_second;conditional_no;conditional_no;conditional_no].
Example reached_branch_path:
sole_parent erase_row_marker erase_loop /\unique_route branch_route index_marker erase_step delete_index_binding.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem reached_delete_branch_cursor {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start delete_index_binding s ->exists key len level,
has_word s(strlit "key")key /\has_word s(strlit "klen")len /\has_word s(strlit "level")level /\w2n level<w2n len.
Proof.
intros M B Site;destruct reached_branch_path as(Parent & Route).
destruct(recover_route _ _ _ _ _ _ Route (proj1 M) Site) as(row & Seen & Path).
destruct(recover_sole_parent _ _ _ _ _ Parent (proj1 M) Seen eq_refl) as(head & Loop & Edge).
destruct(reached_delete_loop_cursor start head M B Loop) as(key & len & lev & K & L & Lv & Cap).
assert(Same:locals row=locals head) by(inversion Edge;subst;reflexivity).
assert(K':has_word s(strlit "key")key) by(unfold has_word;rewrite(branch_local branch_route erase_step delete_index_binding (strlit "key") _ _ eq_refl Path),Same;exact K).
assert(L':has_word s(strlit "klen")len) by(unfold has_word;rewrite(branch_local branch_route erase_step delete_index_binding (strlit "klen") _ _ eq_refl Path),Same;exact L).
assert(V':has_word s(strlit "level")lev) by(unfold has_word;rewrite(branch_local branch_route erase_step delete_index_binding (strlit "level") _ _ eq_refl Path),Same;exact Lv).
exists key,len,lev;repeat split;try assumption;exact(reached_delete_index_room start s lev len (proj1 M) Site V' L' Cap).
Qed.
End Qz8ae.

Module Qz8af.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz8a5 Qz86b Qz4be Qz6be Qzba.
Definition delete_row_operands {F}(s:state 64 F):=exists live node key len floor,
has_word s(strlit "node")node /\live_child live node /\delete_nodes_closed(memory s)live /\
has_word s(strlit "key")key /\has_word s(strlit "klen")len /\nibble_slice s key len floor /\floor<=scratchStart.
Lemma cut_dispatch {F}(s t:state 64 F) rest target:
follows_route(dispatch_path++rest)erase_step s target t ->
exists u,follows_route dispatch_path erase_step s kind_dispatch u /\follows_route rest kind_dispatch u target t.
Proof.
intros(p & u & [= <-] & A & p2 & u2 & [= <-] & B & p3 & u3 & [= <-] & C & p4 & u4 & [= <-] & D & p5 & u5 & [= <-] & E & Tail).
exists u5;split;[|exact Tail];do 5 (eexists; eexists;split;[reflexivity|split;[eassumption|]]);split;reflexivity.
Qed.
Lemma checked_kind_else {F}(s t:state 64 F) a b tag i:
has_word s(strlit "k")tag ->child_run(If(Cmp asm.Equal(Var Local(strlit "k"))(Const(n2w i)))a b)s b t ->a<>b ->
tag<>n2w i /\t=s.
Proof.
intros K Edge Diff;destruct(else_edge _ _ _ _ _ Diff Edge) as(-> & Test);split;[|reflexivity].
intro Eq;subst tag;cbn [eval] in Test;rewrite K in Test;cbn [ValWord asm.word_cmp] in Test;rewrite bool_decide_eq_true_2 in Test by reflexivity;discriminate.
Qed.
Example branch_push_from_index:unique_route [declaration_tail]
(fun p=>match p with DecCall k _ f _ _=>bool_decide(k=strlit "fr2") &&bool_decide(f=strlit "scratch_alloc")|_=>false end)
delete_index_binding(allocating_push false).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem branch_push_operands_from_row {F}(start st:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
(forall s,reached Qz1d.entry_call start erase_step s ->delete_row_operands s) ->
reached Qz1d.entry_call start(allocating_push false)st ->push_record_inputs st false scratchStart.
Proof.
intros M Start Inputs At;destruct(recover_route _ _ _ _ _ _ branch_push_from_index (proj1 M) At) as(idx & Site & p & en & [= <-] & Decl & _ & <-).
destruct(recover_route _ _ _ _ _ _ (proj2 reached_branch_path) (proj1 M) Site) as(row & Seen & Path).
destruct(Inputs row Seen) as(live & node & key & len & floor & Node & Live & Closed & K & L & Slice & Ceiling).
destruct(cut_dispatch row idx [conditional_no;conditional_no;conditional_no] delete_index_binding Path) as(d & Prefix & Tail).
destruct(live_dispatch_data row d live node key len floor (path_code _ _ (proj1 M) _ _ Seen) Node Live Closed Slice Prefix)
as(Member & Nonzero & Nd & Tag & TagMem & Tree & KeySlice & _ & Vars).
destruct Tail as(p & u & [= <-] & E1 & p2 & u2 & [= <-] & E2 & p3 & u3 & [= <-] & E3 & _ & <-).
destruct(checked_kind_else _ _ _ _ _ 1 Tag E1 ltac:(discriminate)) as(NotLeaf & ->).
destruct(checked_kind_else _ _ _ _ _ 2 Tag E2 ltac:(discriminate)) as(NotExt & ->).
apply else_edge in E3;[|discriminate];destruct E3 as(-> & _).
destruct(Tree node Member) as(_ & _ & Branch);rewrite TagMem in Branch;destruct(Branch Nonzero NotLeaf NotExt) as(Room & _).
destruct(reached_delete_branch_cursor start d M Start Site) as(k & n & lv & Ks & Ls & Level & Strict).
pose proof(Vars (strlit "key") key ltac:(discriminate) ltac:(discriminate) K) as Key;pose proof(Vars (strlit "klen") len ltac:(discriminate) ltac:(discriminate) L) as Len.
unfold has_word in Ks,Ls;rewrite Key in Ks;injection Ks as <-;rewrite Len in Ls;injection Ls as <-.
inversion Decl;subst;eapply(branch_inputs_from_key _ key lv (w2n len) node scratchStart);[exact Key|exact Level|exact Nd|exact(proj2 KeySlice)|exact Strict|exact Room|eassumption].
Qed.
End Qz8af.

Module Qz8b0.
Import Qz1a3.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Definition exact_invalidate(p:prog 64):=match p with panLang.Call(Some(None,None)) f [Var Local k]=>bool_decide(f=strlit "node_invalidate") &&bool_decide(k=strlit "node")|_=>false end.
Definition dispatch_parent(p:prog 64):=match p with Seq a b=>exact_invalidate a &&dispatch_marker b|_=>false end.
Definition other_invalidate_parent(p:prog 64):=immediate_mark exact_invalidate p && negb(dispatch_parent p).
Definition descent_callees(f:funname):=List.existsb(fun n=>bool_decide(f=n))(List.map strlit
["_collapse_branch";"alloc";"common_prefix_length";"memcpy";"memeq";"min";"mpt_fail";"nibbles_concat";"node_invalidate";"node_new_ext";"node_new_leaf";"scratch_alloc";"trap_with"]).
Example descent_callee_exclusion:forallb(excluded_entry other_invalidate_parent descent_callees)(functions guestAst)=true /\
excludes_site other_invalidate_parent descent_callees erase_loop=true.
Proof. vm_compute;split;reflexivity. Qed.
Example invalidate_origins:origins_checked exact_invalidate(immediate_mark exact_invalidate)no_origin /\
guest_sites dispatch_parent Qz1d.entry_call=[Seq invalidate_site kind_dispatch].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition pre_dispatch_path:=[seq_second;conditional_no;declaration_tail;seq_second].
Example invalidate_parent_route:unique_route pre_dispatch_path dispatch_parent erase_step(Seq invalidate_site kind_dispatch).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem invalidate_extent_from_rows {F}(start head st:state 64 F)node:
code start=guest_table ->reached Qz1d.entry_call start erase_loop head ->
(forall row,reached Qz1d.entry_call start erase_step row ->delete_row_operands row) ->
reached erase_loop head invalidate_site st ->has_word st(strlit "node")node ->w2n node+32<=scratchStart.
Proof.
intros C Loop Inputs Site Nn;pose proof(path_code _ _ C _ _ Loop) as Ch.
destruct invalidate_origins as((D & P) & Only).
destruct(reached_incoming _ _ _ D P erase_loop head st invalidate_site Ch eq_refl eq_refl Site eq_refl)
as(p & before & At & Edge & [Marked|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(excluded_reach _ _ (proj1 descent_callee_exclusion) erase_loop head p before Ch (proj2 descent_callee_exclusion) At) as No.
unfold other_invalidate_parent in No;rewrite Marked in No;destruct(dispatch_parent p) eqn:Which;[|discriminate No].
assert(Global:reached Qz1d.entry_call start p before) by(eapply reached_trans;[exact Loop|exact At]).
pose proof(reached_selected _ _ _ _ _ C Global Which) as I;rewrite Only in I;destruct I as[<-|[]].
assert(Same:st=before) by(inversion Edge;subst;reflexivity);subst st.
destruct(recover_route _ _ _ _ _ _ invalidate_parent_route C Global) as(row & Seen & Path).
destruct(Inputs row Seen) as(live & n & key & len & floor & N & Cut & Tree & _).
unfold has_word in Nn;rewrite(branch_local pre_dispatch_path erase_step _ (strlit "node") _ _ eq_refl Path),N in Nn;injection Nn as <-.
destruct Cut as[->|In];[vm_compute;discriminate|exact(proj1(Tree n In))].
Qed.
End Qz8b0.

Module Qz8b1.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz8a5 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz881 Qz30a.
Definition ext_dispatch_tail:=[conditional_no;conditional_yes;declaration_tail;declaration_tail;binding_tail;conditional_no].
Example ext_row_route:unique_route(dispatch_path++ext_dispatch_tail) extension_push_mark erase_step(allocating_push true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma checked_kind_yes {F}(s t:state 64 F) a b tag i:
has_word s(strlit "k")tag ->child_run(If(Cmp asm.Equal(Var Local(strlit "k"))(Const(n2w i)))a b)s a t ->a<>b ->
tag=n2w i /\t=s.
Proof.
intros K Edge Ne;assert(Q:eval s(Cmp asm.Equal(Var Local(strlit "k"))(Const(n2w i)))=Some(ValWord(if bool_decide(tag=n2w i) then n2w 1 else n2w 0))) by(cbn [eval];rewrite K;reflexivity).
inversion Edge;subst;split;[|reflexivity].
match goal with H:eval _ _=Some(ValWord ?w) |- _=>first[rewrite Q in H;injection H as <-|fail 1] end.
destruct(bool_decide(tag=n2w i)) eqn:D;[apply bool_decide_spec in D;exact D|congruence || (cbn in *;congruence)].
Qed.
Theorem extension_push_operands_from_row {F}(start st:state 64 F):mapped start ->
(forall s,reached Qz1d.entry_call start erase_step s ->delete_row_operands s) ->
reached Qz1d.entry_call start(allocating_push true)st ->push_record_inputs st true scratchStart.
Proof.
intros M Inputs At;destruct(recover_route _ _ _ _ _ _ ext_row_route (proj1 M) At) as(row & Seen & Path).
destruct(Inputs row Seen) as(live & node & key & len & floor & Node & Live & Closed & K & L & Slice & Ceiling).
destruct(cut_dispatch row st ext_dispatch_tail _ Path) as(d & Prefix & Tail).
destruct(live_dispatch_data row d live node key len floor (path_code _ _ (proj1 M) _ _ Seen) Node Live Closed Slice Prefix)
as(Member & Nonzero & Nd & Tag & TagMem & Tree & KeySlice & _ & Vars).
destruct Tail as(p & u & [= <-] & E1 & p2 & u2 & [= <-] & E2 & p3 & u3 & [= <-] & D1 & p4 & u4 & [= <-] & D2 & p5 & u5 & [= <-] & Bind & p6 & u6 & [= <-] & Cond & _ & <-).
destruct(checked_kind_else _ _ _ _ _ 1 Tag E1 ltac:(discriminate)) as(_ & ->).
destruct(checked_kind_yes _ _ _ _ _ 2 Tag E2 ltac:(discriminate)) as(IsExt & ->).
destruct(Tree node Member) as(_ & Ext & _);rewrite TagMem,IsExt in Ext;destruct(Ext eq_refl) as(Room & _).
assert(DispatchCode:code d=guest_table).
{ unfold dispatch_path in Prefix;destruct Prefix as(b & v1 & _ & P1 & b2 & v2 & _ & P2 & b3 & v3 & _ & P3 & b4 & v4 & _ & P4 & b5 & v5 & _ & P5 & _ & <-).
exact(child_code _ _ _ _ (child_code _ _ _ _ (child_code _ _ _ _ (child_code _ _ _ _ (child_code _ _ _ _ (path_code _ _ (proj1 M) _ _ Seen) P1) P2) P3) P4) P5). }
assert(Cu:code u4=guest_table) by(exact(child_code _ _ _ _ (child_code _ _ _ _ DispatchCode D1) D2)).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ delete_extension_route Cu Bind)
as(b & ls & rt & val & z & _ & _ & ->).
apply else_edge in Cond;[|discriminate];destruct Cond as(-> & _).
inversion D1;subst;inversion D2;subst.
repeat match goal with Sh:One=shape_of ?v |- _=>let w:=fresh "word" in
destruct(shaped_one v(eq_sym Sh)) as(w & ->);clear Sh end.
exists node;split;[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd|split;[exact Room|]].
do 2 eexists;unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
End Qz8b1.

Module Qz8b2.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz8a5 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Definition clear_cell off:=panLang.Store(increment(strlit "node")(n2w off))(Const(n2w 0)).
Definition clear_tail:=Seq(clear_cell 160)(Seq(clear_cell 168)collapse_delete_site).
Definition clear_mark (off:N)(p:prog 64):=match p with panLang.Store(Op asm.Add[Var Local k;Const n])(Const z)=>
bool_decide(k=strlit "node") &&bool_decide(n=n2w off) &&bool_decide(z=n2w 0)|_=>false end.
Definition clear_pair_mark(p:prog 64):=match p with Seq a (Seq b _) =>clear_mark 160 a &&clear_mark 168 b|_=>false end.
Definition clear_choice_path:=[conditional_no;conditional_no;conditional_yes;conditional_no].
Example clear_pair_route:unique_route(dispatch_path++clear_choice_path) clear_pair_mark erase_step clear_tail.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example clear_sites:unique_route [seq_first](clear_mark 160) clear_tail(clear_cell 160) /\
unique_route [seq_second;seq_first](clear_mark 168) clear_tail(clear_cell 168).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma if_locals_same {F}g a b(s t:state 64 F) p:child_run(If g a b)s p t ->s=t.
Proof. inversion 1;reflexivity. Qed.
Lemma clear_pair_node_room {F}(start s:state 64 F):code start=guest_table ->
(forall row,reached Qz1d.entry_call start erase_step row ->delete_row_operands row) ->
reached Qz1d.entry_call start clear_tail s ->exists node,has_word s(strlit "node")node /\w2n node+176<=scratchStart.
Proof.
intros C Inputs Site;destruct(recover_route _ _ _ _ _ _ clear_pair_route C Site) as(row & Seen & Path).
destruct(cut_dispatch row s clear_choice_path _ Path) as(d & Prefix & Tail).
destruct(Inputs row Seen) as(live & node & key & len & floor & Node & Live & Closed & K & L & Slice & Cap).
destruct(live_dispatch_data row d live node key len floor (path_code _ _ C _ _ Seen) Node Live Closed Slice Prefix)
as(Member & Nonzero & Nd & Tag & TagMem & Tree & _).
destruct Tail as(p & u & [= <-] & E1 & p2 & u2 & [= <-] & E2 & p3 & u3 & [= <-] & E3 & p4 & u4 & [= <-] & E4 & _ & <-).
destruct(checked_kind_else _ _ _ _ _ 1 Tag E1 ltac:(discriminate)) as(NotLeaf & ->).
destruct(checked_kind_else _ _ _ _ _ 2 Tag E2 ltac:(discriminate)) as(NotExt & ->).
apply if_locals_same in E3,E4;subst u3 u4.
destruct(Tree node Member) as(_ & _ & Branch);rewrite TagMem in Branch;destruct(Branch Nonzero NotLeaf NotExt) as(Room & _);exists node;auto.
Qed.
Theorem clear_sites_from_rows {F}(start s:state 64 F)off node:code start=guest_table ->
(forall row,reached Qz1d.entry_call start erase_step row ->delete_row_operands row) ->List.In off [160;168] ->
reached Qz1d.entry_call start(clear_cell off)s ->has_word s(strlit "node")node ->w2n node+176<=scratchStart.
Proof.
intros C Inputs [<-|[<-|[]]] Site Nn.
- destruct(recover_route _ _ _ _ _ _ (proj1 clear_sites) C Site) as(pre & At & p & u & [= <-] & Edge & _ & <-).
destruct(clear_pair_node_room start pre C Inputs At) as(n & N & Room);inversion Edge;subst;unfold has_word in Nn;rewrite N in Nn;now injection Nn as <-.
- destruct(recover_route _ _ _ _ _ _ (proj2 clear_sites) C Site) as(pre & At & p & u & [= <-] & E1 & p2 & u2 & [= <-] & E2 & _ & <-).
apply second_statement_edge in E1;[|discriminate];destruct(store_keeps_bindings _ _ _ _ E1) as(Loc & _).
destruct(clear_pair_node_room start pre C Inputs At) as(n & N & Room);inversion E2;subst;unfold has_word in Nn;rewrite Loc,N in Nn;now injection Nn as <-.
Qed.
End Qz8b2.

Module Qz8b3.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.
Import Qz8a7 Qz4d Qz96 Qz62b Qz51 Qz359 Qz3a3 Qz7e Qz1b Qz78 Qz18 Qz29f Qz7f Qz465 Qz884.
Import Qz8a9 Qz8a0 Qz60 Qzba Qz62c Qz387 Qzf Qz870 Qz8ab Qz8aa Qz869.
Lemma null_delete_row {F}(s t:state 64 F):has_word s(strlit "node")(n2w 0) ->evaluate(erase_step,s)=(None,t) ->
t=set_var(strlit "res")(ValWord(n2w 0))(set_var(strlit "go")(ValWord(n2w 0))s).
Proof.
intros Null Run;rewrite erase_reset_site in Run;destruct(seq_done _ _ _ _ Run) as(mid & Reset & Tail).
destruct(assignment_state _ _ _ _ Reset) as(v & [= <-] & ->).
unfold erase_tail in Tail;cbn [erase_step outer_step first_loop function_body guestFn__mpt_delete_node_body body] in Tail.
rewrite evaluate_eqn in Tail;cbn [evaluate_body eval] in Tail.
change(has_word (set_var(strlit "go")(ValWord(n2w 0))s)(strlit "node")(n2w 0)) in Null.
rewrite Null in Tail.
change(evaluate(Assign Local(strlit "res")(Const(n2w 0)),set_var(strlit "go")(ValWord(n2w 0))s)=(None,t)) in Tail.
destruct(assignment_state _ _ _ _ Tail) as(v & [= <-] & ->);reflexivity.
Qed.
End Qz8b3.

Module Qz8b4.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qz887 Qzba Qz31f Qz888.
Import Qz886 Qz8ae Qz8af Qz8a1 Qz8a5 Qz88b.
Definition active_delete {F}(s:state 64 F):=exists w,eval s descent_guard=Some(ValWord w) /\w<>n2w 0.
Definition row_continuation {F}(start:state 64 F):=forall s t,reached Qz1d.entry_call start erase_step s ->
delete_row_operands s ->evaluate(erase_step,s)=(None,t) ->active_delete t ->delete_row_operands t.
Theorem reached_active_delete_head {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
(forall st,reached Qz1d.entry_call start setter_body st ->setter_published_tree st) ->row_continuation start ->
reached Qz1d.entry_call start erase_loop s ->active_delete s ->delete_row_operands s.
Proof.
intros M Base Trees Step Site;remember(clock start-clock s) as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH] using(well_founded_induction N.lt_wf_0);intros s Site -> Active.
destruct erase_loop_origins as((D & P) & Sites & Route).
destruct(reached_incoming _ _ _ D P Qz1d.entry_call start s erase_loop (proj1 M) eq_refl eq_refl Site eq_refl)
as(p & before & At & Edge & [Marked|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ (proj1 M) At Marked) as Member;rewrite Sites in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before) by(inversion Edge;subst;reflexivity);subst s.
destruct(recover_route _ _ _ _ _ _ Route (proj1 M) At) as(en & Entry & Path).
destruct(reached_delete_live_root start en M Base Trees Entry) as(node & live & Nd & Closed & Valid).
destruct(reached_delete_entry_key start en M Base Entry) as(key & len & floor & K & L & Lv & Slice & Cap).
destruct Path as(p & u & [= <-] & E1 & p2 & u2 & [= <-] & E2 & p3 & u3 & [= <-] & E3 & _ & <-).
inversion E1;subst;inversion E2;subst;inversion E3;subst.
exists live,node,key,len,floor;split;[exact Nd|split;[exact Valid|split;[exact Closed|split;[exact K|split;[exact L|exact(conj Slice Cap)]]]]].
- inversion Edge;subst.
assert(Run:evaluate(erase_step,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _ (no_continue_checked erase_step eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run) as Drop;change(clock s<=clock before-1) in Drop.
pose proof(path_clock_bound _ _ _ _ At) as Time.
assert(Old:active_delete before) by(exists w;auto).
pose proof(IH (clock start-clock before) ltac:(lia) before At eq_refl Old) as Ready.
assert(Row:reached Qz1d.entry_call start erase_step(dec_clock before)) by(eapply reached_child;[exact At|apply while_body_run with(w:=w);assumption]).
exact(Step _ _ Row Ready Run Active).
Qed.
Theorem reached_delete_row_operands {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
(forall st,reached Qz1d.entry_call start setter_body st ->setter_published_tree st) ->row_continuation start ->
reached Qz1d.entry_call start erase_step s ->delete_row_operands s.
Proof.
intros M B Trees Step At;destruct(recover_sole_parent _ _ _ _ _ (proj1 reached_branch_path)(proj1 M) At eq_refl) as(head & Site & Edge).
inversion Edge;subst;apply(reached_active_delete_head start head M B Trees Step Site);exists w;auto.
Qed.
End Qz8b4.

Module Qz8b5.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Theorem live_rows_supply_descent {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
(forall s,reached Qz1d.entry_call start erase_step s ->delete_row_operands s) ->delete_body_site_bounds start.
Proof.
intros M B Rows body At;destruct(entered_delete_descent _ _ body At) as(Visit & _).
split;[intros ext s Push;assert(G:reached Qz1d.entry_call start(allocating_push ext)s) by(eapply reached_trans;[exact Visit|exact Push]);
destruct ext;[exact(extension_push_operands_from_row start s M Rows G)|exact(branch_push_operands_from_row start s M B Rows G)]|split].
- intros s n Inv Node;exact(invalidate_extent_from_rows start (delete_start body) s n (proj1 M) Visit Rows Inv Node).
- intros off s n Member Seen Node;apply(clear_sites_from_rows start s off n (proj1 M) Rows Member);[eapply reached_trans;[exact Visit|exact Seen]|exact Node].
Qed.
End Qz8b5.

Module Qz8b6.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Definition selected_delete_edge {F}(ext:bool)(s:state 64 F)(node:word 64):Prop:=
let tag:=theWord(memory s node) in if ext then
(exists seg sl,has_word s(strlit "seg")seg /\has_word s(strlit "sl")sl) /\tag=n2w 2
else (exists idx,has_word s(strlit "idx")idx /\w2n idx<16) /\tag<>n2w 0 /\tag<>n2w 1 /\tag<>n2w 2.
Theorem push_supplies_next_row {F} ext(s t:state 64 F) live node key len floor parent:
code s=guest_table ->guest_arenas s ->has_word s top_key parent ->
has_word s(strlit "node")node ->live node ->delete_nodes_closed(memory s)live ->
has_word s(strlit "key")key ->has_word s(strlit "klen")len ->nibble_slice s key len floor ->
floor<=scratchStart ->selected_delete_edge ext s node ->evaluate(allocating_push ext,s)=(None,t) ->
delete_row_operands t.
Proof.
intros C (hp & fp & sp & (_ & Fp & Sp) & _ & _ & Low & Order & _) Top Nd Member Closed K L Slice Cap Select Run.
assert(Fields:Qz37e.push_locals s ext).
{ split;[now exists node|destruct ext;cbn in Select|-*;[exact(proj1 Select)|destruct Select as((i & Ix & _) & _);now exists i]]. }
pose proof(delete_push_frames_key ext s t fp sp parent key len floor C Sp Fp Order Top Fields Run ltac:(lia) Slice) as KeyFrame.
assert(Post:delete_nodes_closed(memory t)live /\ exists child,has_word t(strlit "node")child /\live_child live child).
{ destruct ext.
- destruct Select as((seg & sl & Seg & Sl) & Tag).
exact(closed_ext_push s t live node seg sl parent sp fp C Sp Fp (conj Low Order) Top Nd Seg Sl Closed Member Tag Run).
- destruct Select as((idx & Ix & Strict) & N0 & N1 & N2).
exact(closed_branch_push s t live node idx parent sp fp C Sp Fp (conj Low Order) Top Nd Ix Strict Closed Member N0 N1 N2 Run). }
destruct Post as(Tree & child & Child & Valid);exists live,child,key,len,floor;repeat first [exact Child|exact Valid|exact Tree|exact KeyFrame|exact Cap|split].
- unfold has_word;rewrite(framed_sound (strlit "key")(allocating_push ext) ltac:(destruct ext;reflexivity) s t None Run I);exact K.
- unfold has_word;rewrite(framed_sound (strlit "klen")(allocating_push ext) ltac:(destruct ext;reflexivity) s t None Run I);exact L.
Qed.
End Qz8b6.

Module Qz8b7.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz3c3 Qz8b1.
Theorem reached_delete_top_shape {F}(start s:state 64 F):mapped start ->
reached Qz1d.entry_call start erase_loop s ->slot_shape s top_key=Some One.
Proof.
intros M Site;remember(clock start-clock s) as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH] using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct erase_loop_origins as((D & P) & Sites & Route).
destruct(reached_incoming _ _ _ D P Qz1d.entry_call start s erase_loop (proj1 M) eq_refl eq_refl Site eq_refl)
as(p & before & At & Edge & [Marked|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ (proj1 M) At Marked) as Member;rewrite Sites in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before) by(inversion Edge;subst;reflexivity);subst s.
destruct(recover_route _ _ _ _ _ _ Route (proj1 M) At) as(en & Entry & Path).
destruct Path as(p & u & [= <-] & E1 & p2 & u2 & [= <-] & E2 & p3 & u3 & [= <-] & E3 & _ & <-).
inversion E1;subst;inversion E2;subst;inversion E3;subst.
unfold slot_shape;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some(shape_of val)=Some One);f_equal;symmetry;assumption.
- inversion Edge;subst.
assert(Run:evaluate(erase_step,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _ (no_continue_checked erase_step eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run) as Drop;change(clock s<=clock before-1) in Drop.
pose proof(path_clock_bound _ _ _ _ At) as Time.
rewrite(shape_checked_sound top_key erase_step eq_refl _ _ None Run I).
exact(IH (clock start-clock before) ltac:(lia) before At eq_refl).
Qed.
Theorem reached_row_top {F}(start s:state 64 F):mapped start ->
reached Qz1d.entry_call start erase_step s ->exists w,has_word s top_key w.
Proof.
intros M At;destruct(recover_sole_parent _ _ _ _ _ (proj1 reached_branch_path)(proj1 M) At eq_refl) as(head & Site & Edge).
pose proof(reached_delete_top_shape start head M Site) as S;inversion Edge;subst;unfold slot_shape in S.
destruct(FLOOKUP(locals head)top_key) as[v|] eqn:L;[|discriminate];injection S as Sh.
destruct(shaped_one v Sh) as[parent ->];exists parent;exact L.
Qed.
End Qz8b7.

Module Qz8b8.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz7f Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz196 Qz195 Qz191 Qz51.
Import Qz46c.
Import Qz4be Qz3e.
Import Qz4bf.
Fixpoint conditional_slot_route (key:mlstring) ds (p:prog 64):bool:=match ds,p with
|[],_=>true|seq_second::rest,Seq a b=>framed key a &&conditional_slot_route key rest b
|declaration_tail::rest,Dec k _ _ b|binding_tail::rest,DecCall k _ _ _ b=>negb(bool_decide(key=k)) &&conditional_slot_route key rest b
|conditional_yes::rest,If _ a _=>conditional_slot_route key rest a
|conditional_no::rest,If _ _ b=>conditional_slot_route key rest b
|_,_=>false end.
Theorem conditional_lexical_slot {F} ds mark p goal key(s t:state 64 F):unique_route ds mark p goal ->
conditional_slot_route key ds p=true ->code s=guest_table ->follows_route ds p s goal t ->
FLOOKUP(locals t) key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Unique Frame C Path.
- destruct Path as(_ & <-);reflexivity.
- destruct Path as(b & u & Child & Edge & Steps).
assert(Tail:unique_route rest mark b goal) by(cbn [unique_route] in Unique;rewrite Child in Unique;exact(proj2 Unique)).
assert(Cu:code u=guest_table) by(exact(child_code _ _ _ _ C Edge)).
destruct d,p;try discriminate Frame;injection Child as <-;first [apply andb_true_iff in Frame as(Safe & Next)|rename Frame into Next];
rewrite(IH _ _ Tail Next Cu Steps).
+ inversion Edge;subst;[reflexivity|];eapply(framed_sound _ _ Safe);[eassumption|exact Logic.I].
+ inversion Edge;subst;reflexivity.
+ inversion Edge;subst;reflexivity.
+ inversion Edge;subst;cbn [set_var set_locals locals];apply slot_update_unequal;exact Safe.
+ destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ Unique C Edge) as(pc & ls & rt & val & z & _ & _ & ->).
cbn [set_var set_locals locals];apply slot_update_unequal;exact Safe.
Qed.
End Qz8b8.

Module Qz8b9.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz3c3 Qz8b1.
Import Qz8b7 Qz8b8 Qz881.
Definition push_route ext:=if ext:bool then dispatch_path++ext_dispatch_tail else branch_route++[declaration_tail].
Definition push_mark ext:=if ext:bool then extension_push_mark else
(fun p=>match p with DecCall k _ f _ _=>bool_decide(k=strlit "fr2") &&bool_decide(f=strlit "scratch_alloc")|_=>false end).
Lemma installed_push_route ext:unique_route(push_route ext)(push_mark ext)erase_step(allocating_push ext).
Proof. destruct ext;vm_compute;repeat split;reflexivity. Qed.
Theorem reached_push_top {F}(start s:state 64 F) ext:mapped start ->
reached Qz1d.entry_call start(allocating_push ext)s ->exists parent,has_word s top_key parent.
Proof.
intros M At;destruct(recover_route _ _ _ _ _ _ (installed_push_route ext) (proj1 M) At) as(row & Seen & Path).
destruct(reached_row_top start row M Seen) as(parent & Word);exists parent;unfold has_word.
rewrite(conditional_lexical_slot _ _ _ _ top_key _ _ (installed_push_route ext) ltac:(destruct ext;reflexivity)
(path_code _ _ (proj1 M) _ _ Seen) Path);exact Word.
Qed.
End Qz8b9.

Module Qz8ba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Local Opaque evaluate.
Import Qz387 Qz8c Qz249.
Import Ast.
Import Qzd7 Qze6 Qz3b6.
Import lemmas.
Import Qz3e.
Import alist.
Import panProps.
Import Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Import asm.
Import Qz3b7 Qz7f Qz4c Qze5 Qza4.
Import Qz3b8 Qz3b9.
Import Qz123 Qz1b Qz7 Qz77 Qz31 Qz29f Qz3ae Qz51 Qz33d.
Import Qz64 Qz46.
Import Qzca Qz3bc Qz75 Qz3bb.
Import Parameters.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Local Opaque guest_table.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Local Opaque guest_table.
Import Qz3c7 ProtectedGlobal Qz3c8 Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz319 Qz31a.
Import Qz1a3 Qz43d Qz43e Qz440 Qz441 Qz346 Qz327 Qz323 Qz2f7 Qz2f9 Qz2f6 Qz2f5.
Import Qz442 Qz443 Qz447 Qz444 Qz31c Qz43c.
Import Qz19d Qz1c5 Qz1c6.
Import Qz611 Qz60f Qz5ef Qz5f2.
Import Qz62f Qz887 Qz865 Qz869.
Import Qz37e.
Definition delete_allocation_site(p:prog 64):=match p with DecCall k _ f _ _=>
(bool_decide(k=strlit "fr") ||bool_decide(k=strlit "fr2")) &&bool_decide(f=strlit "scratch_alloc")|_=>false end.
Example delete_push_excludes_writers:forallb(excluded_entry delete_allocation_site arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example delete_push_excludes_initializers:forallb(excluded_entry delete_allocation_site init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem delete_push_arena_observer {F}(s u:state 64 F) p lower:
mapped s ->base_addr s=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call s lower ->
saved_pair_words Qz1d.entry_call s lower ->
delete_allocation_site p=true ->reached Qz1d.entry_call s p u ->lower<=clock u ->guest_arenas u.
Proof.
apply(paired_source_arena delete_allocation_site s u p lower delete_push_excludes_writers delete_push_excludes_initializers).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;destruct tail;reflexivity.
Qed.
Theorem reached_delete_push_arenas {F}(start s:state 64 F) ext:mapped start ->base_addr start=n2w sourceBase ->
checked_live_saved_pairs start ->reached Qz1d.entry_call start(allocating_push ext)s ->guest_arenas s.
Proof.
intros M B Sites At;destruct(checked_pair_order _ M B (live_saved_pairs_sound _ (proj1 M) Sites)) as(Standalone & Pairs).
apply(delete_push_arena_observer start s (allocating_push ext) 0 M B Standalone Pairs);[destruct ext;reflexivity|exact At|apply N.le_0_l].
Qed.
End Qz8ba.

Module Qz8bb.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz3c3 Qz8b1.
Import Qz8b7 Qz8b8 Qz881.
Import Qz8b9.
Fixpoint lexical_paths (mark:prog 64->bool)(p:prog 64):list(list lexical_edge):=
(if mark p then [[]] else []) ++
match p with
|Seq a b=>List.map(cons seq_first)(lexical_paths mark a)++List.map(cons seq_second)(lexical_paths mark b)
|If _ a b=>List.map(cons conditional_yes)(lexical_paths mark a)++List.map(cons conditional_no)(lexical_paths mark b)
|Dec _ _ _ b=>List.map(cons declaration_tail)(lexical_paths mark b)
|DecCall _ _ _ _ b=>List.map(cons binding_tail)(lexical_paths mark b)
|_=>[] end.
Lemma followed_lexical_path {F} ds mark p(s:state 64 F)q t:
mark q=true ->follows_route ds p s q t ->List.In ds(lexical_paths mark p).
Proof.
revert p s;induction ds as[|d ds IH];intros p s Mark Path.
- destruct Path as[-> _];destruct q;cbn [lexical_paths];rewrite Mark;left;reflexivity.
- destruct Path as(b & u & Child & _ & Next);specialize(IH b u Mark Next).
destruct d,p;try discriminate Child;injection Child as <-;cbn [lexical_paths];apply List.in_or_app;right;
first[apply List.in_map;exact IH|apply List.in_or_app;first[left;apply List.in_map;exact IH|right;apply List.in_map;exact IH]].
Qed.
Theorem followed_push_path {F} ds ext (row st:state 64 F):
follows_route ds erase_step row(allocating_push ext)st ->ds=push_route ext.
Proof.
intro Path;pose proof(followed_lexical_path ds (push_mark ext) erase_step row (allocating_push ext) st ltac:(destruct ext;reflexivity) Path) as In.
assert(Only:lexical_paths(push_mark ext)erase_step=[push_route ext]) by(destruct ext;vm_compute;reflexivity).
rewrite Only in In;destruct In as[<-|[]];reflexivity.
Qed.
End Qz8bb.

Module Qz8bc.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz1a3 Qz8a1 Qz886.
Import Qz18 Qz78 Qz95 Qz8b4 Qz8a8.
Definition pushes_return_rows {F} p(s:state 64 F):=forall ds ext st u,
follows_route ds p s(allocating_push ext)st ->evaluate(allocating_push ext,st)=(None,u) ->delete_row_operands u.
Definition row_exit {F}(t:state 64 F):=inactive(strlit "go")t \/delete_row_operands t.
Definition tail_exit {F} p:=forall(s t:state 64 F),inactive(strlit "go")s ->pushes_return_rows p s ->evaluate(p,s)=(None,t) ->row_exit t.
Lemma under_route {F} d p(s:state 64 F)b u:descend d p=Some b ->child_run p s b u ->pushes_return_rows p s ->pushes_return_rows b u.
Proof. intros H E P ds ext st last Path Run;apply(P (d::ds) ext st last);[exists b,u;auto|exact Run]. Qed.
Lemma exit_framed {F} p:Qz3e.framed(strlit "go")p=true ->@tail_exit F p.
Proof. intros H s t Z _ E;left;unfold inactive,has_word;rewrite(framed_sound _ _ H _ _ _ E I);exact Z. Qed.
Lemma exit_push {F} ext:@tail_exit F(allocating_push ext).
Proof. intros s t _ Post E;right;apply(Post [] ext s t);[split;reflexivity|exact E]. Qed.
Lemma exit_seq {F} a b:Qz3e.framed(strlit "go")a=true ->@tail_exit F b ->@tail_exit F(Seq a b).
Proof.
intros H Next s t Z Post E;destruct(seq_done _ _ _ _ E) as(u & A & B).
apply(Next u t);[unfold inactive,has_word;rewrite(framed_sound _ _ H _ _ _ A I);exact Z|
eapply(under_route seq_second (Seq a b) s b u);[reflexivity|apply seq_right_run,A|exact Post]|exact B].
Qed.
Lemma exit_if {F} g a b:@tail_exit F a ->@tail_exit F b ->@tail_exit F(If g a b).
Proof.
intros A B s t Z Post E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as [[[w]| |]|] eqn:G;try discriminate.
pose proof(branch_run g a b s w G) as Edge;destruct(negb _).
- exact(A s t Z (under_route conditional_yes (If g a b) s a s eq_refl Edge Post) E).
- exact(B s t Z (under_route conditional_no (If g a b) s b s eq_refl Edge Post) E).
Qed.
Definition row_binder (k:mlstring):=k<>strlit "go" /\k<>strlit "node" /\k<>strlit "key" /\k<>strlit "klen".
Lemma exit_leave {F} (s t:state 64 F) k:row_binder k ->row_exit t ->row_exit(leave_local s t k).
Proof.
intros(G & Nn & K & L)[Z|(live & n & key & len & floor & N & Live & Tree & Key & Len & Slice & Cap)].
- left;apply leave_word;assumption.
- right;exists live,n,key,len,floor;split;[now apply leave_word|split;[exact Live|split;[exact Tree|split;[now apply leave_word|split;[now apply leave_word|exact(conj Slice Cap)]]]]].
Qed.
Lemma exit_decl {F} k sh e q:row_binder k ->@tail_exit F q ->@tail_exit F(Dec k sh e q).
Proof.
intros Bind Next s t Z Post E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e) as[v|] eqn:V;[|discriminate].
destruct(bool_decide _) eqn:S;[apply bool_decide_spec in S|discriminate];destruct(evaluate(q,_)) as[r u] eqn:R;injection E as -> <-.
apply exit_leave;[exact Bind|eapply Next;[| |exact R]].
- unfold inactive,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[exfalso;apply(proj1 Bind);congruence|exact Z].
- eapply(under_route declaration_tail (Dec k sh e q) s q _);[reflexivity|apply dec_run;eassumption|exact Post].
Qed.
Lemma exit_binding {F} k sh f args q:row_binder k ->@tail_exit F q ->@tail_exit F(DecCall k sh f args q).
Proof.
intros Bind Next s t Z Post E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate].
destruct(lookup_code _ _ _) as[[b [ls rt]]|] eqn:L;[|discriminate].
destruct(clock s=?0) eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as[[r|] z] eqn:Call;[destruct r|];try discriminate E.
destruct(_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_)) as[r last] eqn:Body;injection E as -> <-.
assert(Enter:Qz7e.entry_call s f args b ls rt) by(exists vs;auto).
apply exit_leave;[exact Bind|eapply Next;[| |exact Body]].
- unfold inactive,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[exfalso;apply(proj1 Bind);congruence|exact Z].
- eapply(under_route binding_tail (DecCall k sh f args q) s q _);[reflexivity|eapply continuation_run;eassumption|exact Post].
Qed.
Theorem installed_erase_tail_exit {F}:@tail_exit F erase_tail.
Proof.
unfold erase_tail,erase_step,outer_step;cbn [first_loop function_body guestFn__mpt_delete_node_body body].
repeat first [apply exit_framed;reflexivity|exact(exit_push true)|exact(exit_push false)|apply exit_seq;[reflexivity|]|
apply exit_if|apply exit_decl;[repeat split;discriminate|]|apply exit_binding;[repeat split;discriminate|]].
Qed.
Theorem active_erase_returns_row {F}(s t:state 64 F):pushes_return_rows erase_step s ->
evaluate(erase_step,s)=(None,t) ->active_delete t ->delete_row_operands t.
Proof.
intros Post E Active;rewrite erase_reset_site in E,Post;destruct(seq_done _ _ _ _ E) as(u & Reset & Tail).
assert(Sub:pushes_return_rows erase_tail u) by(eapply(under_route seq_second (Seq (Assign Local (strlit "go") (Const(n2w 0))) erase_tail) s erase_tail u);[reflexivity|apply seq_right_run,Reset|exact Post]).
rewrite evaluate_eqn in Reset;cbn [evaluate_body eval] in Reset;destruct(is_valid_value _ _ _ _);[injection Reset as <-|discriminate].
assert(Z:inactive(strlit "go")(set_var(strlit "go")(ValWord(n2w 0))s)) by(unfold inactive,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(installed_erase_tail_exit _ t Z Sub Tail) as[Stop|Done];[|exact Done].
destruct Active as(w & Test & NZ);unfold inactive,has_word in Stop;cbn [descent_guard run_guard eval] in Test;rewrite Stop in Test;injection Test as <-;exfalso;apply NZ;reflexivity.
Qed.
End Qz8bc.

Module Qz8bd.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8b6 Qz8b9 Qz8ba.
Lemma lexical_reached {F} ds p(s:state 64 F)q t root start:
reached root start p s ->follows_route ds p s q t ->reached root start q t.
Proof.
revert p s;induction ds as[|d rest IH];intros p s R Path;[destruct Path as[<- <-];exact R|].
destruct Path as(b & u & _ & Edge & Tail);eapply IH;[eapply reached_child;[exact R|exact Edge]|exact Tail].
Qed.
Theorem branch_push_transfer {F}(start row st t:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
checked_live_saved_pairs start ->reached Qz1d.entry_call start erase_step row ->delete_row_operands row ->
follows_route(push_route false)erase_step row(allocating_push false)st ->evaluate(allocating_push false,st)=(None,t) ->delete_row_operands t.
Proof.
intros M B Pairs Seen (live & node & key & len & floor & Node & Live & Closed & K & L & Slice & Ceiling) Path Run.
pose proof(lexical_reached _ _ _ _ _ _ _ Seen Path) as At.
destruct(reached_push_top start st false M At) as(parent & Top).
pose proof(reached_delete_push_arenas start st false M B Pairs At) as Arenas.
destruct(cut_dispatch row st [conditional_no;conditional_no;conditional_no;declaration_tail] _ Path) as(d & Prefix & Tail).
destruct(live_dispatch_data row d live node key len floor (path_code _ _ (proj1 M) _ _ Seen) Node Live Closed Slice Prefix)
as(Member & Nonzero & Nd & Tag & TagMem & Tree & KeySlice & _ & Vars).
destruct Tail as(p & u & [= <-] & E1 & p2 & u2 & [= <-] & E2 & p3 & u3 & [= <-] & E3 & p4 & u4 & [= <-] & Decl & _ & <-).
destruct(checked_kind_else _ _ _ _ _ 1 Tag E1 ltac:(discriminate)) as(NotLeaf & ->).
destruct(checked_kind_else _ _ _ _ _ 2 Tag E2 ltac:(discriminate)) as(NotExt & ->).
apply else_edge in E3 as Same;[|discriminate];destruct Same as(-> & _).
assert(Site:reached Qz1d.entry_call start delete_index_binding d).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply lexical_reached;[exact Seen|exact Prefix]|exact E1]|exact E2]|exact E3]. }
destruct(reached_delete_branch_cursor start d M B Site) as(k & n & lv & Ks & Ls & Level & Strict).
pose proof(Vars (strlit "key") key ltac:(discriminate) ltac:(discriminate) K) as Key;pose proof(Vars (strlit "klen") len ltac:(discriminate) ltac:(discriminate) L) as Len.
unfold has_word in Ks,Ls;rewrite Key in Ks;injection Ks as <-;rewrite Len in Ls;injection Ls as <-.
destruct(Tree node Member) as(_ & _ & Br);rewrite TagMem in Br;destruct(Br Nonzero NotLeaf NotExt) as(Room & _).
inversion Decl;subst.
match goal with H:eval _ _=Some ?v |- _=>destruct(branch_inputs_from_key _ key lv (w2n len) node scratchStart v Key Level Nd (proj2 KeySlice) Strict Room H) as(_ & _ & _ & idx & Ix & Small) end.
eapply(push_supplies_next_row false _ t live node key len floor parent);[exact(path_code _ _ (proj1 M) _ _ At)|exact Arenas|exact Top| |exact Member|exact Tree| | |exact KeySlice|exact Ceiling| |exact Run].
- unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd.
- unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key.
- unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len.
- split;[exists idx;exact(conj Ix Small)|change(theWord(memory d node)<>n2w 0 /\theWord(memory d node)<>n2w 1 /\theWord(memory d node)<>n2w 2);rewrite TagMem;auto].
Qed.
End Qz8bd.

Module Qz8be.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8b6 Qz8b9 Qz8ba.
Import Qz8bd Qz895 Qz30a Qz881.
Theorem extension_push_transfer {F}(start row st t:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
checked_live_saved_pairs start ->reached Qz1d.entry_call start erase_step row ->delete_row_operands row ->
follows_route(push_route true)erase_step row(allocating_push true)st ->evaluate(allocating_push true,st)=(None,t) ->delete_row_operands t.
Proof.
intros M B Pairs Seen (live & node & key & len & floor & Node & Live & Closed & K & L & Slice & Ceiling) Path Run.
pose proof(lexical_reached _ _ _ _ _ _ _ Seen Path) as At.
destruct(reached_push_top start st true M At) as(parent & Top).
pose proof(reached_delete_push_arenas start st true M B Pairs At) as Arenas.
destruct(cut_dispatch row st ext_dispatch_tail _ Path) as(d & Prefix & Tail).
destruct(live_dispatch_data row d live node key len floor (path_code _ _ (proj1 M) _ _ Seen) Node Live Closed Slice Prefix)
as(Member & Nonzero & Nd & Tag & TagMem & Tree & KeySlice & _ & Vars).
destruct Tail as(p & u & [= <-] & E1 & p2 & u2 & [= <-] & E2 & p3 & u3 & [= <-] & D1 & p4 & u4 & [= <-] & D2 & p5 & u5 & [= <-] & Bind & p6 & u6 & [= <-] & Cond & _ & <-).
destruct(checked_kind_else _ _ _ _ _ 1 Tag E1 ltac:(discriminate)) as(_ & ->).
destruct(checked_kind_yes _ _ _ _ _ 2 Tag E2 ltac:(discriminate)) as(IsExt & ->).
destruct(Tree node Member) as(_ & Ext & _);rewrite TagMem,IsExt in Ext;destruct(Ext eq_refl) as(Room & _).
assert(DispatchCode:code d=guest_table).
{ unfold dispatch_path in Prefix;destruct Prefix as(b & v1 & _ & P1 & b2 & v2 & _ & P2 & b3 & v3 & _ & P3 & b4 & v4 & _ & P4 & b5 & v5 & _ & P5 & _ & <-).
exact(child_code _ _ _ _ (child_code _ _ _ _ (child_code _ _ _ _ (child_code _ _ _ _ (child_code _ _ _ _ (path_code _ _ (proj1 M) _ _ Seen) P1) P2) P3) P4) P5). }
assert(Cu:code u4=guest_table) by(exact(child_code _ _ _ _ (child_code _ _ _ _ DispatchCode D1) D2)).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ delete_extension_route Cu Bind)
as(b & ls & rt & val & z & (vs & Args & Look & Ticks) & Call & ->).
rewrite Cu in Look.
pose proof(erase_reads_sound (strlit "common_prefix_length") eq_refl vs b ls rt Look (set_locals ls(dec_clock u4)) z _ Cu Call) as Obs.
assert(Memory:memory z=memory u4) by(exact(f_equal fst Obs)).
assert(Slice4:nibble_slice u4 key len floor) by(inversion D1;subst;inversion D2;subst;exact KeySlice).
pose proof(frame_key_slice (set_locals ls(dec_clock u4)) z b _ key len floor (fun _=>False) Call Slice4
ltac:(intros a _;rewrite Memory;reflexivity) ltac:(intros a _ Bad;exact Bad)) as SliceZ.
pose proof(Vars (strlit "key") key ltac:(discriminate) ltac:(discriminate) K) as Key.
pose proof(Vars (strlit "klen") len ltac:(discriminate) ltac:(discriminate) L) as Len.
apply else_edge in Cond;[|discriminate];destruct Cond as(-> & _).
inversion D1;subst;inversion D2;subst.
repeat match goal with Sh:One=shape_of ?v |- _=>let w:=fresh "word" in
destruct(shaped_one v(eq_sym Sh)) as(w & ->);clear Sh end.
eapply(push_supplies_next_row true _ t live node key len floor parent);[exact(path_code _ _ (proj1 M) _ _ At)|exact Arenas|exact Top| |exact Member| | | |exact SliceZ|exact Ceiling| |exact Run].
- unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd.
- change(delete_nodes_closed(memory z)live);rewrite Memory;exact Tree.
- unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key.
- unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Len.
- split;[do 2 eexists;unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity|change(theWord(memory z node)=n2w 2);rewrite Memory;exact(eq_trans TagMem IsExt)].
Qed.
End Qz8be.

Module Qz8bf.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz1a3 Qz8a1 Qz886.
Import Qz8b6 Qz8b9 Qz8ba.
Import Qz8b4 Qz8bb Qz8bc Qz8be Qz8bd.
Theorem reached_row_continuation {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
checked_live_saved_pairs start ->row_continuation start.
Proof.
intros M Base Pairs row t Seen Inputs Run On;eapply(active_erase_returns_row row t);[|exact Run|exact On].
intros ds ext st u Path Push;pose proof(followed_push_path ds ext row st Path) as ->.
destruct ext;[exact(extension_push_transfer start row st u M Base Pairs Seen Inputs Path Push)|
exact(branch_push_transfer start row st u M Base Pairs Seen Inputs Path Push)].
Qed.
Theorem published_trees_supply_rows {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
checked_live_saved_pairs start ->(forall s,reached Qz1d.entry_call start setter_body s ->setter_published_tree s) ->
forall row,reached Qz1d.entry_call start erase_step row ->delete_row_operands row.
Proof.
intros M B Pairs Trees row At;exact(reached_delete_row_operands start row M B Trees (reached_row_continuation start M B Pairs) At).
Qed.
End Qz8bf.

Module Qz8c0.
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
Import alignment.
Import Qz3 Qz5 Qz162 Qz4b Qz400 Qz2a0 Qz17.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz88e Qz2a5 Qz7.
Import list.
Import Qz88f Qz7e Qz2f5 Qz435 Qz2f4 Qz5dc Qz5da Qz31a Qz31b Qz319 Qz40a Qz316 Qz1ad Qz31f Qz1a2 ProtectedGlobal Qz2b7 Qz191 Qz8c.
Import extra.
Import Parameters.
Import Qz890 Qz434 Qz432 Qz72 Qz5f Qz433 Qz431 Qz1d Qz7 Qza Qz1a2.
Import Qz891 Qz88b Qz436 Qz400.
Import Qz78e Qz89f Qz317 Qz31b.
Definition trie_allocation(p:prog 64):=match p with DecCall k _ f _ _=>
(bool_decide(k=strlit "m") ||bool_decide(k=strlit "nd")) &&bool_decide(f=strlit "alloc")|_=>false end.
Example trie_allocation_checks:
List.forallb(excluded_entry trie_allocation before_database_calls)(functions guestAst)=true /\
List.forallb(excluded_entry trie_allocation writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma before_trie_allocation {F} a b(s u:state 64 F)p:code s=guest_table ->excludes_site trie_allocation before_database_calls a=true ->
trie_allocation p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C A Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Rest)];[discriminate|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 trie_allocation_checks) _ _ _ _ C A Rest);congruence|eauto].
Qed.
Theorem trie_allocation_workspace {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->trie_allocation p=true ->reached Qz1d.entry_call start p u ->
exists out,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ allocated_through(key_workspace_end out)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry p u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_trie_allocation first_initializer _ entry u p (proj1 M0) eq_refl Mark Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_trie_allocation sha_start _ a u p (proj1 Ma) eq_refl Mark T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_trie_allocation sponge_start _ b u p (proj1 Mb) eq_refl Mark T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_trie_allocation mpt_ssz_start _ c u p (proj1 Mc) eq_refl Mark T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_trie_allocation mpt_start _ d u p (proj1 Md) eq_refl Mark T4) as(e & Mpt & T5).
assert(Arenas:forall ph (x y:state 64 F),arena_check checkpoint_env ph=true ->mapped x ->guest_arenas x ->evaluate(ph,x)=(None,y) ->guest_arenas y).
{ intros ph x y Q Map A Run;exact(arena_check_sound _ checkpoint_env_sound ph Q x y None Map A Run Logic.I). }
pose proof(Arenas sha_start a b ltac:(vm_compute;reflexivity) Ma Aa Sha) as Ab.
pose proof(Arenas sponge_start b c ltac:(vm_compute;reflexivity) Mb Ab Sponge) as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity) Mc Ac SSZ) as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
destruct(runtime_mpt_scratch d e hp (proj1 Md) Ptr Hi Mpt) as(out & _ & Stable).
destruct(Stable trie_allocation (proj2 trie_allocation_checks) p u T5 Mark) as(Val & Span).
assert(Floor:allocated_through(w2n sponge_frontier)(globals u)).
{ destruct permanent_sponge_checks as(Closed & Early & Marks & Pure).
refine(runtime_heap_floor after_sponge_startup c (w2n sponge_frontier) (proj1 Mc) _ trie_allocation (proj2 trie_allocation_checks)
Marks Pure (post_sponge_cursor entry a b c M0 Base Mem Sha Sponge) p u T3 Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 Mc) Early Visit) as Ex.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Ex. }
exists out;split;[|split;[exact Val|]];cycle 1.
- destruct Span as(h & H & Low & HighBound);destruct Floor as(h2 & H2 & Low2 & _);rewrite H in H2;injection H2 as <-.
exists h;split;[exact H|unfold key_workspace_end;lia].
-
unfold startup_mpt_state;cbn [List.fold_left];fold entry;rewrite Mem;cbn [snd];rewrite Sha;cbn [snd];rewrite Sponge;cbn [snd];rewrite SSZ;cbn [snd];rewrite Mpt;cbn [snd].
destruct mpt_scratch_checks as(Closed & Safe & _).
rewrite <-(proj2(reached_keeps_key _ _ Closed _ _ _ _ (proj1(mapped_preserved _ _ _ _ Mpt Md)) Safe T5));exact Val.
Qed.
End Qz8c0.

Module Qz8c1.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Definition published_handle_at {F}(s:state 64 F)(handle:word 64):=exists hp root sec live out,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
w2n handle+16<=w2n hp /\key_workspace_end out<=w2n handle /\(forall n,live n ->key_workspace_end out<=w2n n) /\
holds(trie_handle handle root sec)(memory s) /\delete_nodes_below(w2n hp)(memory s)live /\live_child live root.
Lemma handle_at_setter {F}(s:state 64 F) handle:has_word s(strlit "m")handle ->published_handle_at s handle ->setter_published_tree s.
Proof. intros H (hp & root & sec & live & out & Ptr & Hash & Rest);exists hp,handle,root,sec,live,out;auto. Qed.
End Qz8c1.

Module Qz8c2.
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
Import alignment.
Import Qz3 Qz5 Qz162 Qz4b Qz400 Qz2a0 Qz17.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz88e Qz2a5 Qz7.
Import Qz88f.
Theorem mpt_initializer_index_scratch {F}(s t:state 64 F)hp ret:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->
exists dst last,FLOOKUP(globals t)(strlit "mpt_key_scratch")=Some(ValWord dst) /\heap_ptr_at t last /\
w2n hp<=w2n dst /\w2n dst+16<=w2n last<=w2n heap_limit.
Proof.
intros C H Hi E;rewrite mpt_init_phrases in E.
pose proof(returned_allocation_prefix mpt_first_allocations _ s t hp ret eq_refl C H Hi E) as Prefix.
destruct(allocation_result mpt_first_allocations hp(globals s)) as[out gs].
destruct Prefix as(u & Gu & Ptr & (Low & Upper) & Cu & Tail).
destruct(returning_sequence mpt_hash_allocation _ u t ret eq_refl Tail) as(b & Alloc & Next).
destruct(allocate_global_layout u b _ 40 out Cu Ptr Upper eq_refl Alloc) as(Room & High & Al & Gb).
set(after_hash:=heap_next out(n2w 40)) in *.
assert(Hb:heap_ptr_at b after_hash) by(unfold heap_ptr_at;rewrite Gb,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc) Cu) as Cb.
destruct(returning_sequence mpt_key_allocation _ b t ret eq_refl Next) as(z & Key & End).
destruct(allocate_global_layout b z _ 16 after_hash Cb Hb High eq_refl Key) as(Room2 & High2 & Al2 & Gz).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Key) Cb) as Cz.
assert(G:forall k,call_global_check k(preserves_key k 6)mpt_after_allocations=true ->FLOOKUP(globals t)k=FLOOKUP(globals z)k).
{ intros k Q;exact(full_globals_sound k _ (preserves_key_sound k 6) _ Q z t _ Cz End). }
exists after_hash,(heap_next after_hash(n2w 16));split;[rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|].
split;[unfold heap_ptr_at;rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|lia].
Qed.
End Qz8c2.

Module Qz8c3.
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
Import alignment.
Import Qz3 Qz5 Qz162 Qz4b Qz400 Qz2a0 Qz17.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz88e Qz2a5 Qz7.
Import list.
Import Qz88f Qz7e Qz2f5 Qz435 Qz2f4 Qz5dc Qz5da Qz31a Qz31b Qz319 Qz40a Qz316 Qz1ad Qz31f Qz1a2 ProtectedGlobal Qz2b7 Qz191 Qz8c.
Import Qz890 Qz8c2.
Example mpt_index_checks:
List.forallb(entry_ok(strlit "mpt_key_scratch")after_mpt_calls)(functions guestAst)=true /\
keeps_key(strlit "mpt_key_scratch")after_mpt_calls after_mpt_startup=true /\
List.forallb(excluded_entry calls_mem_init no_main_calls)(functions guestAst)=true /\
excludes_site calls_mem_init no_main_calls after_mpt_startup=true /\
check_marks [] after_mpt_startup=true /\writes_other_heap after_mpt_startup=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem runtime_mpt_index {F}(s t:state 64 F) hp:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(mpt_start,s)=(None,t) ->
exists out,w2n hp<=w2n out /\forall observer,
List.forallb(excluded_entry observer writer_family)(functions guestAst)=true ->
forall p u,reached after_mpt_startup t p u ->observer p=true ->
FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord out) /\allocated_through(w2n out+16)(globals u).
Proof.
intros C Ptr Hi Run;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run) C) as Ct.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & sh & val & z & Args & Look & Eval & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "mpt_init")=Some([],(function_body guestFn_mpt_init,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look) as ->.
destruct(mpt_initializer_index_scratch (set_locals ls(dec_clock s)) z hp val C Ptr Hi Eval) as(out & last & Out & Last & Lo & End).
exists out;split;[exact Lo|];intros observer Obs p u Site Mark.
destruct mpt_index_checks as(Closed & Safe & Ex & Pure & Marks & Writes).
split;[rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Ct Safe Site));exact Out|].
refine(runtime_heap_floor after_mpt_startup _ (w2n out+16) Ct _ observer Obs Marks Writes _ p u Site Mark).
- intros q y args Visit Here;pose proof(excluded_reach _ _ Ex _ _ _ _ Ct Pure Visit) as No.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate No.
- exists last;split;[exact Last|exact End].
Qed.
End Qz8c3.

Module Qz8c4.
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
Import alignment.
Import Qz3 Qz5 Qz162 Qz4b Qz400 Qz2a0 Qz17.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz88e Qz2a5 Qz7.
Import list.
Import Qz88f Qz7e Qz2f5 Qz435 Qz2f4 Qz5dc Qz5da Qz31a Qz31b Qz319 Qz40a Qz316 Qz1ad Qz31f Qz1a2 ProtectedGlobal Qz2b7 Qz191 Qz8c.
Import extra.
Import Parameters.
Import Qz890 Qz434 Qz432 Qz72 Qz5f Qz433 Qz431 Qz1d Qz7 Qza Qz1a2.
Import Qz891 Qz88b Qz436 Qz400.
Import Qz78e Qz89f Qz317 Qz31b.
Import Qz8c3.
Definition index_workspace_site(p:prog 64):=match p with DecCall k _ f _ _=>
((bool_decide(k=strlit "m") ||bool_decide(k=strlit "nd")) &&bool_decide(f=strlit "alloc")) ||(bool_decide(k=strlit "klen") &&bool_decide(f=strlit "rlp_encode_word"))|_=>false end.
Example index_workspace_checks:
List.forallb(excluded_entry index_workspace_site before_database_calls)(functions guestAst)=true /\
List.forallb(excluded_entry index_workspace_site writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma before_index_workspace {F} a b(s u:state 64 F)p:code s=guest_table ->excludes_site index_workspace_site before_database_calls a=true ->
index_workspace_site p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C A Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Rest)];[discriminate|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 index_workspace_checks) _ _ _ _ C A Rest);congruence|eauto].
Qed.
Theorem installed_index_workspace {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->index_workspace_site p=true ->reached Qz1d.entry_call start p u ->
exists out,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord out) /\ allocated_through(w2n out+16)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry p u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_index_workspace first_initializer _ entry u p (proj1 M0) eq_refl Mark Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_index_workspace sha_start _ a u p (proj1 Ma) eq_refl Mark T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_index_workspace sponge_start _ b u p (proj1 Mb) eq_refl Mark T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_index_workspace mpt_ssz_start _ c u p (proj1 Mc) eq_refl Mark T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_index_workspace mpt_start _ d u p (proj1 Md) eq_refl Mark T4) as(e & Mpt & T5).
assert(Arenas:forall ph (x y:state 64 F),arena_check checkpoint_env ph=true ->mapped x ->guest_arenas x ->evaluate(ph,x)=(None,y) ->guest_arenas y).
{ intros ph x y Q Map A Run;exact(arena_check_sound _ checkpoint_env_sound ph Q x y None Map A Run Logic.I). }
pose proof(Arenas sha_start a b ltac:(vm_compute;reflexivity) Ma Aa Sha) as Ab.
pose proof(Arenas sponge_start b c ltac:(vm_compute;reflexivity) Mb Ab Sponge) as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity) Mc Ac SSZ) as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
destruct(runtime_mpt_index d e hp (proj1 Md) Ptr Hi Mpt) as(out & _ & Stable).
destruct(Stable index_workspace_site (proj2 index_workspace_checks) p u T5 Mark) as(Val & Span).
exists out;split;[|exact(conj Val Span)].
unfold startup_mpt_state;cbn [List.fold_left];fold entry;rewrite Mem;cbn [snd];rewrite Sha;cbn [snd];rewrite Sponge;cbn [snd];rewrite SSZ;cbn [snd];rewrite Mpt;cbn [snd].
destruct mpt_index_checks as(Closed & Safe & _).
rewrite <-(proj2(reached_keeps_key _ _ Closed _ _ _ _ (proj1(mapped_preserved _ _ _ _ Mpt Md)) Safe T5));exact Val.
Qed.
End Qz8c4.

Module Qz8c5.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c4 Qz8c1 Qz3ac Qz3ab Qza4.
Definition empty_index_handle {F}(s:state 64 F)h:=exists hp out dst,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp /\
key_workspace_end out<=w2n h /\w2n dst+16<=w2n h /\holds(trie_handle h(n2w 0)(n2w 0))(memory s).


Theorem new_empty_index {F}(start s t:state 64 F) ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn_mpt_new)s ->
has_word s(strlit "root_node")(n2w 0) ->has_word s(strlit "secured")(n2w 0) ->
evaluate(function_body guestFn_mpt_new,s)=(Some(panSem.Return ret),t) ->exists h,ret=ValWord h /\empty_index_handle t h.
Proof.
intros M B Site R S Run.
destruct(trie_allocation_workspace start s (function_body guestFn_mpt_new) M B eq_refl Site) as(out & _ & Hash & hp & Ptr & Low & Hi).
destruct(installed_index_workspace start s (function_body guestFn_mpt_new) M B eq_refl Site) as(dst & _ & Key & hp2 & Ptr2 & IndexLow & _).
rewrite Ptr in Ptr2;injection Ptr2 as <-.
destruct(mpt_new_publishes_root s t hp _ _ ret (path_code _ _ (proj1 M) _ _ Site) Ptr Hi R S Run) as((Ret & Room & _ & G & _) & Handle).
exists hp;split;[exact Ret|exists(heap_next hp(n2w 16)),out,dst;rewrite G,!FLOOKUP_UPDATE].
exact(conj eq_refl(conj Hash(conj Key(conj Room(conj Low(conj IndexLow Handle)))))).
Qed.
End Qz8c5.

Module Qz8c6.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Definition index_new_call:=match function_body guestFn_build_mpt_indexed with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition initialized_index:=match index_new_call with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition index_init_marker(p:prog 64):=match p with Dec i _ _ (Seq (While _ (DecCall k _ f _ _)) _)=>
bool_decide(i=strlit "i") &&bool_decide(k=strlit "klen") &&bool_decide(f=strlit "rlp_encode_word")|_=>false end.
Example installed_index_init:unique_route[binding_tail]index_init_marker index_new_call initialized_index.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qz8c5.
Theorem reached_indexed_empty_layout {F}(start st:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start initialized_index st ->
exists handle,has_word st(strlit "m")handle /\empty_index_handle st handle.
Proof.
intros M B At;destruct(recover_route _ _ _ _ _ _ installed_index_init (proj1 M) At) as(s & Site & p & u & [= <-] & Edge & _ & <-).
pose proof(path_code _ _ (proj1 M) _ _ Site) as C.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ installed_index_init C Edge) as(pc & ls & rt & v & z & Enter & Run & ->).
destruct Enter as(vs & Args & Look & Pos);cbn [OPT_MMAP eval] in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(function_body guestFn_mpt_new,One))) by(vm_compute;reflexivity).
assert(Look0:=Look);unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(Entry:reached Qz1d.entry_call start(function_body guestFn_mpt_new)entry).
{ eapply reached_child;[exact Site|apply bound_run with(rt:=One);eexists;split;[reflexivity|exact(conj Look0 Pos)]]. }
assert(Root:has_word entry(strlit "root_node")(n2w 0)) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Sec:has_word entry(strlit "secured")(n2w 0)) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(new_empty_index start entry z _ M B Entry Root Sec Run) as(handle & -> & Owned).
exists handle;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Owned].
Qed.
End Qz8c6.

Module Qz8c7.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz313 Qz8bd.
Lemma caller_publishes_setter {F}(s:state 64 F) h k a b c d ls rt:
code s=guest_table ->has_word s k h ->published_handle_at s h ->
Qz7e.entry_call s(strlit "mpt_set")[Var Local k;a;b;c;d] setter_body ls rt ->
setter_published_tree(set_locals ls(dec_clock s)).
Proof.
intros C H Own (vs & Args & Look & _);cbn [OPT_MMAP] in Args;change(eval s(Var Local k)) with (FLOOKUP(locals s)k) in Args.
rewrite H in Args;destruct(eval s a),(eval s b),(eval s c),(eval s d);try discriminate Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,declmpt_set in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
apply(handle_at_setter _ h);[unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Own].
Qed.
End Qz8c7.

Module Qz8c8.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Definition indexed_set_call:=match trie_row with DecCall _ _ _ _ (Seq a _)=>a|_=>panLang.Skip end.
Definition indexed_set_mark(p:prog 64):=match p with panLang.Call _ f [Var Local k;Var Global g;_;_;_]=>bool_decide(f=strlit "mpt_set") &&bool_decide(k=strlit "m") &&bool_decide(g=strlit "mpt_key_scratch")|_=>false end.
Example index_encoder_path:unique_route[binding_tail;seq_first]indexed_set_mark trie_row indexed_set_call.
Proof. vm_compute;repeat split;reflexivity. Qed.


Definition index_loop:=match initialized_index with Dec _ _ _ (Seq p _)=>p|_=>panLang.Skip end.


Import Qz8c7 Qz8bd.
Definition indexed_args:=match indexed_set_call with panLang.Call _ _ args=>args|_=>[] end.
End Qz8c8.

Module Qz8c9.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c4 Qz8c1 Qz3ac Qz3ab Qza4.
Import Qz8c5.
Definition indexed_forest {F}(s:state 64 F)h:=exists hp out dst root sec live,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp /\
key_workspace_end out<=w2n h /\w2n dst+16<=w2n h /\(forall n,live n ->w2n h+16<=w2n n) /\
holds(trie_handle h root sec)(memory s) /\delete_nodes_below(w2n hp)(memory s)live /\live_child live root.


Lemma indexed_forest_published {F}(s:state 64 F) h:indexed_forest s h ->published_handle_at s h.
Proof.
intros(hp & out & dst & root & sec & live & Ptr & Hash & Key & Room & Low & IndexLow & NodeLow & Handle & Tree & Valid).
exists hp,root,sec,live,out;split;[exact Ptr|split;[exact Hash|split;[exact Room|split;[exact Low|split;[intros n In;pose proof(NodeLow n In);lia|exact(conj Handle(conj Tree Valid))]]]]].
Qed.
Theorem index_encoder_preserves_forest {F}(s t:state 64 F) h dst w ret:
code s=guest_table ->indexed_forest s h ->allocated_through(w2n dst+16)(globals s) ->
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) ->
has_word s(strlit "dst")dst ->has_word s(strlit "w")w ->evaluate(word_encoder,s)=(Some(panSem.Return ret),t) ->indexed_forest t h.
Proof.
intros C (hp & out & d & root & sec & live & Ptr & Hash & Key & Room & Low & IndexLow & NodeLow & Handle & Tree & Valid)
(hp2 & P2 & _ & Hi) Dst D W E;rewrite Ptr in P2;injection P2 as <-;rewrite Dst in Key;injection Key as <-.
pose proof(w2n_lt hp) as Limit;destruct(rlp_word_output_range s t dst w ret C D W ltac:(lia) E) as(k & B & _ & G & Outside).
exists hp,out,dst,root,sec,live;rewrite G;split;[exact Ptr|split;[exact Hash|split;[exact Dst|split;[exact Room|split;[exact Low|split;[exact IndexLow|split;[exact NodeLow|]]]]]]].
split;[eapply(holds_local(trie_handle h root sec));[|exact Handle];intros a [->| ->];apply Outside;right;[lia|rewrite frame_slot_offset by lia;lia]|split;[|exact Valid]].
eapply(holds_local(delete_tree_assertion hp live));[|exact Tree].
intros a (_ & n & In & [->|[->|(i & Idx & ->)]]);apply Outside;right;pose proof(NodeLow n In) as Above;
destruct(Tree n In) as(Header & _);assert(Cap:w2n heap_limit+176<dimword 64) by(vm_compute;reflexivity);
[lia|rewrite frame_slot_offset by lia;lia|unfold Qz40c.slot_address;rewrite frame_slot_offset by lia;lia].
Qed.
End Qz8c9.

Module Qz8ca.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Lemma forest_at_set_call {F}(start row st:state 64 F) h i:mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start trie_row row ->
has_word row(strlit "m")h ->has_word row(strlit "i")i ->indexed_forest row h ->
follows_route[binding_tail;seq_first]trie_row row indexed_set_call st ->
has_word st(strlit "m")h /\indexed_forest st h.
Proof.
intros M B Seen H Ix Own (b & en & [= <-] & Bind & b2 & en2 & [= <-] & SeqEdge & _ & <-).
pose proof(path_code _ _ (proj1 M) _ _ Seen) as C.
inversion SeqEdge;subst;destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind) as(pc & ls & rt & val & z & (vs & Args & Look & _) & Run & ->).
destruct(installed_index_workspace start row trie_row M B eq_refl Seen) as(dst & _ & Key & Floor).
cbn [OPT_MMAP eval] in Args;rewrite Key,Ix in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(word_encoder,One))) by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord dst;ValWord i]=Some(pc,(ls,rt))) in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(D:has_word entry(strlit "dst")dst) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:has_word entry(strlit "w")i) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H|exact(index_encoder_preserves_forest entry z h dst i val C Own Floor Key D W Run)].
Qed.
Theorem indexed_iteration_setter {F}(start head row st:state 64 F) h ls rt:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start index_loop head ->
has_word head(strlit "m")h ->indexed_forest head h ->
child_run index_loop head trie_row row ->follows_route[binding_tail;seq_first]trie_row row indexed_set_call st ->
Qz7e.entry_call st(strlit "mpt_set")indexed_args setter_body ls rt ->
setter_published_tree(set_locals ls(dec_clock st)).
Proof.
intros M B Seen H Forest Edge Path Enter.
pose proof(reached_child _ _ _ _ _ _ Seen Edge) as Row;pose proof(lexical_reached _ _ _ _ _ _ _ Row Path) as Site.
assert(W:exists i,has_word row(strlit "i")i).
{ inversion Edge;subst.
match goal with G:eval head _=Some(ValWord _) |- _=>
cbn [eval] in G;destruct(FLOOKUP(locals head)(strlit "i")) as[[[i]| |]|] eqn:Ix;try discriminate G;exists i;exact Ix end. }
assert(L:locals row=locals head) by(inversion Edge;subst;reflexivity).
assert(Fo:indexed_forest row h) by(inversion Edge;subst;exact Forest).
destruct W as(i & Ix);destruct(forest_at_set_call start row st h i M B Row ltac:(unfold has_word;rewrite L;exact H) Ix Fo Path) as(Hm & Ready).
eapply(caller_publishes_setter st h (strlit "m"));[exact(path_code _ _ (proj1 M) _ _ Site)|exact Hm|exact(indexed_forest_published _ _ Ready)|exact Enter].
Qed.
End Qz8ca.

Module Qz8cb.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz8ca Qz60.


Lemma normal_binding_route {F} k sh f args q (s t:state 64 F):
evaluate(DecCall k sh f args q,s)=(None,t) ->
exists en last,child_run(DecCall k sh f args q)s q en /\evaluate(q,en)=(None,last) /\t=leave_local s last k.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate].
destruct(lookup_code _ _ _) as[[b [ls rt]]|] eqn:L;[|discriminate].
destruct(clock s=?0) eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate.
destruct(evaluate(b,_)) as[[r|] z] eqn:Run;[destruct r|];try discriminate.
destruct(_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_)) as[r last] eqn:Body;intros[= -> <-].
do 2 eexists;split;[eapply continuation_run;[exists vs;exact(conj A(conj L C))|exact Run|exact S|exact T]|exact(conj Body eq_refl)].
Qed.
End Qz8cb.

Module Qz8cc.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz8ca.
Import Qz8cb.
Definition index_row_mark(p:prog 64):=match p with DecCall k _ f _ (Seq a _)=>bool_decide(k=strlit "klen") &&bool_decide(f=strlit "rlp_encode_word") &&indexed_set_mark a|_=>false end.
Definition index_loop_mark(p:prog 64):=match p with While _ row=>index_row_mark row|_=>false end.
Definition index_spine:=match initialized_index with Dec _ _ _ p=>p|_=>panLang.Skip end.
Definition index_spine_mark(p:prog 64):=match p with Seq w _=>index_loop_mark w|_=>false end.
Example indexed_loop_sites:origins_checked index_loop_mark(immediate_mark index_loop_mark)no_origin /\
guest_sites(immediate_mark index_loop_mark)Qz1d.entry_call=[index_spine;index_loop] /\
unique_route[declaration_tail]index_spine_mark initialized_index index_spine.
Proof. vm_compute;repeat split;reflexivity. Qed.


Example index_loop_parents:sole_parent index_row_mark index_loop.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz8cc.

Module Qz8cd.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8bd.
Import Qz8ca Qz60.
Import Qz8cc Qz8cb Qz88b Qz8c7.
Definition witness_set_call(p:prog 64):=match p with panLang.Call _ _ [Var Local k;_;_;_;_]=>
bool_decide(k=strlit "state_mpt") ||bool_decide(k=strlit "mpt")|_=>false end.
Example all_setter_call_classes:
forallb(fun p=>indexed_set_mark p ||witness_set_call p)(guest_sites(calls_named(strlit "mpt_set")) Qz1d.entry_call)=true /\
guest_sites indexed_set_mark Qz1d.entry_call=[indexed_set_call].
Proof. vm_compute;split;reflexivity. Qed.
Definition witness_setters_owned {F}(start:state 64 F):=forall kind k a b c d s,
k=strlit "state_mpt" \/k=strlit "mpt" ->
reached Qz1d.entry_call start(panLang.Call kind(strlit "mpt_set")[Var Local k;a;b;c;d])s ->
exists h,has_word s k h /\published_handle_at s h.
End Qz8cd.

Module Qz8ce.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz3c5 Qz2a0 Qz886.
Definition setter_update_tail:=match setter_root_site with Dec _ _ _ (Seq _ tail)=>tail|_=>Skip end.
Lemma setter_store_trace {F}(s t:state 64 F) handle newroot ret:
has_word s(strlit "m")handle ->has_word s(strlit "root")newroot ->
evaluate(setter_update_tail,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\ret=ValWord(n2w 0) /\forall a,memory t a=if decide(a=handle) then Word newroot else memory s a.
Proof.
intros Hm Root E.
change(evaluate(Seq (panLang.Store(increment(strlit "m")(n2w 0))(Var Local(strlit "root")))(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t)) in E.
destruct(returning_sequence (panLang.Store(increment(strlit "m")(n2w 0))(Var Local(strlit "root"))) _ s t ret eq_refl E) as(mid & Write & End).
destruct(header_store s mid (strlit "m")handle 0 (Var Local(strlit "root"))newroot Hm Root Write) as(_ & Globals & Cells).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as <- <-|discriminate].
split;[exact Globals|split;[reflexivity|intro a;change(memory mid a=if decide(a=handle) then Word newroot else memory s a);rewrite Cells,(proj1 WORD_ADD_0);reflexivity]].
Qed.
End Qz8ce.

Module Qz8cf.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz39b Qz6be Qz6bc Qz54c.
Import lemmas.
Import asm.
Import alignment.
Import Qz46.
Import Qz61 Qz4a Qz3c Qz94 Qz1 Qz37c Qz895 Qz896 Qz37e Qz37d Qz40c Qz427 Qz883 Qz7f Qz60 Qz4d Qz1b Qz49 Qz3e.
Import Qz897 Qz899 Qz626 Qz625 Qz17.
Import Parameters.
Import Qz89a Qza8 Qz87a Qz898.
Import Qz2ff Qz89b Qz63 Qz51.
Import Qz873.
Lemma leaf_publishes_tag {F}(s t:state 64 F) hp nib nlen ptr len ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->memory t hp=panSem.Word(n2w 1).
Proof.
intros C Hp Nib Nlen Ptr Len Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & v & z & u & [= <-] & Look & Alloc & Tail & ->).
unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
apply(heap_alloc_return _ _ (n2w 64) _) in Alloc;[|exact C|unfold has_word;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 64:word64)))(strlit "n")=Some(ValWord(n2w 64:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as (base & Old & _ & _ & -> & _);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in Old;rewrite Hp in Old;injection Old as <-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x) in Tail end.
assert(K:has_word entry(strlit "nd")hp /\has_word entry(strlit "nib")nib /\has_word entry(strlit "nlen")nlen /\has_word entry(strlit "vptr")ptr /\has_word entry(strlit "vlen")len).
{ unfold entry,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as (Nd & Ni & Nl & P & L);destruct(leaf_tail_exact entry u hp nib nlen ptr len ret Nd Ni Nl P L Tail) as (Kind & Field & Length).
exact Kind.
Qed.
End Qz8cf.

Module Qz8d0.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz39b Qz6be Qz6bc Qz54c.
Import lemmas.
Import asm.
Import alignment.
Import Qz46.
Import Qz61 Qz4a Qz3c Qz94 Qz1 Qz37c Qz895 Qz896 Qz37e Qz37d Qz40c Qz427 Qz883 Qz7f Qz60 Qz4d Qz1b Qz49 Qz3e.
Import Qz897 Qz899 Qz626 Qz625 Qz17.
Import Parameters.
Import Qz89a Qza8 Qz87a Qz898.
Import Qz2ff Qz89b Qz63 Qz51.
Lemma extension_publishes_child {F}(s t:state 64 F) hp nib nlen child ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->has_word s(strlit "child")child ->
evaluate(function_body guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
memory t hp=panSem.Word(n2w 2) /\memory t(hp+n2w 48)%w=panSem.Word child.
Proof.
intros C Hp Nib Nlen Ch Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & v & z & u & [= <-] & Look & Alloc & Tail & ->).
unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
apply(heap_alloc_return _ _ (n2w 56) _) in Alloc;[|exact C|unfold has_word;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 56:word64)))(strlit "n")=Some(ValWord(n2w 56:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as (base & Old & _ & _ & -> & _);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in Old;rewrite Hp in Old;injection Old as <-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x) in Tail end.
assert(K:has_word entry(strlit "nd")hp /\has_word entry(strlit "nib")nib /\has_word entry(strlit "nlen")nlen /\has_word entry(strlit "child")child).
{ unfold entry,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as (Nd & Ni & Nl & ChE);destruct(ext_tail_exact entry u hp nib nlen child ret Nd Ni Nl ChE Tail) as (Kind & Field).
exact(conj Kind Field).
Qed.
End Qz8d0.

Module Qz8d1.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Example key_preserves_workspaces:call_global_check(strlit "mpt_key_scratch")(preserves_key(strlit "mpt_key_scratch")16)(function_body guestFn_mpt_nibble_key)=true /\
call_global_check(strlit "mpt_hash_scratch")(preserves_key(strlit "mpt_hash_scratch")16)(function_body guestFn_mpt_nibble_key)=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qz8d1.

Module Qz8d2.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c4 Qz8c7 Qz8bd.
Import Qz8ca.

Import Qz8c9.
Import Qz8cb Qz4ca Qz49 Qz2a0 Qz191 Qz8ce Qz313 Qz8c Qz1a2.
Import Qz8d1.
Definition setter_update_arm:=match setter_root_site with Dec _ _ _ (Seq arm _)=>arm|_=>panLang.Skip end.


Lemma returning_binding_route {F} k sh f args q (s t:state 64 F) ret:
evaluate(DecCall k sh f args q,s)=(Some(panSem.Return ret),t) ->
exists en last,child_run(DecCall k sh f args q)s q en /\evaluate(q,en)=(Some(panSem.Return ret),last) /\t=leave_local s last k.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate].
destruct(lookup_code _ _ _) as[[b [ls rt]]|] eqn:L;[|discriminate].
destruct(clock s=?0) eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate.
destruct(evaluate(b,_)) as[[r|] z] eqn:Run;[destruct r|];try discriminate.
destruct(_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_)) as[r last] eqn:Body;intros[= -> <-].
do 2 eexists;split;[eapply continuation_run;[exists vs;exact(conj A(conj L C))|exact Run|exact S|exact T]|exact(conj Body eq_refl)].
Qed.
End Qz8d2.

Module Qz8d3.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qz6d3 Qzca.
Import Qz727 Qz307 Qz308 Qz61 Qz304 Qz78 Qz18 Qz95 Qz60 Qz51 Qz52.
Import Qz8d2.
Definition insert_set_call:=match setter_update_arm with If _ _ p=>p|_=>panLang.Skip end.
End Qz8d3.

Module Qz8d4.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz427.
Inductive trie_block_kind:=hashed_block|leaf_block|extension_block|branch_block.
Definition trie_block_bytes kind:N:=match kind with hashed_block=>32|leaf_block=>64|extension_block=>56|branch_block=>176 end.
Definition trie_block_tag kind:word 64:=n2w(match kind with hashed_block=>0|leaf_block=>1|extension_block=>2|branch_block=>3 end).
Definition trie_blocks (limit:N)(live:word 64->Prop)(kind:word 64->trie_block_kind):=
(forall n,live n ->w2n n+trie_block_bytes(kind n)<=limit) /\
(forall a b,live a ->live b ->a<>b ->w2n a+trie_block_bytes(kind a)<=w2n b \/w2n b+trie_block_bytes(kind b)<=w2n a).
Definition extended_kind (kinds:word 64->trie_block_kind) base newkind n:=if decide(n=base) then newkind else kinds n.
Lemma allocate_trie_block live kinds base hi k:trie_blocks(w2n base)live kinds ->w2n base+trie_block_bytes k<=hi ->
trie_blocks hi(fun x=>live x \/x=base)(extended_kind kinds base k).
Proof.
intros(Fit & Sep) Room;assert(Old:forall n,live n ->extended_kind kinds base k n=kinds n).
{ intros n In;unfold extended_kind;destruct(decide _) as[->|];[|reflexivity].
specialize(Fit _ In);destruct(kinds base);cbn in Fit;lia. }
assert(New:extended_kind kinds base k base=k) by(unfold extended_kind;destruct(decide _);congruence).
split.
- intros n [In| ->];[rewrite Old by exact In;specialize(Fit _ In);lia|now rewrite New].
- intros a b [A| ->] [B| ->] Ne;[rewrite !Old by assumption;exact(Sep a b A B Ne)|rewrite Old,New by assumption;left;exact(Fit a A)|rewrite New,Old by assumption;right;exact(Fit b B)|contradiction].
Qed.
Definition structural_cell kinds live a:=exists n:word 64,live n /\(a=n \/match kinds n with
|extension_block=>a=(n+n2w 48)%w|branch_block=>exists i,i<16 /\a=Qz40c.slot_address n i|_=>False end).
Definition stored_edges (live:word 64->Prop) (kind:trie_block_kind) (m:word_heap) n:=match kind with
|extension_block=>live_child live(theWord(m(n+n2w 48)%w))
|branch_block=>forall i,i<16 ->live_child live(slot_at m n i)|_=>True end.
Definition trie_graph_assertion (kinds:word 64->trie_block_kind)(live:word 64->Prop):heap_assertion.
Proof.
refine {|cells:=structural_cell kinds live;holds:=fun m=>forall n,live n ->theWord(m n)=trie_block_tag(kinds n) /\stored_edges live(kinds n)m n|}.
intros m m' Same Graph n In;destruct(Graph n In) as(Tag & Edges);split;[rewrite Same;[exact Tag|exists n;tauto]|].
destruct(kinds n) eqn:Kind;cbn [stored_edges] in *;try exact I.
- rewrite Same;[exact Edges|exists n;split;[exact In|right;rewrite Kind;reflexivity]].
- intros i Lt;unfold slot_at;rewrite Same;[exact(Edges i Lt)|exists n;split;[exact In|right;rewrite Kind;exists i;auto]].
Defined.
Lemma separated_graph_closed limit kinds live m:trie_blocks limit live kinds ->holds(trie_graph_assertion kinds live)m ->delete_nodes_below limit m live.
Proof.
intros(Fit & _) Graph n In;destruct(Graph n In) as(Tag & Edges);specialize(Fit n In);rewrite Tag.
destruct(kinds n);cbn [trie_block_bytes stored_edges] in *;split;[lia| |lia| |lia| |lia|];split;
first[discriminate|intros;split;assumption|intros _ Bad;exfalso;apply Bad;reflexivity|intros Bad;exfalso;apply Bad;reflexivity|intros _ _ Bad;exfalso;apply Bad;reflexivity].
Qed.
End Qz8d4.

Module Qz8d5.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz427.
Import Qz8d4 Qz3c5 Qz49 Qz3ac Qz2a0.
Lemma structural_word_in_block k n (a:word 64):w2n n+trie_block_bytes k<=dimword 64 ->
(a=n \/match k with extension_block=>a=(n+n2w 48)%w|branch_block=>exists i,i<16 /\a=Qz40c.slot_address n i|_=>False end) ->
w2n n<=w2n a /\w2n a+8<=w2n n+trie_block_bytes k.
Proof.
intros Fit [->|Edge];[destruct k;cbn;lia|];destruct k;cbn [trie_block_bytes] in *;try contradiction.
- subst a;rewrite frame_slot_offset by lia;lia.
- destruct Edge as(i & Lt & ->);unfold Qz40c.slot_address;rewrite frame_slot_offset by lia;lia.
Qed.
Lemma leaf_payload_separates limit kinds live n:
limit<=dimword 64 ->trie_blocks limit live kinds ->live n ->kinds n=leaf_block ->
disjoint_cells(cells(trie_graph_assertion kinds live))(fun a=>a=(n+n2w 48)%w \/a=(n+n2w 56)%w).
Proof.
intros Lim(Fit & Sep) In K a (b & Is & Edge) W.
pose proof(Fit n In) as Ncap;rewrite K in Ncap;cbn [trie_block_bytes] in Ncap.
destruct(decide(b=n)) as[->|Ne].
- rewrite K in Edge;destruct Edge as[->|[]];destruct W as[Eq|Eq];apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by lia;lia.
- pose proof(structural_word_in_block (kinds b)b a ltac:(specialize(Fit b Is);lia) Edge) as Range.
destruct(Sep b n Is In Ne) as[Before|After];try rewrite K in After;cbn [trie_block_bytes] in *;
destruct W as[->| ->];rewrite frame_slot_offset in Range by lia;lia.
Qed.
Definition replace_leaf_payload:=Seq(panLang.Store(increment(strlit "node")(n2w 48))(Var Local(strlit "vptr")))
(Seq(panLang.Store(increment(strlit "node")(n2w 56))(Var Local(strlit "vlen")))(panLang.Return(Var Local(strlit "node")))).




Theorem matched_leaf_preserves_graph {F}(s t:state 64 F) limit kinds live n ptr len ret:
limit<=dimword 64 ->trie_blocks limit live kinds ->live n ->kinds n=leaf_block ->
holds(trie_graph_assertion kinds live)(memory s) ->
has_word s(strlit "node")n ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(replace_leaf_payload,s)=(Some(panSem.Return ret),t) ->
ret=ValWord n /\globals t=globals s /\holds(trie_graph_assertion kinds live)(memory t).
Proof.
intros Lim Blocks In K Own N P L E;unfold replace_leaf_payload in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q s t ret eq_refl E) as(u & W1 & Rest) end.
lazymatch type of Rest with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q u t ret eq_refl Rest) as(v & W2 & End) end.
destruct(header_store s u (strlit "node") n 48 (Var Local(strlit "vptr")) ptr N P W1) as(Loc1 & G1 & S1).
assert(Nu:has_word u(strlit "node")n) by(unfold has_word;rewrite Loc1;exact N).
assert(Lu:has_word u(strlit "vlen")len) by(unfold has_word;rewrite Loc1;exact L).
destruct(header_store u v (strlit "node") n 56 (Var Local(strlit "vlen")) len Nu Lu W2) as(Loc2 & G2 & S2).
assert(Nv:has_word v(strlit "node")n) by(unfold has_word;rewrite Loc2;exact Nu).
destruct(encoding_return v _ (Var Local(strlit "node"))n ret Nv End) as(-> & ->).
split;[reflexivity|split;[exact(eq_trans G2 G1)|]].
eapply(heap_frame (trie_graph_assertion kinds live) _ (memory s)(memory v));[|exact(leaf_payload_separates limit kinds live n Lim Blocks In K)|exact Own].
intros a No;rewrite S2,S1;repeat destruct(decide _);intuition congruence.
Qed.
End Qz8d5.

Module Qz8d6.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c4 Qz8c1 Qz3ac Qz3ab Qza4.
Import Qz8c5.
Import Qz8c9 Qz8d4 Qz8d5.
Definition indexed_graph {F}(s:state 64 F)h:=exists hp out dst root sec live kinds,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp /\
key_workspace_end out<=w2n h /\w2n dst+16<=w2n h /\(forall n,live n ->w2n h+16<=w2n n) /\
holds(trie_handle h root sec)(memory s) /\trie_blocks(w2n hp)live kinds /\holds(trie_graph_assertion kinds live)(memory s) /\live_child live root.


Lemma indexed_graph_owns_forest {F}(s:state 64 F) h:indexed_graph s h ->indexed_forest s h.
Proof.
intros(hp & out & dst & root & sec & live & kinds & Ptr & Hash & Key & Room & Low & Idx & Above & Handle & Blocks & Graph & Child).
exists hp,out,dst,root,sec,live;exact(conj Ptr(conj Hash(conj Key(conj Room(conj Low(conj Idx(conj Above(conj Handle(conj(separated_graph_closed _ _ _ _ Blocks Graph)Child))))))))).
Qed.
End Qz8d6.

Module Qz8d7.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qz8d6 Qz8d1 Qz8d4 Qz8d5.
Lemma indexed_graph_key_footprint hp kinds live out:trie_blocks(w2n hp)live kinds ->
(forall n,live n ->key_workspace_end out<=w2n n) ->
owned_below(trie_graph_assertion kinds live)hp /\hash_permissions(trie_graph_assertion kinds live)sponge_state_address sponge_pad_address out.
Proof.
intros(Fit & _) Above.
assert(Range:forall a,cells(trie_graph_assertion kinds live)a ->key_workspace_end out<=w2n a /\w2n a+8<=w2n hp).
{ intros a(n & In & Edge);specialize(Fit n In);specialize(Above n In).
destruct(structural_word_in_block (kinds n)n a ltac:(pose proof(w2n_lt hp);lia) Edge);lia. }
split;[intros a R;exact(proj2(Range a R))|apply above_key_workspace;intros a R;exact(proj1(Range a R))].
Qed.
End Qz8d7.

Module Qz8d8.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz427.
Import Qz8d4 Qz3c5 Qz49 Qz3ac Qz2a0.
Import Qz8d5.
Theorem matched_leaf_frames {F}(s t:state 64 F) n ptr len ret:
has_word s(strlit "node")n ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(replace_leaf_payload,s)=(Some(panSem.Return ret),t) ->
ret=ValWord n /\globals t=globals s /\forall a,a<>(n+n2w 48)%w ->a<>(n+n2w 56)%w ->memory t a=memory s a.
Proof.
intros N P L E;unfold replace_leaf_payload in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q s t ret eq_refl E) as(u & W1 & Rest) end.
lazymatch type of Rest with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q u t ret eq_refl Rest) as(v & W2 & End) end.
destruct(header_store s u (strlit "node") n 48 (Var Local(strlit "vptr")) ptr N P W1) as(Loc1 & G1 & S1).
assert(Nu:has_word u(strlit "node")n) by(unfold has_word;rewrite Loc1;exact N).
assert(Lu:has_word u(strlit "vlen")len) by(unfold has_word;rewrite Loc1;exact L).
destruct(header_store u v (strlit "node") n 56 (Var Local(strlit "vlen")) len Nu Lu W2) as(Loc2 & G2 & S2).
assert(Nv:has_word v(strlit "node")n) by(unfold has_word;rewrite Loc2;exact Nu).
destruct(encoding_return v _ (Var Local(strlit "node"))n ret Nv End) as(-> & ->).
split;[reflexivity|split;[exact(eq_trans G2 G1)|]].
intros a A B;change(memory v a=memory s a);rewrite S2,S1;repeat destruct(decide _);congruence.
Qed.
End Qz8d8.

Module Qz8d9.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz427.
Import Qz8d4 Qz3c5 Qz49 Qz3ac Qz2a0.
Import Qz8d5 Qz96 Qz63 Qz3c.
Definition leaf_probe:=match function_body guestFn__insert_into_leaf with Dec _ _ _ (Dec _ _ _ (Seq p _))=>p|_=>panLang.Skip end.
Lemma returned_if_yes {F} g p(s t:state 64 F) ret:
evaluate(If g p panLang.Skip,s)=(Some(panSem.Return ret),t) ->evaluate(p,s)=(Some(panSem.Return ret),t).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval s g) as[[[w]| |]|];try discriminate;destruct(negb _);[auto|rewrite(evaluate_eqn panLang.Skip);discriminate].
Qed.
Theorem returning_leaf_probe {F}(s t:state 64 F) limit kinds live n ptr len ret:
code s=guest_table ->limit<=dimword 64 ->trie_blocks limit live kinds ->live n ->kinds n=leaf_block ->
holds(trie_graph_assertion kinds live)(memory s) ->has_word s(strlit "node")n ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(leaf_probe,s)=(Some(panSem.Return ret),t) ->
ret=ValWord n /\globals t=globals s /\holds(trie_graph_assertion kinds live)(memory t).
Proof.
intros C Lim Blocks In K Graph Nd P L Run;apply returned_if_yes in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & v & z & u & Args & Look & Compare & Tail & ->).
apply returned_if_yes in Tail;rewrite C in Look.
pose proof(erase_reads_sound(strlit "memeq")eq_refl vs pc ls rt Look (set_locals ls(dec_clock s))z _ C Compare) as Obs.
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(Gz:memory entry=memory s) by(exact(f_equal fst Obs)).
assert(V:forall k w,k<>strlit "eq" ->has_word s k w ->has_word entry k w).
{ intros k w Ne W;unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(matched_leaf_preserves_graph entry u limit kinds live n ptr len ret Lim Blocks In K ltac:(rewrite Gz;exact Graph)
(V (strlit "node") n ltac:(discriminate) Nd)(V (strlit "vptr") ptr ltac:(discriminate) P)(V (strlit "vlen") len ltac:(discriminate) L) Tail) as(R & G & Post).
split;[exact R|split;[exact(eq_trans G(f_equal snd Obs))|exact Post]].
Qed.
End Qz8d9.

Module Qz8da.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz427.
Import Qz8d4 Qz3c5 Qz49 Qz3ac Qz2a0.
Import Qz8d5 Qz96 Qz63 Qz3c.
Import Qz8d8 Qz8d9.
Theorem returning_leaf_frame {F}(s t:state 64 F) n ptr len ret:
code s=guest_table ->has_word s(strlit "node")n ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(leaf_probe,s)=(Some(panSem.Return ret),t) ->
ret=ValWord n /\globals t=globals s /\forall a,a<>(n+n2w 48)%w ->a<>(n+n2w 56)%w ->memory t a=memory s a.
Proof.
intros C Nd P L Run;apply returned_if_yes in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & v & z & u & Args & Look & Compare & Tail & ->).
apply returned_if_yes in Tail;rewrite C in Look.
pose proof(erase_reads_sound(strlit "memeq")eq_refl vs pc ls rt Look (set_locals ls(dec_clock s))z _ C Compare) as Obs.
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(Gz:memory entry=memory s) by(exact(f_equal fst Obs)).
assert(V:forall k w,k<>strlit "eq" ->has_word s k w ->has_word entry k w).
{ intros k w Ne W;unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(matched_leaf_frames entry u n ptr len ret
(V (strlit "node") n ltac:(discriminate) Nd)(V (strlit "vptr") ptr ltac:(discriminate) P)(V (strlit "vlen") len ltac:(discriminate) L) Tail) as(R & G & Post).
split;[exact R|split;[exact(eq_trans G(f_equal snd Obs))|]].
intros a A B;change(memory u a=memory s a);rewrite(Post a A B),Gz;reflexivity.
Qed.
End Qz8da.

Module Qz8db.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.

Import Qz8d4 Qz8d5 Qz8cf Qz899 Qz427.
Lemma inherited_edges live more k m n:(forall x,live x ->more x) ->stored_edges live k m n ->stored_edges more k m n.
Proof.
intros Grow Edges;destruct k;cbn [stored_edges] in *;try exact I.
- destruct Edges as[Zero|In];[left;exact Zero|right;now apply Grow].
- intros i Lt;destruct(Edges i Lt) as[Zero|In];[left;exact Zero|right;now apply Grow].
Qed.
Lemma publish_fresh_graph {F}(s t:state 64 F) base kinds live k ret:
trie_blocks(w2n base)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
fresh_node s t base(trie_block_bytes k)ret ->theWord(memory t base)=trie_block_tag k ->
stored_edges (fun x=>live x \/x=base)k(memory t)base ->
let next:=heap_next base(n2w(trie_block_bytes k)) in let more:=fun x=>live x \/x=base in let ks:=extended_kind kinds base k in
trie_blocks(w2n next)more ks /\holds(trie_graph_assertion ks more)(memory t).
Proof.
intros Bounds Old (_ & Room & Limit & G & Outside) Tag Edges next more ks.
pose proof(allocate_trie_block live kinds base (w2n next) k Bounds Room) as B;split;[exact B|].
assert(Kept:holds(trie_graph_assertion kinds live)(memory t)).
{ apply(holds_local _ (memory s)(memory t));[|exact Old].
intros a(n & In & Edge);destruct Bounds as(Fit & _);specialize(Fit n In).
pose proof(structural_word_in_block (kinds n)n a ltac:(pose proof(w2n_lt base);lia) Edge) as Range;apply Outside;left;lia. }
intros n [In| ->].
- assert(Ne:n<>base) by(intro Eq;subst;destruct Bounds as(Fit & _);specialize(Fit _ In);destruct(kinds base);cbn in Fit;lia).
unfold ks,extended_kind;destruct(decide _) as[Bad|_];[contradiction|].
destruct(Kept n In) as(T & E);split;[exact T|eapply inherited_edges;[intros;left;eassumption|exact E]].
- unfold ks,extended_kind;destruct(decide _) as[_|Bad];[exact(conj Tag Edges)|contradiction].
Qed.
Theorem fresh_leaf_graph {F}(start s t:state 64 F) base kinds live nib nlen ptr len ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn_node_new_leaf)s ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->
trie_blocks(w2n base)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
let more:=fun x=>live x \/x=base in let ks:=extended_kind kinds base leaf_block in
trie_blocks(w2n(heap_next base(n2w 64)))more ks /\holds(trie_graph_assertion ks more)(memory t).
Proof.
intros M B At Ptr Blocks Graph Ni Nl V L E;destruct(node_alloc_site_heap start s (function_body guestFn_node_new_leaf) M B eq_refl At) as(hp & Hp & _ & Lim & _).
rewrite Ptr in Hp;injection Hp as <-;pose proof(path_code _ _ (proj1 M) _ _ At) as C.
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"vptr";"vlen"])s) by(intros k [<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
apply(publish_fresh_graph s t base kinds live leaf_block ret Blocks Graph (leaf_fresh s t base ret C Ptr Lim Sc E));[rewrite(leaf_publishes_tag s t base nib nlen ptr len ret C Ptr Ni Nl V L E);reflexivity|exact I].
Qed.
End Qz8db.

Module Qz8dc.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.

Import Qz8d4 Qz8d5 Qz8cf Qz899 Qz427.
Import Qz8db Qz89b Qz8d0 Qz87a Qza8 Qz898.
Theorem branch_constructor_graph {F}(start s t:state 64 F) base kinds live ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn_node_new_branch)s ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->
trie_blocks(w2n base)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
evaluate(function_body guestFn_node_new_branch,s)=(Some(panSem.Return ret),t) ->
let more:=fun x=>live x \/x=base in let ks:=extended_kind kinds base branch_block in
trie_blocks(w2n(heap_next base(n2w(trie_block_bytes branch_block))))more ks /\holds(trie_graph_assertion ks more)(memory t).
Proof.
intros M B At Ptr Blocks Graph Run;destruct(node_alloc_site_heap start s (function_body guestFn_node_new_branch) M B eq_refl At) as(hp & Hp & _ & Lim & Al).
rewrite Ptr in Hp;injection Hp as <-;pose proof(path_code _ _ (proj1 M) _ _ At) as C.
destruct(new_branch_fields s t base ret C Ptr Lim Al Run) as(Tag & Kids).
apply(publish_fresh_graph s t base kinds live branch_block ret Blocks Graph (branch_fresh s t base ret C Ptr Lim Al Run));[rewrite Tag;reflexivity|].
intros i Lt;left;unfold slot_at,Qz40c.slot_address;replace(32+i*8) with(8*(4+i)) by lia;rewrite Kids by lia;reflexivity.
Qed.
Theorem extension_constructor_graph {F}(start s t:state 64 F) base kinds live nib nlen child ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn_node_new_ext)s ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->
trie_blocks(w2n base)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->has_word s(strlit "child")child ->live_child live child ->evaluate(function_body guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
let more:=fun x=>live x \/x=base in let ks:=extended_kind kinds base extension_block in
trie_blocks(w2n(heap_next base(n2w(trie_block_bytes extension_block))))more ks /\holds(trie_graph_assertion ks more)(memory t).
Proof.
intros M B At Ptr Blocks Graph Ni Nl Ch Valid Run;destruct(node_alloc_site_heap start s (function_body guestFn_node_new_ext) M B eq_refl At) as(hp & Hp & _ & Lim & Al).
rewrite Ptr in Hp;injection Hp as <-;pose proof(path_code _ _ (proj1 M) _ _ At) as C.
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"child"])s) by(intros k [<-|[<-|[<-|[]]]];eexists;eassumption).
destruct(extension_publishes_child s t base nib nlen child ret C Ptr Ni Nl Ch Run) as(Tag & Link).
apply(publish_fresh_graph s t base kinds live extension_block ret Blocks Graph (extension_fresh s t base ret C Ptr Lim Sc Run));[rewrite Tag;reflexivity|].
cbn [stored_edges];rewrite Link;exact(old_child_published live base child Valid).
Qed.
End Qz8dc.

Module Qz8dd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz76b Qz51 Qz782 Qz781 Qz783 Qz191 Qza5 Qz8c Qz49 Qz3c.
Import Qz63 Qz793 Qz76c Qz76d Qz2ff Qz2a0 Qz123 Qz778 Qz4b Qz4d Qz162.
Import Qz29f Qzdb Qz76e Qz769 Qz767 Qz19d Qz46 Qz1c1 Qz75f Qz75e.
Import Qz766 Qz765 Qzd.

Theorem outer_witness_allocation {F}(start s t:state 64 F) scratch p n si (limit:word 64) ret:
mapped start ->reached Qz1d.entry_call start outer_offset_site s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
heap_ptr_at s si ->has_word s(strlit "p")p ->has_word s(strlit "len")n ->w2n scratch+40<=w2n si ->w2n si<=w2n heap_limit ->
w2n p+w2n n<=w2n limit ->evaluate(outer_offset_site,s)=(Some(panSem.Return ret),t) ->
exists u last wit,reached Qz1d.entry_call start input_record_allocation u /\evaluate(input_record_allocation,u)=(Some(panSem.Return ret),last) /\
memory_globals t=memory_globals last /\globals u=globals s /\has_word u(strlit "p")p /\has_word u(strlit "o_npr")(n2w 16) /\
has_word u(strlit "o_wit")wit /\w2n(p+n2w 16)%w+w2n(wit-n2w 16)%w<=w2n limit /\
has_word u(strlit "len")n /\w2n wit<=w2n n.
Proof.
intros M R Sc Hp P Len Low Fit Room E;pose proof(proj1(path_mapped _ _ _ _ M R)) as C.
destruct(returning_sequence outer_check outer_bindings s t ret eq_refl E) as(a & Check & Run).
assert(Args:extra.OPT_MMAP(eval s)[Var Global(strlit "ssz_offs");panLang.Const(n2w 2);panLang.Const(n2w 16);loc "len"]=Some[ValWord scratch;ValWord(n2w 2);ValWord(n2w 16);ValWord n]) by(cbn [extra.OPT_MMAP eval loc];rewrite Sc,Len;reflexivity).
destruct(checked_slice_at_caller s a _ scratch (n2w 16) n 2 p limit C Args ltac:(lia) Check Room) as(wit & F0 & F1 & Bound).
assert(WitBound:w2n wit<=w2n n).
{ destruct(ordinary_call_exit _ _ _ _ _ Check Logic.I)
as(vs & pc & ls & sh & val & z & A & Look & Call & _ & Z).
rewrite Args in A;injection A as <-.
unfold lookup_code in Look;rewrite C,offsets_lookup in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(installed_ssz_offset_range entry z scratch (n2w 16) n 2 1 val C
eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(lia)Call)as(value & Cell & _ & Hi).
pose proof(ssz_offsets_data entry z _ C Call)as Data.
change(memory s(scratch+n2w 8)%w=panSem.Word value)in Cell.
rewrite Z in F1;change(memory z(scratch+n2w 8)%w=panSem.Word wit)in F1.
rewrite(f_equal fst Data:memory z=memory s),Cell in F1;injection F1 as <-;exact Hi. }
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) outer_check eq_refl s a _ C Check) as Data.
assert(G:globals a=globals s) by exact(f_equal snd Data).
assert(Sca:FLOOKUP(globals a)(strlit "ssz_offs")=Some(ValWord scratch)) by(rewrite G;exact Sc).
assert(Pa:has_word a(strlit "p")p) by(unfold has_word;rewrite(Qz3e.framed_sound (strlit "p") outer_check eq_refl _ _ _ Check Logic.I);exact P).
assert(Ra:reached Qz1d.entry_call start outer_bindings a) by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Check)]).
destruct(declared_data_view _ _ _ _ _ _ _ _ _ Ra Run) as(v & last & Read & R1 & Run1 & M1).
destruct(scalar_load_word _ _ _ Read) as(w & ->);pose proof(read_cell_word a (Var Global(strlit "ssz_offs")) scratch w Sca Read) as First;rewrite F0 in First;injection First as <-.
destruct(declared_data_view _ _ _ _ _ _ _ _ _ R1 Run1) as(val & last2 & Read2 & R2 & Run2 & M2).
lazymatch type of Read2 with eval ?st _=_=>set(b:=st) in * end.
destruct(scalar_load_word _ _ _ Read2) as(w & ->).
assert(Addr:eval b(offset_destination 8)=Some(ValWord(scratch+n2w 8)%w)).
{ change(eval b(Op Add[Var Global(strlit "ssz_offs");panLang.Const(n2w 8)])=Some(ValWord(scratch+n2w 8)%w));cbn [eval extra.OPT_MMAP];rewrite(Sca:FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch));change(Some(ValWord(scratch+(n2w 8+n2w 0))%w)=Some(ValWord(scratch+n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(read_cell_word b _ _ _ Addr Read2) as Second;change(memory a(scratch+n2w 8)%w=panSem.Word w) in Second;rewrite F1 in Second;injection Second as <-.
lazymatch type of Run2 with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Pe:has_word en(strlit "p")p) by(unfold en,b;apply bind_other;[discriminate|apply bind_other;[discriminate|exact Pa]]).
assert(O:has_word en(strlit "o_npr")(n2w 16)) by(unfold en,b;apply bind_other;[discriminate|apply bind_same]).
exists en,last2,wit;split;[exact R2|];split;[exact Run2|];split;[exact(eq_trans M1 M2)|];split;[exact G|].
split;[exact Pe|];split;[exact O|];split;[apply bind_same|split;[exact Bound|]].
split;[|exact WitBound].
unfold en,b;apply bind_other;[discriminate|apply bind_other;[discriminate|]].
unfold has_word;rewrite(Qz3e.framed_sound (strlit "len") outer_check eq_refl _ _ _ Check Logic.I);exact Len.
Qed.
End Qz8dd.

Module Qz8de.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz76b Qz51 Qz782 Qz781 Qz783 Qz191 Qza5 Qz8c Qz49 Qz3c.
Import Qz63 Qz793 Qz76c Qz76d Qz2ff Qz2a0 Qz123 Qz778 Qz4b Qz4d Qz162.
Import Qz29f Qzdb Qz76e Qz769 Qz767 Qz19d Qz46 Qz1c1 Qz75f Qz75e.
Import Qz8dd.

Theorem outer_allocation_context {F}(start s t:state 64 F) scratch p n si (limit:word 64) ret:
mapped start ->reached Qz1d.entry_call start outer_offset_site s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
heap_ptr_at s si ->has_word s(strlit "p")p ->has_word s(strlit "len")n ->w2n scratch+40<=w2n si ->w2n si<=w2n heap_limit ->
w2n p+w2n n<=w2n limit ->evaluate(outer_offset_site,s)=(Some(panSem.Return ret),t) ->
exists u last wit,reached Qz1d.entry_call start input_record_allocation u /\evaluate(input_record_allocation,u)=(Some(panSem.Return ret),last) /\
memory_globals t=memory_globals last /\globals u=globals s /\has_word u(strlit "p")p /\has_word u(strlit "o_npr")(n2w 16) /\
has_word u(strlit "o_wit")wit /\w2n(p+n2w 16)%w+w2n(wit-n2w 16)%w<=w2n limit.
Proof.
intros M R Sc Hp P Len Low Fit Room Run.
destruct(outer_witness_allocation start s t scratch p n si limit ret M R Sc Hp P Len Low Fit Room Run)
as(u & last & wit & At & Eval & Data & G & Ptr & Npr & Wit & Bound & _).
exists u,last,wit;exact(conj At(conj Eval(conj Data(conj G(conj Ptr(conj Npr(conj Wit Bound))))))).
Qed.
End Qz8de.

Module Qz8df.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz77e Qz777 Qz162 Qz72 Qz774 Qz356 Qz40a Qz2ff.
Theorem witness_preserves_input_fields {F}(start s t:state 64 F) si rq hp scratch ret:
mapped start ->reached Qz1d.entry_call start input_witness_fields s ->has_word s(strlit "si")si ->heap_ptr_at s hp ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n si+96<=w2n rq ->
w2n rq+80<=w2n hp ->w2n hp<=w2n heap_limit ->evaluate(input_witness_fields,s)=(Some(panSem.Return ret),t) ->
allocated_through(w2n hp)(globals t) /\
(forall off,off<40 ->memory t(si+n2w off)%w=memory s(si+n2w off)%w) /\
(forall off,off+8<=80 ->memory t(rq+n2w off)%w=memory s(rq+n2w off)%w).
Proof.
intros M At Si H Sc Low Room Span Cap E.
assert(Bound:w2n hp<dimword 64) by apply w2n_lt.
split;[exact(credit_check_sound _ (unrelated_heap_floor (w2n hp)) _ (decoder_heap_sound (w2n hp)) input_witness_fields ltac:(vm_compute;reflexivity)
s t _ (path_mapped _ _ _ _ M At) ltac:(exists hp;split;[exact H|lia]) E Logic.I)|].
assert(Keep:forall a:word 64,w2n scratch+40<=w2n a ->w2n a+8<=w2n hp ->(w2n a<w2n si+40 \/ w2n si+96<=w2n a) ->memory t a=memory s a).
{ intros a Above Below Sep;apply(witness_fields_frame F start s t si a scratch ret M At);[|lia|exact Above|exact Sep|exact E].
split;[exact Si|];split;[intros key sh Bad;discriminate Bad|];split;[exact Sc|exists hp;auto]. }
split;intros off O;apply Keep;rewrite frame_slot_offset by lia;lia.
Qed.
End Qz8df.

Module Qz8e0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a2 Qz776 Qz77f Qz2a5 Qz2c8 Qz248 Qz321 Qz51 Qz162 Qz40a Qz2ff Qz1af Qz771 Qz774.
Lemma request_record_site:prefix_target(binding_name "rq") [] request_data=Some allocate_requests.
Proof. reflexivity. Qed.
Theorem request_return_floor {F}(s t:state 64 F) hp ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(request_data,s)=(Some(panSem.Return ret),t) ->allocated_through(w2n hp+80)(globals t).
Proof.
intros M H Cap E;destruct(checked_prefix_path _ _ _ _ request_record_site _ _ _ _ _ (reached_root _ _) E) as(b & last & Path & At & _ & Run).
destruct(before_mark_state _ _ _ _ _ Path) as(pre & Cut & Data).
pose proof(full_globals_sound (strlit "heap_ptr") _ (preserves_key_sound (strlit "heap_ptr") 3) (before_mark (binding_name "rq") request_data)
ltac:(vm_compute;reflexivity) s pre _ (proj1 M) Cut) as G.
assert(Hb:heap_ptr_at b hp) by(unfold heap_ptr_at;rewrite <-(f_equal snd Data:globals pre=globals b),G;exact H).
pose proof(decoder_allocation_floor b last _ _ request_record_fields (n2w 80) hp ret eq_refl (path_mapped _ _ _ _ M At) Hb Cap Run) as Floor.
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Run) as(z & Ez & Out);rewrite E in Ez;injection Ez as <-.
rewrite(f_equal snd Out:globals t=globals last);exact Floor.
Qed.
End Qz8e0.

Module Qz8e1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz77e Qz777 Qz162 Qz72 Qz774 Qz356 Qz40a Qz2ff.
Import Qz8df Qz778 Qz776 Qz8e0 Qz768 Qz194 Qz4d Qz4c Qz2a5.
Definition outer_request_binding:=match find_binding(strlit "rq")input_fields with Some q=>q|_=>panLang.Skip end.
Definition outer_request_args:list(exp 64):=[Op Add[loc "np";loc "o_rq"];Op Sub[loc "nlen";loc "o_rq"]].
Lemma outer_request_lookup(raw len:word 64)pc ls rt:lookup_code guest_table(strlit "decode_requests")[ValWord raw;ValWord len]=Some(pc,(ls,rt)) ->
pc=request_data /\ls=(FEMPTY |+ (strlit "p",ValWord raw) |+ (strlit "len",ValWord len)).
Proof.
assert(Fn:FLOOKUP guest_table(strlit "decode_requests")=Some([(strlit "p",One);(strlit "len",One)],(request_data,One))) by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros [= <- <- <-];auto|discriminate]. Qed.
Theorem outer_request_fields {F}(start s t:state 64 F) si rq scratch raw len n ret
(table:(word 64->word_lab 64)-> word 64->Prop):
(forall m m' ptr,table m ptr ->(forall off,off+8<=80 ->m'(ptr+n2w off)%w=m(ptr+n2w off)%w) ->table m' ptr) ->
(forall (entry z:state 64 F) v,mapped entry ->heap_ptr_at entry rq ->FLOOKUP(globals entry)(strlit "ssz_offs")=Some(ValWord scratch) ->
has_word entry(strlit "p")raw ->has_word entry(strlit "len")len ->evaluate(request_data,entry)=(Some(panSem.Return v),z) ->
v=ValWord rq /\table(memory z)rq) ->
mapped start ->reached Qz1d.entry_call start outer_request_binding s ->has_word s(strlit "si")si ->heap_ptr_at s rq ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n si+96<=w2n rq ->w2n rq<=w2n heap_limit ->
memory s(si+n2w 16)%w=panSem.Word(n2w n) ->extra.OPT_MMAP(eval s)outer_request_args=Some[ValWord raw;ValWord len] ->
evaluate(outer_request_binding,s)=(Some(panSem.Return ret),t) ->
allocated_through(w2n rq+80)(globals t) /\memory t(si+n2w 16)%w=panSem.Word(n2w n) /\memory t(si+n2w 32)%w=panSem.Word rq /\table(memory t)rq.
Proof.
intros Transport Decode M Site Si H Sc Low Room Hi Vh A E;pose proof(path_mapped _ _ _ _ M Site) as Ms.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ Site E) as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Call & Shape & Cont & Body & ->).
change(extra.OPT_MMAP(eval s)outer_request_args=Some vs) in Args;rewrite A in Args;injection Args as <-.
rewrite(proj1 Ms) in Look;destruct(outer_request_lookup _ _ _ _ _ Look) as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en) in * end.
destruct(Decode entry z val Ms H Sc eq_refl eq_refl Call) as(-> & Table).
destruct(request_return_floor entry z rq _ Ms H Hi Call) as(hp & Hz & Span & Bound).
assert(Addr:w2n(si+n2w 16)%w=w2n si+16) by(apply frame_slot_offset;pose proof(w2n_lt rq);lia).
pose proof(request_decoder_frame entry z scratch rq (si+n2w 16)%w _ Ms H Sc ltac:(lia) ltac:(lia) Hi Call) as Word.
assert(Sz:FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch)).
{ rewrite(full_globals_sound (strlit "ssz_offs") _ (preserves_key_sound (strlit "ssz_offs") 6) request_data eq_refl entry z _ (proj1 Ms) Call);exact Sc. }
destruct(return_after_store _ _ _ _ _ _ Body) as(u & Put & Run).
lazymatch type of Put with evaluate(_,?st)=_=>set(b:=st) in * end.
assert(Sib:has_word b(strlit "si")si) by(apply bind_other;[discriminate|exact Si]).
destruct(stored_word b u _ (loc "rq") _ rq (increment_eval _ _ _ (n2w 32) Sib) (bind_same _ _ _) Put) as(_ & Ptr & Other).
destruct(store_keeps_bindings _ _ _ _ Put) as(Loc & Gl).
assert(R:reached Qz1d.entry_call start input_witness_fields u) by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
destruct(witness_preserves_input_fields start u last si rq hp scratch ret M R ltac:(unfold has_word;rewrite Loc;exact Sib)
ltac:(unfold heap_ptr_at;rewrite Gl;exact Hz) ltac:(rewrite Gl;exact Sz) Low Room Span Bound Run) as((fin & Fg & Fin) & Fields & Rows).
assert(Slot:w2n(si+n2w 32)%w=w2n si+32) by(apply frame_slot_offset;pose proof(w2n_lt rq);lia).
split;[exists fin;split;[exact Fg|lia]|].
split;[change(memory last(si+n2w 16)%w=panSem.Word(n2w n));rewrite Fields by lia;rewrite Other by(intro Eq;apply(f_equal w2n) in Eq;lia);exact(eq_trans Word Vh)|].
split;[change(memory last(si+n2w 32)%w=panSem.Word rq);rewrite Fields by lia;exact Ptr|].
change(table(memory last)rq);apply(Transport _ _ rq Table);intros off B;rewrite Rows by exact B;apply Other.
intro Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz8e1.

Module Qz8e2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz77e Qz777 Qz162 Qz72 Qz774 Qz356 Qz40a Qz2ff.
Import Qz8df Qz778 Qz776 Qz8e0 Qz768 Qz194 Qz4d Qz4c Qz2a5.
Import Qz8e1 Qz7e3 Qz75e Qz51.
Import lemmas.
Lemma version_count_lookup(bytes:word 64) pc ls rt:lookup_code guest_table(strlit "ssz_fixed_list_count")
[ValWord bytes;ValWord(n2w 32);ValWord(n2w 9223372036854775807)]=Some(pc,(ls,rt)) ->
pc=function_body guestFn_ssz_fixed_list_count /\ls=(FEMPTY |+ (strlit "len",ValWord bytes) |+ (strlit "sz",ValWord(n2w 32)) |+ (strlit "lim",ValWord(n2w 9223372036854775807))).
Proof.
assert(Fn:FLOOKUP guest_table(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(function_body guestFn_ssz_fixed_list_count,One))) by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros [= <- <- <-];auto|discriminate]. Qed.
Theorem installed_version_count {F}(start s t:state 64 F) si vh rq ret:
mapped start ->reached Qz1d.entry_call start input_fields s ->has_word s(strlit "si")si ->
has_word s(strlit "o_vh")vh ->has_word s(strlit "o_rq")rq ->w2n vh<=w2n rq ->w2n rq<=2^32 ->w2n si+96<dimword 64 ->
evaluate(input_fields,s)=(Some(panSem.Return ret),t) ->
exists n u last,n=(w2n rq-w2n vh)/32 /\n<=2^32/32 /\reached Qz1d.entry_call start outer_request_binding u /\
evaluate(outer_request_binding,u)=(Some(panSem.Return ret),last) /\globals last=globals t /\memory last=memory t /\
memory u(si+n2w 16)%w=panSem.Word(n2w n) /\globals u=globals s /\
forall k,k<>strlit "nvh" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M Site Si Vh Rq Ord Cap Fit E;pose proof(path_mapped _ _ _ _ M Site) as Ms.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ Site E) as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Call & Shape & Cont & Body & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Rq,Vh in Args;injection Args as <-.
rewrite(proj1 Ms) in Look;destruct(version_count_lookup _ _ _ _ Look) as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en) in * end.
pose proof(fixed_count_data entry z val (n2w 32) (proj1 Ms) eq_refl ltac:(discriminate) Call) as Clean.
pose proof(fixed_list_count_answer entry z (rq-vh)%w 32 val (proj1 Ms) eq_refl eq_refl ltac:(lia) Call) as Answer.
rewrite word_sub_w2n in Answer by(apply WORD_LS;exact Ord);subst val.
set(n:=(w2n rq-w2n vh)/32) in *.
destruct(return_after_store _ _ _ _ _ _ Body) as(b & P8 & T8);destruct(return_after_store _ _ _ _ _ _ T8) as(c & P16 & T16);
destruct(return_after_store _ _ _ _ _ _ T16) as(u & P24 & Run).
lazymatch type of P8 with evaluate(_,?st)=_=>set(en:=st) in * end.
destruct(store_keeps_bindings _ _ _ _ P8) as(Lb & Gb);destruct(store_keeps_bindings _ _ _ _ P16) as(Lc & Gc);destruct(store_keeps_bindings _ _ _ _ P24) as(Lu & Gu).
assert(Sib:has_word b(strlit "si")si) by(unfold has_word;rewrite Lb;apply bind_other;[discriminate|exact Si]).
assert(Sic:has_word c(strlit "si")si) by(unfold has_word;rewrite Lc;exact Sib).
assert(Nb:has_word b(strlit "nvh")(n2w n)) by(unfold has_word;rewrite Lb;apply bind_same).
destruct(stored_word b c _ (loc "nvh") _ _ (increment_eval _ _ _ (n2w 16) Sib) Nb P16) as(_ & W & _).
lazymatch type of T16 with evaluate(?p,c)=_=>assert(Rc:reached Qz1d.entry_call start p c) by(eapply reached_child;[eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ P8)]|exact(seq_right_run _ _ _ _ P16)]) end.
assert(Ru:reached Qz1d.entry_call start outer_request_binding u) by(eapply reached_child;[exact Rc|exact(seq_right_run _ _ _ _ P24)]).
assert(Saved:memory u(si+n2w 16)%w=memory c(si+n2w 16)%w).
{ eapply(store_above c u _ _ _ (w2n si+24) (path_mapped _ _ _ _ M Rc)(increment_eval _ _ _ (n2w 24) Sic));[rewrite frame_slot_offset by lia;lia|exact P24|rewrite frame_slot_offset by lia;lia]. }
exists n,u,last;split;[reflexivity|];split;[unfold n;apply N.Div0.div_le_mono;lia|];split;[exact Ru|];split;[exact Run|].
split;[reflexivity|];split;[reflexivity|];split;[rewrite Saved;exact W|];split;[rewrite Gu,Gc,Gb;exact(f_equal snd Clean)|].
intros k Ne;rewrite Lu,Lc,Lb;unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qz8e2.

Module Qz8e3.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Import Qz7d4 Qz7d5.
Import Qz7d6.
Import Qz7d7.
Import Qz7d8 Qz3d Qz33d.
Import Qz7d9 Qz7bd Qz6 Qz31.
Import Qz7db Qz7dc Qz7de Qz7dd.
Import Qz7df.
Import Qz7e2 Qz75e.
Import Qzd Qz763 Qz764 Qz765.

Import Qz7e4 Qz387 Qz8c.
Import Qz7e5 Qz766.
Import Qz37f Qz4c Qz771.
Import Qz7e3 Qz7e6.
Import Qz7e7.
Import Qz7e8.
Import Qz7e9 Qz7ea Qz776.
Import Qz7eb Qz772.
Import Qz7ec.
Theorem decoder_request_counts {F}(s t:state 64 F) scratch hp base len ret:mapped s ->heap_ptr_at s hp ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "p")base ->has_word s(strlit "len")len ->w2n len<=2^32 ->
evaluate(request_data,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp /\bounded_request_table(memory t)hp.
Proof.
intros M H Sc Room Fit P L Cap E;destruct(returning_sequence request_initial_guard request_body s t ret eq_refl E) as(b & Gate & Rest).
destruct(passed_ssz_guard_state s b _ _ (proj1 M) Gate) as(_ & ->).
destruct(returned_decl _ _ _ _ _ _ _ Rest) as(v & last & Init & Run & ->);injection Init as <-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s) in Run.
assert(No:@return_spec F (fun _=>False) request_loop) by(apply while_return_spec;intros x y v Run0;exact(ordinary_or_raise_sound (scratch_row request_row_args) eq_refl _ _ _ Run0)).
destruct(seq_return_after request_loop (Seq request_offsets_call allocate_requests) en last ret No Run) as(u & Scan & Rest2).
destruct(scratch_scan_frame request_row_args 5 scratch hp 0 en u Sc ltac:(apply bind_same) ltac:(lia) ltac:(lia) Room Scan) as(_ & Gu).
pose proof(mapped_preserved _ _ _ _ Scan (M:mapped en)) as Mu.
assert(Pe:has_word en(strlit "p")base) by(apply bind_other;[discriminate|exact P]).
assert(Le:has_word en(strlit "len")len) by(apply bind_other;[discriminate|exact L]).
pose proof(nested_stride_sound(strlit "p")request_loop 0 eq_refl en base Pe) as Pu;
pose proof(nested_stride_sound(strlit "len")request_loop 0 eq_refl en len Le) as Lu;rewrite Scan,(proj1 WORD_ADD_0) in Pu,Lu.
destruct(returning_sequence request_offsets_call allocate_requests u last ret eq_refl Rest2) as(z & Check & Alloc).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 4) request_offsets_call eq_refl u z _ (proj1 Mu) Check) as Read.
assert(Hz:heap_ptr_at z hp) by(unfold heap_ptr_at;rewrite(f_equal snd Read:globals z=globals u),Gu;exact H).
assert(Su:FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch)) by(rewrite Gu;exact Sc).
pose proof(request_check_validates u z scratch len (proj1 Mu) Su Lu Check) as Valid.
pose proof(proj1(discard_done _ _ _ _ Check)) as Lz.
exact(allocated_request_counts z last scratch hp base len ret (mapped_preserved _ _ _ _ Check Mu) Hz Fit
ltac:(rewrite(f_equal snd Read:globals z=globals u);exact Su) ltac:(unfold has_word;rewrite Lz;exact Pu)
ltac:(unfold has_word;rewrite Lz;exact Lu) Cap ltac:(rewrite(f_equal fst Read:memory z=memory u);exact Valid) Alloc).
Qed.
End Qz8e3.

Module Qz8e4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qz5 Qz3 Qz1 Qz46 Qz63 Qz70 Qz3c Qz191 Qza5 Qz4d Qz195 Qz4c Qz159 Qz3e Qz180 Qz7f Qz760 Qz773.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7b1 Qz7e3 Qz75e Qz80e Qz80d.
Import Qz49 Qz8c Qz322.
Import Qz7e5 Qz766 Qz3d Qzd Qz763.
Import Qz75d Qz80f Qz7e9 Qz7e Qz1a3.
Import Qz810 Qz2a0 Qz464 Qz123 Qz51 Qz17.
Theorem reached_payload_offsets {F}(start s t:state 64 F) root scratch len (v:string->word 64) out:
mapped s ->reached root start payload_offset_stage s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
has_word s(strlit "len")len ->(forall k,In k payload_offset_names ->has_word s(strlit k)(v k)) ->w2n scratch+32<dimword 64 ->
evaluate(payload_offset_stage,s)=(Some(panSem.Return out),t) ->
exists u,reached root start payload_checked_tail u /\mapped u /\locals u=locals s /\globals u=globals s /\
w2n(v "o_extra")<=w2n(v "o_txs") /\w2n(v "o_txs")<=w2n(v "o_wd") /\w2n(v "o_wd")<=w2n(v "o_bal") /\w2n(v "o_bal")<=w2n len /\
evaluate(payload_checked_tail,u)=(Some(panSem.Return out),t).
Proof.
intros M Site Sc L Vars Fit E;rewrite installed_offset_writes in E,Site.
destruct(store_payload_offsets_sound payload_offset_names 0 _ s t scratch v out Sc Vars ltac:(change(w2n scratch+0+8*4<dimword 64);lia) E)
as(b & Lb & Gb & (E0 & E1 & E2 & E3 & _) & _ & Path & Run).
destruct(returning_sequence payload_offsets_call payload_checked_tail _ _ _ eq_refl Run) as(u & Call & Tail).
pose proof(evaluate_code_invariant _ _ _ _ E) as C1;pose proof(evaluate_code_invariant _ _ _ _ Run) as C2.
assert(C:code b=guest_table) by(rewrite <-C2,C1;exact(proj1 M)).
pose proof(payload_check_validates b u scratch len _ _ _ _ C ltac:(rewrite Gb;exact Sc) ltac:(unfold has_word;rewrite Lb;exact L) E0 E1 E2 E3 Call) as(A & B & D & Z).
assert(R:reached root start payload_checked_tail u) by(eapply reached_child;[exact(Path root start Site)|exact(seq_right_run _ _ _ _ Call)]).
assert(G:globals u=globals b).
{ pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) payload_offsets_call ltac:(vm_compute;reflexivity) b u None C Call) as Data;exact(f_equal snd Data). }
assert(Loc:locals u=locals b) by(destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I) as(? & ? & ? & ? & ? & ? & _ & _ & _ & _ & ->);reflexivity).
assert(Mu:mapped u) by(pose proof(mapped_preserved _ _ _ _ E M) as Mt;unfold mapped in *;destruct(evaluate_invariants _ _ _ _ Tail) as(Dom & _);rewrite <-(evaluate_code_invariant _ _ _ _ Tail),<-Dom;exact Mt).
exists u;repeat first[assumption|split|congruence].
Qed.
End Qz8e4.

Module Qz8e5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qz5 Qz3 Qz1 Qz46 Qz63 Qz70 Qz3c Qz191 Qza5 Qz4d Qz195 Qz4c Qz159 Qz3e Qz180 Qz7f Qz760 Qz773.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7b1 Qz7e3 Qz75e Qz80e Qz80d.
Definition payload_bal_suffix:=match after_fixed_count with Seq _ (Seq _ q)=>q|_=>panLang.Skip end.
Lemma installed_balance_suffix:payload_suffix_frame 64 payload_bal_suffix.
Proof. repeat first[apply payload_suffix_store;[lia|apply payload_scalar_op|]|apply payload_suffix_return]. Qed.
Theorem payload_count_stores {F}(s t:state 64 F) pl wd len bal out:has_word s(strlit "pl")pl ->
has_word s(strlit "nwd")wd ->has_word s(strlit "len")len ->has_word s(strlit "o_bal")bal ->w2n pl+136<dimword 64 ->
evaluate(after_fixed_count,s)=(Some(panSem.Return out),t) ->
memory t(pl+n2w 56)%w=panSem.Word wd /\memory t(pl+n2w 72)%w=panSem.Word(len-bal)%w.
Proof.
intros P W L B Fit E;destruct(return_after_store _ _ _ _ _ _ E) as(u & P48 & Next).
destruct(return_after_store _ _ _ _ _ _ Next) as(v & P56 & Bal).
destruct(return_after_store _ _ _ _ _ _ Bal) as(y & P64 & Final).
destruct(return_after_store _ _ _ _ _ _ Final) as(z & P72 & Header).
pose proof(proj1(store_keeps_bindings _ _ _ _ P48)) as U;pose proof(proj1(store_keeps_bindings _ _ _ _ P56)) as V;
pose proof(proj1(store_keeps_bindings _ _ _ _ P64)) as Y;pose proof(proj1(store_keeps_bindings _ _ _ _ P72)) as Z.
assert(Slots:forall st:state 64 F,locals st=locals s ->forall k w,has_word s k w ->has_word st k w) by(intros st K k w;unfold has_word;rewrite K;auto).
destruct(stored_word u v _ (loc "nwd") _ wd (increment_eval _ _ _ _ (Slots u U _ _ P))(Slots u U _ _ W) P56) as(_ & A & _).
assert(D:eval y(Op Sub[loc "len";loc "o_bal"])=Some(ValWord(len-bal)%w)) by(cbn [eval loc extra.OPT_MMAP];rewrite Y,V,U,L,B;reflexivity).
destruct(stored_word y z _ _ _ _ (increment_eval _ _ _ _ (Slots y ltac:(congruence) _ _ P)) D P72) as(_ & C & _).
pose proof(proj2(proj2(installed_balance_suffix F v t pl wd out (Slots v ltac:(congruence) _ _ P)(Slots v ltac:(congruence) _ _ W) Fit Bal))) as Keep56.
pose proof(proj2(proj2(installed_header_suffix F z t pl wd out (Slots z ltac:(congruence) _ _ P)(Slots z ltac:(congruence) _ _ W) Fit Header))) as Keep72.
split;[rewrite Keep56|rewrite Keep72];auto;left;rewrite frame_slot_offset by lia;lia.
Qed.
End Qz8e5.

Module Qz8e6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz46 Qz63 Qz70 Qz3c Qz191 Qza5 Qz4d Qz195 Qz4c Qz159 Qz3e Qz180 Qz7f Qz760 Qz773.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7b1 Qz7e3 Qz75e Qz80e Qz80d.
Import Qz8e5 Qz17 Qz51 Qz75d.
Import lemmas.
Lemma payload_withdrawal_lookup(bytes:word 64) pc ls rt:lookup_code guest_table(strlit "ssz_fixed_list_count")
[ValWord bytes;ValWord(n2w 44);ValWord(n2w 9223372036854775807)]=Some(pc,(ls,rt)) ->
pc=function_body guestFn_ssz_fixed_list_count /\ ls=(FEMPTY |+ (strlit "len",ValWord bytes) |+ (strlit "sz",ValWord(n2w 44)) |+ (strlit "lim",ValWord(n2w 9223372036854775807))).
Proof.
assert(Fn:FLOOKUP guest_table(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(function_body guestFn_ssz_fixed_list_count,One))) by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros [= <- <- <-];auto|discriminate]. Qed.
Theorem payload_withdrawal_result {F}(s t:state 64 F) pl len bal wd out:
code s=guest_table ->has_word s(strlit "pl")pl ->has_word s(strlit "len")len ->
has_word s(strlit "o_bal")bal ->has_word s(strlit "o_wd")wd ->w2n pl+136<dimword 64 ->
evaluate(payload_nwd_call,s)=(Some(panSem.Return out),t) ->
out=ValWord pl /\globals t=globals s /\
memory t(pl+n2w 56)%w=panSem.Word(n2w(w2n(bal-wd)%w/44)) /\memory t(pl+n2w 72)%w=panSem.Word(len-bal)%w /\
forall a,w2n a<w2n pl+48 \/ w2n pl+136<=w2n a ->memory t a=memory s a.
Proof.
intros Code P L B W Fit E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & last & Args & Look & Call & Run & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite B,W in Args;injection Args as <-.
rewrite Code in Look;destruct(payload_withdrawal_lookup _ _ _ _ Look) as[-> ->].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(fixed_count_data st z val (n2w 44) Code eq_refl ltac:(discriminate) Call) as Clean;
pose proof(fixed_list_count_answer st z (bal-wd)%w 44 val Code eq_refl eq_refl ltac:(lia) Call) as -> end.
set(cnt:=n2w(w2n(bal-wd)%w/44):word 64).
set(b:=set_var(strlit "nwd")(ValWord cnt)(set_locals(locals s)z)).
change(evaluate(after_fixed_count,b)=(Some(panSem.Return out),last)) in Run.
assert(K:forall k w,k<>strlit "nwd" ->has_word s k w ->has_word b k w) by(intros k w Ne Hw;unfold b;apply bind_other;[congruence|exact Hw]).
assert(Nw:has_word b(strlit "nwd")cnt) by apply bind_same.
destruct(installed_withdrawal_suffix F b last pl cnt out (K (strlit "pl") _ ltac:(discriminate) P) Nw Fit Run) as(Out & Gl & Keep).
destruct(payload_count_stores b last pl cnt len bal out (K (strlit "pl") _ ltac:(discriminate) P) Nw (K (strlit "len") _ ltac:(discriminate) L) (K (strlit "o_bal") _ ltac:(discriminate) B) Fit Run) as(A & C).
split;[exact Out|];split;[exact(eq_trans Gl(f_equal snd Clean))|];split;[exact A|];split;[exact C|].
intros a S;exact(eq_trans(Keep a S)(f_equal(fun obs=>fst obs a)Clean)).
Qed.
End Qz8e6.

Module Qz8e7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qz5 Qz3 Qz1 Qz46 Qz63 Qz70 Qz3c Qz191 Qza5 Qz4d Qz195 Qz4c Qz159 Qz3e Qz180 Qz7f Qz760 Qz773.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7b1 Qz7e3 Qz75e Qz80e Qz80d.
Import Qz8e6 Qz805 Qz7fa.
Import lemmas.
Theorem returned_payload_hash_inputs {F}(s t:state 64 F) pl hp scratch arr n len bal wd out:
code s=guest_table ->has_word s(strlit "pl")pl ->has_word s(strlit "len")len ->has_word s(strlit "o_bal")bal ->has_word s(strlit "o_wd")wd ->
w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->w2n scratch+32<=w2n pl ->w2n pl+136<=w2n hp ->
payload_count_at(memory s)pl 24 ->memory s(pl+n2w 32)%w=panSem.Word arr ->memory s(pl+n2w 40)%w=panSem.Word(n2w n) ->
n<=2^32 ->(0<n ->w2n pl+136<=w2n arr) ->w2n arr+16*n<=w2n hp ->tx_lengths(memory s)arr n ->
evaluate(payload_nwd_call,s)=(Some(panSem.Return out),t) ->
out=ValWord pl /\globals t=globals s /\payload_hash_inputs(memory t)pl hp scratch.
Proof.
intros Code P L B W Ord Cap Low Room (extra & Bound & Word) Ptr Count N Sep Span Sizes E.
assert(Fit:w2n pl+136<dimword 64) by(pose proof(w2n_lt hp);lia).
destruct(payload_withdrawal_result s t pl len bal wd out Code P L B W Fit E) as(Out & G & WCount & BCount & Keep).
split;[exact Out|];split;[exact G|];split;[exact Low|];split;[exact Room|].
assert(Early:forall off,off<48 ->memory t(pl+n2w off)%w=memory s(pl+n2w off)%w) by(intros off H;apply Keep;left;rewrite frame_slot_offset by lia;lia).
split;[exists extra;rewrite Early by lia;auto|].
split;[exists(w2n(bal-wd)%w/44);split;[rewrite word_sub_w2n by(apply WORD_LS;lia);apply N.le_trans with (m:=w2n bal-w2n wd);[apply N.div_le_upper_bound;lia|lia]|exact WCount]|].
split;[exists(w2n(len-bal)%w);split;[rewrite word_sub_w2n by(apply WORD_LS;lia);lia|rewrite n2w_w2n;exact BCount]|].
exists arr,n;rewrite !Early by lia;split;[exact Ptr|];split;[exact Count|];split;[exact N|];split;[intros Pos;specialize(Sep Pos);lia|];split;[exact Span|].
intros j J;destruct(Sizes j J) as(bytes & Limit & Cell);exists bytes;split;[exact Limit|rewrite Keep;[exact Cell|right]].
unfold tx_length_cell;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);specialize(Sep ltac:(lia));lia.
Qed.
End Qz8e7.

Module Qz8e8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qz5 Qz3 Qz1 Qz46 Qz63 Qz70 Qz3c Qz191 Qza5 Qz4d Qz195 Qz4c Qz159 Qz3e Qz180 Qz7f Qz760 Qz773.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7b1 Qz7e3 Qz75e Qz80e Qz80d.
Import Qz8e6 Qz805 Qz7fa.
Import lemmas.
Import Qz8e7 Qz761 Qz7e Qz1a3 Qz162 Qz72 Qz356 Qz774 Qz40a Qz4b Qz17 Qz75c.
Lemma split_payload_floor {F} low:@credit_effect(allocated_through low) F payload_split_binding.
Proof. apply(credit_check_sound _ (unrelated_heap_floor low) _ (decoder_heap_sound low));vm_compute;reflexivity. Qed.
Theorem split_payload_hash_inputs {F}(start s t:state 64 F) pl hp scratch base lo wd bal len out:
mapped start ->mapped s ->reached Qz1d.entry_call start payload_split_binding s ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n scratch+32<=w2n pl ->w2n pl+136<=w2n hp ->
has_word s(strlit "pl")pl ->has_word s(strlit "p")base ->has_word s(strlit "o_txs")lo ->has_word s(strlit "o_wd")wd ->
has_word s(strlit "o_bal")bal ->has_word s(strlit "len")len ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->
payload_count_at(memory s)pl 24 ->evaluate(payload_split_binding,s)=(Some(panSem.Return out),t) ->
exists fin,heap_ptr_at t fin /\w2n fin<=w2n heap_limit /\out=ValWord pl /\payload_hash_inputs(memory t)pl fin scratch.
Proof.
intros Ms M Site H Hi Low Room P Base Lo W B L O1 O2 Cap (extra & Bound & Extra) E.
pose proof(split_payload_floor (w2n hp) s t _ M ltac:(exists hp;split;[exact H|lia]) E I) as(fin & Hp & Final).
destruct(payload_split_result s t hp base lo wd out M H Hi Base Lo W O1 ltac:(lia) E)
as(arr & n & b & last & Small & Sizes & Where & (top & Top & Space) & Tx & Local & Mb & Frame & Run & Mem & Gl).
assert(Fit:w2n pl+136<dimword 64) by(pose proof(w2n_lt hp);lia).
assert(Pl:has_word b(strlit "pl")pl) by(unfold has_word;rewrite Local by discriminate;exact P).
assert(Sep:0<n ->w2n pl+136<=w2n arr) by(intro Pos;rewrite Where by exact Pos;exact Room).
destruct(payload_transaction_fields b last pl arr n out Pl Tx Fit Sep ltac:(pose proof(w2n_lt top);lia) Sizes Run)
as(u & Ptr & Count & Lens & Untouched & LocU & Gu & End).
assert(Inherit:forall k w,k<>strlit "txs" ->has_word s k w ->has_word u k w) by(intros k w Ne;unfold has_word;rewrite LocU,Local by exact Ne;auto).
assert(Early:memory u(pl+n2w 24)%w=panSem.Word(n2w extra)).
{ rewrite Untouched;[rewrite(Frame start Ms Site ltac:(lia));[exact Extra|rewrite frame_slot_offset by lia;lia]| |];
intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
pose proof(evaluate_code_invariant _ _ _ _ End) as C1;pose proof(evaluate_code_invariant _ _ _ _ Run) as C2.
assert(C:code u=guest_table) by(rewrite <-C1,C2;exact(proj1 Mb)).
pose proof(Inherit (strlit "pl") pl ltac:(discriminate) P) as Pu.
pose proof(Inherit (strlit "len") len ltac:(discriminate) L) as Lu.
pose proof(Inherit (strlit "o_bal") bal ltac:(discriminate) B) as Bu.
pose proof(Inherit (strlit "o_wd") wd ltac:(discriminate) W) as Wu.
pose proof(proj1(proj2(payload_withdrawal_result u last pl len bal wd out C Pu Lu Bu Wu Fit End))) as G.
change(FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord fin)) in Hp.
rewrite <-Gl,G,Gu,Top in Hp;injection Hp as <-.
destruct(returned_payload_hash_inputs u last pl top scratch arr n len bal wd out C Pu Lu Bu Wu O2 Cap Low ltac:(lia)
ltac:(exists extra;auto) Ptr Count ltac:(lia) Sep (proj1 Space) Lens End) as(Out & _ & Hash).
exists top;split;[unfold heap_ptr_at;rewrite <-Gl,G,Gu;exact Top|];split;[lia|];split;[exact Out|rewrite <-Mem;exact Hash].
Qed.
End Qz8e8.

Module Qz8e9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qz5 Qz3 Qz1 Qz46 Qz63 Qz70 Qz3c Qz191 Qza5 Qz4d Qz195 Qz4c Qz159 Qz3e Qz180 Qz7f Qz760 Qz773.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7b1 Qz7e3 Qz75e Qz80e Qz80d.
Import Qz49 Qz8c Qz322.
Import Qz7e5 Qz766 Qz3d Qzd Qz763.
Import Qz75d Qz80f Qz7e9 Qz7e Qz1a3.
Import Qz810 Qz2a0 Qz464 Qz123 Qz51 Qz17.
Import Qz8e4 Qz8e8 Qz162 Qz4b Qz805 Qz76f Qz37f Qz761 Qz1d.
Import lemmas.
Definition decoder_hash_result {F}(t:state 64 F) pl scratch out:=exists fin,heap_ptr_at t fin /\w2n fin<=w2n heap_limit /\
out=ValWord pl /\payload_hash_inputs(memory t)pl fin scratch.
Definition checked_extra_guard:=match payload_checked_tail with Seq g _=>g|_=>panLang.Skip end.
Theorem checked_payload_tail_result {F}(start s t:state 64 F) hp hash pl base extra lo wd bal len out:
mapped start ->mapped s ->reached Qz1d.entry_call start payload_checked_tail s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
w2n hash+32<=w2n pl ->w2n pl+136<=w2n hp ->has_word s(strlit "pl")pl ->has_word s(strlit "p")base ->
has_word s(strlit "o_extra")extra ->has_word s(strlit "o_txs")lo ->has_word s(strlit "o_wd")wd ->has_word s(strlit "o_bal")bal ->
has_word s(strlit "len")len ->w2n extra<=w2n lo ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->
evaluate(payload_checked_tail,s)=(Some(panSem.Return out),t) ->decoder_hash_result t pl hash out.
Proof.
intros Ms M Site H Hi Low Room P Base X Lo W B L A C D Cap E.
destruct(returning_sequence checked_extra_guard _ _ _ _ eq_refl E) as(u & Check & Stores).
destruct(passed_ssz_guard_state s u _ (n2w 51)(proj1 M) Check) as(_ & ->).
destruct(return_after_store _ _ _ _ _ _ Stores) as(b & Ptr & Next).
destruct(return_after_store _ _ _ _ _ _ Next) as(z & Count & Run).
destruct(store_keeps_bindings _ _ _ _ Ptr) as(Lb & Gb);destruct(store_keeps_bindings _ _ _ _ Count) as(Lz & Gz).
assert(T:forall k w,has_word s k w ->has_word z k w) by(intros k w;unfold has_word;rewrite Lz,Lb;auto).
assert(Pb:has_word b(strlit "pl")pl) by(unfold has_word;rewrite Lb;exact P).
assert(V:eval b(Op Sub[loc "o_txs";loc "o_extra"])=Some(ValWord(lo-extra)%w)) by(cbn [eval loc extra.OPT_MMAP];rewrite Lb,Lo,X;reflexivity).
destruct(stored_word b z _ _ _ _ (increment_eval b _ _ (n2w 24) Pb) V Count) as(_ & Written & _).
assert(R:reached Qz1d.entry_call start payload_split_binding z).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Check)]|exact(seq_right_run _ _ _ _ Ptr)]|exact(seq_right_run _ _ _ _ Count)]. }
refine(split_payload_hash_inputs start z t pl hp hash base lo wd bal len out Ms (mapped_preserved _ _ _ _ Count(mapped_preserved _ _ _ _ Ptr M)) R
ltac:(unfold heap_ptr_at;rewrite Gz,Gb;exact H) Hi Low Room (T _ _ P)(T _ _ Base)(T _ _ Lo)(T _ _ W)(T _ _ B)(T _ _ L) C D Cap _ Run).
exists(w2n(lo-extra)%w);split;[rewrite word_sub_w2n by(apply WORD_LS;lia);lia|rewrite n2w_w2n;exact Written].
Qed.
End Qz8e9.

Module Qz8ea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qz5 Qz3 Qz1 Qz46 Qz63 Qz70 Qz3c Qz191 Qza5 Qz4d Qz195 Qz4c Qz159 Qz3e Qz180 Qz7f Qz760 Qz773.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7b1 Qz7e3 Qz75e Qz80e Qz80d.
Import Qz49 Qz8c Qz322.
Import Qz7e5 Qz766 Qz3d Qzd Qz763.
Import Qz75d Qz80f Qz7e9 Qz7e Qz1a3.
Import Qz810 Qz2a0 Qz464 Qz123 Qz51 Qz17.
Import Qz8e4 Qz8e8 Qz162 Qz4b Qz805 Qz76f Qz37f Qz761 Qz1d.
Import lemmas.
Import Qz8e9.
Definition payload_word {F}(s:state 64 F)(k:string):word 64:=match FLOOKUP(locals s)(strlit k) with
|Some(Val(panSem.Word w))=>w|_=>n2w 0 end.
Definition offset_locals_ready {F}(s:state 64 F)(keys:list string):=forall k,In k keys ->exists w,has_word s(strlit k)w.
Lemma ready_offset {F}(s:state 64 F) keys:offset_locals_ready s keys ->forall k,In k keys ->has_word s(strlit k)(payload_word s k).
Proof. intros Env k H;destruct(Env k H) as(w & W);unfold payload_word;rewrite W;exact W. Qed.
Definition payload_stage_result keys(p:prog 64):=forall F(start s t:state 64 F) hp hash scratch pl base len out,
mapped start ->mapped s ->reached Qz1d.entry_call start p s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
w2n hash+32<=w2n pl ->w2n pl+136<=w2n hp ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<dimword 64 ->has_word s(strlit "pl")pl ->has_word s(strlit "p")base ->has_word s(strlit "len")len ->
w2n len<=2^32 ->offset_locals_ready s keys ->evaluate(p,s)=(Some(panSem.Return out),t) ->decoder_hash_result t pl hash out.
Lemma offset_stage_result:payload_stage_result payload_offset_names payload_offset_stage.
Proof.
intros F start s t hp hash scratch pl base len out Ms M Site H Hi Low Room Sc Fit P Base L Cap Vars E.
set(v:=payload_word s);pose proof(ready_offset s payload_offset_names Vars) as Ready.
destruct(reached_payload_offsets start s t _ scratch len v out M Site Sc L Ready Fit E)
as(u & R & Mu & Loc & Gl & A & B & C & D & Run).
assert(T:forall k w,has_word s k w ->has_word u k w) by(intros k w;unfold has_word;rewrite Loc;auto).
refine(checked_payload_tail_result start u t hp hash pl base (v "o_extra")(v "o_txs")(v "o_wd")(v "o_bal")len out Ms Mu R
ltac:(unfold heap_ptr_at;rewrite Gl;exact H) Hi Low Room (T _ _ P)(T _ _ Base) _ _ _ _ (T _ _ L) A B (conj C D) Cap Run);
apply T,Ready;cbn;auto.
Qed.
Lemma declare_offset_result keys key op args p:
strlit key<>strlit "pl" ->strlit key<>strlit "p" ->strlit key<>strlit "len" ->
payload_stage_result(key::keys)p ->payload_stage_result keys(Dec(strlit key)One(Op op args)p).
Proof.
intros Npl Np Nlen Inner F start s t hp hash scratch pl base len out Ms M Site H Hi Low Room Sc Fit P Base L Cap Vars E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(v & last & V & Tail & ->);destruct(op_returns_word _ _ _ _ V) as(w & ->).
set(b:=set_var(strlit key)(ValWord w)s) in *.
assert(R:reached Qz1d.entry_call start p b) by(eapply reached_child;[exact Site|eapply dec_run;[exact V|reflexivity]]).
assert(New:offset_locals_ready b(key::keys)).
{ intros nm [<-|K];[exists w;apply bind_same|];destruct(decide(key=nm)) as[->|Ne];[exists w;apply bind_same|].
destruct(Vars nm K) as(old & W);exists old;apply bind_other;[intro Eq;injection Eq;congruence|exact W]. }
exact(Inner F start b last hp hash scratch pl base len out Ms M R H Hi Low Room Sc Fit
(bind_other _ _ _ _ _ Npl P)(bind_other _ _ _ _ _ Np Base)(bind_other _ _ _ _ _ Nlen L) Cap New Tail).
Qed.
Definition payload_offset_decls:=match after_raw_install with Seq _ q=>q|_=>panLang.Skip end.
Theorem bound_offset_decls:payload_stage_result [] payload_offset_decls.
Proof.
do 4 (apply declare_offset_result;[discriminate|discriminate|discriminate|]).
intros F start s t hp hash scratch pl base len out Ms M Site H Hi Low Room Sc Fit P Base L Cap Vars E.
apply(offset_stage_result F start s t hp hash scratch pl base len out Ms M Site H Hi Low Room Sc Fit P Base L Cap);[|exact E].
intros k K;apply Vars;cbn [payload_offset_names List.In] in *;tauto.
Qed.
End Qz8ea.

Module Qz8eb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qz5 Qz3 Qz1 Qz46 Qz63 Qz70 Qz3c Qz191 Qza5 Qz4d Qz195 Qz4c Qz159 Qz3e Qz180 Qz7f Qz760 Qz773.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7b1 Qz7e3 Qz75e Qz80e Qz80d.
Import Qz49 Qz8c Qz322.
Import Qz7e5 Qz766 Qz3d Qzd Qz763.
Import Qz75d Qz80f Qz7e9 Qz7e Qz1a3.
Import Qz810 Qz2a0 Qz464 Qz123 Qz51 Qz17.
Import Qz8e4 Qz8e8 Qz162 Qz4b Qz805 Qz76f Qz37f Qz761 Qz1d.
Import lemmas.
Import Qz8e9.
Import Qz8ea Qz249.
Lemma payload_setup_store a e p:payload_stage_result [] p ->payload_stage_result [](Seq(panLang.Store a e)p).
Proof.
intros Inner F start s t hp hash scratch pl base len out Ms M Site H Hi Low Room Sc Fit P Base L Cap _ E.
destruct(return_after_store _ _ _ _ _ _ E) as(u & Put & Run);destruct(store_keeps_bindings _ _ _ _ Put) as(Loc & Gl).
assert(R:reached Qz1d.entry_call start p u) by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Put)]).
assert(T:forall k w,has_word s k w ->has_word u k w) by(intros k w;unfold has_word;rewrite Loc;auto).
exact(Inner F start u t hp hash scratch pl base len out Ms (mapped_preserved _ _ _ _ Put M) R ltac:(unfold heap_ptr_at;rewrite Gl;exact H)
Hi Low Room ltac:(rewrite Gl;exact Sc) Fit (T _ _ P)(T _ _ Base)(T _ _ L) Cap ltac:(intros k Bad;contradiction) Run).
Qed.
Definition payload_body:=function_body guestFn_decode_payload.
Definition payload_entry_guard:=match payload_body with Seq g _=>g|_=>panLang.Skip end.
Definition payload_alloc_stage:=match payload_body with Seq _ q=>q|_=>panLang.Skip end.
Definition payload_record_setup:=match payload_alloc_stage with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma installed_record_setup:payload_stage_result [] payload_record_setup.
Proof. apply payload_setup_store,payload_setup_store,bound_offset_decls. Qed.
Theorem installed_payload_hash_layout {F}(start s t:state 64 F) hp hash scratch base len out:
mapped start ->mapped s ->reached Qz1d.entry_call start payload_body s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
w2n hash+32<=w2n hp ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<dimword 64 ->
has_word s(strlit "p")base ->has_word s(strlit "len")len ->w2n len<=2^32 ->
evaluate(payload_body,s)=(Some(panSem.Return out),t) ->decoder_hash_result t hp hash out.
Proof.
intros Ms M Site H Hi Low Sc Fit P L Cap E.
destruct(returning_sequence payload_entry_guard payload_alloc_stage _ _ _ eq_refl E) as(u & Guard & Alloc).
destruct(passed_ssz_guard_state s u _ (n2w 50)(proj1 M) Guard) as(_ & ->).
assert(R:reached Qz1d.entry_call start payload_alloc_stage s) by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Guard)]).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Alloc) as(vs & pc & ls & rt & val & z & last & Args & Look & Call & Run & ->).
assert(Entry:Qz7e.entry_call s (strlit "alloc")[panLang.Const(n2w 136)] pc ls rt).
{ exists vs;split;[exact Args|];split;[exact Look|];exact(returned_bind_has_clock _ _ _ _ _ _ _ _ Alloc). }
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as Pc Ls Rt;subst pc ls rt|discriminate].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 136) val (proj1 M) eq_refl Call) as(ptr & Hp & Room & Limit & -> & _ & Gl) end.
change(heap_ptr_at s ptr) in Hp;unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-.
set(top:=heap_next hp(n2w 136));set(b:=set_var(strlit "pl")(ValWord hp)(set_locals(locals s)z)).
assert(Rb:reached Qz1d.entry_call start payload_record_setup b) by(eapply reached_child;[exact R|eapply continuation_run;[exact Entry|exact Call|reflexivity|reflexivity]]).
assert(G:globals b=globals s |+ (strlit "heap_ptr",ValWord top)) by exact Gl.
apply(installed_record_setup F start b last top hash scratch hp base len out Ms (mapped_preserved _ _ _ _ Call M) Rb);
[unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity|exact Limit|exact Low|exact(Room Hi)|rewrite G,FLOOKUP_UPDATE;exact Sc|exact Fit|
apply bind_same|apply bind_other;[discriminate|exact P]|apply bind_other;[discriminate|exact L]|exact Cap|intros k Bad;contradiction|exact Run].
Qed.
End Qz8eb.

Module Qz8ec.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qz5 Qz3 Qz1 Qz46 Qz63 Qz70 Qz3c Qz191 Qza5 Qz4d Qz195 Qz4c Qz159 Qz3e Qz180 Qz7f Qz760 Qz773.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7b1 Qz7e3 Qz75e Qz80e Qz80d.
Import Qz49 Qz8c Qz322.
Import Qz7e5 Qz766 Qz3d Qzd Qz763.
Import Qz75d Qz80f Qz7e9 Qz7e Qz1a3.
Import Qz810 Qz2a0 Qz464 Qz123 Qz51 Qz17.
Import Qz8e4 Qz8e8 Qz162 Qz4b Qz805 Qz76f Qz37f Qz761 Qz1d.
Import lemmas.
Import Qz8e9.
Import Qz8ea Qz249.
Import Qz8eb Qz7fa.
Lemma transport_payload_hash_inputs mem mem' pl hp hp' scratch scratch':
payload_hash_inputs mem pl hp scratch ->w2n hp<=w2n hp' ->w2n scratch'<=w2n scratch ->
(forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n hp ->mem' a=mem a) ->
payload_hash_inputs mem' pl hp' scratch'.
Proof.
intros (Low & Room & X & W & B & arr & n & A & Nw & Small & Sep & Span & Sizes) H S Frame.
assert(Field:forall off,off+8<=136 ->mem'(pl+n2w off)%w=mem(pl+n2w off)%w).
{ intros off F;apply Frame;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Count:forall off,off+8<=136 ->payload_count_at mem pl off ->payload_count_at mem' pl off).
{ intros off Bound (x & Xb & Xv);exists x;rewrite Field by exact Bound;auto. }
split;[lia|];split;[lia|];split;[apply(Count 24);[lia|exact X]|];split;[apply(Count 56);[lia|exact W]|];split;[apply(Count 72);[lia|exact B]|].
exists arr,n;rewrite !Field by lia;split;[exact A|];split;[exact Nw|];split;[exact Small|];split;[intros P;specialize(Sep P);lia|];split;[lia|].
intros j J;destruct(Sizes j J) as(bytes & Cap & Cell);exists bytes;split;[exact Cap|rewrite Frame;[exact Cell| |]];
unfold tx_length_cell;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);specialize(Sep ltac:(lia));lia.
Qed.
Definition before_payload(pl:word 64):word 64:=n2w(w2n pl-32).
Lemma before_payload_end pl:32<=w2n pl ->w2n(before_payload pl)+32=w2n pl.
Proof. intros Low;unfold before_payload;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt pl);lia);lia. Qed.
End Qz8ec.

Module Qz8ed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qz5 Qz3 Qz1 Qz46 Qz63 Qz70 Qz3c Qz191 Qza5 Qz4d Qz195 Qz4c Qz159 Qz3e Qz180 Qz7f Qz760 Qz773.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7b1 Qz7e3 Qz75e Qz80e Qz80d.
Import Qz49 Qz8c Qz322.
Import Qz7e5 Qz766 Qz3d Qzd Qz763.
Import Qz75d Qz80f Qz7e9 Qz7e Qz1a3.
Import Qz810 Qz2a0 Qz464 Qz123 Qz51 Qz17.
Import Qz8e4 Qz8e8 Qz162 Qz4b Qz805 Qz76f Qz37f Qz761 Qz1d.
Import lemmas.
Import Qz8e9.
Import Qz8ea Qz249.
Import Qz8eb Qz8ec Qz768 Qz778 Qz780 Qz2ff Qz2a5 Qz2f5 ProtectedGlobal.
Lemma input_payload_lookup (raw n:word 64) pc ls rt:lookup_code guest_table(strlit "decode_payload")[ValWord raw;ValWord n]=Some(pc,(ls,rt)) ->
pc=payload_body /\ls=(FEMPTY |+ (strlit "p",ValWord raw) |+ (strlit "len",ValWord n)).
Proof.
assert(Fn:FLOOKUP guest_table(strlit "decode_payload")=Some([(strlit "p",One);(strlit "len",One)],(payload_body,One))) by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros [= <- <- <-];auto|discriminate]. Qed.
Theorem input_decodes_hashable_payload {F}(start s t:state 64 F) si pl scratch raw n ret:
mapped start ->reached Qz1d.entry_call start input_payload_binding s ->
has_word s(strlit "si")si ->heap_ptr_at s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n heap_limit ->w2n n<=2^32 ->
extra.OPT_MMAP(eval s)payload_args=Some[ValWord raw;ValWord n] ->evaluate(input_payload_binding,s)=(Some(panSem.Return ret),t) ->
exists u last hp,reached Qz1d.entry_call start input_fields u /\evaluate(input_fields,u)=(Some(panSem.Return ret),last) /\
memory t=memory last /\globals t=globals last /\heap_ptr_at u hp /\w2n hp<=w2n heap_limit /\has_word u(strlit "si")si /\
FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch) /\memory u si=panSem.Word pl /\payload_hash_inputs(memory u)pl hp(before_payload pl) /\
(forall k,k<>strlit "pl" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k).
Proof.
intros M Site Si H Sc Low Room Hi Cap A E;pose proof(path_mapped _ _ _ _ M Site) as Ms.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ Site E) as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Call & Sh & Cont & Body & ->).
rewrite A in Args;injection Args as <-.
rewrite(proj1 Ms) in Look;destruct(input_payload_lookup _ _ _ _ _ Look) as[-> ->].
assert(Before:w2n(before_payload pl)+32=w2n pl) by(apply before_payload_end;lia).
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en) in * end.
destruct(installed_payload_hash_layout start entry z pl (before_payload pl) scratch raw n val M Ms Visit H Hi ltac:(lia) Sc
ltac:(pose proof(w2n_lt pl);lia) eq_refl eq_refl Cap Call) as(hp & Hz & Bound & -> & Layout).
destruct(return_after_store _ _ _ _ _ _ Body) as(u & Put & Tail).
lazymatch type of Put with evaluate(_,?b)=_=>set(inst:=b) in * end.
assert(Sib:has_word inst(strlit "si")si) by(apply bind_other;[discriminate|exact Si]).
pose proof(increment_eval inst(strlit "si")si(n2w 0) Sib) as Dest;rewrite(proj1 WORD_ADD_0) in Dest.
destruct(stored_word inst u _ (loc "pl") si pl Dest (bind_same _ _ _) Put) as(_ & W & Rest).
destruct(store_keeps_bindings _ _ _ _ Put) as(Loc & G).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch)).
{ rewrite(full_globals_sound (strlit "ssz_offs") _ (preserves_key_sound (strlit "ssz_offs") 6) payload_body eq_refl entry z _ (proj1 Ms) Call);exact Sc. }
exists u,last,hp;split;[eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]|];split;[exact Tail|].
split;[reflexivity|];split;[reflexivity|];split;[unfold heap_ptr_at;rewrite G;exact Hz|];split;[exact Bound|].
split;[unfold has_word;rewrite Loc;exact Sib|];split;[rewrite G;exact Sz|];split;[exact W|].
split;[apply(transport_payload_hash_inputs (memory z) _ pl hp hp (before_payload pl) (before_payload pl) Layout ltac:(lia) ltac:(lia));intros a Above _;apply Rest;intro Eq;apply(f_equal w2n) in Eq;lia|].
intros k Diff;rewrite Loc;unfold inst;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qz8ed.

Module Qz8ee.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Import Qz49 Qz162 Qz4b Qz7fa Qz805 Qz8ec Qz8ed Qz768 Qz780 Qz77e Qz777 Qz40a Qz72 Qz774 Qz356 Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem returned_outer_payload_layout {F}(start s t:state 64 F) si pl scratch raw n ret:
mapped start ->reached Qz1d.entry_call start input_payload_binding s ->
has_word s(strlit "si")si ->heap_ptr_at s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n heap_limit ->w2n n<=2^32 ->
extra.OPT_MMAP(eval s)payload_args=Some[ValWord raw;ValWord n] ->evaluate(input_payload_binding,s)=(Some(panSem.Return ret),t) ->
exists fin,heap_ptr_at t fin /\w2n fin<=w2n heap_limit /\ret=ValWord si /\memory t si=panSem.Word pl /\payload_hash_inputs(memory t)pl fin (before_payload pl).
Proof.
intros M Site Si H Sc Low Room Hi Cap A E.
destruct(input_decodes_hashable_payload start s t si pl scratch raw n ret M Site Si H Sc Low Room Hi Cap A E)
as(u & last & hp & At & Run & Mem & Gl & Hu & Bound & Siu & Su & Word & Layout & _).
pose proof(path_mapped _ _ _ _ M At) as Mu.
assert(Floor:allocated_through(w2n hp)(globals last)).
{ exact(credit_check_sound _ (unrelated_heap_floor (w2n hp)) _ (decoder_heap_sound (w2n hp)) input_fields ltac:(vm_compute;reflexivity)
u last _ Mu ltac:(exists hp;split;[exact Hu|lia]) Run Logic.I). }
destruct Floor as(fin & Hfin & Order).
assert(Keep:forall a:word 64,w2n scratch+40<=w2n a ->w2n a+8<=w2n hp ->(a=si \/w2n si+96<=w2n a) ->memory last a=memory u a).
{ intros a Lo Fit Where;apply(input_fields_frame F start u last si a scratch ret M At);[|pose proof(w2n_lt pl);lia|exact Lo|destruct Where as[->|];[left;lia|right;assumption]|exact Run].
split;[exact Siu|];split;[intros k sh Bad;discriminate Bad|];split;[exact Su|exists hp;auto]. }
pose proof(proj1(proj2 Layout)) as PlRoom.
exists fin;split;[unfold heap_ptr_at;rewrite Gl;exact Hfin|];split;[lia|];split;[exact(input_fields_return_value start u last si ret At Siu Run)|].
rewrite Mem;split;[rewrite Keep;[exact Word|exact Low|lia|left;reflexivity]|].
apply(transport_payload_hash_inputs (memory u) _ pl hp fin (before_payload pl)(before_payload pl) Layout ltac:(lia) ltac:(lia)).
intros a Above Fit;rewrite before_payload_end in Above by lia;apply Keep;[lia|exact Fit|right;lia].
Qed.
End Qz8ee.

Module Qz8ef.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Import Qz7d4 Qz7d5.
Import Qz7d6.
Import Qz7d7.
Import Qz7d8 Qz3d Qz33d.
Import Qz7d9 Qz7bd Qz6 Qz31.
Import Qz7db Qz7dc Qz7de Qz7dd.
Import Qz7df.
Import Qz7e2 Qz75e.
Import Qzd Qz763 Qz764 Qz765.

Import Qz7e4 Qz387 Qz8c.
Import Qz7e5 Qz766.
Import Qz37f Qz4c Qz771.
Import Qz7e3 Qz7e6.
Import Qz7e7.
Import Qz7e8.
Import Qz7e9 Qz7ea Qz776.
Import Qz7eb Qz772.
Import Qz7ec.
Import Qz7ed Qz7dd Qz7ef.
Import Qz7f0.
Import Qz7f1 Qz7f2.
Import Qz7f3.
Import Qz7f4 Qz7de.
Import Qz7f5.
Import Qz7d4.
Import Qz7f6 Qz7f7.
Import Qz7f8.
Import Qz7da Qz7d9 Qz7b Qzc Qz10.
Import Qz7f9 Qz7d8.
Import Qz7fa.
Import Qz7fb Qz7fc.
Import Qz7fd.
Import Qz7fe.
Import Qz7ff.
Import Qz800.
Import Qz801.
Import Qz802.
Import Qz803 Qz804.
Import Qz805 Qz806.
Lemma payload_input_heap_weaken mem pl lo hi scratch:w2n lo<=w2n hi ->payload_hash_inputs mem pl lo scratch ->payload_hash_inputs mem pl hi scratch.
Proof.
intros Le (Sc & Gap & A & B & C & txs & n & P & Nw & Cap & Low & Room & Sizes);split;[exact Sc|];split;[lia|];split;[exact A|];split;[exact B|];split;[exact C|].
exists txs,n;repeat split;try assumption;lia.
Qed.
Lemma installed_payload_field_call {F}(s t:state 64 F) hp si pl ch scratch:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "si")si ->has_word s(strlit "ch")ch ->
memory s(si+n2w 0)%w=panSem.Word pl ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n ch+32<=dimword 64 ->
payload_hash_inputs(memory s)pl hp scratch ->evaluate(payload_field_hash,s)=(None,t) ->prior_hash_cell s t hp scratch ch.
Proof.
intros M H Hi Si Ch Ptr Sc Safe Inputs E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;change(eval s(loc "ch")=Some(ValWord ch)) in Ch;rewrite Ch in Args;destruct(eval s(input_field 0)) as[v|] eqn:Read;[|discriminate Args].
rewrite(returned_field_value s si 0 v pl Si Ptr Read) in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htr_payload")=Some([(strlit "pl",One);(strlit "out",One)],(payload_hash_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(installed_payload_hash_frame en z hp pl ch scratch rv M H Hi _ _ Sc Safe Inputs Run) end.
all:unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition payload_request_inputs(mem:word 64->word_lab 64)(si ch scratch:word 64):=
w2n scratch+32<=w2n si /\w2n si+40<=w2n ch /\exists pl rq n,mem(si+n2w 0)%w=panSem.Word pl /\
mem(si+n2w 16)%w=panSem.Word(n2w n) /\n<=2^32 /\mem(si+n2w 32)%w=panSem.Word rq /\
w2n scratch+32<=w2n rq /\w2n rq+80<=w2n ch /\bounded_request_table mem rq /\payload_hash_inputs mem pl ch scratch.
Theorem installed_payload_request_frame {F}(s t:state 64 F) ch si out scratch ret:
mapped s ->heap_ptr_at s ch ->w2n ch<=w2n heap_limit ->has_word s(strlit "si")si ->has_word s(strlit "out")out ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->
payload_request_inputs(memory s)si ch scratch ->evaluate(full_request_hash,s)=(Some(panSem.Return ret),t) ->prior_hash_cell s t ch scratch out.
Proof.
intros M H Hi Si O Sc Room (Ss & Gs & pl & rq & n & Ptr & Cnt & Cap & Rq & Sr & Gr & Table & Inputs) E.
rewrite full_request_hash_shape in E;set(seqbody:=Seq payload_field_hash after_payload_hash).
set(alloc:=DecCall(strlit "ch")One(strlit "alloc")[Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)]]seqbody).
destruct(reached_payload_mark full_request_hash s s t (strlit "mark") alloc ch ret M H (reached_root _ _) E)
as(b & z & Site & Mb & Lb & Db & Alloc & End).
assert(Hb:heap_ptr_at b ch) by(unfold heap_ptr_at;rewrite(f_equal snd Db:globals b=globals s);exact H).
destruct(reached_payload_allocation full_request_hash s b z (strlit "ch") (Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)]) seqbody 128 ch ret Mb Hb Hi ltac:(vm_compute;reflexivity)
ltac:(change(eval b(Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)])=Some(ValWord(n2w 128)));reflexivity) Site Alloc)
as(c & fin & At & Mc & Lc & Mem & Next & Gap & High & Body & End2).
set(next:=heap_next ch(n2w 128)) in *;assert(Fit:w2n ch+128<=dimword 64) by(pose proof(w2n_lt next);lia).
assert(Mc0:memory c=memory s) by(exact(eq_trans Mem(f_equal fst Db))).
assert(Sic:has_word c(strlit "si")si) by(unfold has_word;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact Si).
assert(Oc:has_word c(strlit "out")out) by(unfold has_word;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact O).
assert(Ch:has_word c(strlit "ch")ch) by(unfold has_word;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
destruct(returning_sequence payload_field_hash _ _ _ _ eq_refl Body) as(u & Hash & Tail).
assert(Here:reached full_request_hash s after_payload_hash u) by(eapply reached_child;[exact At|apply seq_right_run;exact Hash]).
destruct length_path_checks as(_ & Keys & _);pose proof(proj2(reached_keeps_key _ _ Keys full_request_hash s _ _ (proj1 M) eq_refl At)) as K.
pose proof(installed_payload_field_call c u next si pl ch scratch Mc Next High Sic Ch ltac:(rewrite Mc0;exact Ptr) (eq_trans K Sc)
ltac:(lia) ltac:(rewrite Mc0;apply(payload_input_heap_weaken _ _ ch);[lia|exact Inputs]) Hash) as W.
assert(Save:forall a,w2n a+8<=w2n ch ->(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->memory u a=memory s a)
by(intros a Old Sep;rewrite(W a ltac:(lia) Sep ltac:(left;exact Old)),Mc0;reflexivity).
assert(Field:forall off,off+8<=40 ->memory u(si+n2w off)%w=memory s(si+n2w off)%w).
{ intros off B;assert(A:w2n(si+n2w off)%w=w2n si+off) by(apply frame_slot_offset;lia);apply Save;[lia|right;lia]. }
pose proof(proj1(discard_done _ _ _ _ Hash)) as L.
assert(Tu:bounded_request_table(memory u)rq) by(apply(digest_keeps_request_table c u next scratch ch rq);[rewrite Mc0;exact Table|exact Sr|lia|left;exact Gr|exact W]).
pose proof(payload_request_suffix_frame s u fin ch si rq out scratch n ret M H Hi Sc Here ltac:(unfold has_word;rewrite L;exact Sic)
ltac:(unfold has_word;rewrite L;exact Ch) ltac:(unfold has_word;rewrite L;exact Oc) Ss Sr Gs Gr Fit Room ltac:(rewrite(Field 16 ltac:(lia));exact Cnt)
Cap ltac:(rewrite(Field 32 ltac:(lia));exact Rq) Tu Tail) as Rest.
intros a Old Sep D;rewrite End,End2,(Rest a Old Sep D);exact(Save a Old Sep).
Qed.
End Qz8ef.

Module Qz8f0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz77e Qz777 Qz162 Qz72 Qz774 Qz356 Qz40a Qz2ff.
Import Qz8df Qz778 Qz776 Qz8e0 Qz768 Qz194 Qz4d Qz4c Qz2a5.
Import Qz8e1 Qz8e2 Qz8e3 Qz7eb Qz7f4 Qz8ec Qz8ee Qz8ed Qz8ef Qz805.
Import lemmas.
Theorem bound_request_input {F}(start s t:state 64 F) si pl scratch hash np lo vh rq len ret:
mapped start ->reached Qz1d.entry_call start input_payload_binding s ->
has_word s(strlit "si")si ->heap_ptr_at s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+40<=w2n si ->w2n hash+32<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n heap_limit ->
has_word s(strlit "np")np ->has_word s(strlit "o_pl")lo ->has_word s(strlit "o_vh")vh ->
has_word s(strlit "o_rq")rq ->has_word s(strlit "nlen")len ->
w2n lo<=w2n vh ->w2n vh<=w2n rq ->w2n rq<=w2n len ->w2n len<=2^32 ->
evaluate(input_payload_binding,s)=(Some(panSem.Return ret),t) ->
exists fin,heap_ptr_at t fin /\w2n fin<=w2n heap_limit /\ret=ValWord si /\payload_request_inputs(memory t)si fin hash.
Proof.
intros M Site Si H Sc Gap Low Room Hi Np Lo Vh Rq Len A B C Cap E.
assert(Args:extra.OPT_MMAP(eval s)payload_args=Some[ValWord(np+lo)%w;ValWord(vh-lo)%w]).
{ cbn [payload_args extra.OPT_MMAP loc eval];rewrite Np,Lo,Vh;change(Some[ValWord(np+(lo+n2w 0))%w;ValWord(vh-lo)%w]=Some[ValWord(np+lo)%w;ValWord(vh-lo)%w]);rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Bound:w2n(vh-lo)%w<=2^32) by(rewrite word_sub_w2n by(apply WORD_LS;lia);lia).
destruct(returned_outer_payload_layout start s t si pl scratch (np+lo)%w (vh-lo)%w ret M Site Si H Sc Gap Room Hi Bound Args E)
as(fin & Hfin & High & Out & Obj & Layout).
destruct(input_decodes_hashable_payload start s t si pl scratch (np+lo)%w (vh-lo)%w ret M Site Si H Sc Gap Room Hi Bound Args E)
as(u & last & hp & At & Run & Mt & Gt & Hu & Hcap & Siu & Su & Ptr & Initial & Vars).
assert(K:forall k w,k<>strlit "pl" ->has_word s k w ->has_word u k w) by(intros k w Diff;unfold has_word;rewrite Vars by exact Diff;auto).
destruct(installed_version_count start u last si vh rq ret M At Siu (K (strlit "o_vh") _ ltac:(discriminate) Vh)
(K (strlit "o_rq") _ ltac:(discriminate) Rq) B ltac:(lia) ltac:(pose proof(w2n_lt pl);lia) Run)
as(n & c & z & Size & Max & Stage & Tail & Gz & Mz & Stored & Gc & Vc).
assert(Values:forall k w,k<>strlit "nvh" ->k<>strlit "pl" ->has_word s k w ->has_word c k w)
by(intros k w N P Word;unfold has_word;rewrite Vc by exact N;apply K;assumption).
assert(ArgRq:extra.OPT_MMAP(eval c)outer_request_args=Some[ValWord(np+rq)%w;ValWord(len-rq)%w]).
{ cbn [outer_request_args extra.OPT_MMAP loc eval];rewrite(Values (strlit "np") _ ltac:(discriminate) ltac:(discriminate) Np),
(Values (strlit "o_rq") _ ltac:(discriminate) ltac:(discriminate) Rq),(Values (strlit "nlen") _ ltac:(discriminate) ltac:(discriminate) Len);
change(Some[ValWord(np+(rq+n2w 0))%w;ValWord(len-rq)%w]=Some[ValWord(np+rq)%w;ValWord(len-rq)%w]);rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(proj1(proj2 Initial)) as PlRoom.
destruct(outer_request_fields start c z si hp scratch (np+rq)%w (len-rq)%w n ret bounded_request_table
ltac:(intros m m' ptr T Keep;apply(bounded_table_transport _ _ _ T);intros off Row;apply Keep;destruct Row as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia)
ltac:(intros en end0 rv Map Hp Sc0 P L Call;exact(decoder_request_counts en end0 scratch hp (np+rq)%w (len-rq)%w rv Map Hp Sc0 ltac:(lia) Hcap P L ltac:(rewrite word_sub_w2n by(apply WORD_LS;lia);lia) Call))
M Stage (Values (strlit "si") _ ltac:(discriminate) ltac:(discriminate) Si) ltac:(unfold heap_ptr_at;rewrite Gc;exact Hu)
ltac:(rewrite Gc;exact Su) Gap ltac:(lia) Hcap Stored ArgRq Tail) as((top & Top & TopFit) & Nvh & Rp & Table).
unfold heap_ptr_at in Hfin;rewrite Gt,<-Gz,Top in Hfin;injection Hfin as <-.
exists top;split;[unfold heap_ptr_at;rewrite Gt,<-Gz;exact Top|];split;[exact High|];split;[exact Out|].
split;[exact Low|];split;[lia|];exists pl,hp,n;rewrite(proj1 WORD_ADD_0);split;[exact Obj|];rewrite Mt,<-Mz;split;[exact Nvh|];split;[lia|];split;[exact Rp|];split;[lia|];split;[lia|];split;[exact Table|].
rewrite Mz,<-Mt;refine(transport_payload_hash_inputs _ _ pl top top (before_payload pl) hash Layout ltac:(lia) _ ltac:(intros;reflexivity));pose proof(before_payload_end pl ltac:(lia));lia.
Qed.
End Qz8f0.

Module Qz8f1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz76b Qz51 Qz782 Qz781 Qz783 Qz191 Qza5 Qz8c Qz49 Qz3c.
Import Qz63 Qz76c Qz76d Qz2ff Qz2a0 Qz123 Qz778 Qz4b Qz4d Qz162.
Import Qz29f Qzdb Qz76e Qz769 Qz767 Qz19d Qz46 Qz1c1 Qz75f Qz75e.
Import Qz60 Qz76f.
Import Qz794 Qz8de Qz7ae Qz793 Qz812 Qz8f0 Qz8ef.
Theorem stateless_input_hash_layout {F}(start s t:state 64 F) scratch hash si p len (limit:word 64) ret:
mapped start ->reached Qz1d.entry_call start stateless_decoder_body s ->heap_ptr_at s si ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n hash+32<=w2n si ->w2n si<=w2n heap_limit ->
has_word s(strlit "p")p ->has_word s(strlit "len")len ->w2n p+w2n len<=w2n limit ->w2n limit<=2^32 ->
evaluate(stateless_decoder_body,s)=(Some(panSem.Return ret),t) ->
exists fin,heap_ptr_at t fin /\w2n fin<=w2n heap_limit /\ret=ValWord si /\payload_request_inputs(memory t)si fin hash.
Proof.
intros M Site H Sc Gap Low Hi P L Fit Cap E.
destruct(outer_decoder_context start s t scratch p len si limit ret M Site Sc H P L Fit E)
as(u & R1 & E1 & G1 & P1 & L1 & Fit1).
destruct(outer_allocation_context start u t scratch (p+n2w 2)%w (len-n2w 2)%w si limit ret M R1 ltac:(rewrite G1;exact Sc)
ltac:(unfold heap_ptr_at;rewrite G1;exact H) P1 L1 Gap Hi Fit1 E1)
as(a & t2 & wit & R2 & E2 & D2 & G2 & Pa & O & W & Fit2).
destruct(allocated_request_header start a t2 scratch (p+n2w 2)%w wit si ret M R2 ltac:(rewrite G2,G1;exact Sc)
ltac:(unfold heap_ptr_at;rewrite G2,G1;exact H) Pa O W Gap Hi E2)
as(b & t3 & R3 & E3 & D3 & G3 & Room & Top & Sib & Np & NL).
destruct(payload_offset_context start b t3 si ((p+n2w 2)+n2w 16)%w (wit-n2w 16)%w ret R3 Sib Np NL E3)
as(o & t4 & lo & vh & rq & R4 & E4 & D4 & G4 & Sio & Npo & NLo & Lo & Vh & Rq).
assert(So:FLOOKUP(globals o)(strlit "ssz_offs")=Some(ValWord scratch)) by(rewrite G4,G3,FLOOKUP_UPDATE,G2,G1;exact Sc).
destruct(checked_request_binding start o t4 scratch lo vh rq (wit-n2w 16)%w ret M R4 So
ltac:(pose proof(w2n_lt si);lia) Lo Vh Rq NLo E4) as(c & R5 & E5 & L5 & G5 & A & B & C).
assert(K:forall k w,has_word o k w ->has_word c k w) by(intros k w;unfold has_word;rewrite L5;auto).
set(pl:=heap_next si(n2w 96)) in *.
destruct(bound_request_input start c t4 si pl scratch hash ((p+n2w 2)+n2w 16)%w lo vh rq (wit-n2w 16)%w ret M R5
(K _ _ Sio) ltac:(unfold heap_ptr_at;rewrite G5,G4,G3,FLOOKUP_UPDATE;reflexivity) ltac:(rewrite G5;exact So) Gap Low Room Top
(K _ _ Npo)(K _ _ Lo)(K _ _ Vh)(K _ _ Rq)(K _ _ NLo) A B C ltac:(lia) E5) as(fin & Hp & CapF & Out & Hash).
pose proof(eq_trans D2(eq_trans D3 D4)) as Final;exists fin;split;[unfold heap_ptr_at;rewrite(f_equal snd Final:globals t=globals t4);exact Hp|].
split;[exact CapF|];split;[exact Out|rewrite(f_equal fst Final:memory t=memory t4);exact Hash].
Qed.
End Qz8f1.

Module Qz8f2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz76b Qz51 Qz782 Qz781 Qz783 Qz191 Qza5 Qz8c Qz49 Qz3c.
Import Qz63 Qz76c Qz76d Qz2ff Qz2a0 Qz123 Qz778 Qz4b Qz4d Qz162.
Import Qz29f Qzdb Qz76e Qz769 Qz767 Qz19d Qz46 Qz1c1 Qz75f Qz75e.
Import Qz60 Qz76f.
Import Qz794 Qz8de Qz7ae Qz793 Qz812 Qz8f0 Qz8ef.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz8f1 Qz787 Qz770 Qze8 Qze Qz786 Qz778 Qz1a0.
Lemma returning_tail_data {F}(s t:state 64 F) f args ret:
evaluate(panLang.Call None f args,s)=(Some(panSem.Return ret),t) ->
exists vs b ls rt u,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\memory_globals t=memory_globals u.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate E].
destruct(lookup_code _ _ _) as[[b [ls rt]]|] eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as[[r|]u] eqn:Run;try destruct r;try discriminate E.
destruct(negb _) in E;[discriminate E|];injection E as -> <-;exists vs,b,ls,rt,u;repeat split;assumption || reflexivity.
Qed.
Theorem host_blob_hash_layout input (start s t:state 64 HostMemory) base scratch hash ret:
mapped start ->reached Qz1d.entry_call start host_blob_binding s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n hash+32<=w2n base ->w2n base<=w2n heap_limit ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(host_blob_binding,s)=(Some(panSem.Return ret),t) ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
exists fin,heap_ptr_at t fin /\w2n fin<=w2n heap_limit /\ret=ValWord si /\payload_request_inputs(memory t)si fin hash.
Proof.
intros M R Hp Sc Low Hash Fit Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R)) as C.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ R E) as(vs & pc & ls & sh & val & z & last & Args & Look & Visit & Call & _ & Cont & Body & ->).
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "input_blob")=Some([],(blob,Comb[One;One]))) by(vm_compute;reflexivity).
rewrite C in Look;pose proof(Qz1a0.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(input_reservation input base en z val C Hp Fit Al Oracle Host Dom Call) as(-> & Size & Hnew & Space & Limit & Snew) end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(Cb:code b=guest_table) by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(returning_tail_data _ _ _ _ _ Body) as(args & pc2 & ls2 & sh2 & end_ & Args2 & Look2 & Run & Mem).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))]) by(exact(f_equal (fun a=>match a with Some v=>v|None=>[] end)(eq_sym Args2))).
subst args.
assert(Enter:Qz7e.entry_call b (strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")] pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached Qz1d.entry_call start pc2 (set_locals ls2(dec_clock b))) by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP guest_table(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_decode_stateless_input,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
set(si:=heap_next base(n2w(LENGTH input)+n2w 8)%w) in *.
lazymatch type of Run with evaluate(_,?en)=_=>destruct(stateless_input_hash_layout start en end_ scratch hash si base (n2w(LENGTH input)) si ret M EndR Hnew
(eq_trans Snew Sc) ltac:(lia) ltac:(lia) Limit eq_refl eq_refl ltac:(unfold guest_input_length in Space;lia) ltac:(change(w2n heap_limit) with 2952790016 in Limit;lia) Run)
as(fin & HpFin & Bound & Out & Layout) end.
exists fin;split;[change(heap_ptr_at last fin);unfold heap_ptr_at;rewrite(f_equal snd Mem:globals last=globals end_);exact HpFin|].
split;[exact Bound|];split;[exact Out|change(payload_request_inputs(memory last)si fin hash);rewrite(f_equal fst Mem:memory last=memory end_);exact Layout].
Qed.
End Qz8f2.

Module Qz8f3.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz8dc.
Import Qz8f2 Qz51.
Import Qz383 Qz3ac.
Definition leaf_split_end:=match function_body guestFn__insert_into_leaf with
Dec _ _ _ (Dec _ _ _ (Seq _ (DecCall _ _ _ _ (DecCall _ _ _ _ p))))=>p|_=>panLang.Skip end.
End Qz8f3.

Module Qz8f4.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz427.
Import Qz8d4 Qz3c5 Qz49 Qz3ac Qz2a0.
Import Qz8d5 Qz96 Qz63 Qz3c.
Import Qz8da Qz8d9.
Import Qz2a5 Qz878 Qz436 Qz5e2.
Import alignment.
Import Qz2ff Qz87b.
Import Qz8f3 Qz630.
Definition leaf_split_bind:=match function_body guestFn__insert_into_leaf with
Dec _ _ _ (Dec _ _ _ (Seq _ (DecCall _ _ _ _ p)))=>p|_=>panLang.Skip end.
End Qz8f4.

Module Qz8f5.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz427.
Import Qz8d4 Qz3c5 Qz49 Qz3ac Qz2a0.
Import Qz8d5 Qz877.
Lemma branch_payload_separates limit kinds live n:
limit<=dimword 64 ->trie_blocks limit live kinds ->live n ->kinds n=branch_block ->
disjoint_cells(cells(trie_graph_assertion kinds live))(fun a=>a=(n+n2w 160)%w \/a=(n+n2w 168)%w).
Proof.
intros Lim(Fit & Sep) In K a (b & Is & Edge) W.
pose proof(Fit n In) as Ncap;rewrite K in Ncap;cbn [trie_block_bytes] in Ncap.
destruct(decide(b=n)) as[->|Ne].
- rewrite K in Edge;destruct Edge as[->|(i & Lt & ->)];destruct W as[Eq|Eq];apply(f_equal w2n) in Eq;unfold Qz40c.slot_address in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
- pose proof(structural_word_in_block (kinds b)b a ltac:(specialize(Fit b Is);lia) Edge) as Range.
destruct(Sep b n Is In Ne) as[Before|After];try rewrite K in After;cbn [trie_block_bytes] in *;
destruct W as[->| ->];rewrite frame_slot_offset in Range by lia;lia.
Qed.
Lemma terminal_value_frame {F}(s u t:state 64 F) limit kinds live node key vk lk ptr len:
limit<=dimword 64 ->trie_blocks limit live kinds ->live node ->kinds node=branch_block ->
holds(trie_graph_assertion kinds live)(memory s) ->has_word s key node ->has_word s vk ptr ->has_word s lk len ->
evaluate(panLang.Store(increment key(n2w 160))(Var Local vk),s)=(None,u) ->
evaluate(panLang.Store(increment key(n2w 168))(Var Local lk),u)=(None,t) ->
holds(trie_graph_assertion kinds live)(memory t) /\globals t=globals s /\locals t=locals s /\
forall a,a<>(node+n2w 160)%w ->a<>(node+n2w 168)%w ->memory t a=memory s a.
Proof.
intros Limit Blocks In K Graph N V L A B.
destruct(header_store s u key node 160 (Var Local vk) ptr N V A) as(Lu & Gu & M1).
assert(Nu:has_word u key node) by(unfold has_word;rewrite Lu;exact N).
assert(Len:has_word u lk len) by(unfold has_word;rewrite Lu;exact L).
destruct(header_store u t key node 168 (Var Local lk) len Nu Len B) as(Lt & Gt & M2).
assert(Frame:forall a,a<>(node+n2w 160)%w ->a<>(node+n2w 168)%w ->memory t a=memory s a).
{ intros a X Y;rewrite M2,M1;repeat destruct(decide _);congruence. }
split;[|exact(conj(eq_trans Gt Gu)(conj(eq_trans Lt Lu)Frame))].
eapply(heap_frame (trie_graph_assertion kinds live) _ (memory s)(memory t));[|exact(branch_payload_separates limit kinds live node Limit Blocks In K)|exact Graph].
intros a Ne;apply Frame;tauto.
Qed.
End Qz8f5.

Module Qz8f6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz304 Qz7a Qz303 Qz30d Qz312 Qz2 Qz1 Qzd2 Qz5d Qzbd Qz17 Qz7e Qzc.
Open Scope N_scope.
Import Qz105 Qz4c Qz4d Qz1b Qz308 Qz307 Qz8c Qz3e Qz61.
Import asm.
Import Qz30b Qz727.
Local Opaque evaluate.
Import Qz728 Qz729 Qz727 Qz3e Qz40c Qz8d4 Qz427.
Lemma setup_selected_slot {F} branch delta (s t:state 64 F) node slot:
has_word s(strlit "node")node ->eval s(child_address branch)=Some(ValWord slot) ->
evaluate(child_setup(child_address branch)delta,s)=(None,t) ->
has_word t(strlit "next_slot")slot /\has_word t(strlit "next_node")(theWord(memory s slot)).
Proof.
intros Node Addr E;destruct(sequence_normal _ _ _ _ E) as (u & Save & Body).
destruct(sequence_normal _ _ _ _ Body) as (v & Fetch & Tail).
destruct(sequence_normal _ _ _ _ Tail) as (z & Slot & Advance).
destruct(sequence_normal _ _ _ _ Advance) as (y & Level & Go).
destruct(assigned_value _ _ _ _ Go) as (gv & _ & ->);destruct(assigned_value _ _ _ _ Level) as (lv & _ & ->).
destruct(assigned_value _ _ _ _ Slot) as (sv & Address & ->).
destruct(assigned_value _ _ _ _ Fetch) as (cv & Read & ->).
destruct(read_child_pointer _ _ _ Read) as (p & w & At & M & ->).
rewrite child_address_frame,At in Address;injection Address as <-.
rewrite(assign_from_word _ _ _ _ _ Node Save) in *.
assert(P:p=slot).
{ assert(H:eval(set_var(strlit "r")(ValWord node)s)(child_address branch)=eval s(child_address branch)).
{ destruct branch;cbn [child_address eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
rewrite H,Addr in At;injection At as <-;reflexivity. }
subst p;change(memory s slot=panSem.Word w) in M;rewrite M.
unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
Lemma descent_slot_eval {F}(s:state 64 F) node i:
has_word s(strlit "node")node ->has_word s(strlit "idx")(n2w i) ->
eval s(child_address true)=Some(ValWord(slot_address node i)).
Proof.
intros N J;cbn [child_address eval extra.OPT_MMAP];rewrite N,J.
change(Some(ValWord(node+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address node i))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.
End Qz8f6.

Module Qz8f7.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qz6d3 Qzca.
Import Qz727 Qz307 Qz308 Qz61 Qz304 Qz78 Qz18 Qz95 Qz60 Qz51 Qz52.
Import Qz8d6.
Import Qz8f4 Qz8ac Qz30c Qz625.
Import Qz8f6 Qz728 Qz30b Qz87c Qz6bc Qz8d4 Qz427.
Definition branch_index_arm:=match insert_branch with If _ _ p=>p|_=>panLang.Skip end.
Lemma loaded_address_byte {F}(s:state 64 F) (e:exp 64) addr:eval s e=Some(ValWord addr) ->
eval s(LoadByte e)=eval s(LoadByte(panLang.Const addr)).
Proof. intro H;cbn [eval];rewrite H;reflexivity. Qed.
Theorem indexed_branch_selection {F}(s t:state 64 F) kinds live node key len level floor:
holds(trie_graph_assertion kinds live)(memory s) ->live node ->kinds node=branch_block ->
has_word s(strlit "node")node ->has_word s(strlit "key")key ->has_word s(strlit "level")level ->
nibble_slice s key len floor ->w2n level<w2n len ->evaluate(branch_index_arm,s)=(None,t) ->
exists i,i<16 /\let slot:=Qz40c.slot_address node i in let child:=theWord(memory s slot) in
has_word t(strlit "r")node /\has_word t(strlit "next_slot")slot /\has_word t(strlit "next_node")child /\
live_child live child /\memory t=memory s.
Proof.
intros Graph In Kind N K L (_ & Bytes) Lt E.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ (reached_root _ _) E) as(v & z & Read & _ & Setup & ->).
pose proof(Bytes (w2n level)Lt) as Byte;rewrite n2w_w2n in Byte.
destruct(small_nibble_index s (key+level)%w Byte) as(i & Small & Value).
assert(V:eval s(LoadByte(Op asm.Add[Var Local(strlit "key");Var Local(strlit "level")]))=Some(ValWord(n2w i))).
{ rewrite(loaded_address_byte s _ (key+level)%w);[exact Value|].
cbn [eval extra.OPT_MMAP];rewrite K,L.
change(Some(ValWord(key+(level+n2w 0))%w)=Some(ValWord(key+level)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
rewrite V in Read;injection Read as <-.
set(en:=set_var(strlit "idx")(ValWord(n2w i))s) in *.
assert(Nd:has_word en(strlit "node")node) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
assert(Idx:has_word en(strlit "idx")(n2w i)) by reflexivity.
change(evaluate(branch_descends,en)=(None,z)) in Setup;rewrite(proj2 checked_child_setups) in Setup.
destruct(setup_selected_slot true _ en z node _ Nd (descent_slot_eval en node i Nd Idx) Setup) as(S & Child).
destruct(child_setup_link true _ en z node Nd Setup) as(Mem & R & _).
destruct(Graph node In) as(_ & Edges);rewrite Kind in Edges.
exists i;split;[exact Small|];cbn zeta;split;[apply leave_word;[discriminate|exact R]|split;[apply leave_word;[discriminate|exact S]|split;[apply leave_word;[discriminate|exact Child]|exact(conj(Edges i Small)Mem)]]].
Qed.
End Qz8f7.

Module Qz8f8.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz427.
Import Qz8d4 Qz3c5 Qz49 Qz3ac Qz2a0.
Import Qz8d5 Qz96 Qz63 Qz3c.
Import Qz8da Qz8d9.
Import Qz8f5 Qz30b.
Definition insert_terminal:=match insert_branch with If _ p _=>p|_=>panLang.Skip end.
End Qz8f8.

Module Qz8f9.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz427.
Import Qz8d4 Qz3c5 Qz49 Qz3ac Qz2a0.
Import Qz8d5 Qz96 Qz63 Qz3c.
Import Qz8da Qz8d9.
Import Qz8f5 Qz30b.
Import Qz8f7 Qz30c Qz87c Qz51 Qz52.
Import Qz8f6 Qz729 Qz727.
Import Qz8f8 Qz359 Qz60.


Lemma branch_setup_running {F}(s t:state 64 F):evaluate(branch_index_arm,s)=(None,t) ->has_word t(strlit "go")(n2w 1).
Proof.
intro E;destruct(normal_reached_decl _ _ _ _ _ _ _ _ (reached_root _ _) E) as(v & z & _ & _ & Run & ->).
apply leave_word;[discriminate|].
do 4 (let u:=fresh "mid" in destruct(seq_done _ _ _ _ Run) as(u & _ & Tail);clear Run;rename Tail into Run).
destruct(assignment_state _ _ _ _ Run) as(w & [= <-] & ->);reflexivity.
Qed.
End Qz8f9.

Module Qz8fa.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qz6d3 Qzca.
Import Qz727 Qz307 Qz308 Qz61 Qz304 Qz78 Qz18 Qz95 Qz60 Qz51 Qz52.
Import Qz8d6.
Import Qz8f4 Qz8ac Qz30c Qz625.
Import Qz8f9 Qz8a3 Qz87c.
Definition insertion_key_operands {F}(s:state 64 F):=exists key len level floor ptr size,
has_word s(strlit "key")key /\has_word s(strlit "level")level /\has_word s(strlit "klen")len /\
has_word s(strlit "vptr")ptr /\has_word s(strlit "vlen")size /\nibble_slice s key len floor /\w2n level<=w2n len.
End Qz8fa.

Module Qz8fb.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz427.
Import Qz8d4 Qz3c5 Qz49 Qz3ac Qz2a0.
Import Qz63 Qz3c.
Import Qz8da Qz8d9.
Import Qz8f5 Qz30b.
Import Qz8f6 Qz729 Qz727.
Import Qz96.
Import Qz8f7 Qz8f8 Qz30c Qz87c Qz51 Qz52.
Import Qz72b Qz8d5.
Lemma live_cache_disjoint limit kinds live node a:
limit<=dimword 64 ->trie_blocks limit live kinds ->live node ->
structural_cell kinds live a ->~cache_cell node a.
Proof.
intros Limit Blocks N (n & In & Edge) Cache.
pose proof(proj1 Blocks n In) as Fit;pose proof(proj1 Blocks node N) as NodeFit.
assert(Size:32<=trie_block_bytes(kinds node)) by(destruct(kinds node);cbn;lia).
assert(A:w2n node+8<=w2n a /\w2n a<=w2n node+24).
{ destruct Cache as[->|[->| ->]];rewrite frame_slot_offset by lia;lia. }
destruct(decide(n=node)) as[->|Ne].
- destruct Edge as[->|E];[lia|]. destruct(kinds node);cbn [trie_block_bytes] in *;try contradiction.
+ subst a;rewrite frame_slot_offset in A by lia;lia.
+ destruct E as(i & Lt & ->);unfold Qz40c.slot_address in A;rewrite frame_slot_offset in A by lia;lia.
- pose proof(structural_word_in_block (kinds n) n a ltac:(lia) Edge) as Extent;destruct(proj2 Blocks n node In N Ne);lia.
Qed.
End Qz8fb.

Module Qz8fc.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898.
Import Qz2a5 Qz8a1.
Import Qz6d3 Qzca.
Import Qz307 Qz308 Qz61 Qz304 Qz78 Qz18 Qz95.
Import Qz8d6.
Import Qz8f4 Qz8ac Qz625.
Import Qz8f9 Qz8a3.
Import Qz8fa Qz72b Qz8fb.
Import Qz427.
Import Qz8d4 Qz3c5 Qz49 Qz3ac Qz2a0.
Import Qz8d5 Qz96 Qz63 Qz3c.
Import Qz8da Qz8d9.
Import Qz8f5 Qz30b.
Import Qz8f7 Qz30c Qz87c Qz51 Qz52.
Import Qz8f6 Qz729 Qz727.
Import Qz8f8 Qz359 Qz60.
Import asm.
Import Qz306 Qz304 Qz303 Qz191 Qz3c Qz7e Qz105 Qz305 Qz2 Qz1 Qz95 Qz7a Qz5.
Import Qz3 Qz49 Qz8c Qz3e Qz195 Qz192 Qz194 Qzd7 Qz63 Qz13.
Import list.
Import Qz309 Qz7f Qz307.
Import Qz308 Qz1b Qz61 Qz46.
Import Qz30b Qz4d Qz9a Qzf.
Import Qz159 Qz30d Qz30c.
Import Qz30e.
Import Qz311 Qz359 Qz30a.
Definition extension_mismatch:=match insert_extension with Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ (If _ _ q)))=>q|_=>panLang.Skip end.
Definition outside_extension_locals k:=k<>strlit "seg" /\k<>strlit "sl" /\k<>strlit "pl".
Lemma prefix_result_one (vs:list(v 64)) pc ls rt: lookup_code guest_table (strlit "common_prefix_length") vs=Some(pc,(ls,rt)) ->rt=One.
Proof. unfold lookup_code;rewrite prefix_decl;destruct(_ && _)%bool;[intros[= <- <- <-];reflexivity|discriminate]. Qed.
Theorem reached_extension_arms {F}(start s t:state 64 F) node key level len:
mapped start ->reached Qz1d.entry_call start insert_extension s ->has_word s(strlit "node")node ->
has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "klen")len ->
w2n level<=w2n len ->evaluate(insert_extension,s)=(None,t) ->
exists en fin seg sl pl,
let arm:=if bool_decide(pl=sl) then extension_matched else extension_mismatch in
reached Qz1d.entry_call start arm en /\evaluate(arm,en)=(None,fin) /\
(forall key len floor,nibble_slice s key len floor ->nibble_slice en key len floor) /\memory en=memory s /\globals en=globals s /\memory t=memory fin /\globals t=globals fin /\
(forall k w,outside_extension_locals k ->has_word s k w ->has_word en k w) /\
(forall k w,outside_extension_locals k ->has_word fin k w ->has_word t k w) /\
has_word en(strlit "seg")seg /\has_word en(strlit "sl")sl /\has_word en(strlit "pl")pl /\
memory s(node+n2w 32)%w=Word seg /\memory s(node+n2w 40)%w=Word sl /\
w2n pl<=w2n sl /\w2n pl<=w2n len-w2n level.
Proof.
intros M At Node Key Level Len Room E;pose proof(path_code _ _ (proj1 M) _ _ At) as Code.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E) as(x & u & Read & At1 & B & ->).
destruct(memory s(node+n2w 32)%w) as[seg] eqn:Seg;pose proof(node_field_value s node 32 seg x Node Seg Read) as ->.
set(a:=set_var(strlit "seg")(ValWord seg)s) in *.
assert(Na:has_word a(strlit "node")node) by(unfold a,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At1 B) as(y & v & Read2 & At2 & Call & ->).
destruct(memory s(node+n2w 40)%w) as[sl] eqn:Size;pose proof(node_field_value a node 40 sl y Na Size Read2) as ->.
set(b:=set_var(strlit "sl")(ValWord sl)a) in *.
pose proof(normal_bind_clock _ _ _ _ _ b v Call) as Clock.
destruct(normal_bind _ _ _ _ _ _ _ Call) as(vs & pc & ls & rt & val & z & fin & Args & Look & Run & Tail & ->).
assert(Site:Qz7e.entry_call b(strlit "common_prefix_length")insertion_prefix_args pc ls rt) by(exists vs;auto).
assert(S:has_word b(strlit "seg")seg /\has_word b(strlit "sl")sl /\has_word b(strlit "key")key /\has_word b(strlit "level")level /\has_word b(strlit "klen")len).
{ unfold b,a,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct S as(S & L & K & Lv & Kl).
destruct(insertion_matched_prefix b z pc ls rt val seg sl key level len Code S L K Lv Kl Site Run) as(pl & -> & P & Q).
rewrite word_sub_w2n in Q by(apply WORD_LS;exact Room).
assert(Cb:code b=guest_table) by exact Code.
change(lookup_code (code b)(strlit "common_prefix_length")vs=Some(pc,(ls,rt))) in Look.
assert(Rt:rt=One) by(apply(prefix_result_one vs pc ls rt);rewrite <-Cb;exact Look).
subst rt;set(en:=set_var(strlit "pl")(ValWord pl)(set_locals(locals b)z)) in *.
assert(Fields:has_word en(strlit "seg")seg /\has_word en(strlit "sl")sl /\has_word en(strlit "pl")pl).
{ unfold en,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Fields as(Se & Sl & Pl).
pose proof(compare_locals en _ _ pl sl Pl Sl) as Guard.
lazymatch type of Tail with evaluate(?p,_)=_=>assert(AtIf:reached Qz1d.entry_call start p en)
by(eapply reached_child;[exact At2|eapply continuation_run;[exact Site|exact Run|reflexivity|reflexivity]]) end.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run _ _ _ en _ Guard)) as Ch.
pose proof Look as Guest;change(code b) with(code s) in Guest;rewrite Code in Guest.
pose proof(erase_reads_sound(strlit "common_prefix_length")eq_refl vs pc ls One Guest (set_locals ls(dec_clock b)) z _ Code Run) as Obs.
exists en,fin,seg,sl,pl;cbn zeta.
assert(Selected:let arm:=if bool_decide(pl=sl) then extension_matched else extension_mismatch in
reached Qz1d.entry_call start arm en /\evaluate(arm,en)=(None,fin)).
{ destruct(bool_decide(pl=sl));[rewrite(take_true _ _ _ _ Guard) in Tail|rewrite(take_false _ _ _ _ Guard) in Tail];split;assumption. }
destruct Selected as(T & U);split;[exact T|split;[exact U|]].
split.
{ intros ptr size floor H;change(nibble_slice z ptr size floor);eapply(cleared_key_slice (set_locals ls(dec_clock b)) z pc _ ptr size floor Run);[intro addr;left;rewrite(f_equal fst Obs:memory z=memory s);reflexivity|exact H]. }
split;[exact(f_equal fst Obs)|split;[exact(f_equal snd Obs)|split;[reflexivity|split;[reflexivity|]]]].
split.
- intros k w (D1 & D2 & D3) Old;unfold en,b,a,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- split;[intros k w (D1 & D2 & D3) H;repeat(apply leave_word;[congruence|]);exact H|].
repeat split;assumption.
Qed.
End Qz8fc.

Module Qz8fd.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qz6d3 Qzca.
Import Qz8d6.

Import Qz8fc.
Definition extension_wrap:=match extension_mismatch with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
End Qz8fd.

Module Qz8fe.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898.
Import Qz2a5 Qz8a1.
Import Qz6d3 Qzca.
Import Qz307 Qz308 Qz61 Qz304 Qz78 Qz18 Qz95.
Import Qz8d6.
Import Qz8f4 Qz8ac Qz625.
Import Qz8f9 Qz8a3.
Import Qz72b Qz8fb.
Import Qz427.
Import Qz8d4 Qz3c5 Qz49 Qz3ac Qz2a0.
Import Qz8d5 Qz96 Qz63 Qz3c.
Import Qz8da Qz8d9.
Import Qz8f5 Qz30b.
Import Qz8f7 Qz30c Qz87c Qz51 Qz52.
Import Qz8f6 Qz729 Qz727.
Import Qz8f8 Qz359 Qz60.
Import Qz8fa Qz8fc Qz311.






Lemma matched_sets_go {F}(s t:state 64 F):evaluate(extension_matched,s)=(None,t) ->has_word t(strlit "go")(n2w 1).
Proof.
intro E;do 4 (let u:=fresh "mid" in destruct(seq_done _ _ _ _ E) as(u & _ & Tail);clear E;rename Tail into E).
destruct(assignment_state _ _ _ _ E) as(w & [= <-] & ->);reflexivity.
Qed.
End Qz8fe.

Module Qz8ff.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qz6d3 Qzca.
Import Qz8d6.

Import Qz8fc.
Import Qz8fd Qz8fe Qz87c Qz7f.
Import asm.
Definition split_extension_body:=function_body guestFn__split_extension.
End Qz8ff.
