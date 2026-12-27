From Candidate Require Import ProofBatch0023 ProofBatch0014 ProofBatch0004 ProofBatch0010 ProofBatch0000 ProofBatch0008 ProofBatch0007 ProofBatch0006 ProofBatch0009 ProofBatch0005 ProofBatch0001 ProofBatch0003 ProofBatch0012 ProofBatch0022 ProofBatch0020 ProofBatch0017 ProofBatch0021 ProofBatch0015 ProofBatch0018 ProofBatch0016 ProofBatch0011.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.

Module QaA4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaYN Qje QjO QaL QaM QaB QJ Qiv QOz QdQ QU QjG QgJ QN.
Open Scope N_scope.
Import Ast.
Import QT QaT Qau QaM Qcy QZP Qcp Qda Qat QsE.
Import list.
Import Q5I Qaj Qab2.
Import Q3Q Qaez QaZ QeR QZ.
Local Opaque evaluate guest_table.
Definition insert_child_arms := match insert_choice with
|If _ _ (Dec _ _ _ (Seq _ (Seq _ (If _ _ (If _ ext branch)))))=>(ext,branch)
|_=>(panLang.Skip,panLang.Skip) end.
Definition insert_extension:=fst insert_child_arms.
Definition insert_branch:=snd insert_child_arms.
Definition extension_matched:=match insert_extension with Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ (If _ p _)))=>p|_=>panLang.Skip end.
Definition branch_descends:=match insert_branch with If _ _ (Dec _ _ _ p)=>p|_=>panLang.Skip end.
End QaA4.

Module Qme.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaYN Qje QjO QaL QaM QaB QJ Qiv QOz QdQ QU QjG QgJ QN.
Open Scope N_scope.
Import Ast.
Import QT QaT Qau QaM Qcy QZP Qcp Qda Qat QsE.
Import list.
Import Q5I Qaj Qab2.
Import Q3Q Qaez QaZ QeR QZ.
Local Opaque evaluate guest_table.
Import QaA4 QaI QhA QbB.


Lemma unbind_pending {F} k (s t:state 64 F):unbound_key insert_keys k=true ->pending_level t ->pending_level(leave_local s t k).
Proof.
intros Good;apply keep_pending;intros key H;apply leave_other_local;intros ->.
unfold unbound_key in Good;apply Bool.negb_true_iff in Good.
assert(existsb(fun x=>bool_decide(x=key))insert_keys=true) by(apply existsb_exists;exists key;split;[exact H|apply bool_decide_spec;reflexivity]);congruence.
Qed.
Lemma compare_locals {F} (s:state 64 F) a b x y:
has_word s a x ->has_word s b y ->
eval s (Cmp Equal(Var Local a)(Var Local b))=Some(ValWord(if bool_decide(x=y) then n2w 1 else n2w 0)).
Proof. intros A B;cbn [eval];rewrite A,B;reflexivity. Qed.
Lemma node_field_value {F} (s:state 64 F) node off w val:
has_word s(strlit "node")node ->memory s(node+n2w off)%w=panSem.Word w ->
eval s (panLang.Load One(increment (strlit "node")(n2w off)))=Some val -> val=ValWord w.
Proof.
intros Node M E;cbn [eval] in E;rewrite(increment_eval _ _ _ _ Node) in E;cbn [ValWord mem_load mem_load_f] in E.
destruct(classical_dec _);[rewrite M in E;now injection E|discriminate].
Qed.
Lemma normal_bind_clock {F} k sh fn args p (s t:state 64 F):
evaluate(DecCall k sh fn args p,s)=(None,t) -> clock s<>0.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _) as [[b [ls rt]]|];[|discriminate].
intros Z;rewrite Z in E;discriminate.
Qed.
End Qme.

Module QaI5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaYN Qje QjO QaL QaM QaB QJ Qiv QOz QdQ QU QjG QgJ QN.
Open Scope N_scope.
Import Qab2 Qaez Qme.
Local Opaque evaluate.
Definition remaining_at {F} (s:state 64 F) cursor :=
let length:=n2w(local_index s "klen"):word 64 in
ordered_index (fun w=>w2n(length-w)%w) s (strlit cursor).
Definition pending_remaining {F} (s:state 64 F):=
inactive(strlit "go")s \/ remaining_at s "next_level"<remaining_at s "level".
Definition cursor_keys:=map strlit ["go";"level";"next_level";"klen"].
Lemma remaining_frame {F} (s t:state 64 F) key:
FLOOKUP(locals t)(strlit "klen")=FLOOKUP(locals s)(strlit "klen") ->
FLOOKUP(locals t)(strlit key)=FLOOKUP(locals s)(strlit key) ->remaining_at t key=remaining_at s key.
Proof. intros L K;unfold remaining_at,local_index,ordered_index;now rewrite L,K. Qed.


Lemma preserve_pending_remaining {F} (s t:state 64 F):same_slots cursor_keys s t ->pending_remaining s ->pending_remaining t.
Proof.
intros Keep [Off|Less];[left;unfold inactive,has_word in *;rewrite Keep;[exact Off|cbn;tauto]|right].
rewrite(remaining_frame s t "next_level"),(remaining_frame s t "level");try exact Less;apply Keep;cbn;tauto.
Qed.
Lemma modular_advance (length level step:word 64):0<w2n step<=w2n(length-level)%w ->
w2n(length-(level+step))%w<w2n(length-level)%w.
Proof. intros (Pos & Bound);rewrite WORD_SUB_PLUS,word_sub_w2n by(rewrite WORD_LS;exact Bound);lia. Qed.
Lemma remaining_advance {F} d (s t:state 64 F) level length step:
has_word s(strlit "level")level ->has_word s(strlit "klen")length ->
eval s d=Some(ValWord step) ->0<w2n step<=w2n(length-level)%w ->
evaluate(advance_by d,s)=(None,t) ->pending_remaining t.
Proof.
intros L K D B E;destruct(sequence_normal _ _ _ _ E) as (u & A & Tail).
assert(V:eval s(Op Add[Var Local(strlit "level");d])=Some(ValWord(level+step)%w)).
{ cbn [eval extra.OPT_MMAP];rewrite L,D;change(Some(ValWord(level+(step+n2w 0))%w)=Some(ValWord(level+step)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
rewrite evaluate_eqn in A;cbn [evaluate_body] in A;rewrite V in A;destruct(is_valid_value _ _ _ _) in A;[injection A as <-|discriminate].
rewrite evaluate_eqn in Tail;cbn [evaluate_body eval] in Tail;destruct(is_valid_value _ _ _ _) in Tail;[injection Tail as <-|discriminate].
right;unfold remaining_at,local_index,ordered_index;cbn [set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,K;change(w2n(n2w(w2n length)-(level+step))%w<w2n(n2w(w2n length)-level)%w);rewrite n2w_w2n;apply modular_advance;exact B.
Qed.
End QaI5.

Module Qbun.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaYN Qje QjO QaL QaM QaB QJ Qiv QOz QdQ QU QjG QgJ QN.
Open Scope N_scope.
Import Ast.
Import QT QaT Qau QaM Qcy QZP Qcp Qda Qat QsE.
Import list.
Import Q5I Qaj Qab2.
Import Q3Q Qaez QaZ QeR QZ.
Local Opaque evaluate guest_table.
Import QaA4 QaI QhA QbB.
Import Qba QaI5 Qme.
Lemma preserved_remaining {F} p (s t:state 64 F):
forallb(fun k=>framed k p) cursor_keys=true ->evaluate(p,s)=(None,t) ->pending_remaining s ->pending_remaining t.
Proof.
intros C E;apply preserve_pending_remaining;intros k H;apply forallb_forall with(x:=k) in C;[exact(framed_sound k p C s t None E I)|exact H].
Qed.
Lemma unbind_remaining {F} k (s t:state 64 F):unbound_key cursor_keys k=true ->pending_remaining t ->pending_remaining(leave_local s t k).
Proof.
intros Good;apply preserve_pending_remaining;intros key H;apply leave_other_local;intros ->.
unfold unbound_key in Good;apply Bool.negb_true_iff in Good.
assert(existsb(fun x=>bool_decide(x=key))cursor_keys=true) by(apply existsb_exists;exists key;split;[exact H|apply bool_decide_spec;reflexivity]);congruence.
Qed.

Lemma child_remaining {F} a b c d (s t:state 64 F) level length step:
framed(strlit "level")(Seq a(Seq b c))=true ->framed(strlit "klen")(Seq a(Seq b c))=true ->
(forall u:state 64 F,(forall k,framed k(Seq a(Seq b c))=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->eval u d=Some(ValWord step)) ->
has_word s(strlit "level")level ->has_word s(strlit "klen")length ->0<w2n step<=w2n(length-level)%w ->
evaluate(Seq a(Seq b(Seq c(advance_by d))),s)=(None,t) ->pending_remaining t.
Proof.
intros Fr Fk Delta Lv Kl B E;destruct(sequence_normal _ _ _ _ E) as (u & A & T).
destruct(sequence_normal _ _ _ _ T) as (v & B1 & Rest);destruct(sequence_normal _ _ _ _ Rest) as (z & C & Run).
assert(Keep:forall k,framed k (Seq a(Seq b c))=true -> FLOOKUP(locals z)k=FLOOKUP(locals s)k).
{ intros k H;cbn [framed] in H;apply Bool.andb_true_iff in H as [Fa H];apply Bool.andb_true_iff in H as [Fb Fc].
rewrite(framed_sound k c Fc v z None C I),(framed_sound k b Fb u v None B1 I);exact(framed_sound k a Fa s u None A I). }
apply(remaining_advance d z t level length step);[unfold has_word;rewrite(Keep _ Fr);exact Lv|unfold has_word;rewrite(Keep _ Fk);exact Kl|exact(Delta z Keep)|exact B|exact Run].
Qed.
Lemma extension_match_remaining {F} (s t:state 64 F) level length step:
has_word s(strlit "level")level ->has_word s(strlit "klen")length ->has_word s(strlit "pl")step ->
0<w2n step<=w2n(length-level)%w ->evaluate(extension_matched,s)=(None,t) ->pending_remaining t.
Proof.
intros L K P B E;eapply child_remaining in E;[exact E|reflexivity|reflexivity| |exact L|exact K|exact B].
intros u Keep;cbn [eval];rewrite(Keep(strlit "pl")eq_refl);exact P.
Qed.
Lemma words_differ_remaining (level length:word 64):level<>length ->1<=w2n(length-level)%w.
Proof.
intros D;destruct(N.eq_dec(w2n(length-level)%w)0) as [Zero|Nonzero];[|lia].
assert(E:(length-level)%w=n2w 0) by(rewrite <-(n2w_w2n(length-level)%w),Zero;reflexivity).
exfalso;apply D;rewrite <-(WORD_SUB_ADD length level),E,(proj2 WORD_ADD_0);reflexivity.
Qed.
Theorem branch_remaining {F} (s t:state 64 F):evaluate(insert_branch,s)=(None,t) ->pending_remaining s ->pending_remaining t.
Proof.
intros E Old;let p:=eval hnf in insert_branch in change(evaluate(p,s)=(None,t)) in E.
pose proof E as Test;rewrite evaluate_eqn in Test;cbn [evaluate_body eval] in Test.
destruct(FLOOKUP(locals s)(strlit "level")) as [[[level]| | ]|] eqn:L;try discriminate Test;
destruct(FLOOKUP(locals s)(strlit "klen")) as [[[len]| | ]|] eqn:K;try discriminate Test.
pose proof(compare_locals s _ _ level len L K) as Guard;destruct(bool_decide(level=len)) eqn:Eq.
- rewrite(take_true _ _ _ _ Guard) in E;eapply preserved_remaining;[|exact E|exact Old];reflexivity.
- rewrite(take_false _ _ _ _ Guard) in E;destruct(normal_decl _ _ _ _ _ _ E) as (idx & done0 & Read & Body & ->).
apply unbind_remaining;[reflexivity|].
eapply child_remaining in Body;[exact Body|reflexivity|reflexivity|intros;reflexivity|apply bind_other;[discriminate|exact L]|apply bind_other;[discriminate|exact K]|].
change(0<1<=w2n(len-level)%w);split;[reflexivity|apply words_differ_remaining;intro Same;apply Bool.not_true_iff_false in Eq;apply Eq,bool_decide_spec;exact Same].
Qed.
End Qbun.

Module Qk2.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QJ QcG QgF QdG QZC QIW Qi5 QgJ Qig Qhi Qhg QaF Qhm.
Open Scope N_scope.
Import Qje QjO Qaw1 Qli QdQ QQ.
Local Opaque segment_price trie_ops_table ins_cost del_cost fill_cost guest_table evaluate.





Import QY8 Qiv.
Lemma if_cont_free g a b:continuing_free a ->continuing_free b ->continuing_free(If g a b).
Proof.
intros A B F s t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as [[[w]| | ]|];try discriminate.
destruct(negb _);[exact(A _ _ _ E)|exact(B _ _ _ E)].
Qed.
Fixpoint row_free (p:prog 64):bool:=match p with
| While _ _=>true | Seq a b|If _ a b=>row_free a && row_free b
| Dec _ _ _ b|DecCall _ _ _ _ b=>row_free b | _=>no_continue_check p end.
Lemma row_free_sound p:row_free p=true ->continuing_free p.
Proof.
induction p;try solve[intro H;intro F;apply no_continue_checked;exact H].
- intro H;apply decl_cont_free;exact(IHp H).
- cbn [row_free];intros H;apply Bool.andb_true_iff in H as [A B];exact(seq_cont_free _ _ (IHp1 A)(IHp2 B)).
- cbn [row_free];intros H;apply Bool.andb_true_iff in H as [A B];exact(if_cont_free _ _ _ (IHp1 A)(IHp2 B)).
- intros _ F;apply QY8.while_no_continue.
- intro H;apply bind_cont_free;exact(IHp H).
Qed.
End Qk2.

Module QbBg.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaYN Qje QjO QaL QaM QaB QJ Qiv QOz QdQ QU QjG QgJ QN.
Open Scope N_scope.
Import Qab2 Qaez Qme.
Local Opaque evaluate.
Import QaI5 Qk2 Qi5 QcG QaF Qhi.
Local Opaque evaluate.
Lemma copied_remaining {F} (s t:state 64 F):pending_remaining s ->
evaluate(final_level_copy,s)=(None,t) ->inactive(strlit "go")t \/remaining_at t "level"<remaining_at s "level".
Proof.
intros P E;rewrite evaluate_eqn in E;cbn [final_level_copy evaluate_body eval] in E.
destruct(FLOOKUP(locals s)(strlit "next_level")) as [v|] eqn:V;[|discriminate].
destruct(is_valid_value _ _ _ _) in E;[injection E as <-|discriminate].
destruct P as [H|H];[left;unfold inactive,has_word in *|right;unfold remaining_at,local_index,ordered_index in *;rewrite V in H];
cbn [set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption.
Qed.
Lemma tail_remaining {F} (s t:state 64 F):pending_remaining s ->evaluate(insert_tail,s)=(None,t) ->
inactive(strlit "go")t \/remaining_at t "level"<remaining_at s "level".
Proof.
intros P E;destruct(sequence_normal _ _ _ _ E) as (u & A & T).
destruct(sequence_normal _ _ _ _ T) as (v & B & T');destruct(sequence_normal _ _ _ _ T') as (z & C & End).
assert(Keep:same_slots cursor_keys s z).
{ intros k H;change(List.In k [strlit "go";strlit "level";strlit "next_level";strlit "klen"]) in H.
destruct H as [<-|[<-|[<-|[<-|[]]]]];repeat match goal with
|Run:evaluate(?q,?st)=(None,?u)|- FLOOKUP(locals ?u)?key=_=>rewrite(framed_sound key q ltac:(reflexivity) st u None Run I)
end;reflexivity. }
destruct(copied_remaining z t (preserve_pending_remaining _ _ Keep P) End) as [H|H];[left;exact H|right].
rewrite(remaining_frame s z "level") in H;try exact H;apply Keep;cbn;tauto.
Qed.
End QbBg.

Module Qbuo.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaYN Qje QjO QaL QaM QaB QJ Qiv QOz QdQ QU QjG QgJ QN.
Open Scope N_scope.
Import Ast.
Import QT QaT Qau QaM Qcy QZP Qcp Qda Qat QsE.
Import list.
Import Q5I Qaj Qab2.
Import Q3Q Qaez QaZ QeR QZ.
Local Opaque evaluate guest_table.
Import QaA4 QaI QhA QbB.
Import Qba QaI5 Qme.
Import Qbun.
Definition positive_extension {F} (s:state 64 F):=forall node len,has_word s(strlit "node")node ->
memory s(node+n2w 40)%w=panSem.Word len ->0<w2n len.
Lemma successful_node_read {F} (s:state 64 F) off v:
eval s(panLang.Load One(increment(strlit "node")(n2w off)))=Some v ->
exists node w,has_word s(strlit "node")node /\memory s(node+n2w off)%w=panSem.Word w /\v=ValWord w.
Proof.
intros Read;assert(N:exists node,has_word s(strlit "node")node).
{ unfold has_word;cbn [eval increment extra.OPT_MMAP] in Read;destruct(FLOOKUP(locals s)(strlit "node")) as [[[node]| | ]|] eqn:H;[exists node;reflexivity| | |];destruct(is_wf_shape (structs s) One) in Read;discriminate Read. }
destruct N as (node & N);destruct(memory s(node+n2w off)%w) as [w] eqn:W;exists node,w;split;[exact N|split;[exact W|exact(node_field_value s node off w v N W Read)]].
Qed.
Lemma cursor_arguments {F} (b:state 64 F) vs seg sl:
has_word b(strlit "seg")seg ->has_word b(strlit "sl")sl ->extra.OPT_MMAP(eval b)insertion_prefix_args=Some vs ->
exists key level len,has_word b(strlit "key")key /\has_word b(strlit "level")level /\has_word b(strlit "klen")len.
Proof.
intros S L A;cbn [insertion_prefix_args extra.OPT_MMAP eval] in A;rewrite S,L in A;unfold has_word.
destruct(FLOOKUP(locals b)(strlit "key")) as [[[key]| | ]|];destruct(FLOOKUP(locals b)(strlit "level")) as [[[level]| | ]|];try discriminate A;
destruct(FLOOKUP(locals b)(strlit "klen")) as [[[len]| | ]|];try discriminate A;exists key,level,len;repeat split;reflexivity.
Qed.
Theorem extension_remaining {F} (s t:state 64 F):
code s=guest_table ->positive_extension s ->evaluate(insert_extension,s)=(None,t) ->
pending_remaining s ->pending_remaining t.
Proof.
intros Code Positive E Pending.
destruct(normal_decl _ _ _ _ _ _ E) as (x & u & Read & B & ->).
destruct(successful_node_read s 32 x Read) as (node & seg & Node & Seg & ->).
set(a:=set_var(strlit "seg")(ValWord seg)s) in *.
assert(Na:has_word a(strlit "node")node) by(unfold a,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
destruct(normal_decl _ _ _ _ _ _ B) as (y & v & Read2 & Call & ->).
destruct(memory s(node+n2w 40)%w) as [sl] eqn:Len;rewrite(node_field_value a node 40 sl y Na Len Read2) in Call.
pose proof(Positive node sl Node Len) as Pos.
set(b:=set_var(strlit "sl")(ValWord sl)a) in *.
pose proof(normal_bind_clock _ _ _ _ _ b v Call) as Clock.
destruct(normal_bind _ _ _ _ _ _ _ Call) as (vs & pc & ls & rt & val & z & done0 & Args & Look & Run & Tail & ->).
assert(S:has_word b(strlit "seg")seg) by(unfold b,a,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(L:has_word b(strlit "sl")sl) by apply bind_same.
destruct(cursor_arguments b vs seg sl S L Args) as (key & level & klen & K & Lv & Kl).
assert(Site:QJ.entry_call b(strlit "common_prefix_length")insertion_prefix_args pc ls rt) by(exists vs;auto).
destruct(insertion_matched_prefix b z pc ls rt val seg sl key level klen Code S L K Lv Kl Site Run) as (w & -> & _ & Bound).
set(after:=set_var(strlit "pl")(ValWord w)(set_locals(locals b)z)) in *.
assert(Has:has_word after(strlit "pl")w /\ has_word after(strlit "sl")sl /\ has_word after(strlit "level")level).
{ unfold after,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Has as (Pl & Sl & Current).
assert(Length:has_word after(strlit "klen")klen) by(unfold after,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kl).
apply unbind_remaining;[reflexivity|apply unbind_remaining;[reflexivity|apply unbind_remaining;[reflexivity|]]].
pose proof(compare_locals after _ _ w sl Pl Sl) as Guard;destruct(bool_decide(w=sl)) eqn:Eq.
- apply bool_decide_spec in Eq;subst w;rewrite(take_true _ _ _ _ Guard) in Tail.
exact(extension_match_remaining after done0 level klen sl Current Length Pl (conj Pos Bound) Tail).
- rewrite(take_false _ _ _ _ Guard) in Tail;eapply preserved_remaining;[|exact Tail|];[reflexivity|].
apply(preserve_pending_remaining s);[|exact Pending]. intros k H;change(List.In k [strlit "go";strlit "level";strlit "next_level";strlit "klen"]) in H.
destruct H as [<-|[<-|[<-|[<-|[]]]]];unfold after,b,a;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qbuo.

Module QaB0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaYN Qje QjO QaL QaM QaB QJ Qiv QOz QdQ QU QjG QgJ QN.
Open Scope N_scope.
Import Ast.
Import QT QaT Qau QaM Qcy QZP Qcp Qda Qat QsE.
Import list.
Import Q5I Qaj Qab2.
Import Q3Q Qaez QaZ QeR QZ.
Local Opaque evaluate guest_table.
Import QaA4 QaI QhA QbB.
Import Qba QaI5 Qme.
Import Qbun.
Import QQ QbBg Qbuo Qaf Qi5 Qhg QaF QaO.
Section Remaining.
Context {F:Type} (root:prog 64) (start:state 64 F).
Definition remaining_post p:=forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->pending_remaining s ->pending_remaining t.






Lemma dec_post k sh e p:unbound_key cursor_keys k=true ->remaining_post p ->remaining_post(Dec k sh e p).
Proof.
intros Good Body s t Site E Pre;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e) as [v|] eqn:Val;[|discriminate];destruct(bool_decide _) eqn:Sh;[apply bool_decide_spec in Sh|discriminate].
destruct(evaluate(p,_)) as [r z] eqn:Run;injection E as -> <-.
apply( unbind_remaining k s z Good);eapply Body;[eapply reached_child;[exact Site|apply(dec_run k sh e p s v Val Sh)]|exact Run|].
apply(preserve_pending_remaining s);[exact(unshadowed cursor_keys k s s v (proj1(Bool.negb_true_iff _) Good))|exact Pre].
Qed.




Definition insertion_descent_price remaining:=4+(4+segment_price insert_row insert_step_ticks)*(1+remaining).


End Remaining.
End QaB0.

Module QaAf.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QJ QcG QgF QdG QZC QIW Qi5 QgJ Qig Qhi Qhg QaF Qhm.
Open Scope N_scope.
Import Qje QjO Qaw1 Qli QdQ QQ.
Import Qk2 Q2s QbV QIW QyH.
Local Opaque guest_table trie_ops_table ins_cost del_cost fill_cost.
Lemma decl_mpt_insert_node:FLOOKUP guest_table(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn__mpt_insert_node,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma decl_mpt_delete_node_body:FLOOKUP guest_table(strlit "_mpt_delete_node_body")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One)],(function_body guestFn__mpt_delete_node_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma decl_node_rlp_fill:FLOOKUP guest_table(strlit "_node_rlp_fill")=Some([(strlit "node",One)],(function_body guestFn__node_rlp_fill,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma declmpt_set:FLOOKUP guest_table(strlit "mpt_set")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn_mpt_set,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma declmpt_root:FLOOKUP guest_table(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(function_body guestFn_mpt_root,One)).
Proof. vm_compute;reflexivity. Qed.
End QaAf.

Module QaOE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qje QgJ QjO QaI5 QaB0 QdQ QU Qf4 Qaid QOx QQ QJ QaF.
Open Scope N_scope.
Definition insertion_tail:=Seq (While descent_guard insert_row)(panLang.Return(Var Local(strlit "result"))).
Definition insert_decl k n p:=Dec(strlit k)One (Const(n2w n))p:prog 64.
Definition insertion_prologue:=insert_decl "result" 0 (insert_decl "slot" 0(insert_decl "go" 1 insertion_tail)).
Example insertion_prologue_checked:function_body guestFn__mpt_insert_node=insertion_prologue.
Proof. reflexivity. Qed.


Local Opaque insertion_descent_price.



Local Transparent insertion_descent_price.
End QaOE.

Module QpL.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qje QgJ QjO QaI5 QaB0 QdQ QU Qf4 Qaid QOx QQ QJ QaF.
Open Scope N_scope.
Import extra.
Import alist.
Import QaAf QaOE QaB.
Definition set_insert_args:list(exp 64):=[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));
RField 1(Var Local(strlit "nk"));Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")].




Local Opaque guest_table function_body.
Theorem set_insert_arguments {F} (s:state 64 F) ptr n pc ls sh:
FLOOKUP(locals s)(strlit "nk")=Some(panSem.RStruct[ptr;ValWord n]) ->
entry_call s (strlit "_mpt_insert_node")set_insert_args pc ls sh ->code s=guest_table ->
pc=function_body guestFn__mpt_insert_node /\
has_word(set_locals ls(dec_clock s))(strlit "klen")n /\
has_word(set_locals ls(dec_clock s))(strlit "level")(n2w 0).
Proof.
intros Pair (vs & Args & Lookup & Clock) Code.
cbn [set_insert_args OPT_MMAP eval] in Args;rewrite Pair in Args.
destruct(FLOOKUP(locals s)(strlit "root")), (FLOOKUP(locals s)(strlit "vptr")), (FLOOKUP(locals s)(strlit "vlen"));try discriminate Args.
change(Some [v;ptr;ValWord n;ValWord(n2w 0);v0;v1]=Some vs) in Args.
injection Args as <-.
unfold lookup_code in Lookup.
rewrite Code,decl_mpt_insert_node in Lookup.
lazymatch type of Lookup with (if ?ok then _ else _)=_=>destruct ok eqn:Ok end.
2: discriminate Lookup.
injection Lookup as Pc Ls Sh.
subst pc ls sh.
split;[reflexivity|];unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity.
Qed.
End QpL.

Module QbR.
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
Import QpL.
Import QaM.
Fixpoint mark_preserved key (p:prog 64) : bool :=
match p with
| Assign Local name _=>negb(bool_decide(key=name))
| Dec _ _ _ b | DecCall _ _ _ _ b | While _ b=>mark_preserved key b
| Seq a b | If _ a b=>mark_preserved key a && mark_preserved key b
| Call (Some(None,None)) _ _=>true
| Call (Some(Some(Local,name),None)) _ _=>negb(bool_decide(key=name))
| panLang.Return _ | Raise _ _ | panLang.Skip | Store _ _ | Assign Global _ _=>true
| StoreByte _ _|Store32 _ _|panLang.Continue|panLang.Break=>true
| _=>false end.

Lemma mark_preserved_sound {F} key p : mark_preserved key p=true -> @keeps_slot F key p.
Proof.
induction p;intro C;try discriminate C;try solve [apply while_keeps_slot,IHp,C].
all: intros st t r E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- <-;reflexivity.
- destruct (eval st e) as [val|];[|injection E as <- <-;contradiction];destruct (bool_decide _);[|injection E as <- <-;contradiction].
destruct (evaluate(p,_)) as [res u] eqn:B;injection E as <- <-.
eapply (restored_slot key m st u);[exact (IHp C _ _ _ B ok)|].
intros D;cbn [set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
- destruct (eval st e);[|injection E as <- <-;contradiction];destruct (is_valid_value _ _ _ _);[|injection E as <- <-;contradiction].
injection E as <- <-;destruct v;[|reflexivity];cbn [mark_preserved] in C;cbn [set_kvar set_var set_locals locals].
rewrite FLOOKUP_UPDATE;destruct (decide _) as [->|];[cbn [mark_preserved] in C;match type of C with context [bool_decide ?P]=>assert (T:bool_decide P=true) by (apply bool_decide_spec;reflexivity);rewrite T in C end;discriminate C|reflexivity].
- destruct (eval st e) as [[[w]|xs|nm xs]|],(eval st e0);try solve [injection E as <- <-;contradiction].
destruct (mem_stores _ _ _ _);injection E as <- <-;reflexivity.
- repeat match type of E with context [match ?scrut with _=>_ end]=>destruct scrut end;injection E as <- <-;reflexivity.
- repeat match type of E with context [match ?scrut with _=>_ end]=>destruct scrut end;injection E as <- <-;reflexivity.
- apply Bool.andb_true_iff in C as [A B];destruct (evaluate(p1,st)) as [[res|] u] eqn:U.
+ injection E as <- <-;exact (IHp1 A _ _ _ U ok).
+ rewrite (IHp2 B _ _ _ E ok);exact (IHp1 A _ _ _ U Logic.I).
- apply Bool.andb_true_iff in C as [A B];destruct (eval st e) as [[[w]|xs|nm xs]|];try solve [injection E as <- <-;contradiction].
destruct (negb _);[exact (IHp1 A _ _ _ E ok)|exact (IHp2 B _ _ _ E ok)].
- injection E as <- <-;reflexivity.
- injection E as <- <-;reflexivity.
- destruct o as [[[[kind name]|][handler|]]|];try destruct kind;try discriminate C.
all: destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;contradiction];destruct (lookup_code _ _ _) as [[b [ls sh]]|];[|injection E as <- <-;contradiction];
destruct (clock st=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E;
destruct (evaluate(b,_)) as [[res|] u];[destruct res|];try solve [injection E as <- <-;contradiction];
destruct (negb _);[injection E as <- <-;contradiction|].
+ destruct (is_valid_value _ _ _ _);[|injection E as <- <-;contradiction];injection E as <- <-.
cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _) as [->|];[cbn [mark_preserved] in C;match type of C with context [bool_decide ?P]=>assert (T:bool_decide P=true) by (apply bool_decide_spec;reflexivity);rewrite T in C end;discriminate C|reflexivity].
+ injection E as <- <-;reflexivity.
- destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;contradiction];destruct (lookup_code _ _ _) as [[b [ls sh]]|];[|injection E as <- <-;contradiction].
destruct (clock st=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [[res|] z];[destruct res|];try solve [injection E as <- <-;contradiction].
destruct (_ && _)%bool;[|injection E as <- <-;contradiction];destruct (evaluate(p,_)) as [o u] eqn:U;injection E as <- <-.
eapply (restored_slot key m st u);[exact (IHp C _ _ _ U ok)|].
intros D;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
- destruct (FLOOKUP _ _),(eval st e);try solve [injection E as <- <-;contradiction];destruct (_ && _)%bool;injection E as <- <-;contradiction.
- destruct (eval st e);[destruct (_<=?_)|];injection E as <- <-;contradiction.
Qed.
Definition erase_mark k (marks:list mlstring):=filter(fun x=>negb(bool_decide(x=k)))marks.
Definition surviving_marks p (marks:list mlstring):=filter(fun x=>mark_preserved x p)marks.
Definition capture_mark k f (args:list(exp 64)) marks:=
if bool_decide(f=strlit "heap_mark") then match args with []=>k::marks|_=>erase_mark k marks end else erase_mark k marks.
Definition check_release f (args:list(exp 64)) marks:=if bool_decide(f=strlit "heap_release") then
match args with [Var Local k]=>existsb(fun x=>bool_decide(x=k))marks|_=>false end else true.
Fixpoint check_marks marks (p:prog 64):bool:=match p with
|Seq a b=>check_marks marks a && check_marks(surviving_marks a marks)b
|If _ a b=>check_marks marks a && check_marks marks b
|While _ b=>check_marks(surviving_marks b marks)b
|Dec k _ _ b=>check_marks(erase_mark k marks)b
|DecCall k _ f args b=>check_release f args marks && check_marks(capture_mark k f args marks)b
|Call(Some(_,Some(_, (k,b)))) f args=>check_release f args marks && check_marks(erase_mark k marks)b
|Call _ f args=>check_release f args marks
|_=>true end.
Definition mark_entry (d:funname*(list(varname*shape)*(prog 64*shape))):=check_marks [] (fst(snd(snd d))).
Example all_heap_releases_checked:forallb mark_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QbR.

Module Qjl.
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
Import QpL.
Import QaM.
Import QbR QcX QG.
Section Marks.
Context {F:Type} (root:prog 64) (start:state 64 F).
Definition captured_before c (v:panSem.v 64):=exists st key sh tail,
reached root start (DecCall key sh (strlit "heap_mark") [] tail) st /\
c<clock st /\ FLOOKUP(globals st)(strlit "heap_ptr")=Some v.
Lemma capture_earlier c d v:d<=c ->captured_before c v ->captured_before d v.
Proof. intros H (st & key & sh & tail & Site & T & Ptr);exists st,key,sh,tail;repeat split;auto;lia. Qed.
Definition mark_values names (s:state 64 F):=forall k,List.In k names ->
exists v,FLOOKUP(locals s)k=Some v /\ captured_before (clock s) v.
Lemma no_marks s:mark_values [] s.
Proof. intros k []. Qed.
Lemma marked_local_result names (s t:state 64 F) p r:
mark_values names s ->evaluate(p,s)=(r,t) ->resumes r ->mark_values(surviving_marks p names)t.
Proof.
intros Marks Run Ok k Inside;apply filter_In in Inside as [In Check];destruct(Marks k In) as [v [V B]].
exists v;split;[rewrite(mark_preserved_sound k p Check s t r Run Ok);exact V|].
apply(capture_earlier _ _ _ (evaluate_clock _ _ _ _ Run) B).
Qed.
Lemma retained_binding names k (s t:state 64 F) v:mark_values names s ->clock t<=clock s ->
mark_values(erase_mark k names)(set_var k v(set_locals(locals s)t)).
Proof.
intros Marks C x Inside;apply filter_In in Inside as [In Dif];apply Bool.negb_true_iff in Dif.
destruct(Marks x In) as [w [W B]];exists w;split;[|exact(capture_earlier _ _ _ C B)].
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _) as [E|N];[subst;rewrite (proj2(bool_decide_spec _) eq_refl) in Dif;discriminate|exact W].
Qed.
Local Opaque guest_table evaluate.
Lemma captured_binding names k sh f args q (s t:state 64 F) b ls rt v:
code s=guest_table ->reached root start(DecCall k sh f args q)s ->mark_values names s ->
QJ.entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
mark_values(capture_mark k f args names)(set_var k v(set_locals(locals s)t)).
Proof.
intros Code Site Marks (vs & Args & L & Clock) Run.
pose proof(evaluate_clock _ _ _ _ Run) as Spent;change(clock t<=clock s-1) in Spent.
assert(Le:clock t<=clock s) by lia;unfold capture_mark.
destruct(bool_decide(f=strlit "heap_mark")) eqn:Name;[|exact(retained_binding _ _ _ _ _ Marks Le)].
apply bool_decide_spec in Name;subst f;destruct args as [|a args];[|exact(retained_binding _ _ _ _ _ Marks Le)].
change(Some []=Some vs) in Args;injection Args as <-.
unfold lookup_code in L;rewrite Code,heap_mark_entry in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as <- <- <-.
rewrite evaluate_eqn in Run;cbn [function_body guestFn_heap_mark body evaluate_body eval lookup_kvar globals set_locals dec_clock set_clock] in Run.
destruct(FLOOKUP(globals s)(strlit "heap_ptr")) as [w|] eqn:W;[|discriminate Run].
destruct(_<=?_) in Run;[injection Run as <- _|discriminate Run].
intros x In;destruct(decide(x=k)) as [->|Ne].
- exists w;split;[cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
exists s,k,sh,q;split;[exact Site|split;[change(clock t<clock s);lia|exact W]].
- apply(retained_binding names k s t w Marks Le x);apply filter_In;split;[destruct In as [Eq|In];congruence || assumption|].
apply Bool.negb_true_iff;destruct(bool_decide(x=k)) eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity].
Qed.
End Marks.
End Qjl.

Module Qjs.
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
Import QpL.
Import QaM.
Import QcX QbR Qjl QG.
Lemma reflected_mark_callee f ps p sh:
FLOOKUP guest_table f=Some(ps,(p,sh)) ->check_marks [] p=true.
Proof.
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst)) f=Some(ps,(p,sh)) ->check_marks [] p=true).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _) as [v|] eqn:L;[|discriminate].
intros [= ->];apply ALOOKUP_In in L;apply List.in_rev in L;pose proof all_heap_releases_checked as A.
rewrite forallb_forall in A;exact(A _ L).
Qed.
Local Opaque guest_table evaluate.
Lemma mark_entry_checked {F} (s:state 64 F) f args b ls sh:
code s=guest_table ->QJ.entry_call s f args b ls sh ->check_marks [] b=true.
Proof.
intros C (vs & _ & Look & _);unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP guest_table f) as [[ps [p rt]]|] eqn:D;[|discriminate Look].
destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look];exact(reflected_mark_callee _ _ _ _ D).
Qed.
Lemma marks_idempotent p names:surviving_marks p(surviving_marks p names)=surviving_marks p names.
Proof. unfold surviving_marks;induction names as [|x xs IH];[reflexivity|];cbn;destruct(mark_preserved x p) eqn:E;cbn;rewrite ?E,IH;reflexivity. Qed.
Section Paths.
Context {F:Type} (start:state 64 F).
Variable root:prog 64.
Hypothesis root_checked:check_marks [] root=true.
Lemma decremented_marks names s:mark_values root start names s ->mark_values root start names (dec_clock s).
Proof.
intros H k In;destruct(H k In) as [v [V Before]];exists v;split;[exact V|].
apply(capture_earlier root start (clock s));[cbn [clock dec_clock set_clock];lia|exact Before].
Qed.
Theorem reached_heap_marks (p:prog 64) s:code start=guest_table ->reached root start p s ->
exists names,check_marks names p=true /\mark_values root start names s.
Proof.
intros C Site;induction Site.
- exists [];split;[exact root_checked|apply no_marks].
- destruct IHSite as (names & Syn & Marks);pose proof(path_code _ _ C _ _ Site) as Code.
destruct H;cbn [check_marks] in Syn.
+ exists(erase_mark x names);split;[exact Syn|];apply(retained_binding root start names x s s val Marks (N.le_refl _)).
+ exists names;apply andb_true_iff in Syn;tauto.
+ exists(surviving_marks p names);apply andb_true_iff in Syn;split;[tauto|exact(marked_local_result root start names s u p None Marks H I)].
+ exists names;apply andb_true_iff in Syn;destruct(negb _);tauto.
+ exists [];split;[exact(mark_entry_checked s _ _ _ _ _ Code H)|apply no_marks].
+ exists [];split;[exact(mark_entry_checked s _ _ _ _ _ Code H)|apply no_marks].
+ exists(surviving_marks p names);split;[exact Syn|];apply decremented_marks.
intros x In;apply filter_In in In as [In _];exact(Marks x In).
+ exists(surviving_marks p names);split;[cbn [check_marks];rewrite marks_idempotent;exact Syn|].
apply(marked_local_result root start names (dec_clock s) u p r (decremented_marks names s Marks) H2);destruct H3 as [->| ->];exact I.
+ exists(erase_mark key names);apply andb_true_iff in Syn as [_ Syn];split;[exact Syn|].
pose proof(evaluate_clock _ _ _ _ H0) as Cl;change(clock u<=clock s-1) in Cl.
exact(retained_binding root start names key s u exn Marks ltac:(lia)).
+ exists(capture_mark key f args names);apply andb_true_iff in Syn;split;[tauto|].
eapply(captured_binding root start);eassumption.
Qed.
Lemma heap_release_argument s args b ls sh names:
check_release(strlit "heap_release")args names=true ->mark_values root start names s ->
QJ.entry_call s (strlit "heap_release") args b ls sh ->code s=guest_table ->
forall w,has_word(set_locals ls(dec_clock s))(strlit "m")w ->captured_before root start (clock s)(ValWord w).
Proof.
intros Check Values (vs & A & Lookup & _) Code w Arg.
unfold check_release in Check;destruct(decide(strlit "heap_release"=strlit "heap_release"));[|contradiction].
destruct args as [|a [|aa tail]];try discriminate Check;destruct a;try discriminate Check;destruct v;try discriminate Check.
apply existsb_exists in Check as (x & In & Eq);apply bool_decide_spec in Eq;subst x.
destruct(Values _ In) as [v [V Before]];cbn [OPT_MMAP eval] in A;rewrite V in A;injection A as <-.
unfold lookup_code in Lookup;rewrite Code,heap_release_entry in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
unfold has_word in Arg;cbn [locals set_locals list.ZIP list.MAP List.map] in Arg;rewrite FLOOKUP_FUPDATE_LIST in Arg.
change(Some v=Some(ValWord w)) in Arg;injection Arg as ->;exact Before.
Qed.
Theorem reached_release_argument kind args s b ls sh w:
code start=guest_table ->reached root start(Call kind(strlit "heap_release")args)s ->
QJ.entry_call s (strlit "heap_release") args b ls sh ->
has_word(set_locals ls(dec_clock s))(strlit "m")w ->captured_before root start(clock s)(ValWord w).
Proof.
intros C Site Entry Arg;destruct(reached_heap_marks _ _ C Site) as (names & Syn & Values).
refine(heap_release_argument s args b ls sh names _ Values Entry (path_code _ _ C _ _ Site) w Arg).
destruct kind as [[dst [[tag [key handler]]|]]|];try exact Syn;apply andb_true_iff in Syn;tauto.
Qed.
Theorem reached_bound_release_argument k shape args q s b ls sh w:
code start=guest_table ->reached root start(DecCall k shape(strlit "heap_release")args q)s ->
QJ.entry_call s (strlit "heap_release") args b ls sh ->
has_word(set_locals ls(dec_clock s))(strlit "m")w ->captured_before root start(clock s)(ValWord w).
Proof.
intros C Site Entry Arg;destruct(reached_heap_marks _ _ C Site) as (names & Syn & Values).
apply andb_true_iff in Syn as [Checked _].
exact(heap_release_argument s args b ls sh names Checked Values Entry (path_code _ _ C _ _ Site) w Arg).
Qed.
End Paths.
End Qjs.

Module QcB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU Qax.
Open Scope N_scope.

Import QcX Qae QnS QbP Qjs Qjl QbR QJ.
Local Opaque evaluate guest_table.
Definition heap_in_range {F} (s:state 64 F):=exists hp,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\valid_heap_mark hp.
Lemma heap_capture_valid {F} root (start s:state 64 F) w:
(forall st k sh tail,reached root start(DecCall k sh(strlit "heap_mark")[] tail)st ->
clock s<clock st ->heap_in_range st) ->captured_before root start(clock s)(ValWord w) ->valid_heap_mark w.
Proof.
intros H (st & k & sh & tail & Visit & Earlier & Value).
destruct(H _ _ _ _ Visit Earlier) as (hp & V & Range);rewrite V in Value;injection Value as ->;exact Range.
Qed.
Definition heap_writers:=map strlit ["mem_init";"alloc";"heap_release"].
Lemma heap_allocation_range {F} (s t:state 64 F) bytes value:code s=guest_table ->
has_word s(strlit "n")bytes ->heap_in_range s ->evaluate(function_body guestFn_alloc,s)=(Some(panSem.Return value),t) ->
heap_in_range t.
Proof.
intros C Narg (hp & H & Lo & Cap & Align) E.
destruct(heap_alloc_return _ _ _ _ C Narg E) as (p & P & Room & Upper & _ & _ & G).
rewrite H in P;injection P as <-;specialize(Room Cap);exists(heap_next hp bytes);split.
- rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold valid_heap_mark;split;[lia|split;[exact Upper|apply aligned_align]].
Qed.
Lemma heap_release_range {F} (s t:state 64 F) w v:has_word s(strlit "m")w ->
valid_heap_mark w ->evaluate(function_body guestFn_heap_release,s)=(Some(panSem.Return v),t) ->heap_in_range t.
Proof.
intros W B R;unfold function_body in R;cbn [guestFn_heap_release body] in R.
rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite fix_clock_evaluate in R.
rewrite (evaluate_eqn (Assign _ _ _)) in R;cbn [evaluate_body eval lookup_kvar] in R;unfold has_word in W;rewrite W in R.
destruct(is_valid_value _ _ _ _) in R;[|discriminate R];rewrite evaluate_eqn in R;cbn [evaluate_body eval] in R.
destruct(_<=?_) in R;[injection R as _ <-|discriminate R].
exists w;split;[cbn [globals empty_locals set_locals set_kvar set_global set_globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact B].
Qed.
Lemma heap_exception_range {F} (s t:state 64 F) f ps p rt tag v:
List.In f heap_writers ->FLOOKUP guest_table f=Some(ps,(p,rt)) ->code s=guest_table ->heap_in_range s ->
evaluate(p,s)=(Some(Exception tag v),t) ->heap_in_range t.
Proof.
intros In Decl C (hp & Ptr & Range) E;pose proof writer_exceptions_checked as T.
assert(Member:List.In f arena_functions) by(cbv [heap_writers arena_functions List.map List.In] in *;tauto).
apply forallb_forall with(x:=f) in T;[|exact Member];unfold exception_fields in T;rewrite Decl in T.
apply forallb_forall with(x:=strlit "heap_ptr") in T;[|left;reflexivity].
exists hp;split;[rewrite(before_exception_sound _ _ _ T s t tag v C E);exact Ptr|exact Range].
Qed.
Local Opaque guest_table evaluate.
Lemma heap_writer_return {F} (s t:state 64 F) f args b ls sh v:
List.In f heap_writers ->lookup_code guest_table f args=Some(b,(ls,sh)) ->code s=guest_table ->
base_addr s=n2w sourceBase ->heap_in_range s ->
(f=strlit "heap_release" ->forall w,FLOOKUP ls(strlit "m")=Some(ValWord w) ->valid_heap_mark w) ->
evaluate(b,set_locals ls s)=(Some(panSem.Return v),t) ->heap_in_range t.
Proof.
intros Listed Entry Code Base R Saved Run;cbn [heap_writers List.map List.In] in Listed.
destruct Listed as [<-|[<-|[<-|[]]]].
- assert(D:FLOOKUP guest_table(strlit "mem_init")=Some([],(function_body guestFn_mem_init,One))) by(vm_compute;reflexivity).
unfold lookup_code in Entry;rewrite D in Entry;destruct(_ && _)%bool in Entry;[injection Entry as <- _ _|discriminate Entry].
destruct(init_arenas (set_locals ls s) t v Base Run) as (hp & fp & sp & (P & _) & Lo & Hi & _ & _ & _ & A & _).
exists hp;exact(conj P(conj Lo(conj Hi A))).
- assert(D:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One))) by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ D Entry) as (n & _ & NArg & ->).
exact(heap_allocation_range (set_locals ls s)t n v Code NArg R Run).
- destruct(unary_entry_value _ _ _ _ _ _ _ _ heap_release_entry Entry) as (m & _ & M & ->).
exact(heap_release_range (set_locals ls s)t m v M (Saved eq_refl m M) Run).
Qed.
End QcB.

Module Qcx.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcB.
Definition heap_resumes {a} (r:option(result a)):=match r with Some Error|Some TimeOut|Some(FinalFFI _)=>False|_=>True end.
Definition heap_post {F} lower (p:prog 64)(s:state 64 F):=forall r t,evaluate(p,s)=(r,t) ->
heap_resumes r ->lower<=clock t ->heap_in_range s ->heap_in_range t.
Definition heap_child_posts {F} lower p (s:state 64 F):=forall q u,child_run p s q u ->heap_post lower q u.
Definition writes_other_heap p:=keeps_key (strlit "heap_ptr")(fun _=>true)p.
Lemma same_heap_range {F} (s t:state 64 F):FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
heap_in_range s ->heap_in_range t.
Proof. intros E (hp & H & B);exists hp;rewrite E;auto. Qed.
Lemma heap_destination {F} kind k v (s:state 64 F):destination_ok(strlit "heap_ptr")(Some(kind,k))=true ->
heap_in_range s ->heap_in_range(set_kvar kind k v s).
Proof.
destruct kind;[exact(fun _ H=>H)|];cbn [destination_ok];intro Ne;apply bool_decide_spec in Ne.
apply same_heap_range;cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Local Opaque evaluate guest_table heap_in_range.
Theorem heap_call_post {F} lower kind f args (s:state 64 F):
writes_other_heap(Call kind f args)=true ->heap_child_posts lower (Call kind f args)s ->
heap_post lower (Call kind f args)s.
Proof.
intros Q Children r t E Ok Lower Range;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0) eqn:C;[injection E as <- <-;contradiction|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s f args b ls sh) by(exists vs;auto).
destruct(evaluate(b,_)) as [o u] eqn:Body.
pose proof(Children _ _ (called_run kind _ _ _ _ _ _ Entry) o u Body) as Child.
destruct o as [[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _) in E;[injection E as <- <-;contradiction|].
destruct kind as [[[[k key]|] h]|];try solve[injection E as <- <-;exact(Child I Lower Range)].
destruct(is_valid_value _ _ _ _) in E;injection E as <- <-;[|contradiction].
apply heap_destination;[unfold writes_other_heap in Q;change((true && (destination_ok (strlit "heap_ptr")(Some(k,key)) && match h with Some(_,(_,b0))=>writes_other_heap b0|None=>true end))%bool=true) in Q;apply andb_true_iff in Q as [_ Rest];apply andb_true_iff in Rest;tauto|].
destruct k;exact(Child I Lower Range).
- destruct kind as [[dst [[label [binding handler]]|]]|];try solve[injection E as <- <-;exact(Child I Lower Range)].
destruct(bool_decide(tag=label)) eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;exact(Child I Lower Range)].
destruct(FLOOKUP(eshapes s)tag) as [shape|] eqn:Sh;[|injection E as <- <-;contradiction].
destruct(_ && _)%bool eqn:H in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in H as [T V];apply bool_decide_spec in T.
refine(Children _ _ (handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Body Sh T V) _ _ E Ok Lower _).
apply(Child I);[|exact Range];pose proof(evaluate_clock _ _ _ _ E) as Bound;change(clock t<=clock u) in Bound;lia.
Qed.
Theorem heap_binding_post {F} lower key shape f args q (s:state 64 F):
heap_child_posts lower (DecCall key shape f args q)s ->heap_post lower (DecCall key shape f args q)s.
Proof.
intros Children r t E Ok Lower Range;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0) eqn:C;[injection E as <- <-;contradiction|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s f args b ls sh) by(exists vs;auto).
destruct(evaluate(b,_)) as [o u] eqn:Body.
pose proof(Children _ _ (bound_run key shape _ _ q _ _ _ _ Entry) o u Body) as Child.
destruct o as [[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction|injection E as <- <-;exact(Child I Lower Range)].
destruct(_ && _)%bool eqn:H;[|injection E as <- <-;contradiction].
apply andb_true_iff in H as [S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_)) as [res z] eqn:Tail;injection E as <- <-.
refine(Children _ _ (continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Body S T) _ _ Tail Ok Lower _).
apply(Child I);[|exact Range];pose proof(evaluate_clock _ _ _ _ Tail) as Bound;change(clock z<=clock u) in Bound.
change(lower<=clock z) in Lower;lia.
Qed.
End Qcx.

Module Qne.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcB.
Import Qcx.
Lemma no_callees_checked k:forallb(entry_ok k(fun _=>false))(functions guestAst)=true.
Proof. apply forallb_forall;intros item In;reflexivity. Qed.
Local Opaque guest_table evaluate.
Lemma elementary_heap_post {F} lower p (s:state 64 F):
code s=guest_table ->keeps_key(strlit "heap_ptr")(fun _=>false)p=true ->heap_post lower p s.
Proof. intros C Q r t E _ _;apply same_heap_range;exact(run_keeps_key _ _ (no_callees_checked _) (p,s) C Q _ _ E). Qed.
Theorem heap_step_post {F} lower p (s:state 64 F):
code s=guest_table ->writes_other_heap p=true ->heap_child_posts lower p s ->heap_post lower p s.
Proof.
intros C Q Children;destruct p;try solve[apply elementary_heap_post;[exact C|exact Q]|apply heap_call_post;assumption|apply heap_binding_post;exact Children].
all:intros r t E Ok Low Range;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval s e) as [val|] eqn:V;[|injection E as <- <-;contradiction].
destruct(bool_decide _) eqn:Sh;[apply bool_decide_spec in Sh|injection E as <- <-;contradiction].
destruct(evaluate(p,_)) as [res u] eqn:B;injection E as <- <-.
exact(Children _ _ (dec_run _ _ _ _ _ _ V Sh) _ _ B Ok Low Range).
- destruct(evaluate(p1,s)) as [[x|] u] eqn:B.
+ injection E as <- <-;exact(Children _ _ (seq_left_run p1 p2 s) _ _ B Ok Low Range).
+ refine(Children _ _ (seq_right_run _ _ _ _ B) _ _ E Ok Low _).
pose proof(evaluate_clock _ _ _ _ E);exact(Children _ _ (seq_left_run p1 p2 s) _ _ B I ltac:(lia) Range).
- destruct(eval s e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;contradiction].
pose proof(branch_run _ p1 p2 _ _ G) as Edge;destruct(negb _);exact(Children _ _ Edge _ _ E Ok Low Range).
- destruct(eval s e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;contradiction].
destruct(negb _) eqn:Z;[|injection E as <- <-;exact Range];apply Bool.negb_true_iff in Z.
assert(Nz:w<>n2w 0) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct(clock s=?0) eqn:K;[injection E as <- <-;contradiction|apply N.eqb_neq in K].
destruct(evaluate(p,dec_clock s)) as [exit u] eqn:B;pose proof(Children _ _ (while_body_run _ _ _ _ G Nz K) exit u B) as Body.
destruct exit as [[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction|injection E as <- <-;exact(Body I Low Range)].
all: refine(Children _ _ (while_next_run _ _ _ _ _ _ G Nz K B ltac:(auto)) _ _ E Ok Low _);
pose proof(evaluate_clock _ _ _ _ E);apply Body;[exact I|lia|exact Range].
Qed.
End Qne.

Module QaP.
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
Import QpL.
Import QaM.
Import QcX QbR Qjl QG.
Import Qjs QcB Qbo.
Lemma child_clock_bound {F} p (s:state 64 F) q u:child_run p s q u ->clock u<=clock s.
Proof.
intro Step;pose proof(child_decreases _ _ _ _ Step);unfold eval_lt in *;cbn [fst snd] in *;lia.
Qed.
Lemma path_clock_bound {F} root (start:state 64 F) p s:reached root start p s ->clock s<=clock start.
Proof. intro Path;induction Path;[lia|eapply N.le_trans;[apply(child_clock_bound _ _ _ _ H)|assumption]]. Qed.
Section Induction.
Context {F:Type} (root:prog 64) (start:state 64 F).
Definition heap_release_call (p:prog 64) args:=match p with
|Call _ f xs|DecCall _ _ f xs _=>f=strlit "heap_release" /\xs=args|_=>False end.
Definition releases_in_range_from lower:=forall p s args b ls sh w,
reached root start p s ->heap_release_call p args ->lower<=clock s ->
QJ.entry_call s(strlit "heap_release")args b ls sh ->
has_word(set_locals ls(dec_clock s))(strlit "m")w ->valid_heap_mark w.
Definition heap_at_captures_from lower:=forall k sh tail s,
reached root start(DecCall k sh(strlit "heap_mark")[] tail)s ->lower<=clock s ->heap_in_range s.
Lemma release_follows_capture lower:code start=guest_table ->check_marks [] root=true ->
heap_at_captures_from(lower+1) ->releases_in_range_from lower.
Proof.
intros C Check Capt p s args b ls sh w Path Release Le Entry Word.
assert(Old:captured_before root start(clock s)(ValWord w)).
{ destruct p;cbn [heap_release_call] in Release;try contradiction;destruct Release as [-> ->].
- eapply reached_release_argument;eassumption.
- eapply reached_bound_release_argument;eassumption. }
apply(heap_capture_valid root start s w);[|exact Old];intros st k sh0 tail Site Before;eapply Capt;[exact Site|lia].
Qed.
Theorem all_release_values_valid:
code start=guest_table ->check_marks [] root=true ->
(forall lower,releases_in_range_from lower ->heap_at_captures_from lower) ->
releases_in_range_from 0.
Proof.
intros C Check Propagate.
assert(R:forall fuel lower,clock start<lower+fuel ->releases_in_range_from lower).
{ induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros lower Bound;destruct(N.eq_dec fuel 0) as [->|Pos].
- intros p s args b ls sh w Site Rel Le;pose proof(path_clock_bound _ _ _ _ Site);lia.
- apply(release_follows_capture lower C Check);apply Propagate.
apply(IH (fuel-1) ltac:(lia) (lower+1));lia. }
apply(R (clock start+1) 0);lia.
Qed.
End Induction.
End QaP.

Module Ql6.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Import Parameters.
Open Scope N_scope.


Import Qah QcB.
Import QT Qcx QbP QnS.
Fixpoint writer_exit_check (normal:bool) (p:prog 64):bool:=match p with
|panLang.Skip|Assign _ _ _|Call(Some(None,None)) _ _=>normal
|panLang.Return _=>true
|Seq a b=>writer_exit_check true a &&writer_exit_check normal b
|Dec _ _ _ b=>writer_exit_check normal b
|If _ a b=>writer_exit_check normal a &&writer_exit_check normal b
|_=>false end.
Definition allowed_exit {a} normal (r:option(result a)):=match r with
|None=>normal=true|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Local Opaque evaluate guest_table.
Lemma writer_exit_sound {F} p:forall normal,writer_exit_check normal p=true ->forall(s t:state 64 F) r,
evaluate(p,s)=(r,t) ->allowed_exit normal r.
Proof.
induction p;intros ok Q st t r Run;cbn [writer_exit_check] in Q;try discriminate Q;
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite ?fix_clock_evaluate in Run.
- injection Run as <- <-;exact Q.
- destruct(eval st e) as [val|];[|injection Run as <- <-;exact I];destruct(bool_decide _);[|injection Run as <- <-;exact I].
destruct(evaluate(p,_)) as [res u] eqn:B;injection Run as <- <-;exact(IHp _ Q _ _ _ B).
- destruct(eval st e);[destruct(is_valid_value _ _ _ _)|];injection Run as <- <-;exact Q || exact I.
- apply andb_true_iff in Q as [A B];destruct(evaluate(p1,st)) as [[x|] u] eqn:L.
+ injection Run as <- <-;pose proof(IHp1 _ A _ _ _ L) as H;destruct x;exact H.
+ exact(IHp2 _ B _ _ _ Run).
- apply andb_true_iff in Q as [A B];destruct(eval st e) as [[[w]| | ]|];try solve[injection Run as <- <-;exact I].
destruct(negb _);[exact(IHp1 _ A _ _ _ Run)|exact(IHp2 _ B _ _ _ Run)].
- destruct o as [[[dest|][handler|]]|];try discriminate Q.
destruct(OPT_MMAP _ _);[|injection Run as <- <-;exact I];destruct(lookup_code _ _ _) as [[b [ls sh]]|];[|injection Run as <- <-;exact I].
destruct(clock st=?0);[injection Run as <- <-;exact I|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(b,_)) as [[x|] u];[destruct x|];try destruct(negb _) in Run;injection Run as <- <-;exact Q || exact I.
- destruct(eval st e);[destruct(_<=?_)|];injection Run as <- <-;exact I.
Qed.
Lemma writer_exits f ps p sh:List.In f heap_writers ->FLOOKUP guest_table f=Some(ps,(p,sh)) ->writer_exit_check false p=true.
Proof.
intro Listed;cbn [heap_writers List.map List.In] in Listed;destruct Listed as [<-|[<-|[<-|[]]]].
all: lazymatch goal with |- FLOOKUP guest_table ?name = _ -> _ =>
let b:=match name with strlit "mem_init"=>constr:(guestFn_mem_init)|strlit "alloc"=>constr:(guestFn_alloc)|_=>constr:(guestFn_heap_release) end in
let D:=fresh "D" in assert(D:exists ps rt,FLOOKUP guest_table name=Some(ps,(function_body b,rt))) by
(eexists;exists One;vm_compute;reflexivity);destruct D as (params0 & rt0 & D);rewrite D;intros [= <- <- <-];reflexivity end.
Qed.
Lemma writer_heap_post {F} lower f args b ls sh (s:state 64 F):
List.In f heap_writers ->lookup_code guest_table f args=Some(b,(ls,sh)) ->code s=guest_table ->base_addr s=n2w sourceBase ->
(lower<=clock s ->f=strlit "heap_release" ->forall w,FLOOKUP ls(strlit "m")=Some(ValWord w) ->QcX.valid_heap_mark w) ->
heap_post lower b(set_locals ls s).
Proof.
intros In Lookup C Base Marks r t E Ok Low Range;pose proof Lookup as L;unfold lookup_code in L.
destruct(FLOOKUP guest_table f) as [[ps [body rt]]|] eqn:D;[|discriminate].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
pose proof(writer_exit_sound body false (writer_exits f ps body rt In D) _ _ _ E) as Exits.
destruct r as [[| | | |v|tag val|ev]|];try contradiction;try discriminate Exits.
- refine(heap_writer_return s t f args body ls sh v In Lookup C Base Range (Marks _) E).
pose proof(evaluate_clock _ _ _ _ E) as Bound;change(clock t<=clock s) in Bound;lia.
- exact(heap_exception_range (set_locals ls s)t f ps body rt tag val In D C Range E).
Qed.
End Ql6.

Module QnQ.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alist.
Import Qah QN QbG QT.
Open Scope N_scope.
Definition arena_writers k:=map fst (filter (fun item=>negb(keeps_key k (fun _=>true) (fst(snd(snd item))))) (functions guestAst)).
Example writer_lists:
(arena_writers(strlit "heap_ptr"),arena_writers(strlit "frame_mem_ptr"),arena_writers(strlit "scratch_ptr"))=
(map strlit ["mem_init";"alloc";"heap_release"],map strlit ["mem_init";"frame_mem_alloc";"frame_mem_release"],
map strlit ["mem_init";"scratch_alloc";"scratch_release"]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma direct_writer_or_keeps k f ps body rt:
FLOOKUP guest_table f=Some(ps,(body,rt)) ->List.In f(arena_writers k) \/keeps_key k (fun _=>true) body=true.
Proof.
intro L;destruct(keeps_key k (fun _=>true) body) eqn:K;[right;reflexivity|left].
unfold arena_writers;apply in_map_iff;exists(f,(ps,(body,rt)));split;[reflexivity|apply filter_In;split;[|cbn [fst snd];rewrite K;reflexivity]].
unfold guest_table in L;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(alist.ALOOKUP _ _) as [x|] eqn:A;[|discriminate].
injection L as ->;apply alist.ALOOKUP_In in A;apply List.in_rev in A;exact A.
Qed.
End QnQ.

Module Qan.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcB.
Import Parameters.
Import Qcx Qne QaP Ql6 QnQ.
Definition calls_here (p:prog 64) f args:=match p with
|Call _ g xs|DecCall _ _ g xs _=>g=f /\xs=args|_=>False end.
Definition enters_heap_writer {F} p (s:state 64 F) q u:=exists f args ls sh,
List.In f heap_writers /\calls_here p f args /\entry_call s f args q ls sh /\u=set_locals ls(dec_clock s).
Local Opaque guest_table evaluate arena_writers.
Lemma heap_function_class f ps q rt:FLOOKUP guest_table f=Some(ps,(q,rt)) ->
List.In f heap_writers \/writes_other_heap q=true.
Proof.
intro D;destruct(direct_writer_or_keeps (strlit "heap_ptr") f ps q rt D) as [Writer|Safe];[left|right;exact Safe].
pose proof(f_equal (fun z=>fst(fst z)) writer_lists) as H;cbn [fst] in H;rewrite H in Writer;exact Writer.
Qed.
Lemma heap_call_class {F} p (s:state 64 F) q f args ls sh:
calls_here p f args ->entry_call s f args q ls sh ->code s=guest_table ->
writes_other_heap q=true \/enters_heap_writer p s q(set_locals ls(dec_clock s)).
Proof.
intros Here Enter C;pose proof Enter as (vs & _ & L & _);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as [[ps [body rt]]|] eqn:D;[|discriminate];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
destruct(heap_function_class _ _ _ _ D) as [Writer|Normal];[right;exists f,args,ls,sh;auto|auto].
Qed.
Lemma heap_child_class {F} p (s:state 64 F) q u:child_run p s q u ->code s=guest_table ->writes_other_heap p=true ->
writes_other_heap q=true \/enters_heap_writer p s q u.
Proof.
intros Edge C Q;destruct Edge;try solve[left;exact Q];cbn [writes_other_heap keeps_key] in Q.
all:try solve[left;apply andb_true_iff in Q;tauto|left;apply andb_true_iff in Q;destruct(negb _);tauto].
- eapply heap_call_class;[split;reflexivity|exact H|exact C].
- eapply heap_call_class;[split;reflexivity|exact H|exact C].
- left;apply andb_true_iff in Q as [_ Rest];apply andb_true_iff in Rest;tauto.
Qed.
Lemma path_base_address {F} root (start:state 64 F) p s:reached root start p s ->base_addr s=base_addr start.
Proof.
intro Path;induction Path;[reflexivity|];rewrite <-IHPath;destruct H;try reflexivity.
all:match goal with R:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R)))))) end.
Qed.
Section Post.
Context {F:Type} (root:prog 64) (start:state 64 F) (lower:N).
Hypothesis C:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:releases_in_range_from root start lower.
Lemma reached_writer_post p s q u:reached root start p s ->enters_heap_writer p s q u ->heap_post lower q u.
Proof.
intros Site (f & args & ls & sh & In & Here & (vs & Args & L & Clock) & ->).
pose proof(path_code _ _ C _ _ Site) as Code;pose proof L as Lookup;rewrite Code in Lookup.
refine(writer_heap_post lower f vs q ls sh (dec_clock s) In Lookup Code (eq_trans(path_base_address _ _ _ _ Site) Base) _).
intros Low -> w M;refine(Releases p s args q ls sh w Site _ _ _ M).
- destruct p;exact Here.
- change(lower<=clock s-1) in Low;lia.
- exists vs;auto.
Qed.
Theorem heap_run_post x:reached root start (fst x)(snd x) ->writes_other_heap(fst x)=true ->heap_post lower(fst x)(snd x).
Proof.
induction x as [[p s] IH] using(well_founded_induction eval_lt_wf);cbn [fst snd].
intros Site Normal;pose proof(path_code _ _ C _ _ Site) as Code;apply(heap_step_post lower p s Code Normal).
intros q u Edge;destruct(heap_child_class p s q u Edge Code Normal) as [Safe|W].
- exact(IH(q,u)(child_decreases _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge) Safe).
- exact(reached_writer_post _ _ _ _ Site W).
Qed.
End Post.
End Qan.

Module QbX.
Import Base Classical.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qay Qan.

Section incoming.
Variable marked:prog 64->bool.
Variable allowed_parent:prog 64->bool.
Variable allowed_call:funname->bool.
Definition immediate_mark(p:prog 64):bool:=match p with
|Seq a b|If _ a b=>marked a || marked b
|Dec _ _ _ a|DecCall _ _ _ _ a=>marked a
|While _ a=>marked a || marked p
|Call (Some(_,Some(_,(_,a)))) _ _=>marked a
|_=>false end.
Definition disallowed_parent(p:prog 64):=immediate_mark p &&negb(allowed_parent p).
Definition declaration_origin(d:funname*(list(varname*shape)*(prog 64*shape))):=
negb(marked(fst(snd(snd d)))) || allowed_call(fst d).
Hypothesis declarations:forallb declaration_origin(functions guestAst)=true.
Hypothesis parents:forallb(excluded_entry disallowed_parent(fun _=>true))(functions guestAst)=true.
Lemma table_origin fs f ps q sh:forallb declaration_origin fs=true ->
FLOOKUP(FUPDATE_LIST FEMPTY fs) f=Some(ps,(q,sh)) ->marked q=true ->allowed_call f=true.
Proof.
intros Checks D B;rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _) as[v|] eqn:V;[|discriminate D];injection D as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;rewrite forallb_forall in Checks;specialize(Checks _ V).
unfold declaration_origin in Checks;cbn [fst snd] in Checks;rewrite B in Checks;exact Checks.
Qed.
Lemma installed_origin f ps q sh:FLOOKUP guest_table f=Some(ps,(q,sh)) ->marked q=true ->allowed_call f=true.
Proof. exact(table_origin (functions guestAst) f ps q sh declarations). Qed.
Local Opaque guestAst guest_table.
Lemma marked_call_origin {F} (s:state 64 F) f args b ls rt:code s=guest_table ->
entry_call s f args b ls rt ->marked b=true ->allowed_call f=true.
Proof.
intros C (vs & A & L & Tick) B;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as[[ps [q sh]]|] eqn:D;[|discriminate L];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(installed_origin f ps q sh D B).
Qed.
Local Opaque guest_table.
Theorem reached_incoming {F} root(start s:state 64 F) q:
code start=guest_table ->excludes_site disallowed_parent(fun _=>true)root=true ->marked root=false ->
reached root start q s ->marked q=true ->
exists p u,reached root start p u /\child_run p u q s /\
(allowed_parent p=true \/exists f args ls rt,allowed_call f=true /\calls_here p f args /\
entry_call u f args q ls rt /\s=set_locals ls(dec_clock u)).
Proof.
intros C Good Off R M;inversion R as[|p u q' v At Edge];subst;[congruence|].
exists p,u;split;[exact At|split;[exact Edge|]].
pose proof(excluded_reach _ _ parents root start p u C Good At) as Safe.
assert(Parent:immediate_mark p=true ->allowed_parent p=true).
{ intro K;unfold disallowed_parent in Safe;rewrite K in Safe;destruct(allowed_parent p);[reflexivity|discriminate Safe]. }
pose proof(path_code _ _ C _ _ At) as Cu.
destruct Edge;try solve[left;apply Parent;exact M].
- left;apply Parent;cbn [immediate_mark];rewrite M;reflexivity.
- left;apply Parent;cbn [immediate_mark];rewrite M;apply orb_true_r.
- left;apply Parent;cbn [immediate_mark];destruct(negb _) in M;rewrite M;[reflexivity|apply orb_true_r].
- right;exists f,args,ls,rt;split;[eapply marked_call_origin;eassumption|split;[split;reflexivity|auto]].
- right;exists f,args,ls,rt;split;[eapply marked_call_origin;eassumption|split;[split;reflexivity|auto]].
- left;apply Parent;cbn [immediate_mark];rewrite M;reflexivity.
- left;apply Parent;cbn [immediate_mark];rewrite M;apply orb_true_r.
Qed.
End incoming.
End QbX.

Module Qem.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QaL QJ Qag.
Open Scope N_scope.
Local Opaque evaluate.
Lemma caller_path_exit_memory {F} mark target (u:state 64 F) p s:
caller_path mark target u p s ->forall r last,evaluate(target,u)=(r,last) ->
exists t,evaluate(p,s)=(r,t) /\memory_globals t=memory_globals last.
Proof.
induction 1;intros result last End.
- eauto.
- destruct(IHcaller_path _ _ End) as (t & Tail & Mem).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite H0;destruct(bool_decide _) eqn:S;
[unfold set_var,upd_locals in Tail;rewrite Tail;eexists;split;[reflexivity|exact Mem]|match type of S with bool_decide ?P=false=>assert(Q:bool_decide P=true) by (apply bool_decide_spec;congruence);congruence end].
- destruct(IHcaller_path _ _ End) as (t & Tail & Mem).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H0,Tail;eauto.
- destruct(IHcaller_path _ _ End) as (t & Tail & Mem).
destruct H0 as (vs & Args & Look & Cl).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite Args,Look.
destruct(clock s=?0) eqn:C;[apply N.eqb_eq in C;contradiction|];rewrite fix_clock_evaluate,H1.
destruct(_ && _)%bool eqn:Shapes.
+ lazymatch goal with |- context[evaluate(q,?st)] =>change(evaluate(q,st)=(result,t)) in Tail end;rewrite Tail;eexists;split;[reflexivity|exact Mem].
+ apply Bool.andb_false_iff in Shapes;destruct Shapes as [Bad|Bad];match type of Bad with bool_decide ?P=false=>assert(Q:bool_decide P=true) by (apply bool_decide_spec;congruence);congruence end.
Qed.
End Qem.

Module Qco.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaa QaS Q0E QN QT QaF QcG QdG QgF QrR QQ QaL Qbu QaA Qhm QaO.
Open Scope N_scope.
Definition start_call:prog 64:=Call(Some(None,None))(strlit "frame_start")[].
Definition process_launch_tail:=Seq start_call driver_tail.
Example root_frame_launch_path:prefix_target(before_call "frame_start") [] prepared=Some process_launch_tail.
Proof. reflexivity. Qed.
Definition snapshot_prefix:=before_mark(before_call "frame_start") prepared.







Import panProps.
Import extra.
Import option.
Import QJ Qa5 Qau Qao Qcy QgT Qbs.
Local Opaque guest_table evaluate source_work.







Definition returned_work {F} root (s:state 64 F) p j:=exists entry mid rv,
reached root s p entry /\mapped entry /\evaluate(p,entry)=(Some(panSem.Return rv),mid) /\source_work statement_steps p entry=Some j.
Import Qem Qag.
End Qco.

Module QlA.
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
Import QpL.
Import QaM.
Import QbR.
Import asm.
Inductive arena_kind:=ScratchMark|FrameMark.
Definition take_name a:=match a with ScratchMark=>strlit "scratch_mark"|FrameMark=>strlit "frame_mem_mark" end.
Definition restore_name a:=match a with ScratchMark=>strlit "scratch_release"|FrameMark=>strlit "frame_mem_release" end.
Definition mark_record_field a (key:mlstring) (off:word 64):=let n:=w2n off in
(bool_decide(key=strlit "out") && (n=?match a with ScratchMark=>80|FrameMark=>88 end)) ||
(bool_decide(key=strlit "rec") && (n=?match a with ScratchMark=>48|FrameMark=>56 end)) ||
(bool_decide(key=strlit "child") && (n=?match a with ScratchMark=>208|FrameMark=>224 end)).
Definition record_mark a (e:exp 64):=match e with
|panLang.Load One (Op Add [Var Local key;panLang.Const off])=>mark_record_field a key off|_=>false end.
Definition known_mark a (e:exp 64) names:=match e with
|Var Local k=>existsb(fun x=>bool_decide(x=k))names|_=>record_mark a e end.
Definition arena_release_args a f (args:list(exp 64)) names:=
if bool_decide(f=restore_name a) then match args with [e]=>known_mark a e names|_=>false end else true.
Definition slot_after_value a k e names:=if record_mark a e then k::names else erase_mark k names.
Definition slot_after_call a k f (args:list(exp 64)) names:=
if bool_decide(f=take_name a) then match args with []=>k::names|_=>erase_mark k names end else erase_mark k names.
Definition slot_destination k (d:option(varkind*varname)):=match d with Some(Local,x)=>negb(bool_decide(k=x))|_=>true end.
Fixpoint frame_slot k (p:prog 64):bool:=match p with
|Seq a b|If _ a b=>frame_slot k a &&frame_slot k b
|Dec _ _ _ q|DecCall _ _ _ _ q|While _ q=>frame_slot k q
|panLang.Call(Some(dst,Some(_, (x,h)))) _ _=>slot_destination k dst && negb(bool_decide(k=x)) && frame_slot k h
|_=>mark_preserved k p end.
Definition frame_survivors p (names:list mlstring):=filter(fun x=>frame_slot x p)names.
Definition forwards_mark a f:=match a with ScratchMark=>bool_decide(f=strlit "_decode_witness_node_mpt")|FrameMark=>false end.
Definition accepts_mark a f (args:list(exp 64)) names:=arena_release_args a f args names &&
if forwards_mark a f then match args with [_;_;_;e]=>known_mark a e names|_=>false end else true.
Fixpoint arena_sources a names (p:prog 64):bool:=match p with
|Seq l r=>arena_sources a names l &&arena_sources a(frame_survivors l names)r
|If _ l r=>arena_sources a names l &&arena_sources a names r
|While _ b=>arena_sources a(frame_survivors b names)b
|Dec k _ e b=>arena_sources a(slot_after_value a k e names)b
|DecCall k _ f args b=>accepts_mark a f args names &&arena_sources a(slot_after_call a k f args names)b
|panLang.Call(Some(_,Some(_, (k,b)))) f args=>accepts_mark a f args names &&arena_sources a(erase_mark k names)b
|panLang.Call _ f args=>accepts_mark a f args names
|_=>true end.
End QlA.

Module Ql7.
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
Import QpL.
Import QaM.
Import QbR.
Import asm.
Import QlA.
Local Opaque evaluate.
Lemma slot_in_handler {F} k dst tag x h f args (s:state 64 F):
slot_destination k dst=true ->k<>x ->@keeps_slot F k h ->
forall res t,evaluate(panLang.Call(Some(dst,Some(tag,(x,h)))) f args,s)=(res,t) ->resumes res ->
FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros Dest Other Keep res t R Ok;rewrite evaluate_eqn in R;cbn [evaluate_body] in R.
destruct(OPT_MMAP _ _);[|injection R as <- <-;contradiction];destruct(lookup_code _ _ _) as [[b [ls sh]]|];[|injection R as <- <-;contradiction].
destruct(clock s=?0);[injection R as <- <-;contradiction|];rewrite fix_clock_evaluate in R.
destruct(evaluate(b,_)) as [[v|] u];[destruct v|];try solve[injection R as <- <-;contradiction].
- destruct(negb _) in R;[injection R as <- <-;contradiction|];destruct dst as [[vk key]|];[|injection R as <- <-;reflexivity].
destruct(is_valid_value _ _ _ _) in R;injection R as <- <-;[|contradiction];destruct vk;[|reflexivity].
apply Bool.negb_true_iff in Dest;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _) as [E|N];[subst;rewrite(proj2(bool_decide_spec _) eq_refl) in Dest;discriminate|reflexivity].
- destruct(bool_decide _) in R;[|injection R as <- <-;contradiction].
destruct(FLOOKUP _ _) in R;[|injection R as <- <-;contradiction];destruct(_ && _)%bool in R;[|injection R as <- <-;contradiction].
rewrite(Keep _ _ _ R Ok);cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma frame_slot_sound {F} key p:frame_slot key p=true ->@keeps_slot F key p.
Proof.
revert p;fix Rec 1;intro p;destruct p;intro Q;try solve[apply mark_preserved_sound;exact Q|apply while_keeps_slot,Rec,Q].
all:try lazymatch goal with |- keeps_slot _ (panLang.Call ?kind _ _)=>destruct kind as [[dst [[tag [binding handler]]|]]|];try solve[apply mark_preserved_sound;exact Q];
cbn [frame_slot] in Q;apply andb_true_iff in Q as [Pair H];apply andb_true_iff in Pair as [D N];
intros st t r E O;eapply(slot_in_handler key dst tag binding handler _ _ st);[exact D|apply Bool.negb_true_iff in N;intro Eq;apply(proj2(bool_decide_spec _)) in Eq;congruence|apply Rec;exact H|exact E|exact O] end.
all:intros st t r E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct (eval st e) as [val|];[|injection E as <- <-;contradiction];destruct (bool_decide _);[|injection E as <- <-;contradiction].
destruct (evaluate(p,_)) as [res u] eqn:B;injection E as <- <-.
eapply (restored_slot key m st u);[exact (Rec p Q _ _ _ B ok)|].
intros D;cbn [set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
- apply andb_true_iff in Q as [A B];destruct(evaluate(p1,st)) as [[r1|] u] eqn:U.
+ injection E as <- <-;exact(Rec p1 A _ _ _ U ok).
+ rewrite(Rec p2 B _ _ _ E ok);exact(Rec p1 A _ _ _ U I).
- apply andb_true_iff in Q as [A B];destruct(eval st e) as [[[w]| | ]|];try solve[injection E as <- <-;contradiction].
destruct(negb _);[exact(Rec p1 A _ _ _ E ok)|exact(Rec p2 B _ _ _ E ok)].
- destruct (OPT_MMAP _ _);[|injection E as <- <-;contradiction];destruct(lookup_code _ _ _) as [[pc [ls sh]]|];[|injection E as <- <-;contradiction].
destruct(clock st=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];try solve[injection E as <- <-;contradiction].
destruct(_ && _)%bool;[|injection E as <- <-;contradiction];destruct(evaluate(p,_)) as [o z] eqn:U;injection E as <- <-.
eapply(restored_slot key m st z);[exact(Rec p Q _ _ _ U ok)|].
intros D;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Ql7.

Module QDz.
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
Import QpL.
Import QaM.
Import QbR.
Import asm.
Import QlA Ql7 QcX.
Definition arena_global a:=match a with ScratchMark=>strlit "scratch_ptr"|FrameMark=>strlit "frame_mem_ptr" end.
Lemma mark_lookup a:FLOOKUP guest_table(take_name a)=Some([],(panLang.Return(Var Global(arena_global a)),One)).
Proof. destruct a;vm_compute;reflexivity. Qed.










Local Opaque evaluate guest_table.
Lemma mark_global_read {F} a f args b ls sh (s u:state 64 F) v:
f=take_name a ->args=[] ->code s=guest_table ->entry_call s f args b ls sh ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->FLOOKUP(globals s)(arena_global a)=Some v.
Proof.
intros -> -> C (vs & A & L & _) E;change(Some []=Some vs) in A;injection A as <-.
unfold lookup_code in L;rewrite C,mark_lookup in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
rewrite evaluate_eqn in E;cbn [evaluate_body eval lookup_kvar globals set_locals set_clock dec_clock] in E.
destruct(FLOOKUP(globals s)(arena_global a)) as [w|];[|discriminate E].
destruct(_<=?_) in E;[injection E as -> _;reflexivity|discriminate].
Qed.
End QDz.

Module QDu.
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
Import QpL.
Import QaM.
Import QbR.
Import asm.
Import QlA Ql7 QcX.
Import QDz QcB.
Definition uses_mark_expr (p:prog 64) e:=match p with
|Dec _ _ rhs _=>rhs=e |panLang.Call _ _ args|DecCall _ _ _ args _=>List.In e args|_=>False end.
Inductive arena_origin {F} a root (start:state 64 F) v:Prop:=
|origin_capture k sh q s:reached root start(DecCall k sh(take_name a)[] q)s ->
FLOOKUP(globals s)(arena_global a)=Some v ->arena_origin a root start v
|origin_record p s e:reached root start p s ->uses_mark_expr p e ->record_mark a e=true ->
eval s e=Some v ->arena_origin a root start v.








Lemma select_fourth_mark {F} (s:state 64 F) x y z e b ls sh:
entry_call s(strlit "_decode_witness_node_mpt")[x;y;z;e] b ls sh ->code s=guest_table ->
exists val,eval s e=Some val /\FLOOKUP ls(strlit "mark")=Some val.
Proof.
intros (vs & A & L & _) C;cbn [OPT_MMAP] in A.
destruct(eval s x),(eval s y),(eval s z),(eval s e) eqn:E;try discriminate A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "_decode_witness_node_mpt")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(function_body guestFn__decode_witness_node_mpt,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
eexists;split;[reflexivity|cbn [list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.
Local Opaque guest_table evaluate.
End QDu.

Module Qtt.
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
Import QpL.
Import QaM.
Import QbR.
Import asm.
Import QlA Ql7 QcX.
Import QDz QcB.
Import QDu QG.
Local Opaque guestAst.




Local Opaque evaluate guest_table.
Section Sources.
Context {F:Type} (a:arena_kind) (root:prog 64) (start:state 64 F).
Variable Checked:arena_sources a [] root=true.
Variable Code:code start=guest_table.
Let Origin:=arena_origin a root start.


Definition release_in (p:prog 64) f args:=match p with
|panLang.Call _ g xs|DecCall _ _ g xs _=>g=f /\xs=args|_=>False end.
Lemma release_checked p f args names:release_in p f args ->arena_sources a names p=true ->arena_release_args a f args names=true.
Proof.
destruct p;cbn [release_in];try contradiction;intros [-> ->] H;cbn [arena_sources] in H.
- destruct o as [[dst [[tag [k h]]|]]|];try apply andb_true_iff in H as [H _];unfold accepts_mark in *;tauto || (apply andb_true_iff in H;tauto).
- apply andb_true_iff in H as [A _];unfold accepts_mark in A;apply andb_true_iff in A;tauto.
Qed.


End Sources.
End Qtt.

Module QuZ.
Import Base Classical.
Import words alignment.
Import lemmas.
Import panSem.

Import Parameters SourceSemantics.
Import Qae Qax QQ QZ QawB QaAD.
Open Scope N_scope.

Definition polynomial_region (p:word 64) :=
sourceBase<=w2n p /\ w2n p+416<=scratchStart /\ aligned 3 p=true.
Lemma heap_word_access (p:word 64) :
sourceBase<=w2n p -> w2n p<scratchStart -> aligned 3 p=true -> ordinaryDomain p.
Proof.
intros Low High Align;apply aligned_iff in Align;change (w2n p mod 8=0) in Align.
unfold ordinaryDomain;apply pan_globalsProof.in_addresses;exists ((w2n p-sourceBase)/8);split.
- change (p=(n2w sourceBase+n2w ((w2n p-sourceBase)/8)*n2w 8)%w).
rewrite word_mul_n2w,word_add_n2w;rewrite <-(n2w_w2n p) at 1;f_equal.
unfold sourceBase in *;lia.
- change ((w2n p-2701131776)/8<3888119741);change (w2n p<2952790016) in High;lia.
Qed.
Lemma polynomial_region_access {F} (s:state 64 F) p : mapped s -> polynomial_region p -> accessible_coefficients s p.
Proof.
intros [_ Dom] (Low & Room & A) j k J K;cbn zeta.
assert (Val:w2n(p+n2w(32*j+8*k))%w=w2n p+(32*j+8*k)).
{ apply frame_slot_offset;change (dimword 64) with 18446744073709551616;change (w2n p+416<=2952790016) in Room;lia. }
assert (Al:aligned 3 (p+n2w(32*j+8*k))%w=true).
{ apply aligned_iff in A;apply aligned_iff;rewrite Val;change ((w2n p+(32*j+8*k)) mod 8=0);change (w2n p mod 8=0) in A;lia. }
split;[exact Al|rewrite Dom;apply heap_word_access;try rewrite Val;lia || assumption].
Qed.
Definition array_base (hp:word 64) i :=(hp+n2w(416*i))%w.
Lemma next_polynomial_heap hp : aligned 3 hp=true -> w2n hp<=scratchStart ->
w2n(heap_next hp (n2w 416))=w2n hp+416.
Proof.
intros A B;apply aligned_iff in A;change (w2n hp mod 8=0) in A;change (w2n hp<=2952790016) in B.
unfold heap_next;rewrite w2n_align;change (w2n(hp+n2w 423)%w/8*8=w2n hp+416).
rewrite frame_slot_offset by (change (dimword 64) with 18446744073709551616;lia);lia.
Qed.
Lemma array_base_value hp i : w2n hp+416*i<dimword 64 -> w2n(array_base hp i)=w2n hp+416*i.
Proof. apply frame_slot_offset. Qed.
Definition inverse_space (hp:word 64) := sourceBase<=w2n hp /\ w2n hp+2496<=scratchStart /\ aligned 3 hp=true.
Lemma inverse_region hp i:inverse_space hp -> i<6 -> polynomial_region (array_base hp i).
Proof.
intros (Low & Cap & A) I;assert (Addr:w2n(array_base hp i)=w2n hp+416*i) by (apply array_base_value;change (w2n hp+2496<=2952790016) in Cap;change (dimword 64) with 18446744073709551616;lia).
split;[rewrite Addr;lia|split;[rewrite Addr;lia|]];apply aligned_iff;apply aligned_iff in A;rewrite Addr;change ((w2n hp+416*i) mod 8=0);change (w2n hp mod 8=0) in A;lia.
Qed.
End QuZ.

Module Qa9P.
Import Base Classical.
Import words alignment.
Import lemmas.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QT QN QuZ QgO Qax Qae QcX QgR QQ QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition array_names:=List.map strlit ["r0";"r1";"s0";"s1";"q";"tmp"].
Fixpoint alloc_prefix names (tail:prog 64) :=
match names with []=>tail | key::rest=>DecCall key One (strlit "alloc") [panLang.Const(n2w 416)] (alloc_prefix rest tail) end.
Definition initialized_body:=match function_body guestFn_fq12_inv with
|DecCall _ _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ tail))))))=>tail
|_=>panLang.Skip end.
Example checked_allocation_prefix:function_body guestFn_fq12_inv=
DecCall(strlit "mark") One (strlit "heap_mark") [] (alloc_prefix array_names initialized_body).
Proof. reflexivity. Qed.
Fixpoint bind_arrays (hp:word 64) offset names (ls:fmap decname (v 64)) :=
match names with []=>ls|key::rest=>bind_arrays hp (offset+1) rest (ls |+ (key,ValWord(array_base hp offset))) end.
Definition named_array_layout {F} (s:state 64 F) hp :=
forall name idx,List.nth_error array_names idx=Some name -> has_word s name (array_base hp (N.of_nat idx)).







Lemma six_bindings {F} (s:state 64 F) hp ls :
locals s=bind_arrays hp 0 array_names ls -> named_array_layout s hp.
Proof.
intros L name idx H;unfold has_word;rewrite L;do 6 (destruct idx as [|idx];[injection H as <-;cbn [array_names List.map bind_arrays];rewrite !FLOOKUP_UPDATE;reflexivity|]).
destruct idx;discriminate H.
Qed.
End Qa9P.

Module QbE9.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaB QbQ Qawc QxR QawB QaxK QawC QawD.
Open Scope N_scope.
Import Ast.
Import QW4 QJ Qau0 Qax9 QaGD QgF QyH.
Import QaLK QayB QcG QaO QaF QQ.
Import QaL QaB QaQs.
Import extra.
Import QaQt QaM Qhi QOx.
Import QaBY QaQr Qau0 QayB Qax9 QaA1 Q45 Qapj Qiv QaAD.
Import Qaw1 Qgt Qcc Qgu QaCy QaCz Qe5 QaC7 QgR Qaem Qa6 QaC8.
Import lemmas.
Import QaA1 Qa9P Qa6 QxR QayR QanY Qapj QaC.
Local Opaque evaluate.


Definition modulus_address i:exp 64:=if i=?0 then Var Local(strlit "r0") else Op asm.Add [Var Local(strlit "r0");Const(n2w(32*i))].
Definition modulus_rhs a b c d:exp 64:=panLang.RStruct [Const(n2w a);Const(n2w b);Const(n2w c);Const(n2w d)].
Definition modulus_store i a b c d:prog 64:=Store (modulus_address i)(modulus_rhs a b c d).
Definition modulus_constants: list (N*N*N*N*N):=[
(0,5544790254283102953,13698472384431417117,4628036095437277618,2762764518496934255);
(6,10102850021236865696,15026249742141879542,2169086236411634456,2710440286313254821);
(12,15230403791020821917,754611498739239741,7381016538464732716,1011752739694698287)].






Fixpoint write_modulus cs (tail:prog 64):=match cs with []=>tail |(i,a,b,c,d)::rest=>Seq(modulus_store i a b c d)(write_modulus rest tail) end.
Definition after_constants:=match initialized_body with Seq _ (Seq _ (Seq _ (Seq _ tail)))=>tail|_=>panLang.Skip end.
Definition first_clear:=panLang.Call (Some(None,None))(strlit "memzero")[Var Local(strlit "r0");Const(n2w 416)]:prog 64.
Example actual_modulus_setup:initialized_body=Seq first_clear (write_modulus modulus_constants after_constants).
Proof. reflexivity. Qed.
End QbE9.
