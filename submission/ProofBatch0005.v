From Candidate Require Import ProofBatch0000 ProofBatch0002 ProofBatch0003 ProofBatch0004 ProofBatch0001.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Stdlib Require List.
From Galette.HOL.src.list.src.list Require extra.

Module Qza0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz17 Qz5f Qz70 Qz6c Qz71 Qz8b Qz49 Qz63 Qz1.
Open Scope N_scope.
Import Qz8c Qz51 Qz52 Qz5e.
Local Opaque guest_table evaluate.

Import Qz97 Qz67 Qz43 Qz9b Qz89 Qz5c Qz61 Qz46 Qz3a Qz3c Qz44.

Import Qz1b Qz4d Qz4c Qz9a Qz9c Qz60 Qz64.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qz4b Qz99 Qz9f.
Definition extension_args := [(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)].
Lemma ext_lookup : FLOOKUP guest_table (strlit "node_new_ext")=
Some(extension_args,(function_body guestFn_node_new_ext,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma extension_call_fresh {F} (args:list (panSem.v 64)) pc ls rt (s t:state 64 F) hp fp sp v :
lookup_code guest_table (strlit "node_new_ext") args=Some(pc,(ls,rt)) ->
code s=guest_table -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) -> fresh_node s t hp 56 v.
Proof.
intros L C Ptr Ord E;unfold lookup_code in L;rewrite ext_lookup in L.
destruct (_ && _)%bool eqn:B;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in B as [_ R];apply bool_decide_spec in R.
unfold extension_args in R.
inversion R as [|? a ? tail A R1];subst;clear R.
inversion R1 as [|? b ? rest B R2];subst;clear R1.
inversion R2 as [|? c ? last D R3];subst;clear R2.
inversion R3;subst;clear R3.
destruct a as [a| | ],b as [b| | ],c as [c| | ];try discriminate A;try discriminate B;try discriminate D.
eapply extension_fresh in E;[exact E|exact C|exact (proj1 Ptr)|exact (proj1 (proj2 Ord))|].
intros key K;cbn [List.map List.In] in K;destruct K as [<-|[<-|[<-|[]]]];
cbn [set_locals locals extension_args];repeat rewrite FLOOKUP_UPDATE;eexists;reflexivity.
Qed.

Lemma fresh_node_arenas {F} (s t:state 64 F) hp fp sp size v :
arena_pointers s hp fp sp -> ordered_arenas hp fp sp -> fresh_node s t hp size v ->
arena_pointers t (heap_next hp (n2w size)) fp sp /\ ordered_arenas (heap_next hp (n2w size)) fp sp.
Proof.
intros (_ & Fp & Sp) (L & H & FpL & Order & Cap & Ah & Af & As0) (_ & Room & Ceiling & G & _).
split.
- unfold arena_pointers;rewrite G,!FLOOKUP_UPDATE;repeat split;assumption || reflexivity.
- change (w2n heap_limit) with scratchStart in Ceiling.
unfold ordered_arenas;repeat split;try assumption;try lia;apply aligned_align.
Qed.

Definition resume_extension := match resume_nonempty with Dec _ _ _ (Seq _ (If _ p _))=>p|_=>panLang.Skip end.

Theorem extension_resume_pops {F} (s t:state 64 F) hp fp sp root hi fs free :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s empty_mode (n2w 0) -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (ExtensionFrame::fs) ->
evaluate(resume_extension,s)=(None,t) ->
exists prev,has_word t top_key prev /\ has_word t (strlit "result") hp /\ has_word t empty_mode (n2w 0) /\
arena_pointers t (heap_next hp (n2w 56)) fp sp /\ ordered_arenas (heap_next hp (n2w 56)) fp sp /\
w2n hp+56<=w2n(heap_next hp (n2w 56)) /\ witness_chain (memory t) (w2n sp) hi prev fs /\
decoder_rank free fs 0<decoder_rank free (ExtensionFrame::fs) 0.
Proof.
intros M Ptr O Top Mode Cap Chain E.
destruct (seq_done _ _ _ _ E) as (u & Guard & Rest).
pose proof (mpt_fail_guard _ _ s u (proj1 M) Guard) as ->.
destruct (normal_decl _ _ _ _ _ _ Rest) as (ck & z & Read & B & ->).
set (start:=set_var (strlit "ck") ck s) in B.
destruct (seq_done _ _ _ _ B) as (v & Guard2 & Build).
pose proof (mpt_fail_guard _ _ start v (proj1 M) Guard2) as ->.
destruct (normal_bind _ _ _ _ _ _ _ Build) as (args & pc & ls & rt & value & alloc & y & A & L & Run & Tail & ->).
assert (C:code start=guest_table) by exact (proj1 M);change (lookup_code (code start) (strlit "node_new_ext") args=Some(pc,(ls,rt))) in L;rewrite C in L.
pose proof (extension_call_fresh _ _ _ _ (dec_clock start) alloc hp fp sp value L C Ptr O Run) as Fresh.
destruct (fresh_node_arenas _ _ _ _ _ _ _ Ptr O Fresh) as (NewPtr & NewOrder).
assert (Floor:w2n heap_limit<=w2n sp).
{ change (w2n heap_limit) with scratchStart;destruct O as (_ & _ & low & ok & _);lia. }
pose proof (fresh_node_keeps_witness_chain (dec_clock start) alloc hp 56 value (w2n sp) hi root _ Fresh Floor Cap Chain) as Live.
destruct Fresh as (-> & Room & Ceiling & Globals & Outside).
set (entry:=set_var (strlit "ex") (ValWord hp) (set_locals (locals start) alloc)) in Tail.
assert (Ready:has_word entry (strlit "ex") hp /\ has_word entry top_key root /\ has_word entry empty_mode (n2w 0)).
{ unfold has_word,entry,start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Ready as (Ex & T & Md).
change (evaluate(finish_node_fields (strlit "ex"),entry)=(None,y)) in Tail.
destruct (finish_node_fields_state (strlit "ex") entry y root hp (w2n sp) hi ExtensionFrame fs free
ltac:(discriminate) Ex T Md ltac:(clear -Room Ceiling Floor;lia) Cap Live Tail) as (prev & EndT & Res & EndM & G & Ch & Rank).
exists prev;assert (PtrY:arena_pointers y (heap_next hp (n2w 56)) fp sp) by (unfold arena_pointers;rewrite G;exact NewPtr).
split;[apply leave_word;[discriminate|apply leave_word;[discriminate|exact EndT]]|].
split;[apply leave_word;[discriminate|apply leave_word;[discriminate|exact Res]]|].
split;[apply leave_word;[discriminate|apply leave_word;[discriminate|exact EndM]]|].
split;[exact PtrY|split;[exact NewOrder|split;[exact Room|split;assumption]]].
Qed.

Lemma extension_kind_dispatch {F} (s t:state 64 F) root p q :
has_word s top_key root -> memory s (root+n2w 8)%w=Word(n2w 1) ->
evaluate(If (Cmp Equal (panLang.Load One (increment top_key (n2w 8))) (panLang.Const(n2w 1))) p q,s)=(None,t) ->
evaluate(p,s)=(None,t).
Proof.
intros Top Kind E;rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E.
rewrite (increment_eval s _ _ (n2w 8) Top) in E;cbn [ValWord mem_load mem_load_f] in E.
destruct (classical_dec _);[rewrite Kind in E;exact E|discriminate E].
Qed.
Theorem extension_iteration_decreases {F} (s t:state 64 F) hp fp sp hi root rv fs free :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
w2n rv+32<=w2n sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (ExtensionFrame::fs) ->
evaluate(snd witness_loop,s)=(None,t) ->
exists prev,has_word t top_key prev /\ has_word t (strlit "result") hp /\ has_word t empty_mode (n2w 0) /\
arena_pointers t (heap_next hp (n2w 56)) fp sp /\ ordered_arenas (heap_next hp (n2w 56)) fp sp /\
w2n hp+56<=w2n(heap_next hp (n2w 56)) /\ witness_chain (memory t) (w2n sp) hi prev fs /\
decoder_rank free fs 0<decoder_rank free (ExtensionFrame::fs) 0.
Proof.
intros M Ptr O Top R Md Safe Cap Chain E.
rewrite (enter_resume s root Md Top (proj1 Chain)) in E.
destruct (normal_decl _ _ _ _ _ _ E) as (hash & u & Read & Body & ->).
set (start:=set_var (strlit "hash") hash s) in Body.
destruct (seq_done _ _ _ _ Body) as (z & Update & Dispatch).
assert (Local:forall key w,key<>strlit "hash" -> has_word s key w -> has_word start key w).
{ intros key w D V;unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. }
destruct (hash_store_effect start z rv sp (Local (strlit "result") rv ltac:(discriminate) R) Safe Update) as (G & L & Above).
assert (Copy:forall i,i<88 -> memory z (root+n2w i)%w=memory s (root+n2w i)%w).
{ intros i I;apply Above;destruct Chain as (_ & Low & High & _);rewrite frame_slot_offset by lia;lia. }
assert (Words:forall key w,key<>strlit "hash" -> has_word s key w -> has_word z key w)
by (intros key w D V;unfold has_word;rewrite L;apply Local;assumption).
assert (Tz:has_word z top_key root) by (apply Words;[discriminate|exact Top]).
assert (K:memory z (root+n2w 8)%w=Word(n2w 1)).
{ rewrite Copy by lia;exact (proj1 (proj2 (proj2 (proj2 Chain)))). }
pose proof (extension_kind_dispatch z u root _ _ Tz K Dispatch) as Run.
assert (Cz:witness_chain (memory z) (w2n sp) hi root (ExtensionFrame::fs)).
{ apply (witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia.
intros a [Low _];exact (Above a Low). }
assert (Pz:arena_pointers z hp fp sp) by (unfold arena_pointers;rewrite G;exact Ptr).
destruct (extension_resume_pops z u hp fp sp root hi fs free (mapped_preserved _ _ _ _ Update M)
Pz O Tz (Words empty_mode (n2w 0) ltac:(discriminate) Md) Cap Cz Run)
as (prev & T & Res & Mode & P & Ord & Room & C & Rank).
exists prev;split;[apply leave_word;[discriminate|exact T]|].
split;[apply leave_word;[discriminate|exact Res]|].
split;[apply leave_word;[discriminate|exact Mode]|].
split;[exact P|split;[exact Ord|split;[exact Room|split;assumption]]].
Qed.
End Qza0.

Module Qza1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz17 Qz5f Qz70 Qz6c Qz71 Qz8b Qz49 Qz63 Qz1.
Open Scope N_scope.
Import Qz8c Qz51 Qz52 Qz5e.
Local Opaque guest_table evaluate.

Import Qz97 Qz67 Qz43 Qz9b Qz89 Qz5c Qz61 Qz46 Qz3a Qz3c Qz44.

Import Qz9c Qz9d Qz4b Qza0.
Definition catch_rlp dst f args := Call (Some(Some(Local,dst),Some(strlit "RlpErr",(strlit "e",
Call (Some(None,None)) (strlit "mpt_fail") [panLang.Const(n2w 3)])))) f args : prog 64.
Lemma mpt_fail_cannot_finish {F} (s t:state 64 F) args r :
code s=guest_table -> evaluate(Call (Some(None,None)) (strlit "mpt_fail") args,s)=(r,t) ->
normal_or_return r -> False.
Proof.
intros C E Good;destruct (ordinary_call_exit _ _ _ _ _ E Good) as (vs & pc & ls & rt & v & z & _ & L & Run & _).
unfold lookup_code in L;rewrite C,mpt_fail_lookup in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
eapply raise_no_return;exact Run.
Qed.

Lemma after_caught_rlp {F} dst f args tail (s t:state 64 F) out :
code s=guest_table ->
evaluate(Seq (catch_rlp dst f args) tail,s)=(Some(panSem.Return out),t) ->
exists vs pc ls rt v z, extra.OPT_MMAP (eval s) args=Some vs /\
lookup_code guest_table f vs=Some(pc,(ls,rt)) /\
evaluate(pc,set_locals ls (dec_clock s))=(Some(panSem.Return v),z) /\
evaluate(tail,set_var dst v (set_locals (locals s) z))=(Some(panSem.Return out),t).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
unfold catch_rlp in E;rewrite (evaluate_eqn (Call _ _ _)) in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A;[|discriminate E].
rewrite C in E;destruct (lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|discriminate E].
destruct (clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[res|] z] eqn:R;[destruct res|];try discriminate E.
- destruct (negb _);[discriminate E|];destruct (is_valid_value _ _ _ _);[|discriminate E].
exists vs,pc,ls,rt,v,z;auto.
- destruct (bool_decide _);[destruct (FLOOKUP _ _)|];try discriminate E.
destruct (_ && _)%bool;[|discriminate E].
match type of E with context [evaluate(Call _ _ _,?entry)]=>set (handler:=entry) in * end.
destruct (evaluate(Call _ _ _,handler)) as [[r|] u] eqn:H;[injection E as -> ->|].
all:exfalso;exact (mpt_fail_cannot_finish handler _ _ _ (eq_trans (evaluate_code_invariant _ _ _ _ R) C) H I).
Qed.

Fixpoint ends_path (p:prog 64) :=
match p with
| panLang.Return _ | Raise _ _=>true
| Seq _ q | Dec _ _ _ q | DecCall _ _ _ _ q=>ends_path q
| If _ p q=>ends_path p && ends_path q
| _=>false end.
Lemma ends_path_sound {F} p : ends_path p=true -> forall (s t:state 64 F),evaluate(p,s)<>(None,t).
Proof.
induction p;intros Good st t E;try discriminate Good.
- destruct (normal_decl _ _ _ _ _ _ E) as (? & ? & _ & B & _);eapply IHp;eassumption.
- destruct (Qz1b.seq_done _ _ _ _ E) as (? & _ & B);eapply IHp2;eassumption.
- apply Bool.andb_true_iff in Good as [L R];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval st e) as [[[w]| | ]|];try discriminate E;destruct (negb _);[eapply IHp1|eapply IHp2];eassumption.
- destruct (normal_bind _ _ _ _ _ _ _ E) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & B & _);eapply IHp;eassumption.
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (FLOOKUP _ _),(eval st e);try discriminate E;destruct (_ && _)%bool;discriminate E.
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval st e);try discriminate E;destruct (_<=?_);discriminate E.
Qed.
Lemma return_path_split {F} g p q (s t:state 64 F) out :
ends_path p=true ->
evaluate(Seq (If g p panLang.Skip) q,s)=(Some(panSem.Return out),t) ->
evaluate(p,s)=(Some(panSem.Return out),t) \/ evaluate(q,s)=(Some(panSem.Return out),t).
Proof.
intros End E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]| | ]|];try discriminate E;destruct (negb _);[|rewrite evaluate_eqn in E;right;exact E].
destruct (evaluate(p,s)) as [[r|] u] eqn:P;[injection E as -> ->;left;reflexivity|exfalso;exact (ends_path_sound p End s u P)].
Qed.
Lemma after_mpt_guard {F} g args tail (s t:state 64 F) out :
code s=guest_table -> evaluate(Seq (If g (Call (Some(None,None)) (strlit "mpt_fail") args) panLang.Skip) tail,s)=(Some(panSem.Return out),t) ->
evaluate(tail,s)=(Some(panSem.Return out),t).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]| | ]|];try discriminate E;destruct (negb _);[|rewrite evaluate_eqn in E;exact E].
destruct (evaluate(Call _ _ _,s)) as [[r|] u] eqn:H;[injection E as -> ->|];exfalso;exact (mpt_fail_cannot_finish s _ _ _ C H I).
Qed.
End Qza1.

Module Qza2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz17 Qz5f Qz70 Qz6c Qz71 Qz8b Qz49 Qz63 Qz1.
Open Scope N_scope.
Import Qz8c Qz51 Qz52 Qz5e.
Local Opaque guest_table evaluate.

Import Qz97 Qz67 Qz43 Qz9b Qz89 Qz5c Qz61 Qz46 Qz3a Qz3c Qz44.

Import Qz9c Qz9d Qz4b Qza0.
Import Qza1.
Import Parameters.
Lemma return_four {F} a b c d (s t:state 64 F) value :
evaluate(panLang.Return (panLang.RStruct [a;b;c;d]),s)=(Some(panSem.Return value),t) ->
exists w x y z,eval s a=Some w /\ eval s b=Some x /\ eval s c=Some y /\ eval s d=Some z /\
value=panSem.RStruct [w;x;y;z] /\ t=empty_locals s.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body eval extra.OPT_MMAP];
destruct (eval s a),(eval s b),(eval s c),(eval s d);try discriminate.
cbn [option.OPTION_BIND]; destruct (_<=?_);[intros [= <- <-];eauto 12|discriminate].
Qed.
Lemma hashed_call_fresh {F} hash pc ls rt (s t:state 64 F) hp fp sp v :
lookup_code guest_table (strlit "node_new_hashed") [ValWord hash]=Some(pc,(ls,rt)) ->
code s=guest_table -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) -> fresh_node s t hp 32 v.
Proof.
assert (D:FLOOKUP guest_table (strlit "node_new_hashed")=
Some ([(strlit "hash",One)],(function_body guestFn_node_new_hashed,One))) by (vm_compute;reflexivity).
intros L C Ptr O E. unfold lookup_code in L. rewrite D in L. destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
eapply hashed_fresh in E;[exact E|exact C|exact (proj1 Ptr)|exact (proj1 (proj2 O))|].
intros key [<-|[]];cbn [set_locals locals];eexists;reflexivity.
Qed.

Definition resolved_child (v:panSem.v 64) (hp:word 64) :=
(exists ptr,v=panSem.RStruct [ValWord(n2w 0);ValWord ptr;ValWord(n2w 0);ValWord(n2w 0)] /\ w2n ptr+32<=w2n hp) \/
(exists data size (hash:word 64),v=panSem.RStruct [ValWord(n2w 1);data;size;ValWord hash]).
Definition resolve_post {F} (s t:state 64 F) (hp fp sp:word 64) v :=
exists hp', w2n hp<=w2n hp' /\ ordered_arenas hp' fp sp /\ arena_pointers t hp' fp sp /\
unchanged_above s t (w2n sp) /\ resolved_child v hp'.

Theorem resolve_step_post {F} (s t:state 64 F) hp fp sp out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(function_body guestFn__resolve_step,s)=(Some(panSem.Return out),t) ->
resolve_post s t hp fp sp out.
Proof.
intros M Ptr O E;unfold function_body in E;cbn [guestFn__resolve_step body] in E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (it & u & _ & A & ->).
destruct (returned_decl _ _ _ _ _ _ _ A) as (err & y & _ & B & ->).
match type of B with evaluate(_,?entry)=_=>set (start:=entry) in * end.
destruct (after_caught_rlp _ _ _ _ start y out (proj1 M) B) as (args & pc & ls & rt & v & z & _ & L & Run & Rest).
set (input:=set_locals ls (dec_clock start)) in *.
assert (Pre:framed s input hp fp sp) by (split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;reflexivity]]]).
pose proof (item_framed _ _ _ _ L s input z hp fp sp v Pre Run) as Post.
destruct (returned_item_words _ _ _ _ input z v L (proj1 M) Run) as (tag & hash & len & total & ->).
match type of Rest with evaluate(_,?st)=_=>set (parsed:=st) in * end.
assert (It:FLOOKUP (locals parsed) (strlit "it")=Some(panSem.RStruct [ValWord tag;ValWord hash;ValWord len;ValWord total]))
by (unfold parsed;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply return_path_split in Rest;[|reflexivity];destruct Rest as [Bytes|Inline].
2:{ destruct (return_four _ _ _ _ _ _ _ Inline) as (w & x & sz & h & [= <-] & _ & _ & [= <-] & -> & ->).
destruct Post as (_ & _ & P & _ & High);exists hp;split;[lia|split;[exact O|split;[exact P|split;[exact High|right;eauto 6]]]]. }
apply return_path_split in Bytes;[|reflexivity];destruct Bytes as [Empty|Lookup].
{ destruct (return_four _ _ _ _ _ _ _ Empty) as (w & x & sz & h & [= <-] & [= <-] & [= <-] & [= <-] & -> & ->).
destruct Post as (_ & _ & P & _ & High);exists hp;split;[lia|split;[exact O|split;[exact P|split;[exact High|left;exists(n2w 0);split;[reflexivity|]]]]].
change (32<=w2n hp);destruct O as [Low _];change (2701131776<=w2n hp) in Low;lia. }
assert (C:code parsed=guest_table) by exact (proj1 (proj1 Post)).
pose proof (after_mpt_guard _ _ _ parsed y out C Lookup) as DB.
destruct (returned_bind_state _ _ _ _ _ _ _ _ DB) as (vs & b & locals0 & sh & val0 & looked & a & _ & DBL & DBR & Cont & ->).
rewrite C in DBL;pose proof (database_lookup_frame _ _ _ _ DBL s (set_locals locals0 (dec_clock parsed)) looked hp fp sp val0 Post DBR) as PostDB.
match type of Cont with evaluate(_,?st)=_=>set (found:=st) in * end.
assert (IF:FLOOKUP (locals found) (strlit "it")=Some(panSem.RStruct [ValWord tag;ValWord hash;ValWord len;ValWord total])).
{ unfold found;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact It. }
apply return_path_split in Cont;[|reflexivity];destruct Cont as [Miss|Hit].
2:{ destruct (return_four _ _ _ _ _ _ _ Hit) as (w & x & sz & h & [= <-] & _ & _ & H & -> & ->).
cbn [eval] in H;rewrite IF in H;injection H as <-.
destruct PostDB as (_ & _ & P & _ & High);exists hp;split;[lia|split;[exact O|split;[exact P|split;[exact High|right;eauto 6]]]]. }
destruct (returned_bind_state _ _ _ _ _ _ _ _ Miss) as (argsH & pcH & lsH & rtH & node & alloc & final & Hargs & LH & Alloc & Ret & ->).
cbn [extra.OPT_MMAP eval] in Hargs;rewrite IF in Hargs;injection Hargs as <-.
destruct PostDB as (Map & _ & P & _ & High).
assert (Code:code found=guest_table) by exact (proj1 Map);rewrite Code in LH.
pose proof (hashed_call_fresh hash pcH lsH rtH (dec_clock found) alloc hp fp sp node LH Code P O Alloc) as Fresh.
destruct (fresh_node_arenas _ _ _ _ _ _ _ P O Fresh) as [NewP NewO].
destruct Fresh as (-> & Room & Limit & _ & Outside).
destruct (return_four _ _ _ _ _ _ _ Ret) as (w & x & sz & h & [= <-] & X & [= <-] & [= <-] & -> & ->).
cbn [eval set_var set_locals locals] in X;rewrite FLOOKUP_UPDATE in X;injection X as <-.
exists (heap_next hp (n2w 32));split;[clear -Room;lia|split;[exact NewO|split;[exact NewP|split]]].
- intros addr Above;change (memory alloc addr=memory s addr);rewrite Outside.
+ exact (High addr Above).
+ right;destruct O as (_ & _ & Low & Order & _);change (w2n heap_limit) with scratchStart in Limit;clear -Room Limit Above Low Order;lia.
- left;exists hp;auto.
Qed.
End Qza2.

Module Qza3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz17 Qz5f Qz70 Qz6c Qz71 Qz8b Qz49 Qz63 Qz1.
Open Scope N_scope.
Import Qz8c Qz51 Qz52 Qz5e.
Local Opaque guest_table evaluate.

Import Qz97 Qz67 Qz43 Qz9b Qz89 Qz5c Qz61 Qz46 Qz3a Qz3c Qz44.

Import Qz9c Qz9d Qz4b Qza0.
Import Qz66 Qz65 Qz6f Qza1 Qza2 Qz3e Qz58 Qz1b Qz3d.
Import asm.
Import lemmas.
Import Qz5a Qz31 Qz2 Qz5b Qz12 Qz1f.
Import SourceSemantics.
Definition nibble_four_body := match function_body guestFn_key_to_nibbles with Dec _ _ _ (Seq (While _ p) _)=>p|_=>panLang.Skip end.
Definition nibble_four_loop := While (chunk_guard (strlit "i") (strlit "n") 4 true) nibble_four_body.
Fixpoint byte_assign_block (p:prog 64) :=
match p with Dec _ _ _ q=>byte_assign_block q | Seq a b=>byte_assign_block a && byte_assign_block b
| StoreByte _ _ | Assign Local _ _=>true | _=>false end.
Lemma byte_assign_exit {F} p : byte_assign_block p=true -> forall (s t:state 64 F) r,
evaluate(p,s)=(r,t) -> ordinary_exit r.
Proof.
induction p;intros Good st u r E;try discriminate Good;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct (eval st e);[destruct (bool_decide _)|];try (injection E as <- <-;exact I).
destruct (evaluate(p,_)) as [o t] eqn:P;injection E as <- <-;exact (IHp Good _ _ _ P).
- destruct v;[|discriminate Good];destruct (eval st e);[destruct (is_valid_value _ _ _ _)|];injection E as <- <-;exact I.
- destruct (eval st e) as [[[w]| | ]|],(eval st e0) as [[[v]| | ]|];try (injection E as <- <-;exact I).
destruct (mem_store_byte _ _ _ _ _);injection E as <- <-;exact I.
- destruct (evaluate(p1,st)) as [[z|] t] eqn:L;apply Bool.andb_true_iff in Good as [A B].
+ injection E as <- <-;exact (IHp1 A _ _ _ L).
+ exact (IHp2 B _ _ _ E).
Qed.

Lemma wide_nibble_consumption {F} (s t:state 64 F) i n :
has_word s (strlit "i") i -> has_word s (strlit "n") n ->
evaluate(nibble_four_loop,s)=(None,t) ->
w2n n<w2n i+4*(clock s-clock t)+4.
Proof.
remember (clock s) as fuel;revert s i Heqfuel.
induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s i -> I N E;unfold nibble_four_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body chunk_guard eval] in E.
rewrite N,(increment_eval s _ i (n2w 4) I) in E;cbn [ValWord word_cmp] in E.
change (word_hs n (i+n2w 4)%w) with (negb(word_lo n (i+n2w 4)%w)) in E;rewrite word_lo_w2n in E.
assert (Bound:w2n(i+n2w 4)%w<=w2n i+4).
{ unfold word_add;rewrite w2n_n2w;change (w2n(n2w 4:word 64)) with 4;apply N.Div0.mod_le. }
destruct (N.ltb_spec (w2n n) (w2n(i+n2w 4)%w)) as [Stop|Go].
- injection E as <-;lia.
- destruct (clock s=?0) eqn:Z;[discriminate E|apply N.eqb_neq in Z];rewrite fix_clock_evaluate in E.
destruct (evaluate(nibble_four_body,dec_clock s)) as [[z|] u] eqn:B.
{ pose proof (byte_assign_exit nibble_four_body eq_refl _ _ _ B) as K;destruct z;contradiction || discriminate E. }
pose proof (nested_stride_sound (strlit "i") nibble_four_body 4 eq_refl (dec_clock s) i I) as Inc;rewrite B in Inc.
pose proof (nested_stride_sound (strlit "n") nibble_four_body 0 eq_refl (dec_clock s) n N) as Keep;rewrite B,(proj1 WORD_ADD_0) in Keep.
pose proof (evaluate_clock _ _ _ _ B) as T;cbn [clock dec_clock set_clock] in T.
specialize (IH (clock u) ltac:(lia) u _ eq_refl Inc Keep E).
pose proof (evaluate_clock _ _ _ _ E);lia.
Qed.

Lemma byte_loop_no_return {F} g p (s t:state 64 F) value :
byte_assign_block p=true -> evaluate(While g p,s)<>(Some(panSem.Return value),t).
Proof.
intro Shape;remember (clock s) as fuel;revert s Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]| | ]|];try discriminate E;destruct (negb _);[|discriminate E].
destruct (clock s=?0) eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct (evaluate(p,dec_clock s)) as [[r|] u] eqn:B.
- destruct r;try discriminate E;pose proof (byte_assign_exit p Shape _ _ _ B);contradiction.
- pose proof (evaluate_clock _ _ _ _ B) as K;cbn [clock dec_clock set_clock] in K;exact (IH (clock u) ltac:(lia) u eq_refl E).
Qed.
Lemma nibble_four_price {F} : @terminating_budget F nibble_four_loop (window_budget 4).
Proof.
change (window_budget 4) with ((1+0)*window_budget (4*1)).
apply (indexed_window _ _ (strlit "key") (strlit "i") 1 4 true 0);try reflexivity;try solve [split;reflexivity || discriminate].
intros st r t M E _;pose proof (Qz0.source_cost_sound nibble_four_body 0 eq_refl st) as B;rewrite E in B;exact B.
Qed.
Theorem completed_nibble_input {F} (s t:state 64 F) n value :
mapped s -> has_word s (strlit "n") n ->
evaluate(function_body guestFn_key_to_nibbles,s)=(Some(panSem.Return value),t) ->
w2n n<4*window_budget 4+4.
Proof.
intros M N E;destruct (returned_decl _ _ _ _ _ _ _ E) as (i & done0 & [= <-] & B & _).
set (entry:=set_var (strlit "i") (ValWord(n2w 0)) s) in B.
destruct (seq_return_after _ _ _ _ _ (fun s0 t0 v=>byte_loop_no_return _ nibble_four_body s0 t0 v eq_refl) B) as (u & Loop & _).
pose proof (nibble_four_price entry None u M Loop ltac:(discriminate)) as Price.
assert (I:has_word entry (strlit "i") (n2w 0)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert (N':has_word entry (strlit "n") n) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
pose proof (wide_nibble_consumption entry u (n2w 0) n I N' Loop) as Work;change (w2n(n2w 0:word 64)) with 0 in Work;lia.
Qed.

Lemma nibble_argument_limit {F} key n dst pc ls sh (s t:state 64 F) v :
mapped s -> lookup_code guest_table (strlit "key_to_nibbles") [key;ValWord n;dst]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) -> w2n n<4*window_budget 4+4.
Proof.
assert (D:FLOOKUP guest_table (strlit "key_to_nibbles")=
Some ([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_key_to_nibbles,One))) by (vm_compute;reflexivity).
intros M L E;unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
eapply completed_nibble_input;[| |exact E];[exact M|].
unfold has_word;cbn [set_locals locals];change (FLOOKUP (FEMPTY |+ (strlit "key",key) |+ (strlit "n",ValWord n) |+ (strlit "out",dst)) (strlit "n")=Some(ValWord n));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Corollary compact_allocation_nonwrapping {F} key (n:word 64) dst pc ls sh (s t:state 64 F) v :
mapped s -> lookup_code guest_table (strlit "key_to_nibbles") [key;ValWord(n-n2w 1)%w;dst]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->
0<w2n n /\ 2*w2n n+8<dimword 64 /\ w2n(n2w 2*n)%w=2*w2n n.
Proof.
intros M L E;pose proof (nibble_argument_limit _ _ _ _ _ _ s t v M L E) as K.
change (4*window_budget 4+4) with 31104957936 in K.
destruct (N.eq_dec (w2n n) 0) as [Z|NZ].
- assert (n=n2w 0) by (apply word_eq_w2n;exact Z);subst n;vm_compute in K;discriminate.
- rewrite word_sub_w2n in K by (apply WORD_LS;change (1<=w2n n);lia).
change (w2n(n2w 1:word 64)) with 1 in K;change (dimword 64) with 18446744073709551616.
split;[lia|split;[lia|unfold word_mul;rewrite w2n_n2w;change (w2n(n2w 2:word 64)) with 2;apply N.mod_small;change (2*w2n n<18446744073709551616);lia]].
Qed.
End Qza3.

Module Qza4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz17 Qz5f Qz70 Qz6c Qz71 Qz8b Qz49 Qz63 Qz1.
Open Scope N_scope.
Import Qz8c Qz51 Qz52 Qz5e.
Local Opaque guest_table evaluate.

Import Qz97 Qz67 Qz43 Qz9b Qz89 Qz5c Qz61 Qz46 Qz3a Qz3c Qz44.

Import Qz9c Qz9d Qz4b Qza0.
Import Qz66 Qz65 Qz6f Qza1 Qza2 Qz3e Qz58 Qz1b Qz3d.
Import asm.
Import lemmas.
Import Qz5a Qz31 Qz2 Qz5b Qz12 Qz1f.
Import SourceSemantics.
Import alignment.
Import Qza3 Qz60.
Definition unchanged_around_bytes {F} (s t:state 64 F) (start len:N) :=
forall a,w2n a+8<=start \/ start+len<=w2n a -> memory t a=memory s a.

Lemma byte_write_range {F} dst src (s t:state 64 F) addr start len :
eval s dst=Some(ValWord addr) -> start<=w2n addr<start+len ->
evaluate(StoreByte dst src,s)=(None,t) ->
locals t=locals s /\ globals t=globals s /\ unchanged_around_bytes s t start len.
Proof.
intros A In E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A in E.
destruct (eval s src) as [[[w]| | ]|];try discriminate E.
cbn [ValWord] in E;unfold mem_store_byte in E;destruct (memory s (byte_align addr));destruct (classical_dec _);[injection E as <-|discriminate E].
split;[reflexivity|split;[reflexivity|]];intros a Range;cbn [memory set_memory];rewrite combin.APPLY_UPDATE_THM.
destruct (decide _) as [Eq|];[subst a|reflexivity];unfold byte_align in Range;rewrite w2n_align in Range.
change (w2n addr/8*8+8<=start \/ start+len<=w2n addr/8*8) in Range;lia.
Qed.

Definition scaled_index : exp 64 := Panop Mul [panLang.Const(n2w 2);Var Local (strlit "i")].
Definition nibble_address (offset:N) : exp 64 :=
Op Add ([Var Local (strlit "out");scaled_index] ++ if offset=?0 then [] else [panLang.Const(n2w offset)]).
Lemma nibble_address_eval {F} (s:state 64 F) dst x offset :
has_word s (strlit "out") dst -> has_word s (strlit "i") (n2w x) ->
eval s (nibble_address offset)=Some(ValWord(dst+n2w(2*x+offset))%w).
Proof.
intros D X;unfold nibble_address;destruct (N.eqb_spec offset 0) as [->|NZ];cbn [scaled_index eval extra.OPT_MMAP app];
rewrite D,X.
- change (Some(ValWord(dst+(n2w 2*n2w x+n2w 0))%w)=Some(ValWord(dst+n2w(2*x+0))%w));rewrite (proj1 WORD_ADD_0),word_mul_n2w,N.add_0_r;reflexivity.
- change (Some(ValWord(dst+(n2w 2*n2w x+(n2w offset+n2w 0)))%w)=Some(ValWord(dst+n2w(2*x+offset))%w));rewrite (proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.

Inductive nibble_chunk (d:N) : prog 64 -> Prop :=
| nibble_increment : nibble_chunk d (Assign Local (strlit "i") (increment (strlit "i") (n2w d)))
| nibble_decl key sh e p : key<>strlit "out" -> key<>strlit "i" -> nibble_chunk d p -> nibble_chunk d (Dec key sh e p)
| nibble_byte k e p : k<2*d -> nibble_chunk d p ->
nibble_chunk d (Seq (StoreByte (nibble_address k) e) p).
Definition nibble_one_body := match function_body guestFn_key_to_nibbles with Dec _ _ _ (Seq _ (Seq (While _ p) _))=>p|_=>panLang.Skip end.
Ltac nibble_shape :=
first [apply nibble_increment |apply nibble_decl;[discriminate|discriminate|nibble_shape]
| lazymatch goal with |- nibble_chunk _ (Seq (StoreByte (Op _ [_;_;panLang.Const(n2w ?k)]) _) _)=>apply (nibble_byte _ k);[lia|nibble_shape]
| |- nibble_chunk _ (Seq (StoreByte (Op _ [_;_]) _) _)=>apply (nibble_byte _ 0);[lia|nibble_shape] end].
Lemma nibble_chunks_checked : nibble_chunk 4 nibble_four_body /\ nibble_chunk 1 nibble_one_body.
Proof. split;cbv [nibble_four_body nibble_one_body function_body guestFn_key_to_nibbles body];nibble_shape. Qed.

Lemma chunk_writes {F} d p : nibble_chunk d p -> forall (s t:state 64 F) dst x size,
has_word s (strlit "out") dst -> has_word s (strlit "i") (n2w x) ->
x+d<=size -> w2n dst+2*size<=dimword 64 -> evaluate(p,s)=(None,t) ->
globals t=globals s /\ unchanged_around_bytes s t (w2n dst) (2*size).
Proof.
induction 1;intros s t dst x size D X Fit Cap E.
- destruct (assignment_state _ _ _ _ E) as (? & _ & ->);split;[reflexivity|intros a Range;reflexivity].
- destruct (normal_decl _ _ _ _ _ _ E) as (v & z & _ & B & ->).
apply (IHnibble_chunk (set_var key v s) z dst x size);[| |exact Fit|exact Cap|exact B];
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
- destruct (seq_done _ _ _ _ E) as (u & W & Tail).
pose proof (nibble_address_eval s dst x k D X) as A.
assert (Bound:w2n dst<=w2n(dst+n2w(2*x+k))%w<w2n dst+2*size) by (rewrite frame_slot_offset by lia;lia).
destruct (byte_write_range _ _ s u _ _ _ A Bound W) as (Loc & G & Outside).
assert (Du:has_word u (strlit "out") dst) by (unfold has_word;rewrite Loc;exact D).
assert (Xu:has_word u (strlit "i") (n2w x)) by (unfold has_word;rewrite Loc;exact X).
destruct (IHnibble_chunk _ _ _ _ _ Du Xu Fit Cap Tail) as (Gt & Ot).
split;[congruence|intros a R;rewrite Ot,Outside by exact R;reflexivity].
Qed.

Lemma nibble_loop_writes {F} full d p size dst :
nibble_chunk d p -> byte_assign_block p=true -> nested_stride (strlit "i") p=Some d ->
nested_stride (strlit "out") p=Some 0 -> nested_stride (strlit "n") p=Some 0 ->
0<d -> (full=false -> d=1) -> size+d<dimword 64 -> w2n dst+2*size<=dimword 64 ->
forall x (s t:state 64 F),x<=size -> cursor s (strlit "i") (strlit "n") x size -> has_word s (strlit "out") dst ->
evaluate(While (chunk_guard (strlit "i") (strlit "n") d full) p,s)=(None,t) ->
exists y,y<=size /\ cursor t (strlit "i") (strlit "n") y size /\ has_word t (strlit "out") dst /\
globals t=globals s /\ unchanged_around_bytes s t (w2n dst) (2*size).
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Cap x;remember (size-x) as rem;revert x Heqrem.
induction rem as [rem IH] using (well_founded_induction N.lt_wf_0).
intros x -> s t Bound Cur D E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite (chunk_guard_eval _ _ _ _ full x size Cur Bound Fits Unit) in E.
destruct (N.leb_spec (x+d) size) as [Go|Done].
2:{ injection E as <-;exists x;split;[exact Bound|split;[exact Cur|split;[exact D|split;[reflexivity|intros a R;reflexivity]]]]. }
destruct (clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct (evaluate(p,dec_clock s)) as [[r|] u] eqn:B.
{ pose proof (byte_assign_exit p Ordinary _ _ _ B);destruct r;contradiction || discriminate E. }
destruct Cur as [I Narg];destruct (chunk_writes d p Shape (dec_clock s) u dst x size D I Go Cap B) as (G & Mem).
pose proof (nested_stride_sound _ _ _ Step (dec_clock s) _ I) as I';rewrite B,word_add_n2w in I'.
pose proof (nested_stride_sound _ _ _ Out (dec_clock s) _ D) as D';rewrite B,(proj1 WORD_ADD_0) in D'.
pose proof (nested_stride_sound _ _ _ Len (dec_clock s) _ Narg) as N';rewrite B,(proj1 WORD_ADD_0) in N'.
destruct (IH (size-(x+d)) ltac:(lia) (x+d) eq_refl u t Go (conj I' N') D' E) as (y & End & C & Dt & Gt & Mt).
exists y;split;[exact End|split;[exact C|split;[exact Dt|split;[exact (eq_trans Gt G)|]]]].
intros a H;rewrite Mt by exact H;exact (Mem a H).
Qed.

Theorem nibble_output_range {F} (s t:state 64 F) dst n v :
has_word s (strlit "out") dst -> has_word s (strlit "n") n ->
w2n n+4<dimword 64 -> w2n dst+2*w2n n<=dimword 64 ->
evaluate(function_body guestFn_key_to_nibbles,s)=(Some(panSem.Return v),t) ->
globals t=globals s /\ unchanged_around_bytes s t (w2n dst) (2*w2n n).
Proof.
intros D Narg Fits Cap E;destruct (returned_decl _ _ _ _ _ _ _ E) as (zero & final & [= <-] & Run & ->).
set (start:=set_var (strlit "i") (ValWord(n2w 0)) s) in Run.
destruct (seq_return_after _ _ _ _ _ (fun a b w=>byte_loop_no_return _ nibble_four_body a b w eq_refl) Run) as (u & Wide & Tail).
destruct (seq_return_after _ _ _ _ _ (fun a b w=>byte_loop_no_return _ nibble_one_body a b w eq_refl) Tail) as (z & Narrow & Ret).
assert (DS:has_word start (strlit "out") dst) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert (Cur:cursor start (strlit "i") (strlit "n") 0 (w2n n)) by (unfold cursor,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,n2w_w2n;auto).
destruct (nibble_loop_writes true 4 nibble_four_body (w2n n) dst (proj1 nibble_chunks_checked) eq_refl eq_refl eq_refl eq_refl ltac:(lia) ltac:(discriminate) Fits Cap 0 start u ltac:(lia) Cur DS Wide) as (x & Small & C & Du & G & M).
destruct (nibble_loop_writes false 1 nibble_one_body (w2n n) dst (proj2 nibble_chunks_checked) eq_refl eq_refl eq_refl eq_refl ltac:(lia) ltac:(auto) ltac:(lia) Cap x u z Small C Du Narrow) as (_ & _ & _ & _ & G' & M').
pose proof (return_zero_state _ _ _ Ret) as ->.
split;[exact (eq_trans G' G)|intros a A;change (memory z a=memory s a);rewrite M' by exact A;exact (M a A)].
Qed.
End Qza4.

Module Qza5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz17 Qz5f Qz70 Qz6c Qz71 Qz8b Qz49 Qz63 Qz1.
Open Scope N_scope.
Import Qz8c Qz51 Qz52 Qz5e.
Local Opaque guest_table evaluate.

Import Qz97 Qz67 Qz43 Qz9b Qz89 Qz5c Qz61 Qz46 Qz3a Qz3c Qz44.

Import Qz9c Qz9d Qz4b Qza0.
Import Qz66 Qz65 Qz6f Qza1 Qza2 Qz3e Qz58 Qz1b Qz3d.
Import asm.
Import lemmas.
Lemma op_returns_word {F} (s:state 64 F) op args value : eval s (Op op args)=Some value ->
exists w,value=ValWord w.
Proof.
cbn [eval];destruct (extra.OPT_MMAP _ _);[destruct (list.EVERY _ _)|];try discriminate.
destruct (wordLang.word_op _ _);[intros [= <-];eauto|discriminate].
Qed.
Lemma unchecked_word {F} (args:list(panSem.v 64)) pc ls rt (s t:state 64 F) v :
lookup_code guest_table (strlit "rlp_item_total_unchecked") args=Some(pc,(ls,rt)) ->
evaluate(pc,s)=(Some(panSem.Return v),t) -> exists w,v=ValWord w.
Proof.
intros L E;unfold lookup_code in L;rewrite unchecked_lookup in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
assert (Done:checks s (function_body guestFn_rlp_item_total_unchecked) (fun _=>False) (fun val=>exists w,val=ValWord w)).
{ unfold function_body;cbn [guestFn_rlp_item_total_unchecked body].
Ltac scalar_path :=
cbv beta;lazymatch goal with
| |- checks _ (Dec _ _ _ _) _ _ => apply checks_dec;intros ? ?;scalar_path
| |- checks _ (DecCall _ _ _ _ _) _ _=>apply checks_bind;intros ? ? ?;scalar_path
| |- checks _ (Seq _ _) _ _=>apply checks_seq;scalar_path
| |- checks _ (If _ _ _) _ _=>apply checks_if;[intros ? ? ?|intro];scalar_path
| |- checks _ panLang.Skip _ _=>apply checks_skip;scalar_path
| |- checks _ (panLang.Return _) _ _=>apply checks_ret;intros val V;first [eapply op_returns_word;exact V|injection V as <-;eauto]
end.
scalar_path. }
exact (Done _ _ E).
Qed.

Lemma descriptor_step_write {F} (s t:state 64 F) arr i :
code s=guest_table -> has_word s (strlit "arr") arr -> has_word s (strlit "i") i ->
evaluate(slice_iteration,s)=(None,t) ->
globals t=globals s /\ has_word t (strlit "i") (i+n2w 1)%w /\
forall a,a<>slice_address arr i -> a<>(slice_address arr i+n2w 8)%w -> memory t a=memory s a.
Proof.
intros C Arr Id E;destruct (normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & z & u & Args & Look & Run & Write & ->).
change (extra.OPT_MMAP (eval s) [Op Add [Var Local (strlit "p");Var Local (strlit "off")]]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;destruct (eval s (Op Add [Var Local (strlit "p");Var Local (strlit "off")])) as [addr|] eqn:Sum;[|discriminate Args].
destruct (addition_inputs _ _ _ _ Sum) as (p & off & P & O & _).
rewrite C in Look;set (entry:=set_locals ls (dec_clock s)) in Run.
pose proof (unchecked_preserves _ _ _ _ Look entry z _ C Run) as MG.
destruct (unchecked_word _ _ _ _ entry z val Look Run) as [len ->].
set (dest:=set_var (strlit "total") (ValWord len) (set_locals (locals s) z)) in *.
assert (Local:forall k w,k<>strlit "total" -> has_word s k w -> has_word dest k w).
{ unfold dest,has_word;cbn [set_var set_locals locals];intros;rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. }
assert (Len:has_word dest (strlit "total") len) by (unfold dest,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct (slice_write_body_effect dest u arr i p off len (Local (strlit "arr") arr ltac:(discriminate) Arr)
(Local (strlit "i") i ltac:(discriminate) Id) (Local (strlit "p") p ltac:(discriminate) P)
(Local (strlit "off") off ltac:(discriminate) O) Len Write) as (_ & _ & Idx & G & Outside).
unfold memory_globals in MG;injection MG as Mem Glob.
split;[exact (eq_trans G Glob)|split;[apply leave_word;[discriminate|exact Idx]|]].
intros a D1 D2;change (memory u a=memory s a);rewrite (Outside _ D1 D2);change (memory z a=memory s a);rewrite Mem;reflexivity.
Qed.

Theorem descriptor_array_writes {F} (s t:state 64 F) arr count idx :
code s=guest_table -> has_word s (strlit "arr") arr ->
has_word s (strlit "count") (n2w count) -> has_word s (strlit "i") (n2w idx) ->
idx<=count -> count<dimword 64 -> w2n arr+count*16<=dimword 64 ->
evaluate(slices_loop,s)=(None,t) -> globals t=globals s /\
forall a,outside_allocation arr (count*16) a -> memory t a=memory s a.
Proof.
remember (count-idx) as fuel eqn:F0;revert s idx F0.
induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s idx -> C Arr Count I Less Bnd Cap E;unfold slices_loop in E.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite Count,I in E;cbn [ValWord word_cmp] in E;rewrite word_lo_w2n,!w2n_n2w,!N.mod_small in E by lia.
destruct (N.ltb_spec idx count) as [More|Done].
2:{ injection E as <-;split;[reflexivity|intros;reflexivity]. }
destruct (clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct (evaluate(slice_iteration,dec_clock s)) as [[r|] u] eqn:Step.
{ pose proof (ordinary_code_sound slice_iteration eq_refl _ _ _ Step) as Ord.
destruct r;try contradiction;discriminate E. }
destruct (descriptor_step_write (dec_clock s) u arr (n2w idx) C Arr I Step) as (G & Next & Outside).
rewrite word_add_n2w in Next.
assert (Stable:forall k,framed k slice_iteration=true -> FLOOKUP (locals u) k=FLOOKUP (locals s) k)
by (intros k Ok;exact (framed_sound k _ Ok _ _ _ Step Logic.I)).
assert (Arr':has_word u (strlit "arr") arr) by (unfold has_word;rewrite Stable by reflexivity;exact Arr).
assert (Count':has_word u (strlit "count") (n2w count)) by (unfold has_word;rewrite Stable by reflexivity;exact Count).
destruct (IH (count-(idx+1)) ltac:(lia) u (idx+1) eq_refl (eq_trans (evaluate_code_invariant _ _ _ _ Step) C)
Arr' Count' Next ltac:(lia) Bnd Cap E) as (Gt & Final).
split;[exact (eq_trans Gt G)|intros a Bounds;rewrite Final by exact Bounds;apply Outside].
- intro Eq;subst a;unfold outside_allocation in Bounds;rewrite (proj1 (descriptor_offset arr idx 8)) in Bounds.
assert (A:w2n(arr+n2w(idx*16))%w=w2n arr+idx*16) by (apply Qz46.frame_slot_offset;lia).
rewrite A in Bounds;lia.
- intro Eq;subst a;unfold outside_allocation in Bounds;rewrite (proj2 (descriptor_offset arr idx 8)) in Bounds.
assert (A:w2n(arr+n2w(idx*16+8))%w=w2n arr+(idx*16+8)) by (apply Qz46.frame_slot_offset;lia).
rewrite A in Bounds;lia.
Qed.
End Qza5.

Module Qza6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz17 Qz5f Qz70 Qz6c Qz71 Qz8b Qz49 Qz63 Qz1.
Open Scope N_scope.
Import Qz8c Qz51 Qz52 Qz5e.
Local Opaque guest_table evaluate.

Import Qz97 Qz67 Qz43 Qz9b Qz89 Qz5c Qz61 Qz46 Qz3a Qz3c Qz44.

Import Qz9c Qz9d Qz4b Qza0.
Import Qz66 Qz65 Qz6f Qza1 Qza2 Qz3e Qz58 Qz1b Qz3d.
Import asm.
Import lemmas.
Import Qza5 Qz4b Qza0.
Import Parameters.
Lemma alloc_array_call {F} size pc ls rt (s t:state 64 F) hp fp sp val :
code s=guest_table -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
lookup_code guest_table (strlit "alloc") [ValWord size]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return val),t) ->
val=ValWord hp /\ w2n hp+w2n size<=w2n(heap_next hp size) /\
arena_pointers t (heap_next hp size) fp sp /\ ordered_arenas (heap_next hp size) fp sp /\ memory t=memory s.
Proof.
intros C P O L E;unfold lookup_code in L;rewrite alloc_lookup_fields in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
apply (heap_alloc_return _ _ size _) in E;[|exact C|unfold has_word;change (FLOOKUP (FEMPTY |+ (strlit "n",ValWord size)) (strlit "n")=Some(ValWord size));rewrite FLOOKUP_UPDATE;reflexivity].
destruct E as (base & At & Room & Lim & -> & Mem & G).
change (FLOOKUP (globals s) (strlit "heap_ptr")=Some(ValWord base)) in At;rewrite (proj1 P) in At;injection At as <-.
specialize (Room (proj1 (proj2 O))).
assert (Fresh:fresh_node s t hp (w2n size) (ValWord hp)).
{ unfold fresh_node;rewrite n2w_w2n;repeat first [reflexivity|assumption|split];intros;rewrite Mem;reflexivity. }
destruct (fresh_node_arenas s t hp fp sp (w2n size) _ P O Fresh) as [Pt Ot];rewrite n2w_w2n in Pt,Ot;auto 7.
Qed.

Definition slices_frame {F} (s t:state 64 F) hp fp sp count :=
let limit:=heap_next hp (n2w(count*16)) in
w2n hp+count*16<=w2n limit /\ arena_pointers t limit fp sp /\ ordered_arenas limit fp sp /\
unchanged_below s t (w2n hp) /\ unchanged_above s t (w2n sp).
Theorem slices_return_frame {F} (s t:state 64 F) hp fp sp out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(function_body guestFn_rlp_list_to_slices,s)=(Some(panSem.Return out),t) ->
exists count,out=panSem.RStruct [ValWord hp;ValWord count] /\
(w2n count*16<dimword 64 -> slices_frame s t hp fp sp (w2n count)).
Proof.
intros M Ptr O E;destruct (evaluate_invariants _ _ _ _ E) as (Dom & _ & Endian & _).
unfold function_body in E;cbn [guestFn_rlp_list_to_slices body] in E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & val & counted & u & Arg & L & Run & Allocate & ->).
rewrite (proj1 M) in L;set (input:=set_locals ls (dec_clock s)) in Run.
assert (Pre:Qz97.framed s input hp fp sp) by (split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;reflexivity]]]).
destruct (list_count_framed _ _ _ _ L s input counted hp fp sp val Pre Run) as (Map & _ & P & Below & High).
set (start:=set_var (strlit "count") val (set_locals (locals s) counted)) in Allocate.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Allocate) as (vs & b & l & sh & arr & allocated & y & Size & Lookup & Build & Init & ->).
cbn [extra.OPT_MMAP eval start set_var set_locals locals] in Size;rewrite FLOOKUP_UPDATE in Size.
destruct val as [[count] | | ];try discriminate Size.
change (Some [ValWord(count*n2w 16)%w]=Some vs) in Size;injection Size as <-.
assert (C:code start=guest_table) by exact (proj1 Map);rewrite C in Lookup.
destruct (alloc_array_call _ _ _ _ (dec_clock start) allocated hp fp sp arr C P O Lookup Build)
as (-> & Room & Ptr' & Ord & Mem).
set (array:=set_var (strlit "arr") (ValWord hp) (set_locals (locals start) allocated)) in Init.
destruct (returned_decl _ _ _ _ _ _ _ Init) as (i & z & [= <-] & Init2 & ->).
destruct (returned_decl _ _ _ _ _ _ _ Init2) as (off & v & [= <-] & Finish & ->).
match type of Finish with evaluate(_,?st)=_=>set (entry:=st) in * end.
change (evaluate(Seq slices_loop (panLang.Return (panLang.RStruct [Var Local (strlit "arr");Var Local (strlit "count")])),entry)=(Some(panSem.Return out),v)) in Finish.
destruct (seq_return_after _ _ _ _ _ (while_without_return _ slice_iteration eq_refl) Finish) as (done0 & Loop & Ret).
assert (Id:has_word entry (strlit "i") (n2w 0) /\ has_word entry (strlit "arr") hp /\ has_word entry (strlit "count") count).
{ unfold entry,array,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Id as (I & A & N).
assert (A':has_word done0 (strlit "arr") hp) by (unfold has_word;rewrite (framed_sound (strlit "arr") slices_loop eq_refl _ _ _ Loop Logic.I);exact A).
assert (N':has_word done0 (strlit "count") count) by (unfold has_word;rewrite (framed_sound (strlit "count") slices_loop eq_refl _ _ _ Loop Logic.I);exact N).
rewrite evaluate_eqn in Ret;cbn [evaluate_body eval extra.OPT_MMAP] in Ret;rewrite A',N' in Ret;cbn [option.OPTION_BIND] in Ret.
destruct (_<=?_);[injection Ret as <- <-|discriminate Ret].
exists count;split;[reflexivity|intros Fits].
replace (count*n2w 16)%w with (n2w(w2n count*16):word 64) in * by (rewrite <-word_mul_n2w,n2w_w2n;reflexivity).
rewrite w2n_n2w,N.mod_small in Room by exact Fits.
assert (Count:has_word entry (strlit "count") (n2w(w2n count))) by (rewrite n2w_w2n;exact N).
assert (Ce:code entry=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ Build) C).
destruct (descriptor_array_writes entry done0 hp (w2n count) 0 Ce A Count I ltac:(lia) (w2n_lt count)
ltac:(pose proof (w2n_lt (heap_next hp (n2w(w2n count*16))));clear -Room H;lia) Loop) as (G & Other).
split;[exact Room|split;[change (arena_pointers done0 (heap_next hp (n2w (w2n count*16))) fp sp);unfold arena_pointers;rewrite G;exact Ptr'|split;[exact Ord|split]]].
- split;[exact Dom|split;[exact Endian|]];intros addr Low;change (memory done0 addr=memory s addr);rewrite Other by (left;exact Low).
change (memory allocated addr=memory s addr);rewrite Mem;apply (proj2 (proj2 Below));destruct O as (_ & H & Fp & _);lia.
- intros addr Above;change (memory done0 addr=memory s addr);rewrite Other;[change (memory allocated addr=memory s addr);rewrite Mem;exact (High addr Above)|].
right;destruct Ord as (_ & Limit & Fp & Le & _);clear -Room Limit Fp Le Above;lia.
Qed.
End Qza6.

Module Qza7.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qz4b Qz63 Qz4c Qz4d.
Definition clean_post {F} p (s:state 64 F) (P:state 64 F->Prop) :=
let '(r,t):=evaluate(p,s) in match r with None=>P t | Some Error|Some TimeOut=>True|_=>False end.
Lemma clean_sequence {F} p q (s:state 64 F) P :
clean_post p s (fun u=>clean_post q u P) -> clean_post (Seq p q) s P.
Proof.
unfold clean_post;rewrite (evaluate_eqn (Seq p q));cbn [evaluate_body];rewrite fix_clock_evaluate.
destruct (evaluate(p,s)) as [[r|] u];[destruct r|];auto.
Qed.
Lemma chunk_footprint {F} i n d body size (P:state 64 F->Prop)
(stable:forall s,P s -> P (dec_clock s)) (positive:0<d) (small:size+d<dimword 64)
(step:forall x s,x+d<=size -> cursor s i n x size -> P s ->
clean_post body s (fun u=>cursor u i n (x+d) size /\ P u)):
forall x s,x<=size -> cursor s i n x size -> P s ->
clean_post (chunk i n d body) s (fun u=>cursor u i n (chunk_end x size d) size /\ P u).
Proof.
intros x;remember (size-x) as rem eqn:measure;revert x measure;induction rem as [rem IH] using (well_founded_induction N.lt_wf_0).
intros x -> s le cur pre;unfold clean_post at 1;unfold chunk;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
rewrite (chunk_guard_eval _ _ _ _ true _ _ cur le small ltac:(discriminate)).
destruct (N.leb_spec (x+d) size) as [more|done].
- change (bool_decide ((n2w 1:word 64)=n2w 0)) with false;cbn [negb].
destruct (clock s=?0);[exact Logic.I|].
pose proof (step x (dec_clock s) more cur (stable _ pre)) as B;unfold clean_post in B.
destruct (evaluate(body,dec_clock s)) as [[res|] u];[destruct res;exact Logic.I || contradiction|].
destruct B as [C T];pose proof (IH (size-(x+d)) ltac:(lia) (x+d) eq_refl u more C T) as next.
assert (same:chunk_end (x+d) size d=chunk_end x size d).
{ unfold chunk_end,chunk_count;replace (size-x) with ((size-(x+d))+1*d) by lia;rewrite N.div_add by lia;nia. }
unfold clean_post,chunk in next;rewrite same in next;exact next.
- change (bool_decide ((n2w 0:word 64)=n2w 0)) with true;cbn [negb];unfold chunk_end,chunk_count;rewrite N.div_small by lia;rewrite N.mul_0_r,N.add_0_r;exact (conj cur pre).
Qed.

Definition zero_region {F} (origin:state 64 F) base size (u:state 64 F) :=
has_word u (strlit "dst") base /\ globals u=globals origin /\
forall a,outside_allocation base size a -> memory u a=memory origin a.
Lemma apply_store_zero {F} e (s:state 64 F) P addr :
eval s e=Some(ValWord addr) ->
(forall (u:state 64 F),locals u=locals s -> globals u=globals s ->
(forall a,a<>addr -> memory u a=memory s a) -> P u) ->
clean_post (Store e (Const(n2w 0))) s P.
Proof.
intros A finish;unfold clean_post;rewrite evaluate_eqn;cbn [evaluate_body eval];rewrite A.
cbn [ValWord flatten mem_stores];unfold mem_store;destruct (classical_dec (pred_set.IN addr (memaddrs s)));[|exact Logic.I].
apply finish;try reflexivity;intros a diff;cbn [set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct (decide _);congruence.
Qed.
Lemma region_store {F} (origin s:state 64 F) base size x addr e :
cursor s (strlit "i") (strlit "n") x size -> zero_region origin base size s ->
eval s e=Some(ValWord addr) -> w2n base<=w2n addr<w2n base+size ->
clean_post (Store e (Const(n2w 0))) s (fun u=>cursor u (strlit "i") (strlit "n") x size /\ zero_region origin base size u).
Proof.
intros C [D [G mem]] A valid;apply (apply_store_zero _ _ _ _ A);intros u L glob keep.
split;[unfold cursor,has_word;rewrite L;exact C|split;[unfold has_word;rewrite L;exact D|split;[congruence|]]].
intros a O;rewrite keep;[exact (mem _ O)|intros ->;unfold outside_allocation in O;lia].
Qed.
Definition safe_chunk_address {F} (s:state 64 F) (base:word 64) (x size:N) (e:exp 64) :=
exists addr,eval s e=Some(ValWord addr) /\ w2n base<=w2n addr<w2n base+size.
Lemma chunk_addr {F} (s:state 64 F) base x size :
has_word s (strlit "dst") base -> has_word s (strlit "i") (n2w x) -> x<size ->
w2n base+size<=dimword 64 ->
safe_chunk_address s base x size (Op Add [Var Local (strlit "dst");Var Local (strlit "i")]).
Proof.
intros D I X R;exists (base+n2w x)%w;split.
- cbn [eval extra.OPT_MMAP];rewrite D,I;change (Some(ValWord(base+(n2w x+n2w 0))%w)=Some(ValWord(base+n2w x)%w));rewrite (proj1 WORD_ADD_0);reflexivity.
- unfold word_add;rewrite !w2n_n2w;rewrite (N.mod_small x) by lia;rewrite N.mod_small by lia;lia.
Qed.
Lemma chunk_addr_off {F} (s:state 64 F) base x off size :
has_word s (strlit "dst") base -> has_word s (strlit "i") (n2w x) -> x+off<size ->
w2n base+size<=dimword 64 ->
safe_chunk_address s base x size (Op Add [Var Local (strlit "dst");Var Local (strlit "i");Const(n2w off)]).
Proof.
intros D I X R;exists (base+n2w(x+off))%w;split.
- cbn [eval extra.OPT_MMAP];rewrite D,I;change (Some(ValWord(base+(n2w x+(n2w off+n2w 0)))%w)=Some(ValWord(base+n2w(x+off))%w));
rewrite (proj1 WORD_ADD_0),word_add_n2w;reflexivity.
- unfold word_add;rewrite !w2n_n2w;rewrite (N.mod_small (x+off)) by lia;rewrite N.mod_small by lia;lia.
Qed.

Lemma clean_mono {F} p (s:state 64 F) (P Q:state 64 F->Prop) :
clean_post p s P -> (forall u,P u -> Q u) -> clean_post p s Q.
Proof. unfold clean_post;destruct (evaluate(p,s)) as [[r|] u];[destruct r|];auto. Qed.
Lemma clean_store_then {F} (s origin:state 64 F) base size x e p (P:state 64 F->Prop) :
cursor s (strlit "i") (strlit "n") x size -> zero_region origin base size s ->
safe_chunk_address s base x size e ->
(forall u,cursor u (strlit "i") (strlit "n") x size -> zero_region origin base size u -> clean_post p u P) ->
clean_post (Seq (Store e (Const(n2w 0))) p) s P.
Proof.
intros cur region (addr & A & B) tail;apply clean_sequence;eapply clean_mono;
[exact (region_store origin s base size x addr e cur region A B)|intros u [C R];apply tail;assumption].
Qed.
Lemma clean_increment {F} origin base size x d (s:state 64 F) :
cursor s (strlit "i") (strlit "n") x size -> zero_region origin base size s ->
clean_post (Assign Local (strlit "i") (increment (strlit "i") (n2w d))) s
(fun u=>cursor u (strlit "i") (strlit "n") (x+d) size /\ zero_region origin base size u).
Proof.
intros [I Len] [Dst [G Mem]];unfold clean_post;rewrite evaluate_eqn;cbn [evaluate_body];rewrite (increment_eval _ _ _ _ I),word_add_n2w.
destruct (is_valid_value _ _ _ _);[|exact Logic.I].
unfold cursor,zero_region,has_word;cbn [set_kvar set_var set_locals locals globals memory];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity.
Qed.
Definition zero_parts := match recover_scan guestFn_memzero with Some p=>p|None=>Build_scan_parts (Const(n2w 0)) panLang.Skip panLang.Skip panLang.Skip panLang.Skip (Const(n2w 0)) end.
Ltac zero_stores size base d cur reg more room :=
lazymatch goal with
| |- clean_post (Seq (Store _ _) _) _ _ =>
eapply clean_store_then;[exact cur|exact reg|
first [eapply chunk_addr_off|eapply chunk_addr];[exact (proj1 reg)|exact (proj1 cur)|lia|exact room]
|let st:=fresh "st" in let C:=fresh "C" in let R:=fresh "R" in intros st C R;zero_stores size base d C R more room]
| _=>apply clean_increment;assumption
end.
Lemma zero_wide_chunk {F} origin base size (s:state 64 F) x :
cursor s (strlit "i") (strlit "n") x size -> zero_region origin base size s ->
x+32<=size -> w2n base+size<=dimword 64 ->
clean_post (wide_block zero_parts) s (fun u=>cursor u (strlit "i") (strlit "n") (x+32) size /\ zero_region origin base size u).
Proof. intros C R more room;cbv [wide_block zero_parts recover_scan guestFn_memzero body];zero_stores size base 32 C R more room. Qed.
Lemma zero_word_chunk {F} origin base size (s:state 64 F) x :
cursor s (strlit "i") (strlit "n") x size -> zero_region origin base size s ->
x+8<=size -> w2n base+size<=dimword 64 ->
clean_post (word_block zero_parts) s (fun u=>cursor u (strlit "i") (strlit "n") (x+8) size /\ zero_region origin base size u).
Proof. intros C R more room;cbv [word_block zero_parts recover_scan guestFn_memzero body];zero_stores size base 8 C R more room. Qed.
End Qza7.

Module Qza8.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qz4b Qz63 Qza7 Qz49 Qz61.
Lemma after_clean {F} p tail (s t:state 64 F) value P :
clean_post p s P -> evaluate(Seq p tail,s)=(Some(panSem.Return value),t) ->
exists u,P u /\ evaluate(tail,u)=(Some(panSem.Return value),t).
Proof.
unfold clean_post;rewrite (evaluate_eqn (Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate.
destruct (evaluate(p,s)) as [[res|] u];[destruct res|];intuition discriminate || eauto.
Qed.
Lemma skipped_loop {F} g p (s:state 64 F) : eval s g=Some(ValWord(n2w 0)) -> evaluate(While g p,s)=(None,s).
Proof. intros G;rewrite evaluate_eqn;cbn [evaluate_body];rewrite G;reflexivity. Qed.
Definition region_cursor {F} origin base size x (s:state 64 F) :=
cursor s (strlit "i") (strlit "n") x size /\ zero_region origin base size s.
Lemma zero_passes_176 {F} origin base (s:state 64 F) :
region_cursor origin base 176 0 s -> w2n base+176<=dimword 64 ->
clean_post (Seq (chunk (strlit "i") (strlit "n") 32 (wide_block zero_parts))
(chunk (strlit "i") (strlit "n") 8 (word_block zero_parts))) s (region_cursor origin base 176 176).
Proof.
intros [C R] room;apply clean_sequence;eapply clean_mono.
- exact (chunk_footprint _ _ 32 (wide_block zero_parts) 176 (zero_region origin base 176) (fun st H=>H) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
(fun x st more cur region=>zero_wide_chunk origin base 176 st x cur region more room) 0 s ltac:(lia) C R).
- intros u [Cur Region];change (cursor u (strlit "i") (strlit "n") 160 176) in Cur.
change (clean_post (chunk (strlit "i") (strlit "n") 8 (word_block zero_parts)) u
(fun t=>cursor t (strlit "i") (strlit "n") (chunk_end 160 176 8) 176 /\ zero_region origin base 176 t)).
exact (chunk_footprint _ _ 8 (word_block zero_parts) 176 (zero_region origin base 176) (fun st H=>H) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
(fun x st more cur region=>zero_word_chunk origin base 176 st x cur region more room) 160 u ltac:(lia) Cur Region).
Qed.
Lemma aligned_test {F} (s:state 64 F) base : has_word s (strlit "dst") base -> aligned 3 base ->
eval s (alignment_test zero_parts)=Some(ValWord(n2w 1)).
Proof.
intros D A;apply aligned_bitwise_and in A;change (base && n2w 7)%w with (base && n2w 7)%w in A.
cbn [zero_parts alignment_test recover_scan guestFn_memzero body eval extra.OPT_MMAP];rewrite D.
change (Some(ValWord(if bool_decide ((base && n2w 7)%w=n2w 0) then (n2w 1:word 64) else n2w 0))=Some(ValWord(n2w 1))).
rewrite (proj2 (bool_decide_spec _) A);reflexivity.
Qed.

Lemma cleared_branch_block {F} (s t:state 64 F) base value :
has_word s (strlit "dst") base -> has_word s (strlit "n") (n2w 176) ->
aligned 3 base -> w2n base+176<=dimword 64 ->
evaluate(function_body guestFn_memzero,s)=(Some(panSem.Return value),t) ->
value=ValWord(n2w 0) /\ globals t=globals s /\ forall a,outside_allocation base 176 a -> memory t a=memory s a.
Proof.
intros D N A room E;change (function_body guestFn_memzero) with (scan_program (strlit "i") (strlit "n") zero_parts) in E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (v & u & [= <-] & B & ->).
set (entry:=set_var (strlit "i") (ValWord(n2w 0)) s) in B.
assert (start:region_cursor s base 176 0 entry) by
(unfold region_cursor,cursor,zero_region,entry,has_word;cbn [set_var set_locals locals memory globals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity).
pose proof (zero_passes_176 s base entry start room) as passes.
destruct (after_clean (If (alignment_test zero_parts) (Seq (chunk (strlit "i") (strlit "n") 32 (wide_block zero_parts)) (chunk (strlit "i") (strlit "n") 8 (word_block zero_parts))) panLang.Skip) _ entry _ _ (region_cursor s base 176 176) ltac:(unfold clean_post;rewrite take_true;[exact passes|apply aligned_test with (base:=base);[exact (proj1 (proj2 start))|exact A]]) B)
as (mid & [cur [dst [glob same]]] & tail).
unfold scan_suffix in tail;do 2 (rewrite (evaluate_eqn (Seq _ _)) in tail;cbn [evaluate_body] in tail;rewrite fix_clock_evaluate in tail;
match type of tail with context [evaluate(?lp,mid)] =>
let skip:=fresh in assert (skip:evaluate(lp,mid)=(None,mid)) by
(apply skipped_loop;first [exact (chunk_guard_eval mid _ _ 8 true 176 176 cur ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(discriminate))
|exact (chunk_guard_eval mid _ _ 1 false 176 176 cur ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(reflexivity))]);rewrite skip in tail end).
rewrite evaluate_eqn in tail;cbn [result_expr zero_parts recover_scan guestFn_memzero body evaluate_body eval] in tail;
destruct (_<=?_) in tail;[injection tail as <- <-;repeat split;assumption|discriminate].
Qed.

Lemma call_then_return {F} fn args p (s t:state 64 F) out :
evaluate(Seq (Call (Some(None,None)) fn args) p,s)=(Some(panSem.Return out),t) ->
exists vs pc ls sh value u,extra.OPT_MMAP (eval s) args=Some vs /\
lookup_code (code s) fn vs=Some(pc,(ls,sh)) /\ evaluate(pc,set_locals ls (dec_clock s))=(Some(panSem.Return value),u) /\
evaluate(p,set_locals (locals s) u)=(Some(panSem.Return out),t).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate;rewrite (evaluate_eqn (Call _ _ _));cbn [evaluate_body].
destruct (extra.OPT_MMAP _ _) as [vs|];[|discriminate];destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|discriminate].
destruct (clock s=?0);[discriminate|];rewrite fix_clock_evaluate;destruct (evaluate(pc,_)) as [[r|] u] eqn:U;[destruct r|];try discriminate.
destruct (negb _);[discriminate|];intro T;exists vs,pc,ls,sh,v,u;repeat split;assumption || reflexivity.
Qed.
Lemma memzero_lookup_region : FLOOKUP guest_table (strlit "memzero")=Some ([(strlit "dst",One);(strlit "n",One)],(function_body guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
Lemma clear_branch_call {F} (s z:state 64 F) base pc ls sh value :
code s=guest_table -> lookup_code (code s) (strlit "memzero") [ValWord base;ValWord(n2w 176)]=Some(pc,(ls,sh)) ->
aligned 3 base -> w2n base+176<=dimword 64 ->
evaluate(pc,set_locals ls (dec_clock s))=(Some(panSem.Return value),z) ->
globals z=globals s /\ forall a,outside_allocation base 176 a -> memory z a=memory s a.
Proof.
intros C L A room E;unfold lookup_code in L;rewrite C,memzero_lookup_region in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
apply (cleared_branch_block _ _ base _) in E;[exact (proj2 E)| | |exact A|exact room].
all:unfold has_word;change (locals (set_locals _ _)) with (FEMPTY |+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w 176)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma branch_fresh {F} (s t:state 64 F) base value :
code s=guest_table -> FLOOKUP (globals s) (strlit "heap_ptr")=Some(ValWord base) ->
w2n base<=w2n heap_limit -> aligned 3 base ->
evaluate(function_body guestFn_node_new_branch,s)=(Some(panSem.Return value),t) ->
fresh_node s t base 176 value.
Proof.
intros C H safe aligned_base E;destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & ptr & u & v & args & L & init & fields & ->).
cbn [extra.OPT_MMAP eval] in args;injection args as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
pose proof (evaluate_code_invariant _ _ _ _ init) as Cu.
apply (heap_alloc_return _ _ (n2w 176) _) in init;[|exact C|unfold has_word;change (FLOOKUP (FEMPTY |+ (strlit "n",ValWord(n2w 176:word 64))) (strlit "n")=Some(ValWord(n2w 176)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct init as (p & start & reserve & ceiling & -> & mem & glob);change (FLOOKUP (globals s) (strlit "heap_ptr")=Some(ValWord p)) in start;rewrite H in start;injection start as <-.
pose proof (reserve safe) as size_bound;change (w2n(n2w 176:word 64)) with 176 in size_bound.
assert (room:w2n base+176<=dimword 64) by (pose proof (w2n_lt heap_limit);lia).
set (nd:=set_var _ _ _) in fields;destruct (call_then_return _ _ _ _ _ _ fields) as (vs & pc & ls & sh & ret & z & args & L & clear & tail).
cbn [extra.OPT_MMAP eval] in args;unfold nd in args;cbn [set_var set_locals locals] in args;rewrite FLOOKUP_UPDATE in args;injection args as <-.
assert (Cn:code nd=guest_table) by (unfold nd;cbn [set_var set_locals code];rewrite Cu;exact C).
destruct (clear_branch_call nd z base pc ls sh ret Cn L aligned_base room clear) as (unchanged & clean).
set (after:=set_locals (locals nd) z) in tail.
set (last:=match node_tail guestFn_node_new_branch with Seq _ p=>p|_=>panLang.Skip end).
change (evaluate(last,after)=(Some(panSem.Return value),v)) in tail.
assert (W:has_word after (strlit "nd") base) by
(unfold has_word,after,nd;cbn [set_locals set_var locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct (init_fields_effect (strlit "nd") [] 176 last eq_refl after v base value W ltac:(intros k []) room tail) as (-> & G & region).
unfold fresh_node;repeat split;try assumption.
- change (globals v=globals s |+ (strlit "heap_ptr",ValWord(heap_next base (n2w 176))));rewrite G;change (globals z=globals s |+ (strlit "heap_ptr",ValWord(heap_next base (n2w 176))));rewrite unchanged;exact glob.
- intros a O;change (memory v a=memory s a);rewrite (region _ O);change (memory z a=memory s a);rewrite (clean _ O);change (memory u a=memory s a);rewrite mem;reflexivity.
Qed.
End Qza8.

Module Qza9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz17 Qz5f Qz70 Qz6c Qz71 Qz8b Qz49 Qz63 Qz1.
Open Scope N_scope.
Import Qz8c Qz51 Qz52 Qz5e.
Local Opaque guest_table evaluate.

Import Qz97 Qz67 Qz43 Qz9b Qz89 Qz5c Qz61 Qz46 Qz3a Qz3c Qz44.

Import Qz9c Qz9d Qz4b Qza0.
Import Qz66 Qz65 Qz6f Qza1 Qza2 Qz3e Qz58 Qz1b Qz3d.
Import asm.
Import lemmas.
Import Qz5a Qz31 Qz2 Qz5b Qz12 Qz1f.
Import SourceSemantics.
Import alignment.
Import Qza3 Qz60.
Import Qza4 Qza6 Qza8 Qza5.
Import Parameters.
Definition compact_prefix g src := If g (Seq (StoreByte (Var Local (strlit "out")) src)
(Assign Local (strlit "k") (panLang.Const(n2w 1)))) panLang.Skip : prog 64.
Lemma compact_first_byte {F} g src (s t:state 64 F) dst :
has_word s (strlit "out") dst -> has_word s (strlit "k") (n2w 0) -> evaluate(compact_prefix g src,s)=(None,t) ->
exists k:N,k<=1 /\ has_word t (strlit "k") (n2w k) /\
(forall name,name<>strlit "k" -> FLOOKUP (locals t) name=FLOOKUP (locals s) name) /\
globals t=globals s /\ unchanged_around_bytes s t (w2n dst) 1.
Proof.
intros D K E;unfold compact_prefix in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]| | ]|];try discriminate E;destruct (negb _).
- destruct (seq_done _ _ _ _ E) as (u & W & SetK).
destruct (byte_write_range (Var Local (strlit "out")) src s u dst (w2n dst) 1 D ltac:(lia) W) as (L & G & Mem).
destruct (assignment_state _ _ _ _ SetK) as (one & [= <-] & ->).
exists 1;split;[lia|split;[unfold has_word;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|split]].
+ intros key Ne;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE,L;destruct (decide _);congruence.
+ split;assumption.
- rewrite evaluate_eqn in E;injection E as <-;exists 0;split;[lia|split;[exact K|split;[auto|split;[reflexivity|intros a H;reflexivity]]]].
Qed.

Lemma compact_prefix_no_return {F} g src (s t:state 64 F) w :
evaluate(compact_prefix g src,s)<>(Some(panSem.Return w),t).
Proof.
intro H;unfold compact_prefix in H;rewrite evaluate_eqn in H;cbn [evaluate_body] in H.
destruct (eval s g) as [[[v]| | ]|];try discriminate H;destruct (negb _).
- exact (byte_assign_exit (Seq (StoreByte (Var Local (strlit "out")) src)
(Assign Local (strlit "k") (panLang.Const(n2w 1)))) eq_refl s t _ H).
- rewrite evaluate_eqn in H;discriminate H.
Qed.
Lemma expand_range {F} key n dst pc ls rt (s t:state 64 F) v :
lookup_code guest_table (strlit "key_to_nibbles") [ValWord key;ValWord n;ValWord dst]=Some(pc,(ls,rt)) ->
w2n n+4<dimword 64 -> w2n dst+2*w2n n<=dimword 64 ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->
globals t=globals s /\ unchanged_around_bytes s t (w2n dst) (2*w2n n).
Proof.
assert (D:FLOOKUP guest_table (strlit "key_to_nibbles")=
Some ([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_key_to_nibbles,One))) by (vm_compute;reflexivity).
intros L Fit Cap E;unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
eapply nibble_output_range in E;[exact E| | |exact Fit|exact Cap];
unfold has_word;cbn [set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Definition expanded_compact {F} (s t:state 64 F) hp fp sp (n:word 64) v :=
let hp':=heap_next hp (n2w 2*n)%w in
exists (len leaf:word 64),v=panSem.RStruct [ValWord hp;ValWord len;ValWord leaf] /\
w2n len<=2*w2n n /\ w2n hp+2*w2n n<=w2n hp' /\
arena_pointers t hp' fp sp /\ ordered_arenas hp' fp sp /\ unchanged_above s t (w2n sp).

Theorem compact_node_range {F} (s t:state 64 F) hp fp sp p n val :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(function_body guestFn_compact_to_nibbles,s)=(Some(panSem.Return val),t) ->
expanded_compact s t hp fp sp n val.
Proof.
intros M Ptr O P Narg E;unfold function_body in E;cbn [guestFn_compact_to_nibbles body] in E.
apply after_mpt_guard in E;[|exact (proj1 M)].
Ltac decl E name V := let u:=fresh "decl_state" in let B:=fresh "B" in
destruct (returned_decl _ _ _ _ _ _ _ E) as (name & u & V & B & ->);clear E;rename B into E.
decl E byte0 Byte;decl E first_nibble First;decl E leaf Leaf.
destruct (op_returns_word _ _ _ _ Leaf) as (flag & ->).
decl E odd Odd;match type of E with evaluate(_,?st)=_=>set (start:=st) in * end.
assert (Words:has_word start (strlit "p") p /\ has_word start (strlit "n") n /\ has_word start (strlit "is_leaf") flag).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Words as (Ps & Ns & Fl).
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & b & ls & rt & base & allocated & z & Size & L & Run & Init & ->).
cbn [extra.OPT_MMAP eval] in Size;rewrite Ns in Size;injection Size as <-.
assert (C:code start=guest_table) by exact (proj1 M);rewrite C in L.
destruct (alloc_array_call (n2w 2*n)%w b ls rt (dec_clock start) allocated hp fp sp base C Ptr O L Run) as (-> & Room & Pt & Ot & Mem).
decl Init k0 K0;injection K0 as <-.
match type of Init with evaluate(_,?st)=_=>set (entry:=st) in * end.
assert (Keys:has_word entry (strlit "out") hp /\ has_word entry (strlit "k") (n2w 0) /\
has_word entry (strlit "p") p /\ has_word entry (strlit "n") n /\ has_word entry (strlit "is_leaf") flag).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Keys as (D & K & Pe & Ne & Fe).
destruct (seq_return_after _ _ _ _ _ (compact_prefix_no_return _ _) Init) as (u & Write & Tail).
destruct (compact_first_byte _ _ entry u hp D K Write) as (k & Max & Ku & Loc & G & High).
assert (Kept:forall key w,key<>strlit "k" -> has_word entry key w -> has_word u key w)
by (intros key w Dif V;unfold has_word;rewrite Loc by exact Dif;exact V).
pose proof (Kept (strlit "p") p ltac:(discriminate) Pe) as Pu.
pose proof (Kept (strlit "n") n ltac:(discriminate) Ne) as Nu.
pose proof (Kept (strlit "out") hp ltac:(discriminate) D) as Du.
pose proof (Kept (strlit "is_leaf") flag ltac:(discriminate) Fe) as Fu.
destruct (call_then_return _ _ _ u _ _ Tail) as (vs & pc & ls2 & sh & result0 & done0 & Args & Look & Convert & Ret).
cbn [extra.OPT_MMAP eval] in Args;rewrite Pu,Nu,Du,Ku in Args;injection Args as <-.
repeat rewrite (proj1 WORD_ADD_0) in Look.
assert (Mu:mapped u) by (eapply mapped_preserved;[exact Write|exact (mapped_preserved _ _ _ _ Run M)]).
rewrite (proj1 Mu) in Look.
pose proof (compact_allocation_nonwrapping (ValWord(p+n2w 1)%w) n (ValWord(hp+n2w k)%w) pc ls2 sh (dec_clock u) done0 result0 Mu Look Convert) as (NZ & Fits & Width).
rewrite Width in Room.
assert (Sub:w2n(n-n2w 1)%w=w2n n-1) by (rewrite word_sub_w2n by (apply WORD_LS;change (1<=w2n n);lia);reflexivity).
assert (Plus:w2n(hp+n2w k)%w=w2n hp+k) by (apply frame_slot_offset;pose proof (w2n_lt (heap_next hp (n2w 2*n)%w));clear -NZ Room H Max;lia).
destruct (expand_range _ _ _ _ _ _ (dec_clock u) done0 result0 Look ltac:(rewrite Sub;lia)
ltac:(rewrite Plus,Sub;pose proof (w2n_lt (heap_next hp (n2w 2*n)%w));clear -NZ Room H Max;lia) Convert) as (Gt & Mt).
rewrite evaluate_eqn in Ret;cbn [evaluate_body eval extra.OPT_MMAP set_locals locals] in Ret;rewrite Du,Ku,Nu,Fu in Ret.
cbn [option.OPTION_BIND] in Ret;repeat rewrite (proj1 WORD_ADD_0) in Ret.
match type of Ret with context [if ?cond then _ else _]=>destruct cond end;[injection Ret as <- <-|discriminate].
unfold expanded_compact;exists (n2w k+n2w 2*(n-n2w 1))%w,flag;split;[rewrite (proj1 WORD_ADD_0);reflexivity|split].
- unfold word_add,word_mul;rewrite !w2n_n2w;change (dimword 64) with 18446744073709551616 in *.
change (2 mod 18446744073709551616) with 2;rewrite Sub,!N.mod_small by lia;lia.
- split;[exact Room|split;[|split;[exact Ot|]]].
+ change (arena_pointers done0 (heap_next hp (n2w 2*n)%w) fp sp);unfold arena_pointers;rewrite Gt;change (arena_pointers u (heap_next hp (n2w 2*n)%w) fp sp);unfold arena_pointers;rewrite G;exact Pt.
+ intros a Above;change (memory done0 a=memory s a).
assert (Ceil:w2n(heap_next hp (n2w 2*n)%w)<=w2n sp) by (destruct Ot as (_ & A & B & Lw & _);lia).
rewrite Mt by (right;rewrite Plus,Sub;clear -Room NZ Max Above Ceil;lia).
change (memory u a=memory s a);rewrite High by (right;clear -Room NZ Above Ceil;lia).
change (memory allocated a=memory s a);rewrite Mem;reflexivity.
Qed.

Corollary compact_call_range {F} p n pc ls sh (s t:state 64 F) hp fp sp val :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
lookup_code guest_table (strlit "compact_to_nibbles") [ValWord p;ValWord n]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return val),t) -> expanded_compact s t hp fp sp n val.
Proof.
assert (D:FLOOKUP guest_table (strlit "compact_to_nibbles")=
Some ([(strlit "p",One);(strlit "n",One)],(function_body guestFn_compact_to_nibbles,Comb [One;One;One])))
by (vm_compute;reflexivity).
intros M P O L E;unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
eapply compact_node_range in E;[exact E|exact M|exact P|exact O| |];
match goal with |- has_word _ ?key ?word => change (FLOOKUP (FEMPTY |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord n)) key=Some(ValWord word)) end;rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qza9.

Module Qzaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz17 Qz5f Qz70 Qz6c Qz71 Qz8b Qz49 Qz63 Qz1.
Open Scope N_scope.
Import Qz8c Qz51 Qz52 Qz5e.
Local Opaque guest_table evaluate.

Import Qz97 Qz67 Qz43 Qz9b Qz89 Qz5c Qz61 Qz46 Qz3a Qz3c Qz44.

Import Qz9c Qz9d Qz4b Qza0.
Import Qz66 Qz65 Qz6f Qza1 Qza2 Qz3e Qz58 Qz1b Qz3d.
Import asm.
Import lemmas.
Import Qza5 Qz4b Qza0.
Import Parameters.
Import Qza6 Qza1.
Definition list_site := match function_body guestFn__decode_step with
| Dec _ _ _ (Dec _ _ _ (Seq _ (Seq _ p)))=>p|_=>panLang.Skip end.
Definition alternatives := match list_site with
| DecCall _ _ _ _ (Dec _ _ _ (Seq (If _ small _) (Seq _ large)))=>(small,large)
| _=>(panLang.Skip,panLang.Skip) end.
Definition list_arity key n : exp 64 := Cmp key (RField 1 (Var Local (strlit "sl"))) (panLang.Const(n2w n)).
Lemma decode_list_alternatives {F} (s t:state 64 F) arr count out :
code s=guest_table -> FLOOKUP (locals s) (strlit "sl")=Some(panSem.RStruct [ValWord arr;ValWord count]) ->
evaluate(Seq (If (list_arity Equal 2) (fst alternatives) panLang.Skip)
(Seq (If (list_arity NotEqual 17) (panLang.Call (Some(None,None)) (strlit "mpt_fail") [panLang.Const(n2w 4)]) panLang.Skip) (snd alternatives)),s)=(Some(panSem.Return out),t) ->
(count=n2w 2 /\ evaluate(fst alternatives,s)=(Some(panSem.Return out),t)) \/
(count=n2w 17 /\ evaluate(snd alternatives,s)=(Some(panSem.Return out),t)).
Proof.
intros C Sl E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E.
cbn [evaluate_body] in E.
assert (G:eval s (list_arity Equal 2)=Some(ValWord(if bool_decide(count=n2w 2) then n2w 1 else n2w 0))) by (cbn [list_arity eval];rewrite Sl;reflexivity).
rewrite G in E.
destruct (bool_decide (count=n2w 2)) eqn:T.
- apply bool_decide_spec in T;left;split;[exact T|].
destruct (evaluate(fst alternatives,s)) as [[r|] u] eqn:B;[injection E as -> ->;reflexivity|exfalso;exact (ends_path_sound (fst alternatives) eq_refl _ _ B)].
- rewrite (evaluate_eqn panLang.Skip) in E;change (evaluate(Seq (If (list_arity NotEqual 17) (panLang.Call (Some(None,None)) (strlit "mpt_fail") [panLang.Const(n2w 4)]) panLang.Skip) (snd alternatives),s)=(Some(panSem.Return out),t)) in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E.
cbn [evaluate_body] in E.
assert (G2:eval s (list_arity NotEqual 17)=Some(ValWord(if negb(bool_decide(count=n2w 17)) then n2w 1 else n2w 0))) by (cbn [list_arity eval];rewrite Sl;reflexivity).
rewrite G2 in E.
destruct (bool_decide (count=n2w 17)) eqn:V.
+ apply bool_decide_spec in V;rewrite (evaluate_eqn panLang.Skip) in E;right;auto.
+ destruct (evaluate(panLang.Call (Some(None,None)) (strlit "mpt_fail") [panLang.Const(n2w 4)],s)) as [[r|] u] eqn:B;[injection E as -> ->|];exfalso;exact (mpt_fail_cannot_finish s _ _ _ C B I).
Qed.

Theorem decode_list_dispatch {F} (s t:state 64 F) hp fp sp out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(list_site,s)=(Some(panSem.Return out),t) ->
exists (count:word 64) (entry final:state 64 F), slices_frame s entry hp fp sp (w2n count) /\ mapped entry /\
has_word entry (strlit "arr") hp /\
(forall k,k<>strlit "sl" -> k<>strlit "arr" -> FLOOKUP (locals entry) k=FLOOKUP (locals s) k) /\
globals t=globals final /\ memory t=memory final /\
((count=n2w 2 /\ evaluate(fst alternatives,entry)=(Some(panSem.Return out),final)) \/
(count=n2w 17 /\ evaluate(snd alternatives,entry)=(Some(panSem.Return out),final))).
Proof.
intros M Ptr O E;destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & b & ls & rt & sl & z & u & _ & L & Call & Body & ->).
assert (D:FLOOKUP guest_table (strlit "rlp_list_to_slices")=
Some ([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb [One;One]))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Call with evaluate(_,?st)=_=>set (input:=st) in * end.
destruct (slices_return_frame input z hp fp sp sl M Ptr O Call) as (count & -> & Frame).
destruct (returned_decl _ _ _ _ _ _ _ Body) as (array & final & Read & Dispatch & ->).
cbn [eval set_var set_locals locals] in Read;rewrite FLOOKUP_UPDATE in Read;injection Read as <-.
match type of Dispatch with evaluate(_,?st)=_=>set (entry:=st) in * end.
assert (Sl:FLOOKUP (locals entry) (strlit "sl")=Some(panSem.RStruct [ValWord hp;ValWord count])).
{ unfold entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert (Me:mapped entry) by exact (mapped_preserved _ _ _ _ Call M).
pose proof (decode_list_alternatives entry final hp count out (proj1 Me) Sl Dispatch) as Choice.
assert (Small:w2n count*16<dimword 64) by (destruct Choice as [[-> _]|[-> _]];vm_compute;reflexivity).
exists count,entry,final;split;[exact (Frame Small)|split;[exact Me|split]].
- unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- split;[|split;[reflexivity|split;[reflexivity|exact Choice]]].
intros key D1 D2;unfold entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct (decide _);congruence.
Qed.
End Qzaa.

Module Qzab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz5 Qz1 Qz17 Qz5f Qz4b Qz63 Qz9c Qza1 Qz8c Qz8b Qz97 Qza9 Qzaa.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Definition compact_continuation := match fst alternatives with
| DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ cont)) => cont
| _ => panLang.Skip end.

Theorem decode_pair_prefix {F} (s t:state 64 F) hp fp sp arr p n out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "arr") arr -> has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(fst alternatives,s)=(Some(panSem.Return out),t) ->
exists entry final hp' path len flag,
mapped entry /\ arena_pointers entry hp' fp sp /\ ordered_arenas hp' fp sp /\ w2n hp<=w2n hp' /\
unchanged_above s entry (w2n sp) /\ has_word entry (strlit "arr") arr /\
has_word entry (strlit "p") p /\ has_word entry (strlit "n") n /\
FLOOKUP (locals entry) (strlit "cn")=Some(panSem.RStruct [ValWord path;ValWord len;ValWord flag]) /\
globals t=globals final /\ memory t=memory final /\ evaluate(compact_continuation,entry)=(Some(panSem.Return out),final).
Proof.
intros M Ptr O A P Narg E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & pi0 & z & u & Args & L & Run & Tail & ->).
rewrite (proj1 M) in L.
pose proof (returned_item_words _ _ _ _ (set_locals ls (dec_clock s)) _ _ L (proj1 M) Run) as (tag & key & size & total & ->).
assert (Fr:framed s (set_locals ls (dec_clock s)) hp fp sp) by (split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct (item_framed _ _ _ _ L _ _ _ _ _ _ _ Fr Run) as (Mz & Oz & Pz & Low & High).
apply after_mpt_guard in Tail;[|exact (proj1 Mz)].
destruct (returned_bind_state _ _ _ _ _ _ _ _ Tail) as (args & block & ls2 & rt2 & cn0 & done0 & final & Values & Look & Call & Finish & ->).
cbn [extra.OPT_MMAP eval set_var set_locals locals] in Values;rewrite FLOOKUP_UPDATE in Values;injection Values as <-.
cbn [set_var set_locals code] in Look;rewrite (proj1 Mz) in Look.
match type of Call with evaluate(_,set_locals _ ?st)=_=>destruct (compact_call_range _ _ _ _ _ st done0 hp fp sp _ Mz Pz Oz Look Call) as (len & flag & -> & Fit & Room & Pt & Ot & High2) end.
match type of Finish with evaluate(_,?st)=_=>exists st end.
exists final,(heap_next hp (n2w 2*size)%w),hp,len,flag.
split;[exact (mapped_preserved _ _ _ _ Call Mz)|split;[exact Pt|split;[exact Ot|split;[clear -Room;lia|split]]]].
- intros a Bound;change (memory done0 a=memory s a);rewrite High2 by exact Bound;apply High,Bound.
- repeat split;try reflexivity;try exact Finish;
unfold has_word;cbn [set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;assumption || reflexivity.
Qed.
End Qzab.

Module Qzac.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qz5f Qz4a Qz5e Qz62 Qz64 Qz63.
Definition new_record {F} (t:state 64 F) value (hp fp sp:word 64) fs top f :=
exists q, value=built_record q /\ q<>n2w 0 /\ w2n fp<=w2n q /\ w2n q+88<=w2n sp /\
arena_pointers t hp fp q /\ ordered_arenas hp fp q /\ frame_fields (memory t) q f /\
witness_chain (memory t) (w2n sp) scratchEnd top fs.
Definition scratch_site key := DecCall key One (strlit "scratch_alloc") [Const(n2w 88)] (frame_init key).
Lemma scratch_site_ready {F} key f (s t:state 64 F) value hp fp sp top fs :
code s=guest_table -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
witness_chain (memory s) (w2n sp) scratchEnd top fs ->
(forall (z u:state 64 F) q v,let entry:=set_var key (ValWord q) (set_locals (locals s) z) in
w2n q+88<=dimword 64 -> evaluate(frame_init key,entry)=(Some(panSem.Return v),u) -> record_ready entry u q v f) ->
evaluate(scratch_site key,s)=(Some(panSem.Return value),t) -> new_record t value hp fp sp fs top f.
Proof.
intros C [Hp [Fp Sp]] (low & cap & floor & order & upper & Ah & Af & As0) chain ready E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & sh & ptr & z & u & Args & L & call & body & ->).
cbn [extra.OPT_MMAP eval] in Args;injection Args as <-;rewrite C in L.
unfold lookup_code in L;rewrite scratch_lookup_sized in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
apply (scratch_sized_return (n2w 88) _ _ _) in call;[|exact C|unfold has_word;change (FLOOKUP (FEMPTY |+ (strlit "n",ValWord(n2w 88:word 64))) (strlit "n")=Some(ValWord(n2w 88)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct call as (p & l & S & Fp' & above & room & -> & mem & glob).
change (FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord p)) in S;
change (FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord l)) in Fp';rewrite Sp in S;rewrite Fp in Fp';injection S as <-;injection Fp' as <-.
set (q:=scratch_base (n2w 88) sp) in *.
specialize (room order);change (w2n(n2w 88:word 64)) with 88 in room;pose proof (w2n_lt sp) as bounded.
destruct (ready z u q value ltac:(lia) body) as (-> & Gu & FF & outside).
exists q;split;[reflexivity|split;[intros eq;rewrite eq in above;change (w2n fp<=0) in above;unfold scratchStart in floor;lia|]].
split;[exact above|split;[exact room|split]].
- unfold arena_pointers;cbn [leave_local set_locals globals];rewrite Gu;cbn [set_var set_locals globals];rewrite glob;cbn [set_locals dec_clock set_clock globals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity.
- split;[|split;[exact FF|]].
+ unfold ordered_arenas;repeat split;try assumption;try lia;unfold q,scratch_base;change (n2w 0-n2w 8:word 64)%w with ((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align.
+ apply (witness_chain_protected fs (memory s) (memory u) (w2n sp));[lia|vm_compute;discriminate| |exact chain].
intros a range;rewrite outside by (right;lia);change (memory z a=memory s a);rewrite mem;reflexivity.
Qed.

Theorem branch_allocation_site {F} (s t:state 64 F) hp fp sp top fs br arr p n value :
code s=guest_table -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
witness_chain (memory s) (w2n sp) scratchEnd top fs ->
has_word s (strlit "br") br -> has_word s (strlit "arr") arr -> has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(scratch_site (strlit "rec2"),s)=(Some(panSem.Return value),t) -> new_record t value hp fp sp fs top (BranchFrame 0).
Proof.
intros C P O chain B A source len;apply (scratch_site_ready _ _ _ _ _ _ _ _ _ _ C P O chain).
intros z u q v entry;apply (initialized_branch_record entry u q br arr p n v);
unfold has_word,entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity.
Qed.
Theorem extension_allocation_site {F} (s t:state 64 F) hp fp sp top fs arr p n np nl flag value :
code s=guest_table -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
witness_chain (memory s) (w2n sp) scratchEnd top fs ->
has_word s (strlit "arr") arr -> has_word s (strlit "p") p -> has_word s (strlit "n") n ->
FLOOKUP (locals s) (strlit "cn")=Some(panSem.RStruct [ValWord np;ValWord nl;flag]) ->
evaluate(scratch_site (strlit "rec"),s)=(Some(panSem.Return value),t) -> new_record t value hp fp sp fs top ExtensionFrame.
Proof.
intros C P O chain A source len CN;apply (scratch_site_ready _ _ _ _ _ _ _ _ _ _ C P O chain).
intros z u q v entry;apply (initialized_extension_record entry u q arr p n np nl flag v);
unfold has_word,entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity.
Qed.
End Qzac.

Module Qzad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz5 Qz1 Qz17 Qz5f Qz4b Qz63 Qz9c Qza1 Qz8c Qz8b Qz97 Qza9 Qzaa.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qz3 Qzab Qz7f Qz46 Qz4d Qz4c Qza0 Qzac Qz5e.
Import Ast.
Import Parameters.
Definition leaf_arm := match compact_continuation with Seq (If _ leaf _) _ => leaf | _ => panLang.Skip end.
Definition extension_arm := match compact_continuation with Seq _ ext => ext | _ => panLang.Skip end.
Lemma pair_arms {F} (s t:state 64 F) out :
evaluate(compact_continuation,s)=(Some(panSem.Return out),t) ->
evaluate(leaf_arm,s)=(Some(panSem.Return out),t) \/ evaluate(extension_arm,s)=(Some(panSem.Return out),t).
Proof.
intro E;change (evaluate(Seq (If (Cmp NotEqual (RField 2 (Var Local (strlit "cn"))) (panLang.Const(n2w 0))) leaf_arm panLang.Skip) extension_arm,s)=(Some(panSem.Return out),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E.
cbn [evaluate_body] in E;destruct (eval s _) as [[[w]| | ]|];try discriminate E;destruct (negb _).
- destruct (evaluate(leaf_arm,s)) as [[r|] u] eqn:L;[injection E as -> ->;left;reflexivity|exfalso;exact (ends_path_sound leaf_arm eq_refl _ _ L)].
- rewrite (evaluate_eqn panLang.Skip) in E;right;exact E.
Qed.
Lemma four_word_leaf {F} a b c d pc ls sh (s t:state 64 F) hp fp sp out :
lookup_code guest_table (strlit "node_new_leaf") [ValWord a;ValWord b;ValWord c;ValWord d]=Some(pc,(ls,sh)) ->
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return out),t) -> fresh_node s t hp 64 out.
Proof.
assert (D:FLOOKUP guest_table (strlit "node_new_leaf")=Some ([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn_node_new_leaf,One))) by (vm_compute;reflexivity).
intros L M Ptr O E;unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
eapply leaf_fresh in E;[exact E|exact (proj1 M)|exact (proj1 Ptr)|exact (proj1 (proj2 O))|].
intros key K;cbn [List.map List.In] in K;destruct K as [<-|[<-|[<-|[<-|[]]]]];
cbn [set_locals locals];repeat rewrite FLOOKUP_UPDATE;eexists;reflexivity.
Qed.

Theorem decode_leaf_node {F} (s t:state 64 F) hp fp sp path len flag p n out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
FLOOKUP (locals s) (strlit "cn")=Some(panSem.RStruct [ValWord path;ValWord len;ValWord flag]) ->
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(leaf_arm,s)=(Some(panSem.Return out),t) ->
out=panSem.RStruct [ValWord(n2w 0);ValWord hp] /\ w2n hp+64<=w2n(heap_next hp (n2w 64)) /\
arena_pointers t (heap_next hp (n2w 64)) fp sp /\ ordered_arenas (heap_next hp (n2w 64)) fp sp /\
unchanged_above s t (w2n sp).
Proof.
intros M Ptr O Cn P Narg E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & vi0 & z & u & Args & L & Run & Tail & ->).
rewrite (proj1 M) in L.
destruct (returned_item_words _ _ _ _ (set_locals ls (dec_clock s)) _ _ L (proj1 M) Run) as (tag & vp & vn & total & ->).
assert (Fr:framed s (set_locals ls (dec_clock s)) hp fp sp) by
(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct (item_framed _ _ _ _ L _ _ _ _ _ _ _ Fr Run) as (Mz & Oz & Pz & Low & High).
apply after_mpt_guard in Tail;[|exact (proj1 Mz)].
destruct (returned_bind_state _ _ _ _ _ _ _ _ Tail) as (args & block & ls2 & rt2 & val & allocated & final & Values & Look & Call & Finish & ->).
cbn [extra.OPT_MMAP eval set_var set_locals locals] in Values;repeat rewrite FLOOKUP_UPDATE in Values;rewrite Cn in Values;injection Values as <-.
cbn [set_var set_locals code] in Look;rewrite (proj1 Mz) in Look.
match type of Call with evaluate(_,set_locals _ ?st)=_=>pose proof (four_word_leaf _ _ _ _ _ _ _ st allocated hp fp sp _ Look Mz Pz Oz Call) as Fresh end.
destruct (fresh_node_arenas _ _ _ _ _ _ _ Pz Oz Fresh) as (Pt & Ot).
destruct Fresh as (-> & Room & Ceil & G & Other).
match type of Finish with evaluate(_,?st)=_=>set (entry:=st) in * end.
assert (Keys:has_word entry (strlit "lf") hp /\ has_word entry (strlit "p") p /\ has_word entry (strlit "n") n).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as (Lf & Pe & Ne).
destruct (return_after_store _ _ _ _ _ _ Finish) as (a & W1 & Next).
destruct (return_after_store _ _ _ _ _ _ Next) as (b & W2 & Ret).
destruct (store_keeps_bindings _ _ _ _ W1) as (L1 & G1).
destruct (store_keeps_bindings _ _ _ _ W2) as (L2 & G2).
assert (La:has_word a (strlit "lf") hp) by (unfold has_word;rewrite L1;exact Lf).
assert (Na:has_word a (strlit "n") n) by (unfold has_word;rewrite L1;exact Ne).
destruct (stored_word _ _ _ (Var Local (strlit "p")) _ _ (increment_eval entry _ _ (n2w 8) Lf) Pe W1) as (_ & _ & First).
destruct (stored_word _ _ _ (Var Local (strlit "n")) _ _ (increment_eval a _ _ (n2w 16) La) Na W2) as (_ & _ & Second).
rewrite evaluate_eqn in Ret;cbn [evaluate_body eval extra.OPT_MMAP] in Ret;rewrite L2,L1,Lf in Ret.
cbn [option.OPTION_BIND] in Ret;match type of Ret with context [if ?cond then _ else _] => destruct cond end;[injection Ret as <- <-|discriminate Ret].
split;[reflexivity|split;[exact Room|split;[|split;[exact Ot|]]]].
- change (arena_pointers b (heap_next hp (n2w 64)) fp sp);unfold arena_pointers;rewrite G2,G1;exact Pt.
- intros addr Bound;change (memory b addr=memory s addr).
assert (Floor:w2n heap_limit<=w2n sp) by (change (w2n heap_limit) with scratchStart;destruct O as (_ & _ & FpL & Order & _);lia).
rewrite Second,First;try (intro Eq;subst addr;rewrite frame_slot_offset in Bound by (pose proof (w2n_lt (heap_next hp (n2w 64)));clear -Room H;lia);clear -Floor Room Ceil Bound;lia).
change (memory allocated addr=memory s addr);rewrite Other by (right;clear -Floor Room Ceil Bound;lia);exact (High addr Bound).
Qed.
End Qzad.

Module Qzae.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz17 Qz5f Qz70 Qz6c Qz71 Qz8b Qz49 Qz63 Qz1.
Open Scope N_scope.
Import Qz8c Qz51 Qz52 Qz5e.
Local Opaque guest_table evaluate.

Import Qz97 Qz67 Qz43 Qz9b Qz89 Qz5c Qz61 Qz46 Qz3a Qz3c Qz44.

Import Qz9c Qz9d Qz4b Qza0.
Import Qza2 Qz88 Qza1 Qz4d Qz4c Qz1b Qz60.
Import lemmas.
Definition resolve_arm := match snd witness_loop with If _ _ (If _ p _)=>p|_=>panLang.Skip end.
Lemma enter_resolution {F} (s:state 64 F) : has_word s empty_mode (n2w 2) ->
evaluate(snd witness_loop,s)=evaluate(resolve_arm,s).
Proof.
intro M;cbv [resolve_arm witness_loop snd function_body guestFn__decode_witness_node_body body].
etransitivity;[apply take_false;rewrite (branch_guard _ _ _ _ M);reflexivity|].
apply take_true;rewrite (branch_guard _ _ _ _ M);reflexivity.
Qed.

Lemma descending_result {F} (s t:state 64 F) root data size hash lo hi f fs :
has_word s top_key root ->
FLOOKUP (locals s) (strlit "r")=Some(panSem.RStruct [ValWord(n2w 1);data;size;ValWord hash]) ->
hi<=dimword 64 -> witness_chain (memory s) lo hi root (f::fs) ->
evaluate(resolve_tail,s)=(None,t) ->
has_word t top_key root /\ has_word t empty_mode (n2w 1) /\ globals t=globals s /\
witness_chain (memory t) lo hi root (f::fs) /\
FLOOKUP (locals t) (strlit "cur_p")=Some data /\ FLOOKUP (locals t) (strlit "cur_n")=Some size.
Proof.
intros Top R Cap Chain E;unfold resolve_tail in E;
cbv [witness_loop snd function_body guestFn__decode_witness_node_body body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite R in E.
destruct (seq_done _ _ _ _ E) as (u & Save & Assigns).
pose proof (increment_eval s top_key root (n2w 80) Top) as Addr;unfold increment,top_key in Addr.
assert (V:eval s (RField 3 (Var Local (strlit "r")))=Some(ValWord hash)) by (cbn [eval];rewrite R;reflexivity).
destruct (stored_word _ _ _ _ _ _ Addr V Save) as (_ & _ & Same).
destruct (store_keeps_bindings _ _ _ _ Save) as [L G].
destruct (seq_done _ _ _ _ Assigns) as (v & SetP & Rest).
destruct (seq_done _ _ _ _ Rest) as (z & SetN & SetMode).
destruct (assignment_state _ _ _ _ SetP) as (p & P & ->).
cbn [eval] in P;rewrite L,R in P;injection P as <-.
destruct (assignment_state _ _ _ _ SetN) as (n & Narg & ->).
cbn [eval set_var set_locals locals] in Narg;rewrite FLOOKUP_UPDATE,L,R in Narg;injection Narg as <-.
destruct (assignment_state _ _ _ _ SetMode) as (m & [= <-] & ->).
unfold has_word,top_key,empty_mode in *;cbn [set_var set_locals locals globals memory];rewrite !FLOOKUP_UPDATE,L.
repeat first [assumption|reflexivity|match goal with |- _ /\ _ => split end].
eapply witness_metadata_store;[| | |exact Cap|exact Chain|exact Same];lia.
Qed.

Lemma assignment_only {F} p (s t:state 64 F) :
(fix local_assignments (p:prog 64) := match p with Assign Local _ _=>true | Seq a b=>local_assignments a && local_assignments b | _=>false end) p=true ->
evaluate(p,s)=(None,t) -> memory t=memory s.
Proof.
revert s t;induction p;intros a b Good E;try discriminate Good.
- destruct v;[|discriminate Good];destruct (assignment_state _ _ _ _ E) as (? & _ & ->);reflexivity.
- apply Bool.andb_true_iff in Good as [L R];destruct (seq_done _ _ _ _ E) as (z & A & B).
rewrite (IHp2 _ _ R B);exact (IHp1 _ _ L A).
Qed.
Lemma resolve_tail_footprint {F} (s t:state 64 F) root v hp :
has_word s top_key root -> FLOOKUP (locals s) (strlit "r")=Some v -> resolved_child v hp ->
evaluate(resolve_tail,s)=(None,t) -> forall a,a<>(root+n2w 80)%w -> memory t a=memory s a.
Proof.
intros Top R Output E;unfold resolve_tail in E;cbv [witness_loop snd function_body guestFn__decode_witness_node_body body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite R in E.
destruct Output as [(child & -> & _)|(data & size & hash & ->)].
all:destruct (seq_done _ _ _ _ E) as (u & Save & Assigns);apply assignment_only in Assigns;[rewrite Assigns|reflexivity].
- exact (proj2 (proj2 (stored_word s u (increment top_key (n2w 80)) (panLang.Const(n2w 0)) _ _ (increment_eval _ _ _ _ Top) eq_refl Save))).
- assert (Val:eval s (RField 3 (Var Local (strlit "r")))=Some(ValWord hash)) by (cbn [eval];rewrite R;reflexivity).
exact (proj2 (proj2 (stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Top) Val Save))).
Qed.
Definition pending_child {F} (s:state 64 F) (mode:N) (hp:word 64) :=
(mode=0 /\ exists child,has_word s (strlit "result") child /\ w2n child+32<=w2n hp) \/ mode=1.

Theorem resolve_iteration_decreases {F} (s t:state 64 F) hp fp sp hi root f fs free :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s empty_mode (n2w 2) -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (f::fs) ->
evaluate(snd witness_loop,s)=(None,t) ->
exists hp' mode,w2n hp<=w2n hp' /\ arena_pointers t hp' fp sp /\ ordered_arenas hp' fp sp /\
has_word t top_key root /\ has_word t empty_mode (n2w mode) /\ witness_chain (memory t) (w2n sp) hi root (f::fs) /\
(forall a,w2n sp<=w2n a -> a<>(root+n2w 80)%w -> memory t a=memory s a) /\
pending_child t mode hp' /\ decoder_rank free (f::fs) mode<decoder_rank free (f::fs) 2.
Proof.
intros M Ptr O T Mode Cap Chain E;rewrite (enter_resolution s Mode) in E.
destruct (normal_decl _ _ _ _ _ _ E) as (arr & u & Read & Body & ->).
set (start:=set_var (strlit "arr") arr s) in Body.
destruct (normal_bind _ _ _ _ _ _ _ Body) as (args & pc & ls & rt & v & done0 & z & _ & L & Run & Tail & ->).
assert (D:FLOOKUP guest_table (strlit "_resolve_step")=
Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__resolve_step,Comb [One;One;One;One]))) by (vm_compute;reflexivity).
assert (C:code start=guest_table) by exact (proj1 M);change (lookup_code (code start) (strlit "_resolve_step") args=Some(pc,(ls,rt))) in L.
unfold lookup_code in L;rewrite C,D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?entry)=_=>set (input:=entry) in * end.
destruct (resolve_step_post input done0 hp fp sp v M Ptr O Run) as (hp' & Mono & O' & P & High & Output).
set (after:=set_var (strlit "r") v (set_locals (locals start) done0)) in Tail.
change (evaluate(resolve_tail,after)=(None,z)) in Tail.
assert (Top:has_word after top_key root).
{ unfold after,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T. }
assert (Saved:FLOOKUP (locals after) (strlit "r")=Some v).
{ unfold after;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert (Live:witness_chain (memory after) (w2n sp) hi root (f::fs)).
{ apply (witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia.
intros a [Above _];exact (High a Above). }
assert (Outside:forall a,w2n sp<=w2n a -> a<>(root+n2w 80)%w -> memory z a=memory s a).
{ intros a Above Other;rewrite (resolve_tail_footprint after z root v hp' Top Saved Output Tail a Other);exact (High a Above). }
assert (End:forall mode,has_word z top_key root -> has_word z empty_mode (n2w mode) ->
globals z=globals after -> witness_chain (memory z) (w2n sp) hi root (f::fs) -> pending_child z mode hp' ->
decoder_rank free (f::fs) mode<decoder_rank free (f::fs) 2 ->
exists hp2 m,w2n hp<=w2n hp2 /\ arena_pointers (leave_local s (leave_local start z (strlit "r")) (strlit "arr")) hp2 fp sp /\ ordered_arenas hp2 fp sp /\
has_word (leave_local s (leave_local start z (strlit "r")) (strlit "arr")) top_key root /\
has_word (leave_local s (leave_local start z (strlit "r")) (strlit "arr")) empty_mode (n2w m) /\
witness_chain (memory z) (w2n sp) hi root (f::fs) /\ (forall a,w2n sp<=w2n a -> a<>(root+n2w 80)%w -> memory z a=memory s a) /\ pending_child (leave_local s (leave_local start z (strlit "r")) (strlit "arr")) m hp2 /\ decoder_rank free (f::fs) m<decoder_rank free (f::fs) 2).
{ intros mode A B G Ch Next Rank;exists hp',mode;split;[exact Mono|split].
- change (arena_pointers z hp' fp sp);unfold arena_pointers;rewrite G;exact P.
- split;[exact O'|split;[apply leave_word;[discriminate|apply leave_word;[discriminate|exact A]]|]].
split;[apply leave_word;[discriminate|apply leave_word;[discriminate|exact B]]|split;[exact Ch|split;[exact Outside|split;[|exact Rank]]]].
destruct Next as [[Eq [child [Result Bound]]]|Eq];subst mode;[left;split;[reflexivity|exists child;split;[apply leave_word;[discriminate|apply leave_word;[discriminate|exact Result]]|exact Bound]]|right;reflexivity]. }
destruct Output as [(child & V & Room)|(data & size & hash & V)];rewrite V in Saved.
- destruct (resolved_witness_state false after z root child (n2w 0) (n2w 0) (w2n sp) hi f fs free Top Saved Cap Live Tail) as (A & B & Res & G & Ch & Rank).
apply (End 0 A B G Ch);[left;split;[reflexivity|exists child;auto]|exact Rank].
- destruct (descending_result after z root data size hash (w2n sp) hi f fs Top Saved Cap Live Tail) as (A & B & G & Ch & _).
apply (End 1 A B G Ch);[right;reflexivity|unfold decoder_rank;lia].
Qed.
End Qzae.

Module Qzaf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz17 Qz5f Qz70 Qz6c Qz71 Qz8b Qz49 Qz63 Qz1.
Open Scope N_scope.
Import Qz8c Qz51 Qz52 Qz5e.
Local Opaque guest_table evaluate.

Import Qz97 Qz67 Qz43 Qz9b Qz89 Qz5c Qz61 Qz46 Qz3a Qz3c Qz44.

Import Qz9c Qz9d Qz4b Qza0.
Import Qza2 Qz88 Qza1 Qz4d Qz4c Qz1b Qz60.
Import lemmas.
Import Qzae Qz62 Qz9a.
Import words.
Open Scope N_scope.

(** Every suspended branch refers to a full branch node below the heap cursor. *)
Definition branch_owner (mem:word 64->word_lab 64) top limit f :=
match f with ExtensionFrame=>True | BranchFrame _=>
exists br,mem (top+n2w 16)%w=Word br /\ w2n br+176<=limit end.
Fixpoint branch_owners (mem:word 64->word_lab 64) (top:word 64) fs limit :=
match fs with []=>True | f::tail=>branch_owner mem top limit f /\
exists prev,mem top=Word prev /\ branch_owners mem prev tail limit end.

Lemma owner_high_unchanged mem mem' lo hi top fs limit limit' :
witness_chain mem lo hi top fs -> branch_owners mem top fs limit -> hi<=dimword 64 -> limit<=limit' ->
(forall a,lo<=w2n a<hi -> mem' a=mem a) -> branch_owners mem' top fs limit'.
Proof.
revert top lo;induction fs as [|f fs IH];intros top lo Ch Owners Cap Le Same;[exact I|].
destruct Ch as (_ & Low & High & _ & prev & Link & Tail).
destruct Owners as (Node & other & Ptr & T);rewrite Link in Ptr;injection Ptr as <-.
split.
- destruct f;[exact I|];destruct Node as (br & Br & Room);exists br;split;[|lia].
rewrite Same;[exact Br|rewrite frame_slot_offset by lia;lia].
- exists prev;split;[rewrite Same by lia;exact Link|].
apply (IH prev (w2n top+88) Tail T Cap Le);intros a [A B];apply Same;lia.
Qed.

Lemma owner_metadata_update mem mem' lo hi top f fs limit limit' off :
off<88 -> off<>0 -> off<>16 -> witness_chain mem lo hi top (f::fs) ->
branch_owners mem top (f::fs) limit -> hi<=dimword 64 -> limit<=limit' ->
(forall a,lo<=w2n a -> a<>(top+n2w off)%w -> mem' a=mem a) ->
branch_owners mem' top (f::fs) limit'.
Proof.
intros Small NZ Diff (_ & Low & High & _ & prev & Link & Chain) (Node & other & Ptr & Rest) Cap Le Same.
rewrite Link in Ptr;injection Ptr as <-.
assert (At:forall i,i<88 -> w2n(top+n2w i)%w=w2n top+i) by (intros i I;rewrite frame_slot_offset by lia;reflexivity).
split.
- destruct f;[exact I|];destruct Node as (br & Br & Room);exists br;split;[|lia];rewrite Same;[exact Br|rewrite At by lia;lia|].
intro H;apply (f_equal w2n) in H;rewrite !At in H by lia;lia.
- exists prev;split.
+ rewrite Same;[exact Link|lia|intro H;apply (f_equal w2n) in H;rewrite At in H by lia;lia].
+ apply (owner_high_unchanged mem mem' (w2n top+88) hi prev fs limit limit' Chain Rest Cap Le).
intros a A;apply Same;[lia|intros ->;rewrite At in A by lia;lia].
Qed.

Theorem resolve_preserves_branch_owners {F} (s t:state 64 F) hp fp sp hi root f fs free :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s empty_mode (n2w 2) -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (f::fs) -> branch_owners (memory s) root (f::fs) (w2n hp) ->
evaluate(snd witness_loop,s)=(None,t) ->
exists hp' mode,w2n hp<=w2n hp' /\ arena_pointers t hp' fp sp /\ ordered_arenas hp' fp sp /\
has_word t top_key root /\ has_word t empty_mode (n2w mode) /\ witness_chain (memory t) (w2n sp) hi root (f::fs) /\
branch_owners (memory t) root (f::fs) (w2n hp') /\ pending_child t mode hp' /\
decoder_rank free (f::fs) mode<decoder_rank free (f::fs) 2.
Proof.
intros M P O Top Mode Cap Chain Owners E.
destruct (resolve_iteration_decreases s t hp fp sp hi root f fs free M P O Top Mode Cap Chain E)
as (hp' & mode & Le & P' & O' & T & M' & Ch & Foot & Child & Rank).
exists hp',mode;split;[exact Le|split;[exact P'|split;[exact O'|split;[exact T|split;[exact M'|split;[exact Ch|split]]]]]].
- apply (owner_metadata_update _ _ _ _ _ _ _ (w2n hp) _ 80 ltac:(lia) ltac:(lia) ltac:(lia) Chain Owners Cap Le Foot).
- auto.
Qed.

Lemma link_branch_owners {F} (s t:state 64 F) addr rhs q top lo hi fs f limit :
eval s addr=Some(ValWord q) -> eval s rhs=Some(ValWord top) ->
w2n q+88<=lo -> lo<=hi -> hi<=dimword 64 ->
branch_owner (memory s) q limit f -> witness_chain (memory s) lo hi top fs ->
branch_owners (memory s) top fs limit ->
evaluate(Store addr rhs,s)=(None,t) -> branch_owners (memory t) q (f::fs) limit.
Proof.
intros A B Room Lo Cap Node Chain Owners E.
destruct (stored_word s t addr rhs q top A B E) as (_ & Link & Other).
split.
- destruct f;[exact I|destruct Node as (br & N & Fits);exists br;split;[|exact Fits]].
rewrite Other;[exact N|intro Eq;apply (f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by lia;lia].
- exists top;split;[exact Link|];apply (owner_high_unchanged _ _ lo hi top fs limit limit Chain Owners Cap (N.le_refl _)).
intros a Bounds;apply Other;intros ->;lia.
Qed.

Theorem install_branch_owners {F} (s t:state 64 F) tag q top lo hi fs f limit :
FLOOKUP (locals s) (strlit "d")=Some(panSem.RStruct [tag;ValWord q]) ->
has_word s top_key top -> q<>n2w 0 -> w2n q+88<=lo -> lo<=hi -> hi<=dimword 64 ->
frame_fields (memory s) q f -> branch_owner (memory s) q limit f ->
witness_chain (memory s) lo hi top fs -> branch_owners (memory s) top fs limit ->
evaluate(install_witness,s)=(None,t) -> branch_owners (memory t) q (f::fs) limit.
Proof.
intros D T nz Room Lo Cap Fields Owner Chain Owners E.
destruct (seq_done _ _ _ _ E) as (u & Link & U);destruct (seq_done _ _ _ _ U) as (v & SetT & V);
destruct (seq_done _ _ _ _ V) as (z & Choose & SetM).
assert (A:eval s (Op asm.Add [pushed_pointer;panLang.Const(n2w 0)])=Some(ValWord q)).
{ cbn [pushed_pointer eval extra.OPT_MMAP];rewrite D;change (Some(ValWord(q+n2w 0)%w)=Some(ValWord q));rewrite (proj1 WORD_ADD_0);reflexivity. }
pose proof (link_branch_owners s u _ (Var Local top_key) q top lo hi fs f limit A T Room Lo Cap Owner Chain Owners Link) as New.
pose proof (link_witness s u _ (Var Local top_key) q top lo hi fs f A T nz Room Lo Cap Fields Chain Link) as Linked.
destruct (store_keeps_bindings _ _ _ _ Link) as [L G].
destruct (assignment_state _ _ _ _ SetT) as (p & P & ->);cbn [eval] in P;rewrite L,D in P;injection P as <-.
set (entry:=set_var _ _ u) in Choose.
assert (Top:has_word entry top_key q) by (unfold has_word,entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof (select_slot entry z q f Top (proj1 (proj2 (proj2 (proj2 Linked)))) Choose) as ->.
destruct (assignment_state _ _ _ _ SetM) as (mode & _ & ->);exact New.
Qed.
End Qzaf.

Module Qzb0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz17 Qz5f Qz70 Qz6c Qz71 Qz8b Qz49 Qz63 Qz1.
Open Scope N_scope.
Import Qz8c Qz51 Qz52 Qz5e.
Local Opaque guest_table evaluate.

Import Qz97 Qz67 Qz43 Qz9b Qz89 Qz5c Qz61 Qz46 Qz3a Qz3c Qz44.

Import Qz9c Qz9d Qz4b Qza0.
Import Qz66 Qz65 Qz6f Qza1 Qza2 Qz3e Qz58 Qz1b Qz3d.
Import asm.
Import lemmas.
Import Qza5 Qz4b Qza0.
Import Parameters.
Import Qza6 Qza1.
Import Qzaa Qza8 Qzac Qz4a Qz64 Qzaf Qz9a.
Lemma scratch_record_footprint {F} key (s t:state 64 F) hp fp sp out (property:state 64 F->word 64->Prop) :
code s=guest_table -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
(forall (z u:state 64 F) q,let entry:=set_var key (ValWord q) (set_locals (locals s) z) in
w2n q+88<=dimword 64 -> evaluate(frame_init key,entry)=(Some(panSem.Return out),u) ->
out=built_record q /\ property u q /\ (forall a,outside_allocation q 88 a -> memory u a=memory entry a)) ->
evaluate(scratch_site key,s)=(Some(panSem.Return out),t) ->
exists q u,out=built_record q /\ memory t=memory u /\ property u q /\ unchanged_above s t (w2n sp).
Proof.
intros C Ptr Ord Ready E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & b & ls & rt & v & z & u & [= <-] & L & Run & Tail & ->).
rewrite C in L;destruct (guest_witness_allocation _ _ _ (dec_clock s) z v C L Run) as (sp0 & fp0 & q & S & Fp & _ & Room & -> & Mem & G).
change (FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp0)) in S;rewrite (proj2 (proj2 Ptr)) in S;injection S as <-.
change (FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp0)) in Fp;rewrite (proj1 (proj2 Ptr)) in Fp;injection Fp as <-.
destruct Ord as (_ & _ & _ & Order & _);specialize (Room Order).
destruct (Ready z u q ltac:(pose proof (w2n_lt sp);lia) Tail) as (Val & Field & Other).
exists q,u;split;[exact Val|split;[reflexivity|split;[exact Field|]]].
intros a Above;change (memory u a=memory s a);rewrite Other by (right;lia);change (memory z a=memory s a);rewrite Mem;reflexivity.
Qed.

Lemma branch_record_owner {F} (s t:state 64 F) hp fp sp top fs br arr p n out :
code s=guest_table -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
witness_chain (memory s) (w2n sp) scratchEnd top fs -> branch_owners (memory s) top fs (w2n hp) ->
w2n br+176<=w2n hp -> has_word s (strlit "br") br -> has_word s (strlit "arr") arr ->
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(scratch_site (strlit "rec2"),s)=(Some(panSem.Return out),t) ->
new_record t out hp fp sp fs top (BranchFrame 0) /\
exists q,out=built_record q /\ branch_owner (memory t) q (w2n hp) (BranchFrame 0) /\ branch_owners (memory t) top fs (w2n hp).
Proof.
intros C Ptr O Chain Owners Room B A P Narg E;split.
- exact (branch_allocation_site s t hp fp sp top fs br arr p n out C Ptr O Chain B A P Narg E).
- assert (Ready:forall (z u:state 64 F) q,let entry:=set_var (strlit "rec2") (ValWord q) (set_locals (locals s) z) in
w2n q+88<=dimword 64 -> evaluate(frame_init (strlit "rec2"),entry)=(Some(panSem.Return out),u) ->
out=built_record q /\ memory u (q+n2w 16)%w=Word br /\ (forall a,outside_allocation q 88 a -> memory u a=memory entry a)).
{ intros z u q entry Fit Run.
assert (Args:has_word entry (strlit "rec2") q /\ has_word entry (strlit "br") br /\ has_word entry (strlit "arr") arr /\ has_word entry (strlit "p") p /\ has_word entry (strlit "n") n).
{ unfold has_word,entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Args as (Q & Br & Arr & Src & Len).
destruct (initialized_branch_record entry u q br arr p n out Q Br Arr Src Len Fit Run) as (Val & _ & _ & High).
split;[exact Val|split;[exact (initialized_branch_pointer entry u q br arr p n out Q Br Arr Src Len Run)|exact High]]. }
destruct (scratch_record_footprint (strlit "rec2") s t hp fp sp out (fun u q=>memory u (q+n2w 16)%w=Word br) C Ptr O Ready E) as (q & u & Val & Mem & Node & High).
exists q;split;[exact Val|split;[exists br;rewrite Mem;auto|]].
apply (owner_high_unchanged _ _ (w2n sp) scratchEnd top fs (w2n hp) _ Chain Owners);[vm_compute;discriminate|lia|intros a [L _];exact (High a L)].
Qed.

Definition owned_record {F} (t:state 64 F) out hp fp sp fs top f :=
new_record t out hp fp sp fs top f /\
exists q,out=built_record q /\ branch_owner (memory t) q (w2n hp) f /\ branch_owners (memory t) top fs (w2n hp).

Theorem decode_branch_node {F} (s t:state 64 F) hp fp sp top fs arr p n out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
witness_chain (memory s) (w2n sp) scratchEnd top fs -> branch_owners (memory s) top fs (w2n hp) ->
has_word s (strlit "arr") arr -> has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(snd alternatives,s)=(Some(panSem.Return out),t) ->
owned_record t out (heap_next hp (n2w 176)) fp sp fs top (BranchFrame 0).
Proof.
intros M Ptr O Chain Owners A P Narg E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & br & z & u & [= <-] & L & Run & Frame & ->).
assert (D:FLOOKUP guest_table (strlit "node_new_branch")=Some([],(function_body guestFn_node_new_branch,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>set (input:=st) in * end.
assert (Al:alignment.aligned 3 hp) by exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 O)))))).
pose proof (branch_fresh input z hp _ (proj1 M) (proj1 Ptr) (proj1 (proj2 O)) Al Run) as Fresh.
destruct (fresh_node_arenas input z hp fp sp 176 _ Ptr O Fresh) as (Pt & Ot).
assert (Floor:w2n heap_limit<=w2n sp) by (change (w2n heap_limit) with scratchStart;destruct O as (_ & _ & Low & Order & _);lia).
pose proof (fresh_node_keeps_witness_chain input z hp 176 _ (w2n sp) scratchEnd top fs Fresh Floor ltac:(vm_compute;discriminate) Chain) as Live.
destruct Fresh as (-> & Room & Limit & _ & Other).
match type of Frame with evaluate(_,?st)=_=>set (entry:=st) in * end.
assert (Owners':branch_owners (memory entry) top fs (w2n(heap_next hp(n2w 176)))).
{ eapply (owner_high_unchanged (memory s) (memory entry) (w2n sp) scratchEnd top fs (w2n hp));[exact Chain|exact Owners|vm_compute;discriminate|clear -Room;lia|].
intros addr Range;apply Other;right;clear -Room Limit Floor Range;lia. }
assert (Fields:has_word entry (strlit "br") hp /\ has_word entry (strlit "arr") arr /\ has_word entry (strlit "p") p /\ has_word entry (strlit "n") n).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Fields as (B & Arr & Src & Len).
assert (C:code entry=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ Run) (proj1 M)).
exact (branch_record_owner entry u _ fp sp top fs hp arr p n out C Pt Ot Live Owners' Room B Arr Src Len Frame).
Qed.

Lemma owned_record_same {F} (s t:state 64 F) out hp fp sp fs top f :
globals t=globals s -> memory t=memory s -> owned_record s out hp fp sp fs top f ->
owned_record t out hp fp sp fs top f.
Proof. unfold owned_record,new_record,arena_pointers;intros G M;rewrite G,M;auto. Qed.

Theorem decode_list_record_or_pair {F} (s t:state 64 F) hp fp sp top fs p n out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
witness_chain (memory s) (w2n sp) scratchEnd top fs -> branch_owners (memory s) top fs (w2n hp) ->
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(list_site,s)=(Some(panSem.Return out),t) ->
owned_record t out (heap_next (heap_next hp (n2w 272)) (n2w 176)) fp sp fs top (BranchFrame 0) \/
exists entry final,slices_frame s entry hp fp sp 2 /\ mapped entry /\
has_word entry (strlit "arr") hp /\ has_word entry (strlit "p") p /\ has_word entry (strlit "n") n /\
globals t=globals final /\ memory t=memory final /\ evaluate(fst alternatives,entry)=(Some(panSem.Return out),final).
Proof.
intros M Ptr O Chain Owners P Narg E.
destruct (decode_list_dispatch s t hp fp sp out M Ptr O E) as (count & entry & final & Frame & Me & Arr & Local & G & Mem & Paths).
assert (Pe:has_word entry (strlit "p") p) by (unfold has_word;rewrite Local by discriminate;exact P).
assert (Ne:has_word entry (strlit "n") n) by (unfold has_word;rewrite Local by discriminate;exact Narg).
destruct Paths as [(-> & Pair)|(-> & Branch)].
- right;exists entry,final;split;[exact Frame|];auto 8.
- left;destruct Frame as (Size & Alloc & Ord & _ & High).
change (w2n hp+272<=w2n(heap_next hp (n2w 272))) in Size.
assert (Live:witness_chain (memory entry) (w2n sp) scratchEnd top fs).
{ eapply (witness_chain_protected _ (memory s) _ (w2n sp));[lia|vm_compute;discriminate|intros a [Bound _];exact (High a Bound)|exact Chain]. }
assert (Keep:branch_owners (memory entry) top fs (w2n(heap_next hp (n2w 272)))).
{ apply (owner_high_unchanged _ _ (w2n sp) scratchEnd top fs (w2n hp) _ Chain Owners);[vm_compute;discriminate|clear -Size;lia|intros a [Bound _];exact (High a Bound)]. }
eapply (owned_record_same final t);[exact G|exact Mem|].
exact (decode_branch_node entry final (heap_next hp (n2w 272)) fp sp top fs hp p n out Me Alloc Ord Live Keep Arr Pe Ne Branch).
Qed.
End Qzb0.

Module Qzb1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz5 Qz1 Qz17 Qz5f Qz4b Qz63 Qz9c Qza1 Qz8c Qz8b Qz97 Qza9 Qzaa.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qz3 Qzab Qz7f Qz46 Qz4d Qz4c Qza0 Qzac Qz5e.
Import Ast.
Import Parameters.
Import Qzad Qzb0 Qzaf Qz64.
Lemma extension_record_owner {F} (s t:state 64 F) hp fp sp top fs arr p n np nl flag out :
code s=guest_table -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
witness_chain (memory s) (w2n sp) scratchEnd top fs -> branch_owners (memory s) top fs (w2n hp) ->
has_word s (strlit "arr") arr -> has_word s (strlit "p") p -> has_word s (strlit "n") n ->
FLOOKUP (locals s) (strlit "cn")=Some(panSem.RStruct [ValWord np;ValWord nl;flag]) ->
evaluate(extension_arm,s)=(Some(panSem.Return out),t) -> owned_record t out hp fp sp fs top ExtensionFrame.
Proof.
intros C Ptr O Chain Owners A P Narg Cn E;apply after_mpt_guard in E;[|exact C];split.
- exact (extension_allocation_site s t hp fp sp top fs arr p n np nl flag out C Ptr O Chain A P Narg Cn E).
- assert (Ready:forall (z u:state 64 F) q,let entry:=set_var (strlit "rec") (ValWord q) (set_locals (locals s) z) in
w2n q+88<=dimword 64 -> evaluate(frame_init (strlit "rec"),entry)=(Some(panSem.Return out),u) ->
out=built_record q /\ True /\ (forall a,outside_allocation q 88 a -> memory u a=memory entry a)).
{ intros z u q entry Fit Run.
assert (R:record_ready entry u q out ExtensionFrame).
{ apply (initialized_extension_record entry u q arr p n np nl flag out);try assumption;
unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity. }
destruct R as (Val & _ & _ & High);auto. }
destruct (scratch_record_footprint _ s t hp fp sp out (fun _ _=>True) C Ptr O Ready E) as (q & u & Val & Mem & _ & High).
exists q;split;[exact Val|split;[exact I|]].
apply (owner_high_unchanged _ _ (w2n sp) scratchEnd top fs (w2n hp) _ Chain Owners);[vm_compute;discriminate|lia|intros a [Low _];apply High,Low].
Qed.

Definition decoded_leaf {F} (t:state 64 F) out hp fp sp top fs :=
exists node:word 64,out=panSem.RStruct [ValWord(n2w 0);ValWord node] /\ w2n node+64<=w2n hp /\
arena_pointers t hp fp sp /\ ordered_arenas hp fp sp /\
witness_chain (memory t) (w2n sp) scratchEnd top fs /\ branch_owners (memory t) top fs (w2n hp).
Theorem decode_pair_node {F} (s t:state 64 F) hp fp sp top fs arr p n out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
witness_chain (memory s) (w2n sp) scratchEnd top fs -> branch_owners (memory s) top fs (w2n hp) ->
has_word s (strlit "arr") arr -> has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(fst alternatives,s)=(Some(panSem.Return out),t) ->
exists next,w2n hp<=w2n next /\
(decoded_leaf t out next fp sp top fs \/ owned_record t out next fp sp fs top ExtensionFrame).
Proof.
intros M Ptr O Chain Owners A P Narg E.
destruct (decode_pair_prefix s t hp fp sp arr p n out M Ptr O A P Narg E)
as (u & final & next & path & len & flag & Mu & Pu & Ou & Rise & High & Au & Src & Size & Cn & G & Mem & Finish).
assert (Ch:witness_chain (memory u) (w2n sp) scratchEnd top fs).
{ eapply (witness_chain_protected _ (memory s) _ (w2n sp));[lia|vm_compute;discriminate|intros a [Low _];apply High,Low|exact Chain]. }
assert (Own:branch_owners (memory u) top fs (w2n next)).
{ apply (owner_high_unchanged _ _ (w2n sp) scratchEnd top fs (w2n hp) _ Chain Owners);[vm_compute;discriminate|exact Rise|intros a [Low _];apply High,Low]. }
destruct (pair_arms u final out Finish) as [Leaf|Ext].
- destruct (decode_leaf_node u final next fp sp path len flag p n out Mu Pu Ou Cn Src Size Leaf) as (Val & Room & Pt & Ot & Kept).
exists (heap_next next (n2w 64));split;[clear -Rise Room;lia|left;exists next].
split;[exact Val|split;[exact Room|split;[unfold arena_pointers;rewrite G;exact Pt|split;[exact Ot|]]]].
rewrite Mem;split.
+ eapply (witness_chain_protected _ (memory u) _ (w2n sp));[lia|vm_compute;discriminate|intros a [Low _];apply Kept,Low|exact Ch].
+ apply (owner_high_unchanged _ _ (w2n sp) scratchEnd top fs (w2n next) _ Ch Own);[vm_compute;discriminate|clear -Room;lia|intros a [Low _];apply Kept,Low].
- exists next;split;[exact Rise|right];eapply (owned_record_same final t);[exact G|exact Mem|].
exact (extension_record_owner u final next fp sp top fs arr p n path len (ValWord flag) out (proj1 Mu) Pu Ou Ch Own Au Src Size Cn Ext).
Qed.

Import alignment.
Import lemmas.
Lemma rounded_heap_interval hp (k:N) :
w2n hp+k+7<dimword 64 ->
w2n hp+k<=w2n(heap_next hp(n2w k))<=w2n hp+k+7.
Proof.
intro Fit;unfold heap_next;rewrite w2n_align;unfold word_add;rewrite !w2n_n2w.
change (w2n(n2w 7:word 64)) with 7;rewrite (N.mod_small k (dimword 64)) by lia;change (7 mod dimword 64) with 7;rewrite (N.mod_small (k+7) (dimword 64)) by lia;rewrite N.mod_small by lia;change (2^3) with 8.
pose proof (N.div_mod (w2n hp+(k+7)) 8 ltac:(discriminate)).
pose proof (N.mod_lt (w2n hp+(k+7)) 8 ltac:(discriminate));lia.
Qed.
Corollary decode_list_node {F} (s t:state 64 F) hp fp sp top fs p n out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
witness_chain (memory s) (w2n sp) scratchEnd top fs -> branch_owners (memory s) top fs (w2n hp) ->
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(list_site,s)=(Some(panSem.Return out),t) ->
exists next,w2n hp<=w2n next /\
(decoded_leaf t out next fp sp top fs \/ exists f,owned_record t out next fp sp fs top f).
Proof.
intros M Ptr O Chain Owners P Narg E.
destruct (decode_list_record_or_pair s t hp fp sp top fs p n out M Ptr O Chain Owners P Narg E)
as [Br|(u & final & Frame & Mu & A & Src & Size & G & Mem & Pair)].
- exists (heap_next (heap_next hp (n2w 272)) (n2w 176));split;[|right;exists (BranchFrame 0);exact Br].
destruct O as (_ & Heap & _);change (w2n hp<=2952790016) in Heap.
pose proof (rounded_heap_interval hp 272 ltac:(change (w2n hp+272+7<18446744073709551616);lia)) as H1.
pose proof (rounded_heap_interval (heap_next hp(n2w 272)) 176 ltac:(change (w2n(heap_next hp(n2w 272))+176+7<18446744073709551616);lia)) as H2;lia.
- destruct Frame as (Room & Pu & Ou & _ & High).
change (w2n hp+32<=w2n(heap_next hp (n2w 32))) in Room.
assert (Ch:witness_chain (memory u) (w2n sp) scratchEnd top fs).
{ eapply (witness_chain_protected _ (memory s) _ (w2n sp));[lia|vm_compute;discriminate|intros a [Low _];apply High,Low|exact Chain]. }
assert (Own:branch_owners (memory u) top fs (w2n(heap_next hp (n2w 32)))).
{ apply (owner_high_unchanged _ _ (w2n sp) scratchEnd top fs (w2n hp) _ Chain Owners);[vm_compute;discriminate|clear -Room;lia|intros a [Low _];apply High,Low]. }
destruct (decode_pair_node u final (heap_next hp (n2w 32)) fp sp top fs hp p n out Mu Pu Ou Ch Own A Src Size Pair)
as (next & Rise & [Leaf|Ext]).
+ exists next;split;[clear -Rise Room;lia|left];unfold decoded_leaf,arena_pointers in *;rewrite G,Mem;exact Leaf.
+ exists next;split;[clear -Rise Room;lia|right;exists ExtensionFrame];exact (owned_record_same final t out _ fp sp fs top ExtensionFrame G Mem Ext).
Qed.
End Qzb1.

Module Qzb2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz5 Qz1 Qz17 Qz5f Qz4b Qz63 Qz9c Qza1 Qz8c Qz8b Qz97 Qza9 Qzaa.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qz3 Qzab Qz7f Qz46 Qz4d Qz4c Qza0 Qzac Qz5e.
Import Ast.
Import Parameters.
Import Qz49 Qzb1 Qzb0 Qz68 Qzaf.
Lemma full_framed {F} : @frame_call F (strlit "rlp_decode_fully").
Proof. eapply frame_entry;[apply full_lookup|];unfold function_body;cbn [guestFn_rlp_decode_fully body];rlp_frame_effect (@item_framed F). Qed.

Definition empty_or_list (g test:exp 64) :=
Seq (If g (Seq (If test (panLang.Return (panLang.RStruct [panLang.Const(n2w 0);panLang.Const(n2w 0)])) panLang.Skip)
(panLang.Call (Some(None,None)) (strlit "mpt_fail") [panLang.Const(n2w 4)])) panLang.Skip) list_site.
Definition null_child : panSem.v 64 := panSem.RStruct [ValWord(n2w 0);ValWord(n2w 0)].
Lemma before_list {F} g test (s t:state 64 F) out :
code s=guest_table -> evaluate(empty_or_list g test,s)=(Some(panSem.Return out),t) ->
(out=null_child /\ t=empty_locals s) \/ evaluate(list_site,s)=(Some(panSem.Return out),t).
Proof.
intros C E;unfold empty_or_list in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]| | ]|];try discriminate E;destruct (negb _).
- rewrite (evaluate_eqn (Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E.
destruct (eval s test) as [[[w2]| | ]|];try discriminate E;destruct (negb _).
+ rewrite (evaluate_eqn (panLang.Return _)) in E;cbn [evaluate_body eval extra.OPT_MMAP option.OPTION_BIND] in E.
match type of E with context [if ?cond then _ else _]=>destruct cond end;[injection E as <- <-;left;split;reflexivity|discriminate E].
+ rewrite (evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E.
destruct (evaluate(panLang.Call (Some(None,None)) (strlit "mpt_fail") [panLang.Const(n2w 4)],s)) as [[r|] u] eqn:Bad;[injection E as -> ->|];exfalso;exact (mpt_fail_cannot_finish _ _ _ _ C Bad I).
- rewrite (evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E;right;exact E.
Qed.

Definition decode_step_result {F} (t:state 64 F) out hp fp sp top fs :=
(out=null_child /\ arena_pointers t hp fp sp /\ ordered_arenas hp fp sp /\
witness_chain (memory t) (w2n sp) scratchEnd top fs /\ branch_owners (memory t) top fs (w2n hp)) \/
decoded_leaf t out hp fp sp top fs \/ exists f,owned_record t out hp fp sp fs top f.

Theorem decode_step_state {F} (s t:state 64 F) hp fp sp top fs p n out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
witness_chain (memory s) (w2n sp) scratchEnd top fs -> branch_owners (memory s) top fs (w2n hp) ->
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(function_body guestFn__decode_step,s)=(Some(panSem.Return out),t) ->
exists next,w2n hp<=w2n next /\ decode_step_result t out next fp sp top fs.
Proof.
intros M Ptr O Chain Owners P Narg E;unfold function_body in E;cbn [guestFn__decode_step body] in E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (it0 & u & It & R1 & ->).
destruct (returned_decl _ _ _ _ _ _ _ R1) as (e0 & v & Ev & R2 & ->).
match type of R2 with evaluate(_,?st)=_=>set (entry:=st) in * end.
destruct (after_caught_rlp _ _ _ _ entry v _ (proj1 M) R2) as (args & block & ls & rt & val & z & Args & L & Run & Tail).
assert (Fr:framed s (set_locals ls (dec_clock entry)) hp fp sp) by
(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct (full_framed _ _ _ _ L _ _ _ _ _ _ _ Fr Run) as (Mz & Oz & Pz & Low & High).
match type of Tail with evaluate(_,?st)=_=>set (body_entry:=st) in * end.
assert (Ch:witness_chain (memory body_entry) (w2n sp) scratchEnd top fs).
{ eapply (witness_chain_protected _ (memory s) _ (w2n sp));[lia|vm_compute;discriminate|intros a [B _];apply High,B|exact Chain]. }
assert (Own:branch_owners (memory body_entry) top fs (w2n hp)).
{ apply (owner_high_unchanged _ _ (w2n sp) scratchEnd top fs (w2n hp) _ Chain Owners);[vm_compute;discriminate|lia|intros a [B _];apply High,B]. }
destruct (before_list _ _ body_entry v out (proj1 Mz) Tail) as [(Val & ->)|List].
- exists hp;split;[lia|left;auto 8].
- assert (Src:has_word body_entry (strlit "p") p /\ has_word body_entry (strlit "n") n).
{ unfold body_entry,entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct (decode_list_node body_entry v hp fp sp top fs p n out Mz Pz Oz Ch Own (proj1 Src) (proj2 Src) List) as (next & Rise & Result).
exists next;split;[exact Rise|right];exact Result.
Qed.

Corollary decode_step_call {F} args pc ls rt (s t:state 64 F) hp fp sp top fs out :
lookup_code guest_table (strlit "_decode_step") args=Some(pc,(ls,rt)) ->
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
witness_chain (memory s) (w2n sp) scratchEnd top fs -> branch_owners (memory s) top fs (w2n hp) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return out),t) ->
exists next,w2n hp<=w2n next /\ decode_step_result t out next fp sp top fs.
Proof.
assert (D:FLOOKUP guest_table (strlit "_decode_step")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_step,Comb [One;One]))) by (vm_compute;reflexivity).
intros L M P O Ch Own E;unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool eqn:B;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in B as [_ R];apply bool_decide_spec in R.
inversion R as [|? db ? rest DB R1];subst;clear R.
inversion R1 as [|? p ? rem Pshape R2];subst;clear R1.
inversion R2 as [|? n ? tail Nshape R3];subst;clear R2.
inversion R3;subst;clear R3.
destruct p as [[p]| | ],n as [[n]| | ];try discriminate Pshape;try discriminate Nshape.
eapply (decode_step_state _ _ hp fp sp top fs p n out) in E;[exact E|exact M|exact P|exact O|exact Ch|exact Own| |].
all: match goal with |- has_word _ ?key ?w => change (FLOOKUP (FEMPTY |+ (strlit "db",db) |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord n)) key=Some(ValWord w)) end;rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qzb2.

Module Qzb3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz5 Qz1 Qz17 Qz5f Qz4b Qz63 Qz9c Qza1 Qz8c Qz8b Qz97 Qza9 Qzaa.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qz3 Qzab Qz7f Qz46 Qz4d Qz4c Qza0 Qzac Qz5e.
Import Ast.
Import Parameters.
Import Qz49 Qzb1 Qzb0 Qz68 Qzaf.
Import Qzb2 Qz62 Qz61 Qz5c Qz3c Qz1b Qz60 Qzae Qz88 Qz3e Qz64.
Definition decode_arm := match snd witness_loop with If _ p _ => p | _=>panLang.Skip end.
Definition decode_tail := match decode_arm with DecCall _ _ _ _ q=>q | _=>panLang.Skip end.
Lemma enter_decode {F} (s:state 64 F) : has_word s empty_mode (n2w 1) ->
evaluate(snd witness_loop,s)=evaluate(decode_arm,s).
Proof. intro M;apply take_true;rewrite (branch_guard _ _ _ _ M);reflexivity. Qed.

Lemma child_decode_tail {F} (s t:state 64 F) child :
FLOOKUP (locals s) (strlit "d")=Some(panSem.RStruct [ValWord(n2w 0);ValWord child]) ->
evaluate(decode_tail,s)=(None,t) ->
t=set_var empty_mode (ValWord(n2w 0)) (set_var (strlit "result") (ValWord child) s).
Proof.
intros D E;unfold decode_tail,decode_arm in E.
match type of E with evaluate(?p,s)=_=>change p with (If (Cmp Equal (RField 0 (Var Local (strlit "d"))) (panLang.Const(n2w 0)))
(Seq (Assign Local (strlit "result") (RField 1 (Var Local (strlit "d")))) (Assign Local empty_mode (panLang.Const(n2w 0)))) install_witness) in E end.
rewrite take_true in E by (cbn [eval];rewrite D;reflexivity).
destruct (seq_done _ _ _ _ E) as (u & First & Second).
destruct (assignment_state _ _ _ _ First) as (v & Read & ->);cbn [eval] in Read;rewrite D in Read;injection Read as <-.
destruct (assignment_state _ _ _ _ Second) as (v & [= <-] & ->);reflexivity.
Qed.

Lemma record_decode_tail {F} (s t:state 64 F) q :
FLOOKUP (locals s) (strlit "d")=Some(built_record q) ->
evaluate(decode_tail,s)=(None,t) -> evaluate(install_witness,s)=(None,t).
Proof.
intros D E;unfold decode_tail,decode_arm in E.
match type of E with evaluate(?p,s)=_=>change p with (If (Cmp Equal (RField 0 (Var Local (strlit "d"))) (panLang.Const(n2w 0)))
(Seq (Assign Local (strlit "result") (RField 1 (Var Local (strlit "d")))) (Assign Local empty_mode (panLang.Const(n2w 0)))) install_witness) in E end.
rewrite take_false in E by (cbn [eval];rewrite D;reflexivity);exact E.
Qed.

Theorem decode_iteration_decreases {F} (s t:state 64 F) hp fp sp root fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s empty_mode (n2w 1) ->
witness_chain (memory s) (w2n sp) scratchEnd root fs -> branch_owners (memory s) root fs (w2n hp) ->
evaluate(snd witness_loop,s)=(None,t) ->
exists hp' sp' root' fs' mode,w2n hp<=w2n hp' /\
arena_pointers t hp' fp sp' /\ ordered_arenas hp' fp sp' /\ has_word t top_key root' /\
has_word t empty_mode (n2w mode) /\ witness_chain (memory t) (w2n sp') scratchEnd root' fs' /\
branch_owners (memory t) root' fs' (w2n hp') /\
((mode=2 /\ fs'<>[]) \/ pending_child t mode hp') /\
decoder_rank (w2n sp'-w2n fp) fs' mode < decoder_rank (w2n sp-w2n fp) fs 1.
Proof.
intros M Ptr O Top Mode Chain Owners E;rewrite (enter_decode s Mode) in E.
destruct (normal_bind _ _ _ _ _ _ _ E) as (args & pc & ls & rt & val & z & u & Args & L & Run & Tail & ->).
rewrite (proj1 M) in L.
destruct (decode_step_call _ _ _ _ (dec_clock s) z hp fp sp root fs val L M Ptr O Chain Owners Run) as (next & Rise & Post).
set (entry:=set_var (strlit "d") val (set_locals (locals s) z)) in *.
assert (D:FLOOKUP (locals entry) (strlit "d")=Some val) by (unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert (T:has_word entry top_key root) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
match goal with |- ?goal => assert (Child:forall child,val=panSem.RStruct [ValWord(n2w 0);ValWord child] -> w2n child+32<=w2n next ->
arena_pointers z next fp sp -> ordered_arenas next fp sp ->
witness_chain (memory z) (w2n sp) scratchEnd root fs -> branch_owners (memory z) root fs (w2n next) -> goal) end.
{ intros child Val Bound Pt Ot Ch Own;rewrite Val in D.
pose proof (child_decode_tail entry u child D Tail) as ->.
exists next,sp,root,fs,0;split;[exact Rise|split;[exact Pt|split;[exact Ot|]]].
assert (Done:forall k w,strlit "d"<>k -> has_word (set_var empty_mode (ValWord(n2w 0)) (set_var (strlit "result") (ValWord child) entry)) k w ->
has_word (leave_local s (set_var empty_mode (ValWord(n2w 0)) (set_var (strlit "result") (ValWord child) entry)) (strlit "d")) k w)
by (intros;apply leave_word;assumption).
split;[apply Done;[discriminate|unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T]|].
split;[apply Done;[discriminate|unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|split;[exact Ch|split;[exact Own|split]]].
- right;left;split;[reflexivity|exists child;split;[apply Done;[discriminate|unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity]|exact Bound]].
- unfold decoder_rank;lia. }
destruct Post as [(Val & Pt & Ot & Ch & Own)|[(child & Val & Room & Pt & Ot & Ch & Own)|(f & New & q0 & V0 & Owner & Own)]].
- apply (Child (n2w 0) Val);try assumption;change (32<=w2n next);destruct Ot as (Floor & _);change (2701131776<=w2n next) in Floor;lia.
- apply (Child child Val);try assumption;lia.
- destruct New as (q & Val & NZ & Floor & Room & Pt & Ot & Fields & Ch).
rewrite Val in V0;injection V0 as <-;rewrite Val in D.
pose proof (record_decode_tail entry u q D Tail) as Install.
assert (Lim:w2n sp<=scratchEnd) by (destruct O as (_ & _ & _ & _ & B & _);exact B).
destruct (install_witness_state entry u (ValWord(n2w 1)) q root (w2n fp) (w2n sp) scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate) Fields Ch Install)
as (Live & Top' & Mode' & Slot & G & Rank).
pose proof (install_branch_owners entry u (ValWord(n2w 1)) q root (w2n sp) scratchEnd fs f (w2n next) D T NZ Room Lim ltac:(vm_compute;discriminate) Fields Owner Ch Own Install) as Owners'.
exists next,q,q,(f::fs),2;split;[exact Rise|split;[change (arena_pointers u next fp q);unfold arena_pointers;rewrite G;exact Pt|split;[exact Ot|]]].
split;[apply leave_word;[discriminate|exact Top']|split;[apply leave_word;[discriminate|exact Mode']|split;[exact Live|split;[exact Owners'|split;[left;split;[reflexivity|discriminate]|exact Rank]]]]].
Qed.
End Qzb3.

Module Qzb4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz17 Qz5f Qz70 Qz6c Qz71 Qz8b Qz49 Qz63 Qz1.
Open Scope N_scope.
Import Qz8c Qz51 Qz52 Qz5e.
Local Opaque guest_table evaluate.

Import Qz97 Qz67 Qz43 Qz9b Qz89 Qz5c Qz61 Qz46 Qz3a Qz3c Qz44.

Import Qz1b Qz4d Qz4c Qz9a Qz9c Qz60 Qz64.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qz4b Qz99 Qz9f.
Import Qzaf Qza0 Qz98.

Lemma finished_frame_footprint {F} key (s t:state 64 F) root node prev lo :
has_word s key node -> has_word s top_key root -> memory s root=Word prev ->
w2n node+24<=lo -> lo<=w2n root ->
evaluate(finish_node_fields key,s)=(None,t) ->
has_word t top_key prev /\ unchanged_above s t lo.
Proof.
intros N T Link Room Low E;destruct (seq_done _ _ _ _ E) as (u & First & Tail).
destruct (seq_done _ _ _ _ Tail) as (v & Second & Pop).
destruct (copy_frame_field_effect key 8 48 s u node root N T First) as (L1 & _ & _ & O1).
assert (U:forall k w,has_word s k w -> has_word u k w) by (intros k w H;unfold has_word;rewrite L1;exact H).
destruct (copy_frame_field_effect key 16 56 u v node root (U _ _ N) (U _ _ T) Second) as (L2 & _ & _ & O2).
assert (High:unchanged_above s v lo).
{ intros a Bound;rewrite O2,O1;try reflexivity;intro Eq;subst a;rewrite frame_slot_offset in Bound by (pose proof (w2n_lt root);lia);lia. }
destruct (seq_done _ _ _ _ Pop) as (z & Read & Write).
assert (Tv:has_word v top_key root) by (unfold has_word;rewrite L2,L1;exact T).
assert (Saved:memory v (root+n2w 0)%w=Word prev) by (rewrite (proj1 WORD_ADD_0),High by exact Low;exact Link).
pose proof (restore_slot_state v z top_key 0 root prev Tv Saved Read) as ->.
destruct (assignment_state _ _ _ _ Write) as (value & _ & ->).
split;[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact High].
Qed.

Lemma extension_resume_footprint {F} (s t:state 64 F) hp fp sp root prev :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> memory s root=Word prev -> w2n sp<=w2n root ->
evaluate(resume_extension,s)=(None,t) ->
has_word t top_key prev /\ unchanged_above s t (w2n sp).
Proof.
intros M Ptr O Top Link Low E.
destruct (seq_done _ _ _ _ E) as (u & Guard & Rest).
pose proof (mpt_fail_guard _ _ s u (proj1 M) Guard) as ->.
destruct (normal_decl _ _ _ _ _ _ Rest) as (ck & z & Read & B & ->).
set (start:=set_var (strlit "ck") ck s) in B.
destruct (seq_done _ _ _ _ B) as (v & Guard2 & Build).
pose proof (mpt_fail_guard _ _ start v (proj1 M) Guard2) as ->.
destruct (normal_bind _ _ _ _ _ _ _ Build) as (args & pc & ls & rt & value & alloc & y & A & L & Run & Tail & ->).
assert (C:code start=guest_table) by exact (proj1 M);change (lookup_code (code start) (strlit "node_new_ext") args=Some(pc,(ls,rt))) in L;rewrite C in L.
pose proof (extension_call_fresh _ _ _ _ (dec_clock start) alloc hp fp sp value L C Ptr O Run) as Fresh.
destruct (fresh_node_arenas _ _ _ _ _ _ _ Ptr O Fresh) as (NewPtr & NewOrder).
assert (Floor:w2n heap_limit<=w2n sp).
{ change (w2n heap_limit) with scratchStart;destruct O as (_ & _ & low & ok & _);lia. }

destruct Fresh as (-> & Room & Ceiling & _ & Outside).
set (entry:=set_var (strlit "ex") (ValWord hp) (set_locals (locals start) alloc)) in Tail.
assert (Keys:has_word entry (strlit "ex") hp /\ has_word entry top_key root).
{ unfold has_word,entry,start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert (High:unchanged_above s entry (w2n sp)).
{ intros a Bound;change (memory alloc a=memory s a);rewrite Outside by (right;clear -Room Ceiling Floor Bound;lia);reflexivity. }
destruct (finished_frame_footprint (strlit "ex") entry y root hp prev (w2n sp) (proj1 Keys) (proj2 Keys)
ltac:(rewrite High by exact Low;exact Link) ltac:(clear -Room Ceiling Floor;lia) Low Tail) as (Ty & Above).
split;[apply leave_word;[discriminate|apply leave_word;[discriminate|exact Ty]]|].
intros a Bound;change (memory y a=memory s a);rewrite Above,High by exact Bound;reflexivity.
Qed.

Theorem extension_iteration_owners {F} (s t:state 64 F) hp fp sp hi root rv fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
w2n rv+32<=w2n sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (ExtensionFrame::fs) ->
branch_owners (memory s) root (ExtensionFrame::fs) (w2n hp) ->
evaluate(snd witness_loop,s)=(None,t) ->
forall prev,has_word t top_key prev ->
branch_owners (memory t) prev fs (w2n(heap_next hp (n2w 56))).
Proof.
intros M Ptr O Top R Md Safe Cap Chain Owners E prev End.
pose proof (extension_iteration_decreases s t hp fp sp hi root rv fs 0 M Ptr O Top R Md Safe Cap Chain E) as (result & _ & _ & _ & _ & _ & Room & _).
rewrite (enter_resume s root Md Top (proj1 Chain)) in E.
destruct (normal_decl _ _ _ _ _ _ E) as (hash & u & Read & Body & ->).
set (start:=set_var (strlit "hash") hash s) in Body.
destruct (seq_done _ _ _ _ Body) as (z & Update & Dispatch).
assert (Local:forall key w,key<>strlit "hash" -> has_word s key w -> has_word start key w).
{ intros key w D V;unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. }
destruct (hash_store_effect start z rv sp (Local (strlit "result") rv ltac:(discriminate) R) Safe Update) as (G & L & Above).
assert (Copy:forall i,i<88 -> memory z (root+n2w i)%w=memory s (root+n2w i)%w).
{ intros i I;apply Above;destruct Chain as (_ & Low & High & _);rewrite frame_slot_offset by lia;lia. }
assert (Words:forall key w,key<>strlit "hash" -> has_word s key w -> has_word z key w)
by (intros key w D V;unfold has_word;rewrite L;apply Local;assumption).
assert (Tz:has_word z top_key root) by (apply Words;[discriminate|exact Top]).
assert (K:memory z (root+n2w 8)%w=Word(n2w 1)).
{ rewrite Copy by lia;exact (proj1 (proj2 (proj2 (proj2 Chain)))). }
pose proof (extension_kind_dispatch z u root _ _ Tz K Dispatch) as Run.
assert (Cz:witness_chain (memory z) (w2n sp) hi root (ExtensionFrame::fs)).
{ apply (witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia.
intros a [Low _];exact (Above a Low). }
assert (Pz:arena_pointers z hp fp sp) by (unfold arena_pointers;rewrite G;exact Ptr).

destruct Chain as (_ & Low & Hi & _ & old & Link & Ch).
destruct Owners as (_ & other & Other & Own);rewrite Link in Other;injection Other as <-.
assert (Saved:memory z root=Word old) by (rewrite Above by exact Low;exact Link).
destruct (extension_resume_footprint z u hp fp sp root old (mapped_preserved _ _ _ _ Update M) Pz O Tz Saved Low Run) as (Tu & H).
assert (Prev:has_word (leave_local s u (strlit "hash")) top_key old) by (apply leave_word;[discriminate|exact Tu]).
unfold has_word in Prev,End;rewrite Prev in End;injection End as <-.
apply (owner_high_unchanged (memory s) (memory u) (w2n root+88) hi old fs (w2n hp) _ Ch Own Cap);[clear -Room;lia|].
intros a [Lw Up];rewrite H,Above by lia;reflexivity.
Qed.
End Qzb4.

Module Qzb5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz17 Qz5f Qz70 Qz6c Qz71 Qz8b Qz49 Qz63 Qz1.
Open Scope N_scope.
Import Qz8c Qz51 Qz52 Qz5e.
Local Opaque guest_table evaluate.

Import Qz97 Qz67 Qz43 Qz9b Qz89 Qz5c Qz61 Qz46 Qz3a Qz3c Qz44.

Import Qz1b Qz4d Qz4c Qz9a Qz9c Qz60 Qz64.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qz4b Qz99 Qz9f.
Import Qzaf Qza0 Qz98.

Import Qzb4.
Lemma last_value_footprint {F} (s t:state 64 F) br root prev lo ptr len tag total :
code s=guest_table -> has_word s top_key root -> memory s root=Word prev -> lo<=w2n root ->
bv_bindings s br ptr len tag total -> w2n br+176<=lo ->
evaluate(last_branch_tail,s)=(None,t) -> has_word t top_key prev /\ unchanged_above s t lo.
Proof.
intros Code Top Link Low Bind Room E.
destruct (Qz3c.normal_decl _ _ _ _ _ _ E) as (occ & z & Read & Body & ->).
set (start:=set_var occupancy_key occ s) in *.
destruct (seq_done _ _ _ _ Body) as (u & Update & Rest).
destruct (seq_done _ _ _ _ Rest) as (v & Guard & Save).
assert (Tmp:branch_value_effect s start br).
{ constructor;try reflexivity;intros k Ne;unfold start;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. }
assert (B':bv_bindings start br ptr len tag total) by (apply (value_bindings_preserved s start);assumption).
pose proof (value_prefix_sound last_value_updates guest_last_value_updates start u br ptr len tag total ltac:(pose proof (w2n_lt root);lia) B' Update) as Effect.
pose proof (value_effect_trans s start u br Tmp Effect) as [L G Other].
assert (CodeU:code u=guest_table) by (rewrite (evaluate_code_invariant _ _ _ _ Update);exact Code).
pose proof (mpt_fail_guard _ _ u v CodeU Guard) as ->.

assert (T:has_word u top_key root) by (unfold has_word;rewrite L by discriminate;exact Top).
assert (Br:has_word u branch_node_key br) by (unfold has_word;rewrite L by discriminate;exact (proj1 Bind)).
assert (LinkU:memory u root=Word prev) by (rewrite Other by lia;exact Link).
destruct (finished_frame_footprint branch_node_key u z root br prev lo Br T LinkU ltac:(lia) Low Save) as (Tz & High).
split;[apply leave_word;[discriminate|exact Tz]|intros a Bound;change (memory z a=memory s a);rewrite High,Other by lia;reflexivity].
Qed.

Lemma last_slot_footprint {F} (s t:state 64 F) hp fp sp hi br root prev fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s branch_node_key br -> has_word s top_key root -> memory s root=Word prev ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain (memory s) (w2n sp) hi root (BranchFrame 15::fs) ->
evaluate(last_slot,s)=(None,t) -> has_word t top_key prev /\ unchanged_above s t (w2n sp).
Proof.
intros M P O Br T Link Room Bound Chain E.
destruct (normal_decl _ _ _ _ _ _ E) as (arr & u & Read & B & ->).
set (start:=set_var (strlit "arr2") arr s) in *.
destruct (normal_bind _ _ _ _ _ _ _ B) as (args & pc & ls & rt & value & z & y & A & L & Run & Rest & ->).
assert (C:code start=guest_table) by exact (proj1 M);change (lookup_code (code start) (strlit "rlp_item") args=Some(pc,(ls,rt))) in L;rewrite C in L.
set (entry:=set_locals ls (dec_clock start)) in *.
destruct (returned_item_words _ _ _ _ entry z _ L C Run) as (tag & ptr & len & total & ->).
destruct (item_keeps_witness _ _ _ _ entry z hp fp sp hi root _ _ L M P O Bound Chain Run) as ((Ptrs & _ & High) & Frames).
set (after:=set_var branch_value_key (panSem.RStruct [ValWord tag;ValWord ptr;ValWord len;ValWord total]) (set_locals (locals start) z)) in *.
assert (Local:forall key w,key<>branch_value_key -> key<>strlit "arr2" -> has_word s key w -> has_word after key w).
{ intros key w D D' H;unfold after,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct (decide _);congruence. }
assert (Bind:bv_bindings after br ptr len (ValWord tag) (ValWord total)).
{ split;[exact (Local branch_node_key br ltac:(discriminate) ltac:(discriminate) Br)|unfold after;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]. }
assert (Cz:code after=guest_table) by (exact (eq_trans (evaluate_code_invariant _ _ _ _ Run) C)).
change (evaluate(last_branch_tail,after)=(None,y)) in Rest.

assert (Low:w2n sp<=w2n root) by exact (proj1 (proj2 Chain)).
assert (LinkZ:memory after root=Word prev) by (change (memory z root=Word prev);rewrite High by exact Low;exact Link).
destruct (last_value_footprint after y br root prev (w2n sp) ptr len _ _ Cz
(Local top_key root ltac:(discriminate) ltac:(discriminate) T) LinkZ Low Bind Room Rest) as (Ty & Kept).
split;[apply leave_word;[discriminate|apply leave_word;[discriminate|exact Ty]]|].
intros a A0;change (memory y a=memory s a);rewrite Kept by exact A0;apply High,A0.
Qed.
End Qzb5.

Module Qzb6.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qz5c Qz5e Qz62 Qz46 Qz4c Qz4d Qz61 Qz60.
Fixpoint slot_advance_site (p:prog 64) : option (prog 64) :=
match p with
| If (Cmp Less (Var Local name) (Const limit)) yes no=>
if bool_decide(name=strlit "i" /\ limit=n2w 16) then Some yes else
match slot_advance_site yes with Some r=>Some r|None=>slot_advance_site no end
| Seq l r|If _ l r=>match slot_advance_site l with Some q=>Some q|None=>slot_advance_site r end
| Dec _ _ _ q|DecCall _ _ _ _ q|While _ q=>slot_advance_site q
| _=>None end.
End Qzb6.

Module Qzb7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz17 Qz5f Qz70 Qz6c Qz71 Qz8b Qz49 Qz63 Qz1.
Open Scope N_scope.
Import Qz8c Qz51 Qz52 Qz5e.
Local Opaque guest_table evaluate.

Import Qz97 Qz67 Qz43 Qz9b Qz89 Qz5c Qz61 Qz46 Qz3a Qz3c Qz44.

Import Qz1b Qz4d Qz4c Qz9a Qz9c Qz60 Qz64.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qz4b Qz99 Qz9f.
Import Qzaf Qza0 Qz98.

Import Qzb4.
Import Qz7f Qz58 Qzb5 Qz89 Qz9e Qzb6.
Lemma occupancy_owners {F} (s t:state 64 F) root lo hi f fs limit guard :
has_word s top_key root -> hi<=dimword 64 -> witness_chain (memory s) lo hi root (f::fs) ->
branch_owners (memory s) root (f::fs) limit ->
evaluate(If guard (panLang.Store (increment top_key (n2w 40))
(Op Add [panLang.Load One (increment top_key (n2w 40));panLang.Const(n2w 1)])) panLang.Skip,s)=(None,t) ->
branch_owners (memory t) root (f::fs) limit.
Proof.
intros Top Bound Chain Owners Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct (eval s guard) as [[[b]| | ]|];try discriminate Run.
destruct (negb _).
- destruct (stored_value _ _ _ _ Run) as (v & Val).
destruct (addition_inputs _ _ _ _ Val) as (x & y & _ & _ & ->).
destruct (stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Top) Val Run) as (_ & _ & Other).
apply (owner_metadata_update (memory s) (memory t) lo hi root f fs limit limit 40);try assumption;try lia;auto.
- rewrite evaluate_eqn in Run;injection Run as <-;exact Owners.
Qed.

Lemma advance_cursor_owners {F} (s t:state 64 F) root lo hi slot fs limit :
slot<15 -> has_word s top_key root -> has_word s (strlit "i") (n2w slot) ->
hi<=dimword 64 -> witness_chain (memory s) lo hi root (BranchFrame slot::fs) ->
branch_owners (memory s) root (BranchFrame slot::fs) limit ->
evaluate(advance_branch,s)=(None,t) -> branch_owners (memory t) root (BranchFrame (slot+1)::fs) limit.
Proof.
intros Small Top Index Cap Chain Owners Run.
destruct (seq_done _ _ _ _ Run) as (u & Inc & Test).
destruct (assignment_state _ _ _ _ Inc) as (i & I & ->).
pose proof (increment_eval s _ _ (n2w 1) Index) as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as <-.
set (u:=set_var (strlit "i") (ValWord(n2w(slot+1))) s) in *.
rewrite evaluate_eqn in Test;cbn [evaluate_body eval] in Test.
assert (IU:has_word u (strlit "i") (n2w(slot+1))).
{ unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite IU in Test;cbn [ValWord word_cmp] in Test.
assert (Cmp:word_lt (n2w(slot+1):word 64) (n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change ((9223372036854775808<=?(slot+1) mod 18446744073709551616)=false /\
(slot+1) mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Cmp in Test.
destruct (seq_done _ _ _ _ Test) as (v & Store & Assigns).
assert (TU:has_word u top_key root).
{ unfold u,has_word,top_key;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top. }
pose proof (increment_eval u _ _ (n2w 32) TU) as Addr;unfold increment,top_key in Addr.
destruct (stored_word u v _ (Var Local (strlit "i")) _ _ Addr IU Store) as (_ & W & Other).
pose proof (updated_branch_cursor (memory u) (memory v) root lo hi slot fs Cap Small Chain W Other) as New.
destruct (store_keeps_bindings _ _ _ _ Store) as (L & G).
destruct (seq_done _ _ _ _ Assigns) as (z & S & M).
assert (IV:has_word v (strlit "i") (n2w(slot+1))) by (unfold has_word;rewrite L;exact IU).
pose proof (assign_from_word _ _ _ _ _ IV S) as ->.
destruct (assignment_state _ _ _ _ M) as (m & [= <-] & ->).
change (branch_owners (memory v) root (BranchFrame slot::fs) limit).
apply (owner_metadata_update (memory u) (memory v) lo hi root (BranchFrame slot) fs limit limit 32);try assumption;try lia;auto.
Qed.

Lemma last_cursor_owners {F} (s t:state 64 F) hp fp sp hi br root fs limit :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "i") (n2w 15) ->
has_word s branch_node_key br -> has_word s empty_mode (n2w 0) ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain (memory s) (w2n sp) hi root (BranchFrame 15::fs) ->
branch_owners (memory s) root (BranchFrame 15::fs) limit ->
evaluate(advance_branch,s)=(None,t) -> exists prev,has_word t top_key prev /\ branch_owners (memory t) prev fs limit.
Proof.
intros M P O Top Idx Br Mode Room Cap Chain Owners E.
destruct (seq_done _ _ _ _ E) as (u & Inc & Test).
destruct (assignment_state _ _ _ _ Inc) as (i & I & ->).
pose proof (increment_eval s _ _ (n2w 1) Idx) as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as <-.
set (start:=set_var (strlit "i") (ValWord(n2w 16)) s) in *.
rewrite evaluate_eqn in Test;cbn [evaluate_body eval] in Test.
assert (IU:has_word start (strlit "i") (n2w 16)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change (15+1) with 16 in Test;fold start in Test;rewrite IU in Test.
change (evaluate(last_slot,start)=(None,t)) in Test.
assert (Words:has_word start top_key root /\ has_word start branch_node_key br /\ has_word start empty_mode (n2w 0)).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption. }
destruct Words as [T [B Md]].

destruct Owners as (_ & prev & Link & Own).
destruct (last_slot_footprint start t hp fp sp hi br root prev fs M P O B T Link Room Cap Chain Test) as (Prev & High).
exists prev;split;[exact Prev|].
destruct Chain as (_ & Low & Hi & _ & other & Saved & Ch);rewrite Link in Saved;injection Saved as <-.
apply (owner_high_unchanged (memory s) (memory t) (w2n root+88) hi prev fs limit limit Ch Own Cap);[lia|].
intros a [L U];apply High;lia.
Qed.
End Qzb7.

Module Qzb8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz17 Qz5f Qz70 Qz6c Qz71 Qz8b Qz49 Qz63 Qz1.
Open Scope N_scope.
Import Qz8c Qz51 Qz52 Qz5e.
Local Opaque guest_table evaluate.

Import Qz97 Qz67 Qz43 Qz9b Qz89 Qz5c Qz61 Qz46 Qz3a Qz3c Qz44.

Import Qz1b Qz4d Qz4c Qz9a Qz9c Qz60 Qz64.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qz4b Qz99 Qz9f.
Import Qzaf Qza0 Qz98.

Import Qzb4.
Import Qz7f Qz58 Qzb5 Qz89 Qz9e Qzb6.
Import Qzb7.
Definition frames_after_cursor slot fs := if slot <? 15 then BranchFrame (slot+1)::fs else fs.
Definition owners_after_cursor {F} (s:state 64 F) slot fs limit :=
exists top,has_word s top_key top /\ branch_owners (memory s) top (frames_after_cursor slot fs) limit.

Lemma branch_updates_owners {F} (s t:state 64 F) hp fp sp hi br root rv slot fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "i") (n2w slot) -> has_word s branch_node_key br ->
has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain (memory s) (w2n sp) hi root (BranchFrame slot::fs) ->
branch_owners (memory s) root (BranchFrame slot::fs) (w2n hp) ->
evaluate(branch_updates,s)=(None,t) -> owners_after_cursor t slot fs (w2n hp).
Proof.
intros M P O Top Idx Br Rv Md Room Cap Chain Owners E.
assert (Valid:slot<16) by exact (proj1 (proj1 (proj2 (proj2 (proj2 Chain))))).
destruct (seq_done _ _ _ _ E) as (u & Child & Tail);destruct (seq_done _ _ _ _ Tail) as (v & Occ & Cursor).
destruct (stored_word s u child_address (Var Local (strlit "result")) _ _ (child_address_eval s br slot Br Idx) Rv Child) as (_ & _ & Other).
destruct (store_keeps_bindings _ _ _ _ Child) as (L & G).
assert (High:unchanged_above s u (w2n sp)).
{ intros a Bound;apply Other;intros ->;rewrite frame_slot_offset in Bound by (pose proof (w2n_lt sp);lia);lia. }
assert (Cu:witness_chain (memory u) (w2n sp) hi root (BranchFrame slot::fs)).
{ apply (witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia;intros a [B _];apply High,B. }
assert (Ou:branch_owners (memory u) root (BranchFrame slot::fs) (w2n hp)).
{ apply (owner_high_unchanged _ _ (w2n sp) hi root _ _ _ Chain Owners Cap);[lia|intros a [B _];apply High,B]. }
assert (Tu:has_word u top_key root) by (unfold has_word;rewrite L;exact Top).
pose proof (occupancy_owners u v root (w2n sp) hi _ fs (w2n hp) _ Tu Cap Cu Ou Occ) as Ov.
destruct (update_occupancy u v root (w2n sp) hi _ fs _ Tu Cap Cu Occ) as (Lv & Gv & Cv).
assert (Keep:forall key w,has_word s key w -> has_word v key w) by (intros key w V;unfold has_word;rewrite Lv,L;exact V).
unfold owners_after_cursor,frames_after_cursor;destruct (N.ltb_spec slot 15) as [Small|Last].
- exists root;split.
+ exact (proj1 (advance_witness_state v t root (w2n sp) hi slot fs 0 Small (Keep _ _ Top) (Keep _ _ Idx) Cap Cv Cursor)).
+ exact (advance_cursor_owners v t root (w2n sp) hi slot fs _ Small (Keep _ _ Top) (Keep _ _ Idx) Cap Cv Ov Cursor).
- assert (slot=15) by lia;subst slot.
apply (last_cursor_owners v t hp fp sp hi br root fs);try assumption;try (apply Keep;assumption).
+ eapply mapped_preserved;[exact Occ|eapply mapped_preserved;[exact Child|exact M]].
+ unfold arena_pointers;rewrite Gv,G;exact P.
Qed.
Lemma resume_branch_owners {F} (s t:state 64 F) hp fp sp hi br root rv slot fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
memory s (root+n2w 16)%w=Word br -> w2n br+176<=w2n sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (BranchFrame slot::fs) ->
branch_owners (memory s) root (BranchFrame slot::fs) (w2n hp) ->
evaluate(resume_branch,s)=(None,t) -> owners_after_cursor t slot fs (w2n hp).
Proof.
intros M P O Top Rv Mode Payload Room Cap Chain Owners E.
destruct (normal_decl _ _ _ _ _ _ E) as (b & u & Loaded & B & ->).
rewrite (frame_load_value _ _ _ _ _ Top Payload Loaded) in B.
set (start:=set_var (strlit "br") (ValWord br) s) in B.
destruct (normal_decl _ _ _ _ _ _ B) as (i & v & Read & Updates & ->).
assert (T:has_word start top_key root) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
pose proof (proj2 (proj2 (proj1 (proj2 (proj2 (proj2 Chain)))))) as Cursor.
rewrite (frame_load_value start root 32 _ _ T Cursor Read) in Updates.
set (entry:=set_var (strlit "i") (ValWord(n2w slot)) start) in Updates.
assert (Words:has_word entry top_key root /\ has_word entry (strlit "i") (n2w slot) /\
has_word entry branch_node_key br /\ has_word entry (strlit "result") rv /\ has_word entry empty_mode (n2w 0)).
{ unfold entry,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Words as (T' & I & Br & R & Md).

destruct (branch_updates_owners entry v hp fp sp hi br root rv slot fs M P O T' I Br R Md Room Cap Chain Owners Updates) as (endtop & End & Own).
exists endtop;split;[apply leave_word;[discriminate|apply leave_word;[discriminate|exact End]]|exact Own].
Qed.

Theorem branch_iteration_owners {F} (s t:state 64 F) hp fp sp hi br root rv slot fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
memory s (root+n2w 16)%w=Word br -> w2n br+176<=w2n sp -> w2n rv+32<=w2n sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (BranchFrame slot::fs) ->
branch_owners (memory s) root (BranchFrame slot::fs) (w2n hp) ->
evaluate(snd witness_loop,s)=(None,t) -> owners_after_cursor t slot fs (w2n hp).
Proof.
intros M Ptr O Top R Md Br Room Safe Cap Chain Owners E.
rewrite (enter_resume s root Md Top (proj1 Chain)) in E.
destruct (normal_decl _ _ _ _ _ _ E) as (hash & u & Read & Body & ->).
set (start:=set_var (strlit "hash") hash s) in Body.
destruct (seq_done _ _ _ _ Body) as (z & Update & Dispatch).
assert (Local:forall key w,key<>strlit "hash" -> has_word s key w -> has_word start key w).
{ intros key w D V;unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. }
destruct (hash_store_effect start z rv sp (Local (strlit "result") rv ltac:(discriminate) R) Safe Update) as (G & L & Above).
assert (Copy:forall i,i<88 -> memory z (root+n2w i)%w=memory s (root+n2w i)%w).
{ intros i I;apply Above;destruct Chain as (_ & Low & High & _);rewrite frame_slot_offset by lia;lia. }
assert (Words:forall key w,key<>strlit "hash" -> has_word s key w -> has_word z key w)
by (intros key w D V;unfold has_word;rewrite L;apply Local;assumption).
assert (Tz:has_word z top_key root) by (apply Words;[discriminate|exact Top]).
assert (K:memory z (root+n2w 8)%w=Word(n2w 2)).
{ rewrite Copy by lia;exact (proj1 (proj2 (proj1 (proj2 (proj2 (proj2 Chain)))))). }
pose proof (branch_kind_dispatch z u root _ _ Tz K Dispatch) as Run.
assert (Cz:witness_chain (memory z) (w2n sp) hi root (BranchFrame slot::fs)).
{ apply (witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia.
intros a [Low _];exact (Above a Low). }
assert (Pz:arena_pointers z hp fp sp) by (unfold arena_pointers;rewrite G;exact Ptr).

assert (Oz:branch_owners (memory z) root (BranchFrame slot::fs) (w2n hp)).
{ apply (owner_high_unchanged _ _ (w2n sp) hi root _ _ _ Chain Owners Cap);[lia|intros a [B _];apply Above,B]. }
destruct (resume_branch_owners z u hp fp sp hi br root rv slot fs (mapped_preserved _ _ _ _ Update M)
Pz O Tz (Words (strlit "result") rv ltac:(discriminate) R) (Words empty_mode (n2w 0) ltac:(discriminate) Md)
ltac:(rewrite Copy by lia;exact Br) Room Cap Cz Oz Run) as (endtop & End & Own).
exists endtop;split;[apply leave_word;[discriminate|exact End]|exact Own].
Qed.
End Qzb8.

Module Qzb9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz5 Qz1 Qz17 Qz5f Qz4b Qz63 Qz9c Qza1 Qz8c Qz8b Qz97 Qza9 Qzaa.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qz3 Qzab Qz7f Qz46 Qz4d Qz4c Qza0 Qzac Qz5e.
Import Ast.
Import Parameters.
Import Qz49 Qzb1 Qzb0 Qz68.
Import Qz9f Qz60 Qzb3 Qzb8 Qzb4 Qzae Qz61 Qz62 Qz5c Qzaf Qz32 Qz5d Qz1b Qz6f.
Fixpoint body_without_continue (p:prog 64) := match p with
| Seq a b | If _ a b => body_without_continue a && body_without_continue b
| Dec _ _ _ b | DecCall _ _ _ _ b => body_without_continue b
| _=>no_loop_control p || ordinary_code p end.
Lemma without_continue_sound {F} p : body_without_continue p=true ->
forall (s t:state 64 F),evaluate(p,s)<>(Some panSem.Continue,t).
Proof.
induction p;cbn [body_without_continue];intros Good st t E;
try solve [apply Bool.orb_true_iff in Good as [A|A];[exact (no_continue _ A _ _ E)|exact (ordinary_code_sound _ A _ _ _ E)]].
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct (eval st e);[|discriminate E];destruct (bool_decide _);[|discriminate E];destruct (evaluate(p,_)) as [o u] eqn:L;injection E as -> _;exact (IHp Good _ _ L).
- apply Bool.andb_true_iff in Good as [A B];destruct (evaluate(p1,st)) as [[r|] u] eqn:L;[injection E as -> ->;exact (IHp1 A _ _ L)|exact (IHp2 B _ _ E)].
- apply Bool.andb_true_iff in Good as [A B];destruct (eval st e) as [[[w]| | ]|];try discriminate E;destruct (negb _);[exact (IHp1 A _ _ E)|exact (IHp2 B _ _ E)].
- destruct (extra.OPT_MMAP _ _);[|discriminate E];destruct (lookup_code _ _ _) as [[pc [ls sh]]|];[|discriminate E].
destruct (clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[r|] u];[destruct r|];try discriminate E;destruct (_ && _)%bool;[|discriminate E].
destruct (evaluate(p,_)) as [o z] eqn:B;injection E as -> _;exact (IHp Good _ _ B).
Qed.
Lemma witness_no_continue {F} (s t:state 64 F) : evaluate(snd witness_loop,s)<>(Some panSem.Continue,t).
Proof. apply without_continue_sound;vm_compute;reflexivity. Qed.

Definition live_mode {F} (s:state 64 F) hp fs mode :=
((mode=2 /\ fs<>@nil witness_frame) \/ pending_child s mode hp).
Definition witness_configuration {F} (s:state 64 F) hp fp sp root fs mode :=
mapped s /\ arena_pointers s hp fp sp /\ ordered_arenas hp fp sp /\
has_word s top_key root /\ has_word s empty_mode (n2w mode) /\
witness_chain (memory s) (w2n sp) scratchEnd root fs /\ branch_owners (memory s) root fs (w2n hp) /\
live_mode s hp fs mode.
Definition witness_ranked {F} (s:state 64 F) rank :=
(rank=0 /\ has_word s go_key (n2w 0)) \/
exists hp fp sp root fs mode,witness_configuration s hp fp sp root fs mode /\
rank=decoder_rank (w2n sp-w2n fp) fs mode.

Lemma returning_branch_mode {F} (s t:state 64 F) hp fp sp root rv slot fs :
witness_configuration s hp fp sp root (BranchFrame slot::fs) 0 ->
has_word s (strlit "result") rv -> w2n rv+32<=w2n hp ->
evaluate(snd witness_loop,s)=(None,t) ->
exists rank,rank<decoder_rank (w2n sp-w2n fp) (BranchFrame slot::fs) 0 /\ witness_ranked t rank.
Proof.
intros (M & P & O & Top & Md & Ch & Own & _) Child Bound Run.
destruct (proj1 Own) as (br & Br & Room).
assert (Space:w2n hp<=w2n sp) by (destruct O as (_ & H & L & R & _);lia).
assert (Cap:scratchEnd<=dimword 64) by (vm_compute;discriminate).
destruct (branch_iteration_decreases s t hp fp sp scratchEnd br root rv slot fs (w2n sp-w2n fp)
M P O Top Child Md Br ltac:(lia) ltac:(lia) Cap Ch Run) as (newtop & frames & mode & T & Mode & Pt & Live & Rank & Cases).
destruct (branch_iteration_owners s t hp fp sp scratchEnd br root rv slot fs M P O Top Child Md Br ltac:(lia) ltac:(lia) Cap Ch Own Run) as (owner & H & Kept).
unfold has_word in H;rewrite T in H;injection H as <-.
exists (decoder_rank (w2n sp-w2n fp) frames mode);split;[exact Rank|right;exists hp,fp,sp,newtop,frames,mode;split;[|reflexivity]].
split;[exact (mapped_preserved _ _ _ _ Run M)|split;[exact Pt|split;[exact O|split;[exact T|split;[exact Mode|split;[exact Live|]]]]]].
unfold frames_after_cursor in Kept;destruct Cases as [(Lt & _ & -> & ->)|(-> & Result & -> & ->)].
- rewrite (proj2 (N.ltb_lt _ _) Lt) in Kept;split;[exact Kept|left;split;[reflexivity|discriminate]].
- split;[exact Kept|right;left;split;[reflexivity|exists br;split;[exact Result|lia]]].
Qed.

Lemma witness_body_progress {F} (s t:state 64 F) hp fp sp root fs mode :
witness_configuration s hp fp sp root fs mode -> evaluate(snd witness_loop,s)=(None,t) ->
exists rank,rank<decoder_rank (w2n sp-w2n fp) fs mode /\ witness_ranked t rank.
Proof.
intros Config Run;pose proof Config as (M & P & O & Top & Md & Ch & Own & Kind).
assert (Mt:mapped t) by exact (mapped_preserved _ _ _ _ Run M).
assert (Cap:scratchEnd<=dimword 64) by (vm_compute;discriminate).
destruct Kind as [(-> & Nonempty)|[(-> & child & Res & Room)| ->]].
- destruct fs as [|f fs];[contradiction|].
destruct (resolve_preserves_branch_owners s t hp fp sp scratchEnd root f fs (w2n sp-w2n fp) M P O Top Md Cap Ch Own Run)
as (next & mode & _ & Pt & Ot & T & Mode & Ct & Ow & Pending & Rank).
eexists;split;[exact Rank|right;exists next,fp,sp,root,(f::fs),mode;split;[|reflexivity]].
unfold witness_configuration;repeat first [assumption|split];right;exact Pending.
- destruct fs as [|f fs].
+ change (root=n2w 0) in Ch;subst root;rewrite (empty_witness_body s Md Top) in Run.
destruct (assignment_state _ _ _ _ Run) as (w & [= <-] & ->).
exists 0;split;[unfold decoder_rank;lia|left;split;[reflexivity|unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]].
+ destruct f as [|slot];[|exact (returning_branch_mode s t hp fp sp root child slot fs Config Res Room Run)].
assert (Safe:w2n child+32<=w2n sp) by (destruct O as (_ & H & L & R & _);lia).
destruct (extension_iteration_decreases s t hp fp sp scratchEnd root child fs (w2n sp-w2n fp)
M P O Top Res Md Safe Cap Ch Run) as (prev & T & R & Mode & Pt & Ot & Size & Ct & Rank).
pose proof (extension_iteration_owners s t hp fp sp scratchEnd root child fs M P O Top Res Md Safe Cap Ch Own Run prev T) as Kept.
eexists;split;[exact Rank|right;exists (heap_next hp (n2w 56)),fp,sp,prev,fs,0;split;[|reflexivity]].
unfold witness_configuration;repeat first [assumption|split];right;left;split;[reflexivity|exists hp;split;[exact R|lia]].
- destruct (decode_iteration_decreases s t hp fp sp root fs M P O Top Md Ch Own Run)
as (next & sp' & top & fs' & mode & _ & Pt & Ot & T & Mode & Ct & Ow & Next & Rank).
eexists;split;[exact Rank|right;exists next,fp,sp',top,fs',mode;split;[|reflexivity]].
unfold witness_configuration;repeat first [assumption|split].
Qed.

Theorem witness_scan_rank_budget {F} (s:state 64 F) rank :
witness_ranked s rank -> budget_at s witness_scan ((1+witness_iteration_ticks)*rank).
Proof.
intros Start r t Run Good;refine (ranked_while _ _ witness_ranked (1+witness_iteration_ticks) _ rank s r t Start Run Good).
intros z n v res u I Guard NZ Clock Body Nt.
destruct I as [(-> & Stopped)|(hp & fp & sp & root & frames & mode & Config & ->)].
- change (eval z (Cmp NotEqual (Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v)) in Guard.
cbn [eval] in Guard;rewrite Stopped in Guard;injection Guard as <-;contradiction.
- pose proof (witness_iteration_budget (dec_clock z) res u (proj1 Config) Body Nt) as Charge.
cbn [dec_clock set_clock clock] in Charge;split;[lia|].
destruct res as [exit|].
+ destruct exit;try (unfold decoder_rank;lia);exfalso;exact (witness_no_continue _ _ Body).
+ exact (witness_body_progress (dec_clock z) u hp fp sp root frames mode Config Body).
Qed.

Definition ordered_witness_ticks := (1+witness_iteration_ticks)*(scratchEnd-scratchStart+2).
Theorem ordered_witness_entry {F} (s:state 64 F) hp fp sp :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
after_declarations s (function_body guestFn__decode_witness_node_body) (fun u=>budget_at u witness_scan ordered_witness_ticks).
Proof.
intros M P O;cbn [function_body guestFn__decode_witness_node_body body after_declarations].
intros top [= <-] result [= <-] curp Pval curn Nval mode [= <-] slot [= <-] go [= <-].
match goal with |- budget_at ?st _ _ => set (entry:=st) end.
assert (Rank:witness_ranked entry (decoder_rank (w2n sp-w2n fp) [] 1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold witness_configuration;split;[exact M|split;[exact P|split;[exact O|]]].
assert (Keys:has_word entry top_key (n2w 0) /\ has_word entry empty_mode (n2w 1)).
{ unfold has_word,entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact (proj1 Keys)|split;[exact (proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros r t E Nt;pose proof (witness_scan_rank_budget entry _ Rank _ _ E Nt) as Price.
assert (Bound:decoder_rank (w2n sp-w2n fp) [] 1 <= scratchEnd-scratchStart+2).
{ unfold decoder_rank;cbn [chain_work];destruct O as (_ & _ & Low & Ord & High & _);lia. }
eapply N.le_trans;[exact Price|];apply N.add_le_mono_r,N.mul_le_mono_l,Bound.
Qed.
End Qzb9.

Module Qzba.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz1 Qz4a.
Open Scope N_scope.
Import Qz51 Qz52 Qz3.
Import Ast.
Import Qz93.
Import Qz94 Qz3c Qz3e Qz1b Qz3.
Import Qz95 Qz96 Qz7a Qz78 Qzb9.
Import asm.
Import panLang.
Definition erase_step := outer_step guestFn__mpt_delete_node_body.
Definition erase_tail := match erase_step with Seq _ p=>p | _=>panLang.Skip end.
Example erase_reset_site : erase_step=Seq (Assign Local (strlit "go") (Const(n2w 0))) erase_tail.
Proof. reflexivity. Qed.
Example erase_tail_progress : progress_after_reset erase_global_env (strlit "go") erase_tail=true.
Proof. vm_compute;reflexivity. Qed.
Lemma erase_step_effect {F} (s t:state 64 F) : code s=guest_table ->
evaluate(erase_step,s)=(None,t) -> halt_or_spend (strlit "go") s t.
Proof.
intros C E;rewrite erase_reset_site in E;destruct (seq_done _ _ _ _ E) as (u & Reset & Tail).
rewrite evaluate_eqn in Reset;cbn [evaluate_body eval] in Reset;destruct (is_valid_value _ _ _ _);[injection Reset as <-|discriminate Reset].
match type of Tail with evaluate(_,?st)=_=>refine (progress_after_reset_sound _ _ (@erase_globals_sound F)
erase_tail erase_tail_progress st t C _ Tail) end.
unfold inactive,has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Definition erase_credit {F} (s:state 64 F) :=
if classical_dec (inactive (strlit "go") s) then 0 else scratch_credit (globals s).
Lemma unhandled_no_continue {F} dst f args (s t:state 64 F) : evaluate(panLang.Call (Some(dst,None)) f args,s)<>(Some panSem.Continue,t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (extra.OPT_MMAP _ _);[|discriminate E];
destruct (lookup_code _ _ _) as [[pc [ls sh]]|];[|discriminate E];destruct (clock s=?0);[discriminate E|];
rewrite fix_clock_evaluate in E;destruct (evaluate(pc,_)) as [[exit|] u];[destruct exit|];try discriminate E;
destruct (negb _);[discriminate E|];destruct dst as [[k name]|];[destruct (is_valid_value _ _ _ _)|];discriminate E.
Qed.
Fixpoint no_continue_check (p:prog 64) := match p with
| Seq a b|If _ a b=>no_continue_check a && no_continue_check b
| Dec _ _ _ b|DecCall _ _ _ _ b=>no_continue_check b
| panLang.Call (Some(_,None)) _ _=>true
| _=>body_without_continue p end.
Lemma no_continue_checked {F} p : no_continue_check p=true -> forall (s t:state 64 F),evaluate(p,s)<>(Some panSem.Continue,t).
Proof.
induction p;cbn [no_continue_check];try apply without_continue_sound.
all:intros C st t E.
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval st e);[|discriminate];destruct (bool_decide _);[|discriminate];
destruct (evaluate(p,_)) as [r u] eqn:B;injection E as -> _;exact (IHp C _ _ B).
- apply Bool.andb_true_iff in C as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E;
destruct (evaluate(p1,st)) as [[r|] u] eqn:L;[injection E as -> _;exact (IHp1 A _ _ L)|exact (IHp2 B _ _ E)].
- apply Bool.andb_true_iff in C as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval st e) as [[[w]| | ]|];try discriminate E.
destruct (negb _);[exact (IHp1 A _ _ E)|exact (IHp2 B _ _ E)].
- destruct o as [[dst [h|]]|];try exact (without_continue_sound _ C _ _ E);exact (unhandled_no_continue _ _ _ _ _ E).
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (extra.OPT_MMAP _ _);[|discriminate];destruct (lookup_code _ _ _) as [[pc [ls sh]]|];[|discriminate].
destruct (clock st=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[exit|] u];[destruct exit|];try discriminate E.
destruct (_ && _)%bool;[|discriminate];destruct (evaluate(p,_)) as [o z] eqn:B;injection E as -> _;exact (IHp C _ _ B).
Qed.
Import Qz17.
Lemma erase_credit_step {F} (s:state 64 F) v r t :
mapped s -> eval s descent_guard=Some(ValWord v) -> v<>n2w 0 -> 0<clock s ->
evaluate(erase_step,dec_clock s)=(r,t) -> r<>Some TimeOut ->
match r with None|Some panSem.Continue=>erase_credit t<erase_credit s | _=>0<erase_credit s end.
Proof.
intros M G NZ Pos Run Good.
assert (Active:~inactive (strlit "go") s).
{ intro Z;unfold inactive,has_word in Z;cbn [descent_guard run_guard eval] in G;rewrite Z in G;injection G as <-;apply NZ;reflexivity. }
assert (Credit:erase_credit s=scratch_credit(globals s)) by (unfold erase_credit;destruct (classical_dec _);[contradiction|reflexivity]).
pose proof (scratch_credit_range (globals s)) as Bound.
destruct r as [exit|];[destruct exit|];rewrite Credit;try lia.
+ exfalso;exact (no_continue_checked erase_step eq_refl _ _ Run).
+
destruct (erase_step_effect (dec_clock s) t (proj1 M) Run) as [Stop|Spent];
unfold erase_credit;destruct (classical_dec _);try contradiction;cbn [dec_clock set_clock globals] in Spent || idtac;lia.
Qed.
End Qzba.

Module Qzbb.
Import Base.
Import panLang.
Import panSem.
Import Qz21 Qz1f Qz10.
Import List.
Import ListNotations.
Open Scope N_scope.

(** Fuel can fall by different amounts on different edges. A non-timeout
    execution cannot revisit the same frame index, even if an edge called
    other functions. Charge each visited index at most once. *)
Section Walk.
Context {F:Type} (charge:prog 64->N) (p:prog 64) (frame:N->state 64 F)
(size terminal edge:N).
Local Definition at_index i fuel := set_clock fuel (frame i).
Variable advance : forall i fuel r t k, i<size ->
evaluate(p,at_index i fuel)=(r,t) -> r<>Some TimeOut ->
source_work charge p (at_index i fuel)=Some k ->
k<=terminal \/ exists j fuel' h, j<size /\ fuel'<fuel /\
evaluate(p,at_index j fuel')=(r,t) /\ source_work charge p (at_index j fuel')=Some h /\ k<=edge+h.

Theorem indexed_fine_work fuel i r t k : i<size ->
evaluate(p,at_index i fuel)=(r,t) -> r<>Some TimeOut ->
source_work charge p (at_index i fuel)=Some k -> k<=terminal+edge*size.
Proof.
intros small run good work.
assert (trace:forall f x h,x<size -> evaluate(p,at_index x f)=(r,t) ->
source_work charge p (at_index x f)=Some h -> exists path:list N,List.NoDup path /\
(forall y,List.In y path -> y<size /\ exists n,n<=f /\ evaluate(p,at_index y n)=(r,t)) /\
h<=terminal+edge*N.of_nat (List.length path)).
{ induction f as [f IH] using (well_founded_induction N.lt_wf_0).
intros x h fits E W. destruct (advance x f r t h fits E good W) as [stop|(y & f' & j & ys & lt & next & grade & spent)].
- exists [];split;[constructor|split;[intros a bad;inversion bad|cbn;lia]].
- destruct (IH f' lt y j ys next grade) as (path & unique & seen & cost).
exists (x::path);split.
+ constructor;[|exact unique]. intro twice. destruct (seen x twice) as [_ (n & nf & again)].
apply good. eapply (clock_cycle p (at_index x f) n r t);[cbn;lia|exact E|exact again].
+ split.
* intros a [<-|prev];[split;[exact fits|exists f;split;[lia|exact E]]|].
destruct (seen a prev) as [asize (n & nf & visit)];split;[exact asize|exists n;split;[lia|exact visit]].
* cbn [List.length];rewrite Nat2N.inj_succ;nia. }
destruct (trace fuel i k small run work) as (path & unique & seen & cost).
set (all:=List.map N.of_nat (List.seq 0 (N.to_nat size))).
assert (incl:List.incl path all).
{ intros j J;destruct (seen _ J) as [fit _];apply List.in_map_iff;exists (N.to_nat j);split;
[apply N2Nat.id|apply List.in_seq;lia]. }
pose proof (List.NoDup_incl_length unique incl) as limit.
unfold all in limit;rewrite List.length_map,List.length_seq in limit;nia.
Qed.
End Walk.

Import words.
Import panProps.
Import Qzf Qz7b Qz17 Qz11.
Theorem indexed_while_fine {F} charge g b (frame:N->state 64 F) size price :
@fine_budget F charge b price ->
(forall i,i<size -> mapped (frame i)) ->
(forall i f r u,i<size -> 0<f ->
evaluate(b,dec_clock (set_clock f (frame i)))=(r,u) -> repeats_loop r=true ->
(exists j,j<size /\ u=set_clock (clock u) (frame j)) \/ enters_loop g u=false) ->
forall i f r t k,i<size -> evaluate(While g b,set_clock f (frame i))=(r,t) ->
r<>Some TimeOut -> source_work charge (While g b) (set_clock f (frame i))=Some k ->
k<=charge (While g b)+(charge (While g b)+price)*(size+1).
Proof.
intros cost mapped_frame edge i f r t k fit run ok work.
set (guard:=charge (While g b)).
assert (bound:k<=guard+(guard+price)+(guard+price)*size).
{ eapply (indexed_fine_work charge (While g b) frame size (guard+(guard+price)) (guard+price));
[|exact fit|exact run|exact ok|exact work].
intros x fuel out st h small E good W;unfold at_index in *.
set (s:=set_clock fuel (frame x)) in *.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold enters_loop in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[v]|xs|nm xs]|];try solve [left;injection W as <-;unfold guard;lia].
destruct (bool_decide (v=n2w 0));cbn [negb andb] in W,E;[left;injection W as <-;unfold guard;lia|].
destruct (clock s=?0) eqn:Z;[left;injection W as <-;unfold guard;lia|apply N.eqb_neq in Z].
cbn [andb negb] in W. destruct (evaluate(b,dec_clock s)) as [res u] eqn:B.
assert (nt:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct (source_work_total charge b (dec_clock s)) as [j J].
pose proof (cost (dec_clock s) _ _ _ (mapped_frame x small) B nt J) as cap.
rewrite <-source_work_unfold,J in W.
destruct (repeats_loop res) eqn:R.
2:{ left;injection W as <-;unfold guard;lia. }
assert (tail:evaluate(While g b,u)=(out,st)) by (destruct res as [res|];[destruct res|];try discriminate R;exact E).
destruct (source_work_total charge (While g b) u) as [a A];rewrite A in W;injection W as <-.
destruct (edge x fuel res u small ltac:(change (clock s<>0) in Z;change (0<clock s);lia) B R)
as [(y & ys & U)|stop].
- right;exists y,(clock u),a;pose proof (evaluate_clock _ _ _ _ B) as less.
cbn [clock dec_clock set_clock] in less;change (clock s) with fuel in less,Z.
split;[exact ys|split;[lia|split;[rewrite <-U;exact tail|split;[rewrite <-U;exact A|unfold guard;lia]]]].
- rewrite source_work_unfold in A;cbn [work_layer] in A;rewrite stop in A;injection A as <-;left;unfold guard;lia. }
unfold guard in *;nia.
Qed.
End Qzbb.

Module Qzbc.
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
Import Qz45 Qz46 Qz1 Qz48 Qz3 Qz5.
Open Scope N_scope.

Import Qz3b.
Import Qz4d Qz49 Qz3c Qz36 Qz17.
Import Qz4e Qz47 Qz35.
Import Qz4f Qz39 Qz52 Qz51.
Import Qz53 Qz32.
Import Qz54 Qz1f Qz20 Qz57.

Import Qz7b Qzc Qz10 Qz11 Qz7d Qzb Qz42 Qz41.
Definition count_extra callee (_:exp 64) (_:prog 64) :=
option_map (fun price=>(statement_steps (While count_guard count_body)+price)*dimword 64)
(normal_quote callee count_body).
Lemma count_loop_work {F} price : @fine_budget F statement_steps count_body price ->
let p:=While count_guard count_body in
@fine_budget F statement_steps p (statement_steps p+(statement_steps p+price)*dimword 64).
Proof.
intros paid p s r t k M E ok W.
eapply N.le_trans with (m:=statement_steps p+(statement_steps p+price)*(dimword 64-count_offset s));[|nia].
eapply (ranked_fine_work statement_steps _ _ (fun st j=>mapped st /\ j=dimword 64-count_offset st) price);
[|exact (conj M eq_refl)|exact E|exact ok|exact W].
intros st j v res u [S ->] G nz clk run good;split.
- intros h H;exact (paid (dec_clock st) res u h S run good H).
- pose proof (count_offset_bounded st). destruct res as [res|];[destruct res|];try lia.
all:pose proof (guest_count_advances st u v _ S G nz run ltac:(auto));
exists (dimword 64-count_offset u);pose proof (count_offset_bounded u);split;[lia|split;[exact (mapped_preserved _ _ _ _ run S)|reflexivity]].
Qed.
Lemma count_loop_checked {F} callee : @normal_env F callee ->
@loop_obligations (count_extra callee) F (function_body guestFn_rlp_list_count).
Proof.
intros env;cbn [function_body guestFn_rlp_list_count body loop_obligations];repeat split.
intros extra P;unfold count_extra in P;destruct (normal_quote callee count_body) as [price|] eqn:Q in P;[|discriminate].
injection P as <-;exact (count_loop_work price (normal_quote_sound _ env _ _ Q)).
Qed.

Import Qz58.
Lemma parser_loop_fine {F} price base limit n (s t:state 64 F) r k :
@fine_budget F statement_steps (snd validator_loop) price ->
mapped s -> parser_invariant base limit s n -> evaluate(While (fst validator_loop) (snd validator_loop),s)=(r,t) ->
r<>Some TimeOut -> source_work statement_steps (While (fst validator_loop) (snd validator_loop)) s=Some k ->
let g:=statement_steps (While (fst validator_loop) (snd validator_loop)) in k<=g+(g+price)*n.
Proof.
intros paid M inv run good W;cbv zeta.
eapply (ranked_fine_work statement_steps _ _ (fun st j=>mapped st /\ parser_invariant base limit st j) price);
[|exact (conj M inv)|exact run|exact good|exact W].
intros st j v res u [Map I] G nz fuel B ok;split.
- intros h H;exact (paid (dec_clock st) res u h Map B ok H).
- destruct I as [[Go _]|(pos & finish & top & floor & ends & R & ->)].
+ rewrite validator_guard in G;cbn [eval local_word] in G;rewrite Go in G.
change (Some(ValWord(n2w 0:word 64))=Some(ValWord v)) in G;injection G as <-;contradiction.
+ destruct res as [res|];[destruct res|];try solve [unfold live_rank,parser_rank;lia].
* exfalso;exact (falls_without_continue_sound (snd validator_loop) eq_refl _ _ B).
* destruct (live_body_descends (dec_clock st) u base limit pos finish top floor ends Map R B) as (m & lt & post).
exists m;split;[exact lt|split;[exact (mapped_preserved _ _ _ _ B Map)|exact post]].
Qed.
Lemma fine_decl_at {F} key sh e p (s t:state 64 F) r k n :
(forall v,eval s e=Some v -> forall u o h,
evaluate(p,set_var key v s)=(o,u) -> o<>Some TimeOut -> source_work statement_steps p (set_var key v s)=Some h -> h<=n) ->
evaluate(Dec key sh e p,s)=(r,t) -> r<>Some TimeOut -> source_work statement_steps (Dec key sh e p) s=Some k ->
k<=(1+operand_steps e)+n.
Proof.
intros step E ok W;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s e) as [v|] eqn:V;[destruct (bool_decide _)|];try solve [injection W as <-;cbn [statement_steps];lia].
destruct (source_work_total statement_steps p (set_var key v s)) as [h H].
rewrite <-source_work_unfold in W;change (prefix_grade (statement_steps (Dec key sh e p)) (source_work statement_steps p (set_var key v s))=Some k) in W;rewrite H in W;destruct (evaluate(p,set_locals (locals s |+ (key,v)) s)) as [res u] eqn:B.
injection E as <- _;pose proof (step v eq_refl _ _ _ B ok H);injection W as <-;apply N.add_le_mono_l;assumption.
all: injection W as <-;change ((1+operand_steps e)+0<=(1+operand_steps e)+n);apply N.add_le_mono_l;lia.
Qed.

Definition parser_fine_cap price := 17+(4+price)*(1+2*loop_source_limit).
Lemma parser_entry_fine {F} price : @fine_budget F statement_steps (snd validator_loop) price ->
@fine_budget F statement_steps (function_body guestFn__rlp_validate_items_body) (parser_fine_cap price).
Proof.
intros paid s r t k M E nt W;rewrite validator_entry_shape in E,W.
unfold parser_fine_cap.
replace (17+(4+price)*(1+2*loop_source_limit)) with ((1+operand_steps (Const(n2w 0):exp 64))+((1+operand_steps (local_word "p"))+
((1+operand_steps (Op Add [local_word "p";local_word "len"]))+
((1+operand_steps (Const(n2w 1):exp 64))+(7+(4+price)*(1+2*loop_source_limit)))))) by (change (2+(2+(4+(2+(7+(4+price)*(1+2*loop_source_limit)))))=17+(4+price)*(1+2*loop_source_limit));lia).
eapply fine_decl_at;[|exact E|exact nt|exact W];intros top T u o h U good H;injection T as <-.
refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ U good H);intros pos P v r' j V good' J.
refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ V good' J);intros finish End y ry z Y gy Z.
destruct (addition_inputs _ _ _ _ End) as (base & len & Base & Len & ->).
cbn [local_word eval set_var set_locals locals] in P,Base;rewrite !FLOOKUP_UPDATE in P,Base.
change (FLOOKUP (locals s) (strlit "p")=Some pos) in P.
change (FLOOKUP (locals s) (strlit "p")=Some(ValWord base)) in Base;rewrite Base in P;injection P as <-.
refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ Y gy Z);intros go Go endst out total Run ok Work;injection Go as <-.
match type of Run with evaluate(_,?st)=_ => set (entry:=st) in * end.
set (limit:=cursor_offset base (base+len)%w).
assert (off:cursor_offset base base=0) by (unfold cursor_offset;rewrite WORD_SUB_REFL;reflexivity).
assert (ranked:parser_invariant base limit entry (live_rank base limit base [])).
{ right;exists base,(base+len)%w,(n2w 0),0,([]:list (word 64));split;[|reflexivity].
unfold running_parser,has_word;cbn [entry set_locals set_var locals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
rewrite off;split;[lia|split;[split;[reflexivity|unfold limit;lia]|contradiction]]. }
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
rewrite source_work_unfold in Work;cbn [work_layer] in Work.
set (loop:=While (fst validator_loop) (snd validator_loop)) in *.
destruct (evaluate(loop,entry)) as [res mid] eqn:L.
assert (ng:res<>Some TimeOut) by (intros ->;injection Run as <- _;contradiction).
destruct (source_work_total statement_steps loop entry) as [q Q].
pose proof (parser_loop_fine price base limit _ entry mid res q paid M ranked L ng Q) as bound.
change (q<=4+(4+price)*live_rank base limit base []) in bound.
assert (upper:live_rank base limit base []<=1+2*loop_source_limit).
{ unfold live_rank,parser_rank;rewrite off;unfold limit,cursor_offset,loop_source_limit.
pose proof (w2n_lt ((base+len)-base)%w) as lt;change (w2n ((base+len)-base)%w<18446744073709551616) in lt;cbn [List.length];lia. }
rewrite source_work_unfold in Q;unfold loop at 1 in Q;cbn [work_layer] in Q;fold loop in Q;rewrite Q in Work;destruct res;injection Work as <-;
change (1+q<=7+(4+price)*(1+2*loop_source_limit)) || change (1+(q+2)<=7+(4+price)*(1+2*loop_source_limit));nia.
Qed.
End Qzbc.

Module Qzbd.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qz90 Qz91 Qz8f Qzc Qz10 Qzb Qz5 Qz17 Qz1.
Open Scope N_scope.
Import Qz3 Qz7d Qz7c Qz24 Qz1f Qz7b Qz92.


Import Qz50 Qz3e Qz3c Qz58 Qz2a Qz1b Qz27 Qz2b Qzba Qz18 Qzbb.

Import asm.
Import panProps.
Definition trie_loop := match function_body guestFn_trie_walk with
| Dec _ _ _ (Seq (While g b) _) =>(g,b)|_=>(panLang.Const (n2w 0),panLang.Skip) end.
Definition walk_body := snd trie_loop.
Definition walk_guard := fst trie_loop.
Definition walk_node:=strlit "node".
Definition walk_pos:=strlit "pos".
Definition walk_reads f:=bool_decide(f=strlit "memeq") || bool_decide(f=strlit "mpt_fail").
Local Opaque guest_table.
Lemma obs_decl {F} f args body ret :
FLOOKUP guest_table f=Some(args,(body,ret)) ->
@Qz50.preserves_observation F _ (fun x=>x) body ->
@Qz50.observed_call F _ (fun x=>x) f.
Proof.
intros D H vs p ls sh L. unfold lookup_code in L. rewrite D in L.
destruct (_ && _)%bool;[|discriminate L]. injection L as <- _ _. exact H.
Qed.
Lemma no_observed_calls {F} : @Qz50.observed_env F _ (fun x=>x) (fun _=>false).
Proof. intros name bad;discriminate bad. Qed.
Lemma walk_read_env {F} : @Qz50.observed_env F _ (fun s=>s) walk_reads.
Proof.
intros f allow;unfold walk_reads in allow;apply Bool.orb_true_iff in allow.
destruct allow as [M|M];apply bool_decide_spec in M;subst f.
- eapply obs_decl;[exact memeq_decl|]. exact (@Qz50.read_only_observation F _ (fun x=>x) (fun _=>false) no_observed_calls memeq eq_refl).
- assert (D:FLOOKUP guest_table (strlit "mpt_fail")=Some ([(strlit "code",One)],(function_body guestFn_mpt_fail,One))) by (vm_compute;reflexivity).
eapply obs_decl;[exact D|]. exact (@Qz50.read_only_observation F _ (fun x=>x) (fun _=>false) no_observed_calls (function_body guestFn_mpt_fail) eq_refl).
Qed.
Lemma walk_frame {F} (s t:state 64 F) r :
code s=guest_table -> evaluate(walk_body,s)=(r,t) -> state_frame t=state_frame s.
Proof. exact (Qz50.read_only_observation (fun x=>x) walk_reads walk_read_env walk_body eq_refl s t r). Qed.
Lemma walk_other {F} name (s t:state 64 F) :
name<>walk_node -> name<>walk_pos -> evaluate(walk_body,s)=(None,t) ->
FLOOKUP (locals t) name=FLOOKUP (locals s) name.
Proof.
intros N P E. assert (checked:framed name walk_body=true).
{ cbn [walk_body snd trie_loop function_body guestFn_trie_walk body framed].
unfold walk_node in N;unfold walk_pos in P.
destruct (bool_decide (name=strlit "node")) eqn:A;[apply bool_decide_spec in A;contradiction|].
destruct (bool_decide (name=strlit "pos")) eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]. }
exact (framed_sound _ _ checked s t None E Logic.I).
Qed.

Definition word_local {F} key (st:state 64 F) := exists w,has_word st key w.
Fixpoint keeps_word key (p:prog 64) : bool := if framed key p then true else
match p with
| Assign Local dst (Op Add [_;_])=>bool_decide (dst=key)
| Dec dst _ _ b|DecCall dst _ _ _ b=>if bool_decide(dst=key) then true else keeps_word key b
| Seq a b|If _ a b=>keeps_word key a && keeps_word key b
| _=>false end.
Lemma word_res {F} key dst (s u:state 64 F) : word_local key s ->
(key<>dst -> word_local key u) -> word_local key (leave_local s u dst).
Proof.
intros [w W] U;destruct (decide(key=dst)) as [->|D].
- exists w;unfold has_word,leave_local;cbn [set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct (decide _);congruence.
- destruct (U D) as [v V];exists v;unfold has_word,leave_local;cbn [set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct (decide _);congruence.
Qed.
Lemma word_enter {F} key dst v (s:state 64 F) : key<>dst -> word_local key s -> word_local key (set_var dst v s).
Proof. intros D [w W];exists w;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. Qed.
Lemma keeps_word_sound {F} key : forall p,keeps_word key p=true -> forall (s t:state 64 F),
word_local key s -> evaluate(p,s)=(None,t) -> word_local key t.
Proof.
induction p;intros C st u V E;cbn -[framed] in C;
match type of C with context [if framed key ?p then _ else _]=>destruct (framed key p) eqn:Fm in C end;
try solve [destruct V as [w W];exists w;unfold has_word;rewrite (framed_sound _ _ Fm st u None E Logic.I);exact W|discriminate C].
- destruct (normal_decl _ _ _ _ _ _ E) as (v & mid & val & run & ->).
apply word_res;[exact V|];intro D;destruct (bool_decide _) eqn:A in C;[apply bool_decide_spec in A;congruence|].
exact (IHp C _ _ (word_enter _ _ _ _ D V) run).
- destruct v;[|discriminate C];destruct e;try discriminate C;match goal with op:asm.binop |- _=>destruct op end;try discriminate C.
destruct l as [|a [|b [|c tl]]];try discriminate C.
apply bool_decide_spec in C;subst. destruct (local_assignment _ _ _ _ E) as (value & A & U).
destruct (addition_inputs _ _ _ _ A) as (x & y & _ & _ & ->).
exists (x+y)%w;unfold has_word;rewrite U,FLOOKUP_UPDATE;destruct (decide _);congruence.
- apply Bool.andb_true_iff in C as [A B];destruct (seq_done _ _ _ _ E) as (mid & left & right).
exact (IHp2 B _ _ (IHp1 A _ _ V left) right).
- apply Bool.andb_true_iff in C as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval st e) as [[[w]|fs|nm fs]|];try discriminate E;destruct (negb _);[exact (IHp1 A _ _ V E)|exact (IHp2 B _ _ V E)].
- destruct (normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & val & z & mid & args & L & call & run & ->).
apply word_res;[exact V|];intro D;destruct (bool_decide _) eqn:A in C;[apply bool_decide_spec in A;congruence|].
exact (IHp C _ _ (word_enter _ _ _ (set_locals (locals st) z) D V) run).
Qed.

Import Qzf Qz11.
Definition lookup_frame {F} (s:state 64 F) i :=
assign_pair walk_node walk_pos (ValWord(n2w (i/dimword 64))) (ValWord(n2w (i mod dimword 64))) s.
Lemma lookup_frame_pair {F} (s:state 64 F) pos node :
lookup_frame s (word_pair pos node)=assign_pair walk_node walk_pos (ValWord pos) (ValWord node) s.
Proof. unfold lookup_frame;rewrite pair_high,pair_low;reflexivity. Qed.
Lemma walk_frame_rebuild {F} (s u:state 64 F) pos node :
state_frame u=state_frame s ->
(forall x,x<>walk_node -> x<>walk_pos -> FLOOKUP (locals u) x=FLOOKUP (locals s) x) ->
has_word u walk_pos pos -> has_word u walk_node node ->
u=set_clock (clock u) (lookup_frame s (word_pair pos node)).
Proof.
intros frame other P N;rewrite lookup_frame_pair.
assert (loc:locals u=locals (assign_pair walk_node walk_pos (ValWord pos) (ValWord node) s)).
{ apply fmap_eq_flookup;intro x;cbn [assign_pair set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
destruct (decide _) as [eq|D];[subst x;exact N|]. destruct (decide _) as [eq|D'];[subst x;exact P|apply other;congruence]. }
destruct s,u;cbn [state_frame set_clock set_locals] in frame;injection frame;intros;subst;cbn [panSem.locals assign_pair set_var set_locals] in loc;subst;reflexivity.
Qed.
Lemma lookup_pos {F} (s:state 64 F) i : has_word (lookup_frame s i) walk_pos (n2w (i/dimword 64)).
Proof. unfold has_word,lookup_frame,assign_pair;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. Qed.
Lemma missing_node_guard {F} (s:state 64 F) :
(forall w,~has_word s walk_node w) -> enters_loop walk_guard s=false.
Proof.
intro bad;unfold enters_loop;change walk_guard with (Cmp NotEqual (Var Local walk_node) (panLang.Const(n2w 0)):exp 64).
cbn [eval];destruct (FLOOKUP (locals s) walk_node) as [[[w]|fs|nm fs]|] eqn:L;try reflexivity.
exfalso;exact (bad w L).
Qed.
Lemma while_catches_continue {F} g b (s t:state 64 F) : evaluate(While g b,s)<>(Some panSem.Continue,t).
Proof.
remember (clock s) as n eqn:C;revert s C;induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros s C E;subst n;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]|fs|nm fs]|];try discriminate E;destruct (negb _);[|discriminate E].
destruct (clock s=?0) eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct (evaluate(b,dec_clock s)) as [[r|] u] eqn:B;[destruct r|];try discriminate E.
all:pose proof (evaluate_clock _ _ _ _ B) as less;cbn [clock dec_clock set_clock] in less;exact (IH (clock u) ltac:(lia) u eq_refl E).
Qed.
Lemma read_exit_control {F} allow p : Qz50.read_only allow p=true -> forall (s t:state 64 F),evaluate(p,s)<>(Some panSem.Continue,t).
Proof.
induction p;cbn [Qz50.read_only];intros C st u E;try discriminate C;
try solve [exact (no_continue_checked _ eq_refl st u E)].
all:pose proof E as orig;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- discriminate E.
- destruct (eval st e);[|discriminate E];destruct (bool_decide _);[|discriminate E];destruct (evaluate(p,_)) as [r t] eqn:B;injection E as -> _;exact (IHp C _ _ B).
- destruct v;[|discriminate C];destruct (eval st e);[destruct (is_valid_value _ _ _ _)|];discriminate E.
- apply Bool.andb_true_iff in C as [A B];destruct (evaluate(p1,st)) as [[r|] t] eqn:R;[injection E as -> _;exact (IHp1 A _ _ R)|exact (IHp2 B _ _ E)].
- apply Bool.andb_true_iff in C as [A B];destruct (eval st e) as [[[w]|fs|nm fs]|];try discriminate E;destruct (negb _);[exact (IHp1 A _ _ E)|exact (IHp2 B _ _ E)].
- exact (while_catches_continue _ _ _ _ orig).
- destruct o as [[[dst|] [h|]]|];try discriminate C;exact (unhandled_no_continue _ _ _ _ _ orig).
- destruct (extra.OPT_MMAP _ _);[|discriminate E];destruct (lookup_code _ _ _) as [[pc [ls sh]]|];[|discriminate E].
destruct (clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E;destruct (evaluate(pc,_)) as [[r|] t];[destruct r|];try discriminate E;
destruct (andb _ _) in E;[|discriminate E];destruct (evaluate(p,_)) as [r t'] eqn:R;injection E as -> _;apply Bool.andb_true_iff in C as [_ C];exact (IHp C _ _ R).
- destruct (FLOOKUP _ _),(eval st e);try discriminate E;destruct (andb _ _);discriminate E.
- destruct (eval st e);[destruct (_<=?_)|];discriminate E.
Qed.
Lemma lookup_loop_fine {F} price : @fine_budget F statement_steps walk_body price ->
forall (s t:state 64 F) r k, mapped s -> word_local walk_pos s ->
evaluate(While walk_guard walk_body,s)=(r,t) -> r<>Some TimeOut ->
source_work statement_steps (While walk_guard walk_body) s=Some k ->
k<=4+(4+price)*(pair_size+1).
Proof.
intros paid s t r k M [pos P] E ok W.
destruct (FLOOKUP (locals s) walk_node) as [[[node]|fs|nm fs]|] eqn:N.
2-4:assert (off:enters_loop walk_guard s=false) by (apply missing_node_guard;unfold has_word;intros w H;rewrite N in H;discriminate H);
rewrite source_work_unfold in W;cbn [work_layer] in W;rewrite off in W;injection W as <-;change (4+0<=4+(4+price)*(pair_size+1));nia.
assert (init:s=set_clock (clock s) (lookup_frame s (word_pair pos node))) by
(apply walk_frame_rebuild;[reflexivity|intros;reflexivity|exact P|exact N]).
change 4 with (statement_steps (While walk_guard walk_body)).
eapply (indexed_while_fine statement_steps walk_guard walk_body (lookup_frame s) pair_size price paid).
- intros;exact M.
- intros i fuel res u small positive run repeats.
set (st:=dec_clock (set_clock fuel (lookup_frame s i))) in *.
destruct res as [res|];[destruct res|];try discriminate repeats.
{ exfalso;exact (read_exit_control walk_reads walk_body eq_refl st u run). }
destruct (keeps_word_sound walk_pos walk_body eq_refl st u (ex_intro _ _ (lookup_pos s i)) run) as [nextpos NP].
destruct (FLOOKUP (locals u) walk_node) as [[[nextnode]|fs|nm fs]|] eqn:NN.
2-4:right;apply missing_node_guard;unfold has_word;intros w H;rewrite NN in H;discriminate H.
left;exists (word_pair nextpos nextnode);split;[apply pair_range|].
apply walk_frame_rebuild;[exact (walk_frame st u None (proj1 M) run)| |exact NP|exact NN].
intros x n p;rewrite (walk_other x st u n p run).
unfold st,lookup_frame,assign_pair;cbn [dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct (decide _);congruence.
- exact (pair_range pos node).
- rewrite <-init;exact E.
- exact ok.
- rewrite <-init;exact W.
Qed.

Import Qzbc.
Definition lookup_work_cap price := 12+(4+price)*(pair_size+1).
Definition lookup_result : exp 64 := panLang.RStruct [panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)].
Lemma fine_then_return {F} p e (s t:state 64 F) r k n :
(forall o u h,evaluate(p,s)=(o,u) -> o<>Some TimeOut -> source_work statement_steps p s=Some h -> h<=n) ->
evaluate(Seq p (panLang.Return e),s)=(r,t) -> r<>Some TimeOut ->
source_work statement_steps (Seq p (panLang.Return e)) s=Some k -> k<=1+n+(1+operand_steps e).
Proof.
intros bound E ok W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite source_work_unfold in W;cbn [work_layer] in W.
destruct (source_work_total statement_steps p s) as [h H];rewrite <-source_work_unfold,H in W.
destruct (evaluate(p,s)) as [[res|] u] eqn:B.
- injection E as <- _;pose proof (bound _ _ h eq_refl ok H);injection W as <-;change (1+h<=1+n+(1+operand_steps e));lia.
- pose proof (bound _ _ h eq_refl ltac:(discriminate) H);injection W as <-.
change (1+(h+(1+operand_steps e+0))<=1+n+(1+operand_steps e));lia.
Qed.
Theorem trie_lookup_fine {F} price : @fine_budget F statement_steps walk_body price ->
@fine_budget F statement_steps (function_body guestFn_trie_walk) (lookup_work_cap price).
Proof.
intros paid s r t k M E good W.
change (function_body guestFn_trie_walk) with (Dec walk_pos One (panLang.Const(n2w 0))
(Seq (While walk_guard walk_body) (panLang.Return lookup_result))) in E,W.
unfold lookup_work_cap;replace (12+(4+price)*(pair_size+1)) with
((1+operand_steps (panLang.Const(n2w 0):exp 64))+(1+(4+(4+price)*(pair_size+1))+(1+operand_steps lookup_result)))
by (change (2+(1+(4+(4+price)*(pair_size+1))+5)=12+(4+price)*(pair_size+1));lia).
eapply fine_decl_at;[|exact E|exact good|exact W];intros v V u o h B ok H;injection V as <-.
eapply fine_then_return;[|exact B|exact ok|exact H].
intros res mid j run nt J;eapply (lookup_loop_fine price paid (set_var walk_pos (ValWord(n2w 0)) s) mid res j);[exact M| |exact run|exact nt|exact J].
exists (n2w 0);unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qzbd.

Module Qzbe.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qzb Qz1 Qz2 Qz31 Qz6 Qz33 Qz8e Qz7b Qz17 Qz7d Qz10 Qzc Qz7c.
Open Scope N_scope.

Lemma terminating_unit_work {F} project key guard body limit price
(next:forall w:word 64,project w<limit -> project (w+n2w 1)%w=project w+1)
(taken:forall (s:state 64 F) v,eval s guard=Some(ValWord v) -> v<>n2w 0 ->
exists w,has_word s key w /\ project w<limit)
(stride:nested_stride key body=Some 1)
(cost:@fine_budget F statement_steps body price) :
let p:=While guard body in @fine_budget F statement_steps p (statement_steps p+(statement_steps p+price)*limit).
Proof.
intros p s r t k M E good W.
set (rank:=fun st:state 64 F=>limit-ordered_index project st key).
eapply N.le_trans with (m:=statement_steps p+(statement_steps p+price)*rank s);[|unfold rank;nia].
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
Lemma terminating_iteration_price {F} g body b extra :
iteration_price statement_steps g body b=Some extra -> @fine_budget F statement_steps body b ->
@fine_budget F statement_steps (While g body) (statement_steps (While g body)+extra).
Proof.
intros Q B. destruct g;try discriminate Q;destruct c;try discriminate Q;destruct g1;try discriminate Q;destruct v;try discriminate Q.
all:cbn [iteration_price] in Q;match type of Q with context [?l <? ?u]=>destruct (N.ltb_spec l u) as [safe|] end;[|discriminate Q];
destruct (nested_stride _ _) as [[|[x|x|]]|] eqn:S;try discriminate Q;injection Q as <-.
- eapply (terminating_unit_work w2n);[| |exact S|exact B].
+ intros;unfold word_add;rewrite !w2n_n2w;change (1 mod dimword 64) with 1;rewrite N.mod_small;lia.
+ intros st v G nz;destruct (lower_true _ _ _ _ G nz) as (w & upper & word & U & L).
exists w;split;[exact word|pose proof (literal_limit_sound _ _ _ U);lia].
- eapply (terminating_unit_work signed_index);[| |exact S|exact B].
+ intros;apply (signed_index_step _ 1 (signed_limit g2));lia.
+ intros;eapply signed_guard_taken;eassumption.
Qed.

Fixpoint counted_loop_extra callee depth (g:exp 64) (b:prog 64) : option N :=
match depth with O=>loop_extra_price statement_steps g b
| S d=>match normal_quote_using (counted_loop_extra callee d) callee b with
|Some price=>iteration_price statement_steps g b price|None=>None end end.
Definition counted_quote callee depth := normal_quote_using (counted_loop_extra callee depth) callee.
Lemma counted_quote_sound {F} callee d : @normal_env F callee -> forall p n,
counted_quote callee d p=Some n -> @fine_budget F statement_steps p n.
Proof.
intros env;induction d as [|d IH].
- exact (normal_quote_sound _ env).
- intros p n;apply normal_quote_using_sound;[exact env|].
revert p;fix rec 1;intro p;destruct p;cbn [loop_obligations];try exact Logic.I;try solve [split;apply rec|apply rec].
+ intros extra E;cbn [counted_loop_extra] in E.
destruct (normal_quote_using _ _ p) as [price|] eqn:P in E;[|discriminate].
exact (terminating_iteration_price _ _ _ _ E (IH p price P)).
+ destruct o as [[dst [[tag [key h]]|]]|];try exact Logic.I;apply rec.
Qed.
End Qzbe.

Module Qzbf.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz10 Qz11 Qzc Qzb Qz3 Qz5 Qz17 Qz7b Qz7c.
Open Scope N_scope.

Import Qzf Qz7d Qz1f.
Definition shallow_quote := normal_quote_using (fun _ _=>Some 0).
Definition affine_work {F} rate p base :=
forall (s:state 64 F) r t k,mapped s -> evaluate(p,s)=(r,t) -> r<>Some TimeOut ->
source_work statement_steps p s=Some k -> k<=base+rate*(clock s-clock t).

(** Each taken iteration pays for one guard and the straight-line portion of
    its body. Nested iterations use their own ticks from the same execution. *)
Lemma affine_while {F} rate g body base :
@affine_work F rate body base -> statement_steps (While g body)+base<=rate ->
@affine_work F rate (While g body) (statement_steps (While g body)).
Proof.
intros body_bound fits s. remember (clock s) as fuel eqn:C;revert s C.
induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s C r t k M E good W;subst fuel. rewrite source_work_unfold in W;cbn [work_layer] in W;unfold enters_loop in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[v]|fs|nm fs]|] eqn:G;try solve [injection W as <-;nia].
destruct (bool_decide (v=n2w 0));cbn [negb andb] in E,W;[injection W as <-;nia|].
destruct (clock s=?0) eqn:Z;[injection W as <-;nia|apply N.eqb_neq in Z].
cbn [negb andb] in W;destruct (evaluate(body,dec_clock s)) as [res u] eqn:B.
assert (nt:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct (source_work_total statement_steps body (dec_clock s)) as [j J].
pose proof (body_bound (dec_clock s) res u j M B nt J) as bound.
pose proof (evaluate_clock _ _ _ _ B) as dec;cbn [clock set_clock dec_clock] in bound,dec.
rewrite <-source_work_unfold,J in W.
destruct res as [res|];[destruct res|];cbn [repeats_loop] in W;
try solve [injection E as _ <-;injection W as <-;nia].
all:destruct (source_work_total statement_steps (While g body) u) as [h H];
pose proof (IH (clock u) ltac:(lia) u eq_refl _ _ h (mapped_preserved _ _ _ _ B M) E good H);
pose proof (evaluate_clock _ _ _ _ E);rewrite H in W;injection W as <-;nia.
Qed.

Fixpoint rate_checks (rate:N) (callee:mlstring->option N) (p:prog 64) : bool :=
match p with
| Seq a b|If _ a b=> rate_checks rate callee a && rate_checks rate callee b
| Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call (Some(_,Some(_,(_,b)))) _ _=>rate_checks rate callee b
| While _ b=>match shallow_quote callee b with Some n=>(statement_steps p+n<=?rate) && rate_checks rate callee b|None=>false end
| _=>true end.
Local Opaque guest_table evaluate source_work.
Lemma shallow_quote_sound {F} rate callee : @normal_env F callee -> forall p n,
rate_checks rate callee p=true -> shallow_quote callee p=Some n -> @affine_work F rate p n.
Proof.
intros prices;fix IH 1;intros p n checked Q s r t k M E good W.
pose proof W as full. rewrite source_work_unfold in W. destruct p;cbn [shallow_quote normal_quote_using] in Q;cbn [rate_checks] in checked;cbn [work_layer] in W;
try solve [rewrite Q in W;injection W as <-;nia].
all:pose proof E as original;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct (shallow_quote callee p) as [a|] eqn:A;[|discriminate Q]. injection Q as <-.
destruct (eval s e) as [v|];[destruct (bool_decide _)|];try solve [injection W as <-;nia].
rewrite <-source_work_unfold in W. match type of W with context [source_work _ _ ?entry] =>
destruct (source_work_total statement_steps p entry) as [j J];rewrite J in W;
destruct (evaluate(p,entry)) as [z u] eqn:B; injection E as <- <-;
pose proof (IH _ _ checked A entry _ _ j M B good J) end. injection W as <-;cbn [clock set_var set_locals upd_locals] in *;lia.
- apply Bool.andb_true_iff in checked as [left right]. destruct (shallow_quote callee p1) as [a|] eqn:A,(shallow_quote callee p2) as [b|] eqn:B;try discriminate Q.
injection Q as <-. destruct (evaluate (p1,s)) as [[z|] u] eqn:L;rewrite <-?source_work_unfold in W;
destruct (source_work_total statement_steps p1 s) as [j J];rewrite J in W.
+ injection E as <- <-;pose proof (IH _ _ left A s _ _ _ M L good J);injection W as <-;change (1+j<=1+(a+b)+rate*(clock s-clock u));lia.
+ destruct (source_work_total statement_steps p2 u) as [h H];rewrite H in W.
pose proof (IH _ _ left A s _ _ _ M L ltac:(discriminate) J).
pose proof (IH _ _ right B u _ _ _ (mapped_preserved _ _ _ _ L M) E good H).
injection W as <-;change (1+(j+h)<=1+(a+b)+rate*(clock s-clock t));pose proof (evaluate_clock _ _ _ _ L);pose proof (evaluate_clock _ _ _ _ E);nia.
- apply Bool.andb_true_iff in checked as [left right]. destruct (shallow_quote callee p1) as [a|] eqn:A,(shallow_quote callee p2) as [b|] eqn:B;try discriminate Q.
injection Q as <-. destruct (eval s e) as [[[v]|fs|nm fs]|];try solve [injection W as <-;nia].
destruct (negb _);rewrite <-source_work_unfold in W;
match type of E with evaluate(?q,_)=_ =>
destruct (source_work_total statement_steps q s) as [j J];rewrite J in W;
first [pose proof (IH _ _ left A s _ _ _ M E good J)|pose proof (IH _ _ right B s _ _ _ M E good J)] end;
injection W as <-;nia.
- injection Q as <-. destruct (shallow_quote callee p) as [b|] eqn:P in checked;[|discriminate].
apply Bool.andb_true_iff in checked as [fits nested];apply N.leb_le in fits.
rewrite N.add_0_r;exact (affine_while rate e p b (IH _ _ nested P) fits s r t k M original good full).
- unfold call_work in W. destruct (callee m) as [a|] eqn:A;
destruct o as [[dst [[tag [var h]]|]]|];try discriminate Q.
all:try (destruct (shallow_quote callee h) as [b|] eqn:B;[|discriminate Q]);injection Q as <-.
all:destruct (OPT_MMAP _ _) as [vs|];[|injection W as <-;nia];
unfold lookup_code in W,E;rewrite (proj1 M) in W,E;
destruct (FLOOKUP guest_table m) as [[ps [body ret]]|] eqn:L;[|injection W as <-;nia];
destruct (andb _ _);[|injection W as <-;nia];destruct (clock s=?0);[injection W as <-;nia|];
rewrite ?fix_clock_evaluate in E.
all:lazymatch type of W with context [evaluate (?callee_body,?entry)] =>
destruct (evaluate(callee_body,entry)) as [res u] eqn:R;
assert (ok:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction);
destruct (source_work_total statement_steps callee_body entry) as [j J];rewrite J in W;
pose proof (prices _ _ _ _ _ L A entry _ _ _ M R ok J) as body_bound;
pose proof (mapped_preserved _ _ _ _ R (M:mapped entry)) as mid;pose proof (evaluate_clock _ _ _ _ R) as spent;cbn [clock set_locals set_clock dec_clock] in spent end.
all:destruct res as [res|];[destruct res|];cbn beta iota in W;try solve [injection W as <-;nia].
destruct (bool_decide (m0=tag));[destruct (FLOOKUP (eshapes s) m0) as [sh|];[destruct (bool_decide (shape_of v=sh) && is_valid_value s Local var v)|]|];try solve [injection W as <-;nia].
match type of W with context [source_work _ h ?entry] =>
destruct (source_work_total statement_steps h entry) as [z H];rewrite H in W;
pose proof (IH _ _ checked B entry _ _ _ mid E good H) end. injection W as <-;cbn [clock set_locals set_var] in *;nia.
- destruct (callee m0) as [a|] eqn:A,(shallow_quote callee p) as [b|] eqn:B;try discriminate Q.
injection Q as <-. unfold call_work in W.
destruct (OPT_MMAP _ _) as [vs|];[|injection W as <-;nia];unfold lookup_code in W,E;rewrite (proj1 M) in W,E.
destruct (FLOOKUP guest_table m0) as [[ps [body ret]]|] eqn:L;[|injection W as <-;nia].
destruct (andb _ _);[|injection W as <-;nia];destruct (clock s=?0);[injection W as <-;nia|].
rewrite ?fix_clock_evaluate in E. lazymatch type of W with context [evaluate(?callee_body,?entry)] =>
destruct (evaluate(callee_body,entry)) as [res u] eqn:R;
assert (ok:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction);
destruct (source_work_total statement_steps callee_body entry) as [j J];rewrite J in W;
pose proof (prices _ _ _ _ _ L A entry _ _ _ M R ok J) as body_bound;
pose proof (mapped_preserved _ _ _ _ R (M:mapped entry)) as mid;pose proof (evaluate_clock _ _ _ _ R) as spent;cbn [clock set_locals set_clock dec_clock] in spent end.
destruct res as [res|];[destruct res|];cbn beta iota in W;try solve [injection W as <-;nia].
destruct (andb _ _);[|injection W as <-;nia].
match type of W with context [source_work _ p ?entry] =>
destruct (source_work_total statement_steps p entry) as [z H];rewrite H in W;
destruct (evaluate(p,entry)) as [end_r end_s] eqn:T;injection E as <- <-;
pose proof (IH _ _ checked B entry _ _ _ mid T good H) end. injection W as <-;cbn [clock set_locals set_var upd_locals] in *;nia.
Qed.


Fixpoint local_rate (callee:mlstring->option N) (p:prog 64) : N :=
match p with
| Seq a b|If _ a b=>N.max (local_rate callee a) (local_rate callee b)
| Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call (Some(_,Some(_,(_,b)))) _ _=>local_rate callee b
| While _ b=>match shallow_quote callee b with Some n=>N.max (statement_steps p+n) (local_rate callee b)|None=>0 end
| _=>0 end.
Definition affine_quote callee p ticks :=
let rate:=local_rate callee p in
if rate_checks rate callee p then option_map (fun base=>base+rate*ticks) (shallow_quote callee p) else None.
Theorem affine_quote_sound {F} callee p ticks n :
@normal_env F callee -> @terminating_budget F p ticks -> affine_quote callee p ticks=Some n ->
@fine_budget F statement_steps p n.
Proof.
intros env budget;unfold affine_quote;set (rate:=local_rate callee p).
destruct (rate_checks rate callee p) eqn:C;[|discriminate].
destruct (shallow_quote callee p) as [base|] eqn:B;[|discriminate].
intros [= <-] s r t k M E ok W.
pose proof (shallow_quote_sound rate callee env p base C B s r t k M E ok W).
pose proof (budget s r t M E ok);nia.
Qed.
End Qzbf.
