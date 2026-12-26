From Candidate Require Import ProofBatch0000.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte bitstring.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.coretypes Require option pair.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend Require wordLang backend_common stackLang word_alloc word_simp word_inst word_cse word_copy word_unreach word_remove word_to_word word_to_stack stack_rawcall stack_alloc.
From Galette.cakeml.pancake Require panLang pan_simp pan_globals pan_to_crep crepLang pan_common loopLang crep_to_loop crep_arith loop_to_word.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps crepSem crepProps loopSem loopProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.string Require string.
From Galette.cakeml.pancake.proofs Require pan_globalsProof pan_simpProof pan_structsProof pan_to_wordProof pan_to_crepProof loop_liveProof crep_arithProof crep_to_loopProof loop_to_wordProof.
From InitE.InitE Require SourceSemantics Parameters SourceOrder SourceDeclarations SourceFacts SourceAllocation BaselineCompiler.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.semantics.proofs Require semanticsProps.
From InitE.Compilation Require FrontendSimplify FrontendStructs FrontendGlobals FrontendCrep FrontendLoops FrontendWords WordPipeline CompilerConfig Stack RawCalls.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.num.extra_theories Require bit.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From Galette.cakeml.misc Require misc.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof word_simpProof word_instProof word_cseProof word_copyProof word_unreachProof word_removeProof wordConvsProof word_allocProof word_to_wordProof stack_rawcallProof.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From Galette.cakeml.compiler.backend.semantics Require wordSem wordConvs stackSem stackProps.
From Galette.HOL.src.list.src.rich_list Require lastn.
From Galette.cakeml.misc.misc Require fromList2.
From Galette.cakeml.compiler.backend.reg_alloc Require reg_alloc parmove.
From Galette.cakeml.compiler.backend.semantics.wordProps Require consts consts_with clock dec_clock code permute_swap stack_swap stack_max.
From Galette.cakeml.compiler.backend.reg_alloc.parmove Require proofs.
From Galette.cakeml.compiler.backend.proofs.word_to_stackProof Require basic compile_props state_rel gc stack_rel moves inst comp_lemmas syntax comp_correct comp_call comp_semantics.

Module Qz20.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qza.
Open Scope N_scope.

Import Qzb.

Import Qzc.
Import Ast.
Import string.

Import panProps.
Import Qzd Qzf Qz10 Qze.

Import Qz11.
Import Qz12.


Import Qz14 Qz13.
Local Opaque guest_table guestAst.


Import Classical.
Import alignment.

Import SourceSemantics Parameters.
Import Qz1c Qz1e.
Definition writable_base (w : word 64) := sourceBase <= w2n w < heapEnd.
Definition failed (r : option (panSem.result 64)) :=
match r with Some panSem.Error | Some panSem.TimeOut => True | _ => False end.
Definition fails {F} (s : state 64 F) p := failed (fst (evaluate (p,s))).
Lemma fail_sequence {F} p q (s : state 64 F) :
fails s p -> fails s (Seq p q).
Proof. unfold fails. rewrite (evaluate_eqn (Seq p q)); cbn [evaluate_body]; rewrite fix_clock_evaluate.
destruct (evaluate (p,s)) as [[r|] t]; [destruct r|]; cbn [fst failed]; tauto. Qed.
Lemma stores_finish {F} p (s : state 64 F) : store_body p = true ->
match fst (evaluate (p,s)) with None | Some panSem.Error => True | _ => False end.
Proof.
revert s. induction p; intros st C; try discriminate C; rewrite evaluate_eqn; cbn [evaluate_body]; rewrite ?fix_clock_evaluate.
all: try solve [repeat first [exact Logic.I | progress cbn [fst] | match goal with |- context [match ?x with _ => _ end] => is_var x; destruct x end | match goal with |- context [match ?x with _ => _ end] => lazymatch x with context [match _ with _ => _ end] => fail | fst _ => fail | _ => destruct x end end]].
apply Bool.andb_true_iff in C as [L R]. specialize (IHp1 st L).
destruct (evaluate (p1,st)) as [[r|] mid]; [destruct r; exact IHp1|exact (IHp2 _ R)].
Qed.
Lemma guarded_store_fails {F} p stride (s : state 64 F) base :
scan_checks p stride -> 0 < stride <= 32 -> memaddrs s = ordinaryDomain ->
cursor s (strlit "i") (strlit "n") 0 32 -> has_word s (strlit "dst") base ->
~ writable_base base -> fails s (chunk (strlit "i") (strlit "n") stride p).
Proof.
intros [head [frame [delta [stores zero]]]] small D [I Nw] B outside.
unfold fails,chunk. rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate.
rewrite (chunk_guard_eval s (strlit "i") (strlit "n") stride true 0 32 (conj I Nw) ltac:(lia)
ltac:(change (32+stride<18446744073709551616); lia) ltac:(discriminate)).
assert (small' : (0+stride <=? 32) = true) by (apply N.leb_le; lia).
rewrite small'. change (negb (bool_decide ((n2w 1 : word 64)=n2w 0))) with true.
destruct (clock s =? 0); [exact Logic.I|].
pose proof (stores_finish p (dec_clock s) stores) as outcome.
destruct (evaluate (p,dec_clock s)) as [[r|] t] eqn:E; [destruct r; exact Logic.I || contradiction|].
destruct (first_store_address p (dec_clock s) t head D E) as [w [A inside]].
rewrite (dst_index_value (dec_clock s) _ _ B I),(proj1 WORD_ADD_0) in A. injection A as <-.
contradiction.
Qed.

Definition memcpy_parts := match recover_scan guestFn_memcpy with Some p => p | None =>
Build_scan_parts (Const (n2w 0)) panLang.Skip panLang.Skip panLang.Skip panLang.Skip (Const (n2w 0)) end.
Theorem memcpy_requires_destination {F} (s : state 64 F) base :
memaddrs s = ordinaryDomain -> has_word s (strlit "dst") base -> has_word s (strlit "n") (n2w 32) ->
~ writable_base base -> fails s (function_body guestFn_memcpy).
Proof.
intros D B Nw outside. change (function_body guestFn_memcpy) with (scan_program (strlit "i") (strlit "n") memcpy_parts).
unfold fails,scan_program. rewrite evaluate_eqn; cbn [evaluate_body eval].
destruct (bool_decide _); [|exact Logic.I]. set (entry := set_locals _ s).
assert (I : cursor entry (strlit "i") (strlit "n") 0 32).
{ split; unfold has_word,entry; cbn [locals set_locals]; rewrite FLOOKUP_UPDATE; reflexivity || exact Nw. }
assert (dst : has_word entry (strlit "dst") base).
{ unfold entry,has_word; cbn [locals set_locals]; rewrite FLOOKUP_UPDATE; exact B. }
assert (W : fails entry (chunk (strlit "i") (strlit "n") 32 (wide_block memcpy_parts))).
{ apply (guarded_store_fails _ _ _ base); try (repeat split; reflexivity); assumption || lia. }
assert (Y : fails entry (chunk (strlit "i") (strlit "n") 8 (byte_block memcpy_parts))).
{ apply (guarded_store_fails _ _ _ base); try (repeat split; reflexivity); assumption || lia. }
pose proof (fail_sequence _ (chunk (strlit "i") (strlit "n") 8 (word_block memcpy_parts)) _ W) as A.
pose proof (fail_sequence _ _ _ Y : fails entry (scan_suffix (strlit "i") (strlit "n") memcpy_parts)) as Z.
rewrite (evaluate_eqn (Seq (If _ _ _) _)); cbn [evaluate_body]; rewrite fix_clock_evaluate.
rewrite (evaluate_eqn (If _ _ _)); cbn [evaluate_body].
destruct (eval entry (alignment_test memcpy_parts)) as [[[w]|fs|nm fs]|]; try exact Logic.I.
destruct (negb _).
- unfold fails in A. destruct (evaluate (Seq (chunk _ _ _ _) _,entry)) as [[r|] u]; [destruct r|]; exact Logic.I || contradiction.
- rewrite (evaluate_eqn panLang.Skip). cbn [evaluate_body]. unfold fails in Z.
destruct (evaluate (scan_suffix _ _ _,entry)) as [[r|] u]; [destruct r|]; exact Logic.I || contradiction.
Qed.

Theorem memcpy_call_requires_destination {F} (s : state 64 F) dst src base :
mapped s -> eval s dst = Some (ValWord base) -> ~writable_base base ->
fails s (discard "memcpy" [dst;src;Const (n2w 32)]).
Proof.
intros [C D] B outside. unfold fails,discard. rewrite evaluate_eqn; cbn [evaluate_body extra.OPT_MMAP eval].
rewrite B; destruct (eval s src) as [v|]; [|exact Logic.I].
unfold lookup_code. rewrite C,(proj2 scan_code_lookup).
cbn [option.OPTION_BIND].
destruct (_ && _)%bool; [|exact Logic.I]. destruct (clock s =? 0); [exact Logic.I|].
rewrite fix_clock_evaluate.
match goal with |- context [evaluate (function_body guestFn_memcpy,?entry)] =>
pose proof (memcpy_requires_destination entry base D eq_refl eq_refl outside) as Fm;
unfold fails in Fm; destruct (evaluate (function_body guestFn_memcpy,entry)) as [[r|] u];
[destruct r|]; exact Logic.I || contradiction end.
Qed.
End Qz20.

Module Qz21.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qza.
Open Scope N_scope.

Import Qzb.

Import Qzc.
Import Ast.
Import string.

Import panProps.
Import Qzd Qzf Qz10 Qze.

Import Qz11.
Import Qz12.


Import Qz14 Qz13 Qz16.
Local Opaque guest_table guestAst.



Import Qz20 Qz1c Qz1e Qz1f.
Import Parameters SourceSemantics.
Definition no_value {F} (s : state 64 F) p :=
forall v t, evaluate (p,s) <> (Some (panSem.Return v),t).
Lemma binding_no_value {F} (s : state 64 F) key shape f args tail
(P : state 64 F -> Prop) :
(forall u v, mapped u -> P (set_var key v (set_locals (locals s) u))) ->
mapped s -> (forall t, mapped t -> P t -> no_value t tail) ->
no_value s (DecCall key shape f args tail).
Proof.
intros preserve start cont v t E.
rewrite evaluate_eqn in E; cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|]; [|discriminate E].
destruct (lookup_code _ _ _) as [[p [ls sh]]|] eqn:L; [|discriminate E].
destruct (clock s =? 0); [discriminate E|]. rewrite fix_clock_evaluate in E.
destruct (evaluate (p,set_locals ls (dec_clock s))) as [[r|] u] eqn:R; [|discriminate E].
destruct r; try discriminate E. destruct (_ && _)%bool; [|discriminate E].
pose proof (mapped_preserved _ _ _ _ R start) as U.
match type of E with context [evaluate (tail,?entry)] => specialize (cont entry U (preserve u _ U)); destruct (evaluate (tail,entry)) as [[rr|] st] eqn:K end; try discriminate E. destruct rr; try discriminate E. exact (cont _ _ K).
Qed.
Definition zero_bad {F} (w : word 64) (s : state 64 F) :=
has_word s (strlit "n") (n2w 0) /\ has_word s (strlit "out") w.
Lemma bad_merkle_zero {F} (s : state 64 F) out :
mapped s -> zero_bad out s -> ~writable_base out -> no_value s merkle.
Proof.
intros start [Nw O] bad.
repeat (apply (binding_no_value _ _ _ _ _ _ (zero_bad out)); [
intros u v _; split; unfold has_word; cbn [locals set_var set_locals]; rewrite FLOOKUP_UPDATE; assumption
|exact start|clear start s Nw O; intros s start [Nw O]]).
intros v t E. rewrite evaluate_eqn in E; cbn [evaluate_body] in E; rewrite fix_clock_evaluate in E.
match type of E with context [evaluate (If ?g ?l ?r,?st)] => rewrite (evaluate_eqn (If g l r)) in E end.
cbn [evaluate_body eval] in E; rewrite Nw in E.
change (negb (bool_decide ((n2w 1 : word 64)=n2w 0))) with true in E.
match type of E with context [evaluate (Seq (Call _ _ _) ?ret,?st)] =>
rewrite (evaluate_eqn (Seq _ ret)) in E end.
cbn [evaluate_body] in E; rewrite fix_clock_evaluate in E.
match type of E with context [evaluate (Call _ _ [?dest;?src;_],?st)] =>
pose proof (memcpy_call_requires_destination st dest src out start O bad) as Fm;
unfold fails,discard in Fm; destruct (evaluate (Call _ _ [dest;src;_],st)) as [[r|] u];
[destruct r|]; try discriminate E; contradiction end.
Qed.

Lemma empty_merkle_destination {F} (s t : state 64 F) p n lim dest out :
mapped s -> eval s n = Some (ValWord (n2w 0)) -> eval s dest = Some (ValWord out) ->
evaluate (discard "merkleize" [p;n;lim;dest],s) = (None,t) -> writable_base out.
Proof.
intros start empty pointer E. destruct (Classical_Prop.classic (writable_base out)) as [ok|bad]; [exact ok|exfalso].
unfold discard in E. rewrite evaluate_eqn in E; cbn [evaluate_body extra.OPT_MMAP] in E.
rewrite empty,pointer in E. destruct (eval s p) as [a|],(eval s lim) as [l|]; try discriminate E.
unfold lookup_code in E. rewrite (proj1 start),merkle_decl in E. cbn [option.OPTION_BIND] in E. match type of E with context [if ?condition then _ else _] => destruct condition end; [|discriminate E].
destruct (clock s =? 0); [discriminate E|]. rewrite fix_clock_evaluate in E.
match type of E with context [evaluate (merkle,?entry)] =>
pose proof (bad_merkle_zero entry out start (conj eq_refl eq_refl) bad) as never;
destruct (evaluate (merkle,entry)) as [[r|] u] eqn:K end; try discriminate E.
destruct r; try discriminate E. exact (never _ _ K).
Qed.
End Qz21.

Module Qz22.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qza.
Open Scope N_scope.

Import Qzb.

Import Qzc.
Import Ast.
Import string.

Import panProps.
Import Qzd Qzf Qz10 Qze.

Import Qz11.
Import Qz12.


Import Qz14 Qz13 Qz16.
Local Opaque guest_table guestAst.



Import Qz1e Qz1c Qz1f Qz21 Qz20.
Import Parameters SourceSemantics.
Definition progressive := function_body guestFn_merkleize_progressive.
Definition build_path := [nested;nested;nested;nested;nested;nested;left_seq].
Definition build_loop := site build_path progressive.
Definition build_body := match build_loop with While _ b => b | _ => panLang.Skip end.
Definition roots := strlit "roots".
Definition kname := strlit "k".
Definition szname := strlit "size".
Definition cnt := strlit "cnt".
Definition off := strlit "off".
Definition slot_expr : exp 64 := Op Add [Var Local roots;Panop Mul [Var Local kname;Const (n2w 32)]].
Definition slot_addr (base k : word 64) := (base+k*n2w 32)%w.
Definition merkle_map := memory_table |+ (strlit "merkleize",92233720448254212923).
Lemma merkle_map_sound {F} : @mapped_sound F merkle_map.
Proof. apply put_mapped; [exact memory_table_sound|exact merkle_cost]. Qed.
Definition unit_build_price := summarize merkle_map build_body.

Definition build_parts := match build_body with Dec _ _ e (Seq guard (Seq (Call _ _ [p;_;_;_]) tail)) =>
(e,guard,p,tail) | _ => (Const (n2w 0),panLang.Skip,Const (n2w 0),panLang.Skip) end.
Definition count_expr := fst (fst (fst build_parts)).
Definition count_guard := snd (fst (fst build_parts)).
Definition build_ptr := snd (fst build_parts).
Definition bump := snd build_parts.
Definition subtree := discard "merkleize" [build_ptr;Var Local cnt;Var Local szname;slot_expr].
Example build_shape : build_body = Dec cnt One count_expr (Seq count_guard (Seq subtree bump)).
Proof. reflexivity. Qed.


Lemma discard_done {F} f args (s t : state 64 F) :
evaluate (Call (Some (None,None)) f args,s) = (None,t) ->
locals t = locals s /\ exists vs, extra.OPT_MMAP (eval s) args = Some vs.
Proof.
rewrite evaluate_eqn; cbn [evaluate_body].
destruct (extra.OPT_MMAP _ _) as [vs|]; [|discriminate].
destruct (lookup_code _ _ _) as [[q [ls sh]]|]; [|discriminate].
destruct (clock s =? 0); [discriminate|]. rewrite fix_clock_evaluate.
destruct (evaluate (q,_)) as [[r|] u]; try discriminate; destruct r; try discriminate.
destruct (negb _); [discriminate|]. intros [= <-]; split; [reflexivity|eauto].
Qed.
Lemma seq_done {F} a b (s t : state 64 F) :
evaluate (Seq a b,s) = (None,t) -> exists mid, evaluate (a,s) = (None,mid) /\ evaluate (b,mid) = (None,t).
Proof.
rewrite (evaluate_eqn (Seq a b)); cbn [evaluate_body]; rewrite fix_clock_evaluate.
destruct (evaluate (a,s)) as [[r|] mid]; [discriminate|]. intro E; exists mid; auto.
Qed.
Lemma local_assignment {F} key e (s t : state 64 F) : evaluate (Assign Local key e,s) = (None,t) ->
exists v, eval s e = Some v /\ locals t = locals s |+ (key,v).
Proof.
rewrite evaluate_eqn; cbn [evaluate_body]. destruct (eval s e) as [v|]; [|discriminate].
destruct (is_valid_value _ _ _ _); [|discriminate]. intros [= <-]; exists v; auto.
Qed.
Lemma slot_value {F} (s : state 64 F) v : eval s slot_expr = Some v ->
exists base k, has_word s roots base /\ has_word s kname k /\ v=ValWord (slot_addr base k).
Proof.
cbn [slot_expr eval extra.OPT_MMAP]. destruct (FLOOKUP (locals s) roots) as [[[base]|fs|nm fs]|] eqn:B,
(FLOOKUP (locals s) kname) as [[[k]|gs|nm' gs]|] eqn:K; try discriminate.
intro E. change (Some (ValWord (base+((k*n2w 32)+n2w 0))%w) = Some v) in E.
rewrite (proj1 WORD_ADD_0) in E. injection E as <-. exists base,k; repeat split; assumption.
Qed.

Definition fields {F} (s : state 64 F) base k sz :=
has_word s roots base /\ has_word s kname k /\ has_word s szname sz.
Lemma bump_fields {F} (s t : state 64 F) base k sz : fields s base k sz ->
evaluate (bump,s) = (None,t) -> fields t base (k+n2w 1)%w (word_lsl sz 2).
Proof.
intros [B [K S]] E. change bump with (Seq (Assign Local off (Op Add [Var Local off;Var Local szname]))
(Seq (Assign Local szname (panLang.Shift ast.Lsl (Var Local szname) (Const (n2w 2))))
(Assign Local kname (increment kname (n2w 1))))) in E.
destruct (seq_done _ _ _ _ E) as [u [A E2]]. destruct (seq_done _ _ _ _ E2) as [v [G H]].
destruct (local_assignment _ _ _ _ A) as [a [_ U]]. destruct (local_assignment _ _ _ _ G) as [b [V1 V2]].
destruct (local_assignment _ _ _ _ H) as [c [W1 W2]].
cbn [eval] in V1; rewrite U,FLOOKUP_UPDATE in V1. change (FLOOKUP (locals s) szname) with (FLOOKUP (locals s) szname) in V1.
change (match FLOOKUP (locals s) szname with Some (Val (Word w)) => Some (ValWord (word_lsl w 2)) | _ => None end = Some b) in V1.
rewrite S in V1; injection V1 as <-.
assert (Kv : has_word v kname k) by (unfold has_word; rewrite V2,U,!FLOOKUP_UPDATE; exact K).
rewrite (increment_eval _ _ _ _ Kv) in W1; injection W1 as <-.
unfold fields,has_word; rewrite W2,V2,U,!FLOOKUP_UPDATE; auto.
Qed.

Lemma clamp_count {F} (s t : state 64 F) : evaluate (count_guard,s) = (None,t) ->
exists sz, has_word s szname sz /\ (forall key, key <> cnt -> FLOOKUP (locals t) key = FLOOKUP (locals s) key) /\
(sz = n2w 0 -> has_word t cnt (n2w 0)).
Proof.
change count_guard with (@If 64 (Cmp Lower (Var Local szname) (Var Local cnt))
(Assign Local cnt (Var Local szname)) panLang.Skip).
rewrite (evaluate_eqn (If _ _ _)); cbn [evaluate_body eval].
destruct (FLOOKUP (locals s) szname) as [[[sz]|fs|nm fs]|] eqn:S,
(FLOOKUP (locals s) cnt) as [[[c]|gs|nm' gs]|] eqn:C; try discriminate.
cbn [ValWord word_cmp]; rewrite word_lo_w2n.
destruct (N.ltb_spec (w2n sz) (w2n c)) as [lt|ge].
- change (negb (bool_decide ((n2w 1 : word 64)=n2w 0))) with true.
intro E. destruct (local_assignment _ _ _ _ E) as [v [V L]]. cbn [eval] in V; rewrite S in V; injection V as <-.
exists sz; split; [exact S|]. split.
+ intros key neq; rewrite L,FLOOKUP_UPDATE; destruct (decide _); congruence.
+ intros ->. unfold has_word; rewrite L,FLOOKUP_UPDATE; reflexivity.
- change (negb (bool_decide ((n2w 0 : word 64)=n2w 0))) with false.
rewrite (evaluate_eqn panLang.Skip); cbn [evaluate_body]. intros [= <-].
exists sz; split; [exact S|]. split; [reflexivity|].
intros ->; change (w2n c <= 0) in ge. assert (c=n2w 0) by (apply word_eq_w2n; change (w2n c=0); lia).
subst; exact C.
Qed.
Lemma fields_at_lookup {F} (s t : state 64 F) base k sz :
(forall x, x<>cnt -> FLOOKUP (locals t) x = FLOOKUP (locals s) x) ->
fields s base k sz -> fields t base k sz.
Proof.
intros lookup [B [K S]]. unfold fields,has_word; rewrite !lookup by discriminate. auto.
Qed.
Lemma build_progress {F} (s t : state 64 F) : mapped s ->
evaluate (build_body,s) = (None,t) ->
exists base k sz, fields s base k sz /\ fields t base (k+n2w 1)%w (word_lsl sz 2) /\
(sz=n2w 0 -> writable_base (slot_addr base k)).
Proof.
intros M E. rewrite build_shape,evaluate_eqn in E; cbn [evaluate_body] in E.
destruct (eval s count_expr) as [c|]; [|discriminate E]. destruct (bool_decide _); [|discriminate E].
set (entry := set_locals (locals s |+ (cnt,c)) s) in E.
destruct (evaluate (Seq count_guard (Seq subtree bump),entry)) as [[r|] final] eqn:P; [discriminate E|].
injection E as <-. destruct (seq_done _ _ _ _ P) as [u [G Q]].
destruct (clamp_count _ _ G) as [sz [Se [keep zero]]].
destruct (seq_done _ _ _ _ Q) as [v [A B]]. destruct (discard_done _ _ _ _ A) as [local_v [vs args]].
cbn [extra.OPT_MMAP] in args.
destruct (eval u build_ptr), (eval u (Var Local cnt)), (eval u (Var Local szname)),
(eval u slot_expr) as [value|] eqn:dest; try discriminate args.
destruct (slot_value _ _ dest) as [base [k [Bu [Ku ->]]]].
assert (Se' : has_word u szname sz) by (unfold has_word; rewrite keep by discriminate; exact Se).
assert (at_u : fields u base k sz) by (repeat split; assumption).
assert (at_v : fields v base k sz) by (apply (fields_at_lookup u); [intros; now rewrite local_v|exact at_u]).
pose proof (bump_fields _ _ _ _ _ at_v B) as post.
assert (initial : fields s base k sz).
{ apply (fields_at_lookup u); [|exact at_u]. intros key diff. rewrite keep by exact diff.
unfold entry; cbn [locals set_locals]; rewrite FLOOKUP_UPDATE; destruct (decide _); congruence. }
exists base,k,sz; split; [exact initial|]. split.
- apply (fields_at_lookup final); [|exact post]. intros key diff; cbn [locals set_locals].
unfold res_var. destruct (FLOOKUP (locals s) cnt); rewrite FLOOKUP_UPDATE || rewrite DOMSUB_FLOOKUP_THM;
destruct (decide _); congruence.
- intros Z. eapply (empty_merkle_destination u v build_ptr (Var Local cnt) (Var Local szname) slot_expr).
+ exact (mapped_preserved _ _ _ _ G M).
+ exact (zero Z).
+ exact dest.
+ exact A.
Qed.

Definition build_cost := 92233720448254212924.
Example build_price_checked : unit_build_price = Some build_cost.
Proof. vm_compute; reflexivity. Qed.
Lemma build_cost_sound {F} : @mapped_budget F build_body build_cost.
Proof. exact (mapped_summarize merkle_map merkle_map_sound build_body build_cost build_price_checked). Qed.

Fixpoint no_loop_control (p : prog 64) : bool :=
match p with
| Dec _ _ _ q => no_loop_control q
| Seq l r | If _ l r => no_loop_control l && no_loop_control r
| Assign _ _ _ | panLang.Skip | Call (Some (None,None)) _ _ => true
| _ => false end.
Lemma no_continue {F} p : no_loop_control p = true -> forall (s t : state 64 F), evaluate (p,s) <> (Some panSem.Continue,t).
Proof.
induction p; intros C st t E; try discriminate C; rewrite evaluate_eqn in E; cbn [evaluate_body] in E; rewrite ?fix_clock_evaluate in E.
- discriminate E.
- destruct (eval st e) as [v|]; [|discriminate E]. destruct (bool_decide _); [|discriminate E].
destruct (evaluate (p,_)) as [[r|] u] eqn:Q; [|discriminate E]. injection E as -> _. exact (IHp C _ _ Q).
- destruct (eval st e) as [v'|]; [destruct (is_valid_value _ _ _ _)|]; discriminate E.
- apply Bool.andb_true_iff in C as [P Q]. destruct (evaluate (p1,st)) as [[r|] u] eqn:L.
+ injection E as -> ->. exact (IHp1 P _ _ L).
+ exact (IHp2 Q _ _ E).
- apply Bool.andb_true_iff in C as [P Q]. destruct (eval st e) as [[[w]|fs|nm fs]|]; try discriminate E.
destruct (negb _); [exact (IHp1 P _ _ E)|exact (IHp2 Q _ _ E)].
- destruct o as [[[dest|][handler|]]|]; try discriminate C.
destruct (extra.OPT_MMAP _ _) as [vs|]; [|discriminate E].
destruct (lookup_code _ _ _) as [[q [ls sh]]|]; [|discriminate E].
destruct (clock st =? 0); [discriminate E|]. rewrite fix_clock_evaluate in E.
destruct (evaluate (q,_)) as [[r|] u]; try discriminate E; destruct r; try discriminate E.
destruct (negb _); discriminate E.
Qed.

Definition outer_guard : exp 64 := Cmp Lower (Var Local off) (Var Local (strlit "n")).
Lemma build_one_iteration {F} (s : state 64 F) n :
mapped s ->
(forall t, evaluate (build_body,dec_clock s) = (None,t) ->
clock t <= n+clock (snd (evaluate (build_loop,t)))) ->
clock s <= 1+build_cost+n+clock (snd (evaluate (build_loop,s))).
Proof.
intros M again. change build_loop with (While outer_guard build_body).
rewrite (evaluate_eqn (While outer_guard build_body)); cbn [evaluate_body]; rewrite fix_clock_evaluate.
destruct (eval s outer_guard) as [[[w]|fs|nm fs]|]; try (cbn [snd]; lia).
destruct (negb _); [|cbn [snd]; lia]. destruct (clock s =? 0) eqn:Z; [apply N.eqb_eq in Z; lia|]. apply N.eqb_neq in Z.
pose proof (build_cost_sound (dec_clock s) M) as B.
destruct (evaluate (build_body,dec_clock s)) as [[r|] t] eqn:E; cbn [snd clock dec_clock set_clock] in B.
- destruct r; try (cbn [snd]; lia). exfalso; exact (no_continue build_body eq_refl _ _ E).
- specialize (again _ eq_refl). change build_loop with (While outer_guard build_body) in again. lia.
Qed.
End Qz22.

Module Qz23.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qza.
Open Scope N_scope.

Import Qzb.

Import Qzc.
Import Ast.
Import string.

Import panProps.
Import Qzd Qzf Qz10 Qze.

Import Qz11.
Import Qz12.


Import Qz14 Qz13 Qz16.
Local Opaque guest_table guestAst.



Import Qz1e Qz1c Qz1f Qz21 Qz20.
Import Parameters SourceSemantics.
Import Qz22.
Lemma same_fields {F} (s : state 64 F) b k z b' k' z' :
fields s b k z -> fields s b' k' z' -> b=b' /\ k=k' /\ z=z'.
Proof. unfold fields,has_word. intros [A [B C]] [D [E G]]. rewrite A in D; rewrite B in E; rewrite C in G. injection D as <-; injection E as <-; injection G as <-. auto. Qed.
Lemma known_build_step {F} (s t : state 64 F) base k sz :
mapped s -> fields s base k sz -> evaluate (build_body,s) = (None,t) ->
fields t base (k+n2w 1)%w (word_lsl sz 2) /\ (sz=n2w 0 -> writable_base (slot_addr base k)).
Proof.
intros M H E. destruct (build_progress _ _ M E) as [b [i [z [initial done]]]].
destruct (same_fields _ _ _ _ _ _ _ H initial) as [<- [<- <-]]. exact done.
Qed.
Definition unit_cost := 1+build_cost.
Lemma slot_succ base k : slot_addr base (k+n2w 1)%w = (slot_addr base k+n2w 32)%w.
Proof. unfold slot_addr. rewrite WORD_RIGHT_ADD_DISTRIB. change (n2w 1*n2w 32 : word 64)%w with (n2w 32 : word 64). rewrite WORD_ADD_ASSOC; reflexivity. Qed.

Lemma zero_size_loop {F} (s : state 64 F) base k : mapped s -> fields s base k (n2w 0) ->
clock s <= (1+arena_rank (slot_addr base k) 32)*unit_cost + clock (snd (evaluate (build_loop,s))).
Proof.
remember (arena_rank (slot_addr base k) 32) as r eqn:R. revert s base k R.
induction r as [r IH] using (well_founded_induction N.lt_wf_0).
intros s base k -> M H. set (rank := arena_rank (slot_addr base k) 32).
replace ((1+rank)*unit_cost) with (1+build_cost+rank*unit_cost) by (unfold unit_cost; lia).
apply build_one_iteration; [exact M|]. intros t E.
destruct (known_build_step (dec_clock s) t base k (n2w 0) M H E) as [post ok].
specialize (ok eq_refl). assert (lt : arena_rank (slot_addr base (k+n2w 1)%w) 32 < rank).
{ rewrite slot_succ; apply arena_rank_decreases; [lia|exact ok]. }
pose proof (IH _ lt t _ _ eq_refl (mapped_preserved _ _ _ _ E M) post) as T.
eapply N.le_trans; [exact T|]. apply N.add_le_mono_r,N.mul_le_mono_r; lia.
Qed.

Lemma slot_max base k : 1+arena_rank (slot_addr base k) 32 <= window_budget 32.
Proof. unfold window_budget,arena_rank; apply N.add_le_mono_l,N.Div0.div_le_mono; lia. Qed.
Lemma growing_size_loop {F} fuel : forall (s : state 64 F) base k sz,
mapped s -> fields s base k sz -> word_lsl sz (2*N.of_nat fuel) = n2w 0 ->
clock s <= (N.of_nat fuel+window_budget 32)*unit_cost + clock (snd (evaluate (build_loop,s))).
Proof.
induction fuel as [|fuel IH]; intros s base k sz M H zero.
- change (word_lsl sz 0 = n2w 0) in zero. unfold word_lsl in zero. change (n2w (w2n sz*1) = n2w 0 :> word 64) in zero. rewrite N.mul_1_r,n2w_w2n in zero. subst sz.
eapply N.le_trans; [exact (zero_size_loop s base k M H)|]. apply N.add_le_mono_r,N.mul_le_mono_r,slot_max.
- rewrite Nat2N.inj_succ. replace ((N.succ (N.of_nat fuel)+window_budget 32)*unit_cost)
with (1+build_cost+((N.of_nat fuel+window_budget 32)*unit_cost)) by (unfold unit_cost; nia).
apply build_one_iteration; [exact M|]. intros t E.
destruct (known_build_step (dec_clock s) _ _ _ _ M H E) as [post ok].
apply (IH t base (k+n2w 1)%w (word_lsl sz 2)); [exact (mapped_preserved _ _ _ _ E M)|exact post|].
rewrite LSL_ADD. rewrite Nat2N.inj_succ in zero.
replace (2+2*N.of_nat fuel) with (2*N.succ (N.of_nat fuel)) by lia. exact zero.
Qed.
Definition progressive_loop_price := (1+32+window_budget 32)*unit_cost.
Theorem build_loop_cost {F} : @mapped_budget F build_loop progressive_loop_price.
Proof.
intros s M. unfold progressive_loop_price. replace ((1+32+window_budget 32)*unit_cost)
with (1+build_cost+(32+window_budget 32)*unit_cost) by (unfold unit_cost; nia).
apply build_one_iteration; [exact M|]. intros t E.
destruct (build_progress (dec_clock s) t M E) as [b [k [sz [_ [post ok]]]]].
apply (growing_size_loop 32%nat t b (k+n2w 1)%w (word_lsl sz 2)); [exact (mapped_preserved _ _ _ _ E M)|exact post|].
apply LSL_LIMIT; reflexivity.
Qed.

Import Qz17.
Definition build_prefix := [nested;nested;nested;nested;nested;nested].
Definition finish_tree := match site build_prefix progressive with Seq _ p => p | _ => panLang.Skip end.
Definition fold_path := [right_seq;left_seq].
Definition fold_loop := site fold_path finish_tree.
Definition fold_call := match fold_loop with While _ (Seq _ p) => p | _ => panLang.Skip end.
Definition fold_guard : exp 64 := Cmp NotEqual (Var Local kname) (Const (n2w 0)).
Definition fold_body := Seq (subtract_one kname) fold_call.
Lemma fold_known {F} (s : state 64 F) k : code s = guest_table -> has_word s kname k ->
clock s <= 2*w2n k+clock (snd (evaluate (fold_loop,s))).
Proof.
change fold_loop with (While fold_guard fold_body).
remember (w2n k) as n eqn:R; revert s k R. induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros s k -> C K. rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate.
cbn [fold_guard eval]; rewrite K. cbn [ValWord word_cmp].
destruct (bool_decide (k=n2w 0)) eqn:Z; cbn [negb].
- change (negb (bool_decide ((n2w 0 : word 64)=n2w 0))) with false. cbn [snd]; lia.
- change (negb (bool_decide ((n2w 1 : word 64)=n2w 0))) with true.
assert (nz : 0<w2n k).
{ destruct (N.eq_dec (w2n k) 0); [|lia]. assert (k=n2w 0) by (apply word_eq_w2n; exact e).
apply (proj2 (bool_decide_spec _)) in H; congruence. }
assert (pred : w2n (k-n2w 1)%w = w2n k-1).
{ rewrite word_sub_w2n; [reflexivity|rewrite word_ls_w2n; change ((1 <=? w2n k)=true); apply N.leb_le; lia]. }
destruct (clock s =? 0) eqn:clk; [apply N.eqb_eq in clk; lia|]. apply N.eqb_neq in clk.
pose proof (startup_tree_sound 16 fold_body 1 eq_refl (dec_clock s) C) as B.
pose proof (countdown_step kname fold_call (dec_clock s) k K eq_refl) as P. fold fold_body in P.
destruct (evaluate (fold_body,dec_clock s)) as [[r|] t] eqn:R; cbn [snd clock dec_clock set_clock] in B.
+ destruct r; cbn [effect_post snd] in *; try contradiction; lia.
+ specialize (IH (w2n (k-n2w 1)%w) ltac:(rewrite pred; lia) t _ eq_refl (eq_trans (evaluate_code_invariant _ _ _ _ R) C) P).
rewrite pred in IH; lia.
Qed.
Lemma fold_unknown {F} : @mapped_budget F fold_loop (2*(dimword 64-1)).
Proof.
intros s [C D]. destruct (FLOOKUP (locals s) kname) as [[[k]|fs|nm fs]|] eqn:K.
1: pose proof (fold_known s k C K) as B; pose proof (w2n_lt k); lia.
all: change fold_loop with (While fold_guard fold_body); rewrite evaluate_eqn; cbn [evaluate_body fold_guard eval];
rewrite K; change (clock s <= 36893488147419103230+clock s); apply N.le_add_l.
Qed.
Definition finish_price := surround_price merkle_map fold_path finish_tree (2*(dimword 64-1)).
Definition progressive_price := match finish_price with Some f =>
surround_price merkle_map build_prefix progressive (progressive_loop_price+f) | None => None end.
Theorem progressive_sound {F} n : progressive_price = Some n -> @mapped_budget F progressive n.
Proof.
unfold progressive_price. destruct finish_price as [f|] eqn:Fp; [|discriminate].
intro check. eapply (surround_sound merkle_map build_prefix progressive _ _ merkle_map_sound); [|exact check].
change (site build_prefix progressive) with (Seq build_loop finish_tree).
apply mapped_seq; [exact build_loop_cost|].
exact (surround_sound merkle_map fold_path finish_tree _ _ merkle_map_sound fold_unknown Fp).
Qed.
Definition progressive_ticks := 89653940557198417289280465498.
Example progressive_price_checked : progressive_price = Some progressive_ticks.
Proof. vm_compute; reflexivity. Qed.
Local Transparent guest_table guestAst.
Example progressive_decl : FLOOKUP guest_table (strlit "merkleize_progressive") =
Some ([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(progressive,One)).
Proof. vm_compute; reflexivity. Qed.
Local Opaque guest_table guestAst.
Theorem progressive_callee {F} : @mapped_callee F (strlit "merkleize_progressive") progressive_ticks.
Proof. exact (checked_mapped_callee _ _ _ _ _ progressive_decl (progressive_sound _ progressive_price_checked)). Qed.
End Qz23.

Module Qz24.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qza.
Open Scope N_scope.

Import Qzb.

Import Qzc.
Import Ast.
Import string.

Import panProps.
Import Qzd Qzf Qz10 Qze.

Import Qz11.
Import Qz12.


Import Qz14 Qz13 Qz16.
Local Opaque guest_table guestAst.



Import Qz1b Qz1e Qz23 Qz22.
Definition hash_seed := merkle_map |+ (strlit "merkleize_progressive",progressive_ticks).
Definition hash_table := summary_pass (summary_pass (summary_pass hash_seed guestAst) guestAst) guestAst.
Theorem hash_table_sound {F} : @mapped_sound F hash_table.
Proof. apply mapped_pass,mapped_pass,mapped_pass,put_mapped; [exact merkle_map_sound|exact progressive_callee]. Qed.

Import Qz1a Qz15.
Import SourceSemantics.
Import HostMemory.
Definition hash_ticks := 1653823436173979004044656226098739112887822828003.
Example hash_checked : let m := hash_table in
426 <= summary_coverage m /\ FLOOKUP m (strlit "htr_new_payload_request") = Some hash_ticks.
Proof. vm_compute; split; reflexivity || discriminate. Qed.
Theorem full_hash_cost {F} : @mapped_callee F (strlit "htr_new_payload_request") hash_ticks.
Proof. exact (hash_table_sound _ _ (proj2 hash_checked)). Qed.
End Qz24.

Module Qz25.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qza.
Open Scope N_scope.

Import Qzb.

Import Qzc.
Import Ast.
Import string.

Import panProps.
Import Qzd Qzf Qz10 Qze.

Import Qz11.
Import Qz12.


Import Qz14 Qz13 Qz16.
Local Opaque guest_table guestAst.



Import Qz1b Qz1e Qz23 Qz22.
Import Qz1a Qz15.
Import SourceSemantics.
Import HostMemory.
Import Qz24.
Import ffi.
Import semanticsProps.
Local Opaque guest_table guestAst main_body startup_tree.

Definition terminating_budget {F} (p : prog 64) n := forall (s : state 64 F) r t,
mapped s -> evaluate (p,s)=(r,t) -> r<>Some panSem.TimeOut -> clock s<=n+clock t.
Definition terminating_callee {F} f n := forall (args : list (panSem.v 64)) p ls sh,
lookup_code guest_table f args=Some (p,(ls,sh)) -> @terminating_budget F p n.
Lemma terminating_of_mapped {F} p n : @mapped_budget F p n -> @terminating_budget F p n.
Proof. intros B s r t M E _. specialize (B _ M); now rewrite E in B. Qed.

(** Re-entering the same program with unchanged data and less clock can
    only reproduce its result if the evaluation runs out of clock. *)
Lemma clock_cycle {F} p (s : state 64 F) k r t :
k < clock s -> evaluate (p,s)=(r,t) -> evaluate (p,set_clock k s)=(r,t) -> r=Some panSem.TimeOut.
Proof.
intros smaller high low. destruct (Classical_Prop.classic (r=Some panSem.TimeOut)) as [done|good]; [exact done|].
pose proof (evaluate_add_clock_eq p (set_clock k s) r t (clock s-k) (conj low good)) as extra.
cbn [clock set_clock] in extra. replace (k+(clock s-k)) with (clock s) in extra by lia.
assert (same : set_clock (clock s) (set_clock k s)=s) by (destruct s; reflexivity).
rewrite same,high in extra. injection extra as equ. apply (f_equal (@clock 64 F)) in equ; cbn [set_clock clock] in equ; lia.
Qed.
Definition double_local key := Assign Local key (Panop Mul [Var Local key;Const (n2w 2)]) : prog 64.
Lemma doubling_step {F} (s : state 64 F) key w :
has_word s key w -> evaluate (double_local key,s)=(None,set_var key (ValWord (word_lsl w 1)) s).
Proof.
intros W. rewrite evaluate_eqn; cbn [double_local evaluate_body eval extra.OPT_MMAP]. rewrite W.
rewrite WORD_MUL_LSL,(WORD_MULT_COMM (n2w (2^1)) w). change ((if is_valid_value s Local key (ValWord (w*n2w 2)%w)
then (None,set_var key (ValWord (w*n2w 2)%w) s) else (Some (@panSem.Error 64),s)) = (None,set_var key (ValWord (w*n2w 2)%w) s)).
unfold is_valid_value; cbn [lookup_kvar]; rewrite W. change (bool_decide (shape_of (ValWord (w*n2w 2)%w) = shape_of (ValWord w))) with (bool_decide (One=One)). rewrite (proj2 (bool_decide_spec _) eq_refl); reflexivity.
Qed.
Lemma update_same_local {F} (s : state 64 F) key w : has_word s key w ->
set_var key (ValWord w) s = s.
Proof.
intro W. unfold set_var. assert (same : locals s |+ (key,ValWord w) = locals s).
{ apply fmap_ext; intro x; rewrite FLOOKUP_UPDATE; destruct (decide _) as [->|diff]; [symmetry; exact W|reflexivity]. }
rewrite same. destruct s; reflexivity.
Qed.
Theorem bounded_doubling {F} g key fuel (s : state 64 F) w r t :
has_word s key w -> word_lsl w (N.of_nat fuel)=n2w 0 ->
evaluate (While g (double_local key),s)=(r,t) -> r<>Some panSem.TimeOut ->
clock s<=N.of_nat fuel+clock t.
Proof.
revert s w r t; induction fuel as [|fuel IH]; intros s w r t W limit original good.
pose proof original as E. rewrite (evaluate_eqn (While g (double_local key))) in E; cbn [evaluate_body] in E;
rewrite fix_clock_evaluate in E.
- change (word_lsl w 0=n2w 0) in limit. unfold word_lsl in limit.
change (n2w (w2n w*1)=n2w 0 :> word 64) in limit; rewrite N.mul_1_r,n2w_w2n in limit; subst w.
destruct (eval s g) as [[[u]|fs|nm fs]|]; try (injection E as <- <-; cbn [clock empty_locals set_locals]; lia).
destruct (negb _); [|injection E as <- <-; lia]. destruct (clock s =? 0) eqn:Z; [injection E as <- _; contradiction|].
apply N.eqb_neq in Z. rewrite (doubling_step (dec_clock s) key _ W) in E.
change (word_lsl (n2w 0 : word 64) 1) with (n2w 0 : word 64) in E.
rewrite (update_same_local (dec_clock s) key _ W) in E.
exfalso; apply good. apply (clock_cycle _ s (clock s-1) r t ltac:(lia) original E).
- pose proof original as E. rewrite (evaluate_eqn (While g (double_local key))) in E; cbn [evaluate_body] in E;
rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[u]|fs|nm fs]|]; try (injection E as <- <-; lia).
destruct (negb _); [|injection E as <- <-; lia]. destruct (clock s =? 0) eqn:Z; [injection E as <- _; contradiction|].
apply N.eqb_neq in Z. rewrite (doubling_step (dec_clock s) key _ W) in E.
set (next := set_var key (ValWord (word_lsl w 1)) (dec_clock s)) in E.
assert (V : has_word next key (word_lsl w 1)).
{ unfold next,has_word; cbn [set_var set_locals locals]; rewrite FLOOKUP_UPDATE; destruct (decide _); congruence. }
assert (limit' : word_lsl (word_lsl w 1) (N.of_nat fuel)=n2w 0).
{ rewrite LSL_ADD; rewrite Nat2N.inj_succ in limit; replace (1+N.of_nat fuel) with (N.succ (N.of_nat fuel)) by lia; exact limit. }
specialize (IH _ _ _ _ V limit' E good); unfold next in IH; cbn [clock set_var set_locals dec_clock set_clock] in IH.
rewrite Nat2N.inj_succ; lia.
Qed.

Fixpoint doubling_fuel (fuel : nat) (w : word 64) : nat := match fuel with
| O => O | S n => if w2n w =? 0 then O else S (doubling_fuel n (word_lsl w 1)) end.
Lemma doubling_fuel_sound fuel w : word_lsl w (N.of_nat fuel)=n2w 0 ->
word_lsl w (N.of_nat (doubling_fuel fuel w))=n2w 0.
Proof.
revert w; induction fuel as [|fuel IH]; intros w limit; [exact limit|].
cbn [doubling_fuel]. destruct (N.eqb_spec (w2n w) 0).
- assert (w=n2w 0) by (apply word_eq_w2n; exact e). subst; reflexivity.
- rewrite Nat2N.inj_succ. replace (N.succ (N.of_nat (doubling_fuel fuel (word_lsl w 1))))
with (1+N.of_nat (doubling_fuel fuel (word_lsl w 1))) by lia.
rewrite <- LSL_ADD. apply IH. rewrite LSL_ADD. rewrite Nat2N.inj_succ in limit.
replace (1+N.of_nat fuel) with (N.succ (N.of_nat fuel)) by lia; exact limit.
Qed.
Definition capacity_ticks (w : word 64) := N.of_nat (doubling_fuel 64 w).
Lemma capacity_ticks_sound {F} g key (s : state 64 F) w r t : has_word s key w ->
evaluate (While g (double_local key),s)=(r,t) -> r<>Some panSem.TimeOut ->
clock s<=capacity_ticks w+clock t.
Proof.
intros W E good. apply (bounded_doubling g key _ s w r t W); [apply doubling_fuel_sound,LSL_LIMIT; reflexivity|exact E|exact good].
Qed.
Definition db_capacity := match function_body guestFn_nodedb_build with
| Dec _ _ _ (Seq loop _) => loop | _ => panLang.Skip end.
Definition db_test := match db_capacity with While g _ => g | _ => Const (n2w 0) end.
Example db_capacity_price : capacity_ticks (n2w 4) = 62.
Proof. vm_compute; reflexivity. Qed.
Theorem db_capacity_cost {F} (s : state 64 F) r t : has_word s (strlit "cap") (n2w 4) ->
evaluate (db_capacity,s)=(r,t) -> r<>Some panSem.TimeOut -> clock s <= 62+clock t.
Proof.
rewrite <- db_capacity_price. exact (capacity_ticks_sound db_test (strlit "cap") s (n2w 4) r t).
Qed.
End Qz25.

Module Qz26.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qza.
Open Scope N_scope.

Import Qzb.

Import Qzc.
Import Ast.
Import string.

Import panProps.
Import Qzd Qzf Qz10 Qze.

Import Qz11.
Import Qz12.


Import Qz14 Qz13 Qz16.
Local Opaque guest_table guestAst.



Import Qz1b Qz1e Qz23 Qz22.
Import Qz1a Qz15.
Import SourceSemantics.
Import HostMemory.
Import Qz24.
Import ffi.
Import semanticsProps.
Local Opaque guest_table guestAst main_body startup_tree.
Lemma mapped_from_guest {F} p n : @guest_budget F p n -> @mapped_budget F p n.
Proof. intros B s [C D]; exact (B _ C). Qed.









Definition source_overhead := 1+(742+553402322211420766820+hash_ticks+8).


Lemma declaration_domain {F} ds (s t : state 64 F) : evaluate_decls s ds = Some t -> memaddrs t = memaddrs s.
Proof. revert s t; induction ds as [|d ds IH]; intros s t E.
- injection E as <-; reflexivity.
- destruct d; rewrite evaluate_decls_cons_cases in E; repeat match type of E with context [match ?x with _ => _ end] => destruct x eqn:?; cbn beta iota zeta in E end; try discriminate E; apply IH in E; exact E.
Qed.
End Qz26.

Module Qz27.
Import Base.
Import string.
Import finite_map.

Import panSem.

Import mlstring.
Import ffi.
Import semanticsProps.
Import Ast HostMemory.
Import FrontendSimplify FrontendStructs.
Import SourceOrder SourceDeclarations SourceSemantics.
Import Qz15 Qz25 Qz26.
Open Scope N_scope.

(** On the actual guest every struct has already been expressed positionally. *)
Lemma guest_struct_elimination : structured = simplified.
Proof. vm_cast_no_check (eq_refl simplified). Qed.

Lemma structured_context : decs_stcnames [] structured=Some [].
Proof. rewrite guest_struct_elimination,<-simplified_eq,pan_simpProof.decs_stcnames_compile_prog.
exact source_declarations_structs_empty. Qed.

(** The two concrete compiler checkpoints accept exactly the source clock
    already provided, including its unused remainder. *)
Theorem structured_entry input s0 k r t :
evaluate_decls (set_structs [] (sourceInitialState input)) guestAst=Some s0 ->
evaluate (entry_call,set_clock k s0)=(r,t) -> r<>Some panSem.Error ->
exists c0 ct, evaluate_decls (set_structs [] (sourceInitialState input)) structured=Some c0 /\
evaluate (entry_call,set_clock k c0)=(r,ct) /\ clock ct=clock t /\ ffi ct=ffi t.
Proof.
intros D E good. rewrite guest_struct_elimination,<-simplified_eq. rewrite <- source_declarations_evaluation in D.
set (initial := set_structs [] (sourceInitialState input)) in *.
assert (start_rel : pan_simpProof.state_rel initial initial (code initial)).
{ split; [unfold initial; reflexivity|]. split; [auto|].
intros f ps p sh lookup. change (FLOOKUP FEMPTY f=Some (ps,(p,sh))) in lookup; discriminate lookup. }
destruct (pan_simpProof.state_rel_evaluate_decls_aux sourceDeclarations initial initial s0 start_rel D) as [c0 [decls rel]].
destruct rel as [R [_ translated]]. exists c0,(set_code (code c0) t). split; [exact decls|].
split; [|split; reflexivity].
replace (set_clock k c0) with (set_code (code c0) (set_clock k s0)) by (rewrite R at 2; destruct s0; reflexivity).
exact (pan_simpProof.compile_correct_aux entry_call (set_clock k s0) r t (code c0) E good translated).
Qed.
End Qz27.

Module Qz28.
(** Clock-indexed counterparts of the Galette pan_globalsProof simulation.
    The declaration setup follows compile_top_semantics_decls. *)
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import finite_map alist.
Import llist.
Import lprefix_lub.
Import string.
Import mlstring.
Import misc.
Import ffi.
Import asm.


Import panLang pan_globals.
Import panSem pan_commonProps panProps.
Open Scope N_scope.
Local Open Scope fmap_scope.
Open Scope hol_string_scope.
Import pan_globalsProof.
Section ClockedGlobals.
Context {a : N} {ffi_t : Type}.
Implicit Types s t : state a ffi_t.
Definition observe_clock k s start :=
let '(r,t) := evaluate (TailCall start [],set_clock k s) in (r,io_events (ffi t)).
Definition observe_decls k s start ds :=
match decs_stcnames [] ds with Some ctx =>
match evaluate_decls (set_structs ctx s) ds with
| Some entry => Some (observe_clock k entry start) | None => None end
| None => None end.
Lemma clock_observation k s start :
observe_clock k s start=(fst (evaluate (TailCall start [],set_clock k s)),io_events (ffi (snd (evaluate (TailCall start [],set_clock k s))))).
Proof. unfold observe_clock; destruct (evaluate _); reflexivity. Qed.
Lemma observe_permutation k s f g start :
observe_clock k (set_code (fperm_code f g (code s)) s) (fperm_name f g start)=observe_clock k s start.
Proof. unfold observe_clock. change (TailCall (fperm_name f g start) []) with (fperm f g (TailCall start [] : prog a)).
rewrite evaluate_fperm'. destruct (evaluate (TailCall start [],set_clock k s)); reflexivity. Qed.
Lemma observe_locals k s start : observe_clock k s start=observe_clock k (set_locals FEMPTY s) start.
Proof.
rewrite !clock_observation. f_equal; rewrite sc_sl; rewrite !evaluate_unfold; cbn [evaluate_body OPT_MMAP]; cbn beta iota;
rewrite code_sl, clock_sl; destruct (lookup_code _ _ _) as [[p0 [nl rsh]]|]; try reflexivity;
destruct (clock (set_clock k s) =? 0); try reflexivity;
rewrite sl_dec_clock; destruct (fix_clock _ _) as [r st]; destruct r as [[| | | |retv|eid exn|ff]|]; reflexivity.
Qed.
Lemma observe_related k ctxt s t start :
state_rel true ctxt s t -> semantics s start <> Fail -> observe_clock k s start = observe_clock k t start.
Proof.
intros rel good. unfold observe_clock. destruct (evaluate (TailCall start [],set_clock k s)) as [r st] eqn:E.
assert (ok : r<>Some Error) by (intros ->; apply good; eapply semantics_fail_one; rewrite E; reflexivity).
destruct (compile_correct (TailCall start []) (set_clock k s) r ctxt (set_clock k t) st
(conj (sr_set_clock _ _ _ _ k rel) (conj E ok))) as (u & T & R).
cbn [compile MAP List.map] in T. rewrite T,(sr_ffi _ _ _ _ R); reflexivity.
Qed.
Lemma observe_wrapper k s s' start start' body rshape args' body' :
FLOOKUP (code s) start = SOME ([],(Seq body (TailCall start' []),rshape)) ->
FLOOKUP (code s) start' = SOME (args',(body',rshape)) ->
evaluate (body,set_locals FEMPTY s)=(NONE,s') ->
clock s'=clock s -> observe_clock (SUC k) s start=observe_clock k s' start'.
Proof.
intros Hm Hm' Hb Hck.
assert (H0 : evaluate (body, set_clock (clock (set_locals FEMPTY s) - clock s) (set_locals FEMPTY s)) =
(NONE, set_clock 0 s')).
{ apply evaluate_clock_sub. split; [|discriminate]. rewrite Hb. f_equal.
rewrite set_clock_set_clock. cbn [clock set_clock]. rewrite N.add_0_l, <- Hck. symmetry; apply set_clock_id. }
rewrite clock_sl, N.sub_diag in H0.
assert (Hnt : (NONE : option (result a)) <> SOME TimeOut) by discriminate.
pose proof (evaluate_add_clock_eq body (set_clock 0 (set_locals FEMPTY s)) NONE (set_clock 0 s') k
(conj H0 Hnt)) as HA.
rewrite !clock_set_clock_, N.add_0_l,!set_clock_set_clock in HA.
assert (Hc : code s'=code s) by (pose proof (evaluate_invariants _ _ _ _ Hb) as (_ & _ & _ & _ & _ & _ & Hc & _); exact Hc).
assert (Hsh : forall rv, fst (evaluate (TailCall start' [],set_clock k s'))=Some (Return rv) -> shape_of rv = rshape).
{ intros rv E. destruct (evaluate (TailCall start' [],set_clock k s')) as [o u] eqn:R; cbn in E; subst o.
destruct (tailcall_facts _ _ _ _ R) as (_ & _ & _ & shape).
destruct (shape rv eq_refl) as (vs & b & rsh & EF & Hr). cbn [code set_clock] in EF.
rewrite Hc,Hm' in EF; injection EF as _ _ <-; exact Hr. }
destruct (init_call_step s s' start start' body rshape k Hm Hsh HA) as [X Y].
rewrite !clock_observation,X,Y; reflexivity.
Qed.
Theorem globals_clock_transfer k :
forall (s t : state a ffi_t) start (code0 : list (decl a)) mgs free_addrs tmem tlocals,
is_true (ALL_DISTINCT (MAP FST (functions code0))) /\
t = set_locals tlocals (set_memory tmem (set_memaddrs (memaddrs s UNION free_addrs)
(set_top_addr (top_addr s + mgs)%w s))) /\
code s = FEMPTY /\
globals s = FEMPTY /\
is_true (byte_aligned (top_addr s)) /\
good_dimindex a /\
mgs = (bytes_in_word * n2w (SUM (MAP size_of_shape (dec_shapes code0))))%w /\
free_addrs = addresses (top_addr s) (SUM (MAP size_of_shape (dec_shapes code0))) /\
DISJOINT (memaddrs s) free_addrs /\
(forall addr', addr' IN memaddrs s -> memory s addr' = tmem addr') /\
(top_addr s + mgs)%w NOTIN memaddrs s /\
w2n (bytes_in_word : word a) * SUM (MAP size_of_shape (dec_shapes code0)) < dimword a /\
is_true (EVERY (fun d => is_function d || is_decl d || is_exn_decl d) code0) /\
semantics_decls s start code0 <> Fail ->
observe_decls k s start code0 = observe_decls (SUC k) t start (compile_top code0 start).
Proof.
intros s t start code0 mgs free_addrs tmem tlocals
(Hd & Ht & Hcode & Hglob & Hal & Hg & Hmgs & Hfree & Hdis & Hmem & Hnot & Hbnd & He & Hsem).
remember (SUM (MAP size_of_shape (dec_shapes code0))) as N0 eqn:HN0.
(* the main function *)
destruct (semantics_decls_has_main' s start code0 Hsem) as (body & rshape & Hmain).
rewrite Hcode, FLOOKUP_FUPDATE_LIST_ALOOKUP in Hmain by exact Hd.
destruct (ALOOKUP (functions code0) start) as [x|] eqn:EA; [|discriminate]. injection Hmain as ->.
assert (Hst' : ~ In (new_main_name code0) (MAP FST (functions code0))).
{ intros Hin. apply (new_main_name_correct code0). apply MEM_is_true_In. exact Hin. }
(* the source declarations *)
unfold semantics_decls in Hsem; unfold observe_decls.
rewrite (decs_stcnames_only_functions [] code0 He) in Hsem |- *.
assert (Hfe : is_true (EVERY (fun d => is_function d || is_decl d || is_exn_decl d) (compile_top code0 start))).
{ apply (EVERY_mono (fun d => is_function d || is_exn_decl d)); [|apply compile_top_only_functions_or_exns].
intros [] Hx; cbn in *; congruence. }
rewrite (decs_stcnames_only_functions [] _ Hfe).
destruct (evaluate_decls (set_structs [] s) code0) as [s1|] eqn:Es; [|contradiction Hsem; reflexivity].
cbn beta iota in Hsem.
subst t mgs free_addrs.
set (ctxt0 := {| pan_globals.globals := FEMPTY; globals_size := n2w 0;
max_globals_size := (bytes_in_word * n2w N0)%w |} : context a).
destruct (compile_decs ctxt0 (fperm_decs start (new_main_name code0) (resort_decls code0)))
as [ndecls [nfuns [nexns nctxt]]] eqn:Ec.
set (L := MAP (fun '(x, (y, (z, w))) => (x, (y, (compile nctxt z, w))))
(functions (fperm_decs start (new_main_name code0) code0))).
assert (Hfun : functions (compile_top code0 start) =
(start, ([], (Seq (nested_seq ndecls) (TailCall (new_main_name code0) []), rshape))) :: L).
{ unfold compile_top. rewrite EA. cbn zeta. rewrite dec_shapes_fperm_decs, dec_shapes_resort_decls_def, <- HN0.
fold ctxt0. rewrite Ec. rewrite functions_append.
rewrite (functions_exns nexns) by (rewrite (compile_decs_exns_are_exns _ _ _ _ _ _ Ec); apply EVERY_FILTER_self).
cbn [app functions name params panLang.body fun_decl_return MAP List.map]. f_equal.
apply (compile_top_funs _ _ _ _ _ _ _ _ Ec). }
pose proof (evaluate_decls_exns_wf _ _ _ Es) as (D & F & W).
rewrite evaluate_decls_only_functions_and_exns_SOME.
2: { rewrite (exceptions_compile_top code0 start _ EA).
split; [apply compile_top_only_functions_or_exns|].
split; [exact (compile_top_shape_wf (set_structs [] s) code0 s1 start (conj Es He))|].
split; [exact D|split; [|exact W]].
apply EVERY_In. intros [eid sh] Hin. apply bool_decide_spec.
pose proof (proj1 (EVERY_In _ _) F _ Hin) as X. cbn in X. apply bool_decide_spec in X. exact X. }
cbn beta iota.
set (T1 := set_eshapes _ _).
(* the source declarations, in resorted order *)
rewrite <- (resort_decls_evaluate (set_structs [] s) code0 He) in Es.
unfold resort_decls in Es. rewrite (FILTER_is_name_nil _ He) in Es. cbn [app] in Es.
rewrite !evaluate_decls_append in Es.
destruct (evaluate_decls (set_structs [] s) (FILTER is_exn_decl code0)) as [S1|] eqn:E1;
cbn beta iota in Es; [|discriminate].
rewrite evaluate_decls_append in Es.
destruct (evaluate_decls S1 (FILTER is_decl code0)) as [S2|] eqn:E2; cbn beta iota in Es; [|discriminate].
pose proof (evaluate_decls_only_exn_decls _ _ _ (conj (EVERY_FILTER_self _ _) E1)) as HS1.
pose proof (evaluate_decls_only_functions _ _ _ (conj (EVERY_FILTER_self _ _) Es)) as Hs1.
pose proof (evaluate_decls_functions _ _ _ E2) as Hc2. rewrite functions_FILTER' in Hc2.
pose proof (compile_decs_FILTER_decs _ _ _ _ _ _ Ec) as EcD.
rewrite FILTER_is_decl_fperm, FILTER_is_decl_resort in EcD.
pose proof (w2n_bw Hg) as Hbw.
assert (HsrI : state_rel false ctxt0 S1 (set_locals FEMPTY T1)).
{ rewrite HS1. unfold state_rel, T1, ctxt0.
cbn [locals globals structs code eshapes memory memaddrs sh_memaddrs clock be ffi base_addr top_addr
set_locals set_memory set_memaddrs set_top_addr set_eshapes set_code set_structs
pan_globals.globals max_globals_size].
split; [word_ring|]. split; [intros C; discriminate C|].
split; [reflexivity|split; [reflexivity|]].
split; [rewrite (exceptions_compile_top code0 start _ EA), (proj1 (proj2 (proj2 (exceptions_FILTER_is_function _))));
reflexivity|].
split; [reflexivity|split; [reflexivity|split; [reflexivity|]]].
split; [intros v0 val Hv; rewrite Hglob in Hv; discriminate|].
split; [apply FEVERY_FEMPTY|].
split; [intros x Hx; apply IN_UNION; left; exact Hx|].
split; [reflexivity|]. split; [exact Hmem|]. split; [reflexivity|].
split; [intros f vs p r Hf; rewrite Hcode in Hf; discriminate|].
split; [intros v1 v2 sh1 a1 sh2 a2 (_ & Hq1 & _); rewrite Hglob in Hq1; discriminate|].
split.
- intros Hin. apply IN_UNION in Hin as [Hin|Hin]; [exact (Hnot Hin)|].
apply in_addresses in Hin as (i & Hi & Hlt).
assert (E : ((n2w N0 : word a) * bytes_in_word)%w = (n2w i * bytes_in_word)%w).
{ apply (proj1 (WORD_EQ_ADD_LCANCEL (top_addr s) _ _)). rewrite <- Hi. word_ring. }
apply n2w_mul_bw_inj in E; [lia|exact Hg| |].
+ rewrite <- Hbw, N.mul_comm. exact Hbnd.
+ apply (N.le_lt_trans _ (N0 * (dimindex a / 8))); [apply N.mul_le_mono_r; lia|].
rewrite <- Hbw, N.mul_comm. exact Hbnd.
- split; [apply byte_aligned_add; split; [exact Hal|apply byte_aligned_bytes_in_word_mul, Hg]|exact Hg]. }
assert (HD0 : SUM (MAP size_of_shape (dec_shapes (FILTER is_decl code0))) = N0)
by (rewrite (proj1 (proj2 (proj2 (dec_shapes_FILTER code0)))); exact (eq_sym HN0)).
destruct (evaluate_decls_init_globals_lemma S1 (FILTER is_decl code0) S2 ndecls [] [] nctxt ctxt0
(set_locals FEMPTY T1) (addresses (top_addr s) N0)) as (t2 & Et2 & Hr2 & Hck2 & Hff2 & Hlc2 & Hal2).
{ split; [exact E2|]. split; [apply EVERY_FILTER_self|]. split; [exact EcD|]. split; [exact HsrI|].
rewrite HD0. split.
{ f_equal. unfold T1, ctxt0. cbn [top_addr set_locals set_memory set_memaddrs set_top_addr set_eshapes set_code
set_structs globals_size]. word_ring. }
split; [rewrite HS1; exact Hdis|].
split; [intros x Hx; apply IN_UNION; right; exact Hx|].
split; [apply (proj1 aligned_0)|].
split; [rewrite HS1; exact Hcode|].
split; [intros v0 sh addr' (Hq & _); rewrite HS1 in Hq; cbn [globals set_eshapes set_structs] in Hq;
rewrite Hglob in Hq; discriminate|].
exact Hbnd. }
set (start' := new_main_name code0) in *.
set (M := functions (fperm_decs start start' code0)) in *.
assert (HdM : is_true (ALL_DISTINCT (MAP FST M))) by (apply ALL_DISTINCT_fperm_decs, Hd).
assert (HdL : is_true (ALL_DISTINCT (MAP FST L))) by (unfold L; rewrite MAP_FST_compile_fn; exact HdM).
assert (HnM : ALOOKUP M start = NONE).
{ apply ALOOKUP_NONE. intros Hm. apply MEM_is_true_In in Hm. unfold M in Hm.
rewrite MAP_FST_functions_fperm in Hm. apply in_map_iff in Hm as (n & Hn & Hin).
assert (n = start') by (rewrite <- (fperm_name_cancel start start' n), Hn; apply fperm_name_self).
subst n. exact (Hst' Hin). }
assert (HnL : ALOOKUP L start = NONE) by (unfold L; rewrite ALOOKUP_MAP4; cbn; rewrite HnM; reflexivity).
assert (HM' : ALOOKUP M start' = SOME ([], (fperm start start' body, rshape))).
{ unfold M. rewrite <- (fperm_name_self start start') at 2. rewrite ALOOKUP_fperm, EA. reflexivity. }
assert (HL' : ALOOKUP L start' = SOME ([], (compile nctxt (fperm start start' body), rshape)))
by (unfold L; rewrite ALOOKUP_MAP4; cbn beta; rewrite HM'; reflexivity).
assert (HcT1 : code T1 = (FEMPTY |+ (start, ([], (Seq (nested_seq ndecls) (TailCall start' []), rshape)))) |++ L).
{ unfold T1. cbn [code set_eshapes set_code set_structs set_locals set_memory set_memaddrs set_top_addr].
rewrite Hcode, Hfun. reflexivity. }
assert (Hinit : observe_clock (SUC k) T1 start = observe_clock k t2 start').
{ apply (observe_wrapper k T1 t2 start start' (nested_seq ndecls) rshape [] (compile nctxt (fperm start start' body))).
- rewrite HcT1, FLOOKUP_FUPDATE_LIST_ALOOKUP, HnL by exact HdL; apply FLOOKUP_UPDATE_SAME_.
- rewrite HcT1, FLOOKUP_FUPDATE_LIST_ALOOKUP, HL' by exact HdL; reflexivity.
- exact Et2.
- exact Hck2. }
rewrite Hinit.
pose proof (semantics_fperm s1 start start' start) as Hsf. rewrite fperm_name_self in Hsf.
pose proof (observe_permutation k s1 start start' start) as Hobs. rewrite fperm_name_self in Hobs.
set (C := fperm_code start start' (code s1)) in Hsf,Hobs.
assert (HC : C = FEMPTY |++ M).
{ unfold C, M. rewrite Hs1. cbn [code set_code]. rewrite Hc2, HS1. cbn [code set_eshapes set_structs].
rewrite Hcode, ?FUPDATE_LIST_nil_, functions_FILTER, fperm_code_FUPDATE_LIST_functions. cbn [FUPDATE_LIST FOLDL]. rewrite fperm_code_FEMPTY.
reflexivity. }
rewrite <- Hobs,(observe_locals k (set_code C s1)). f_equal. apply (observe_related k nctxt).
- assert (HCrel : forall f vs p r, FLOOKUP C f = SOME (vs, (p, r)) ->
FLOOKUP (code t2) f = SOME (vs, (compile nctxt p, r))).
{ intros f vs p r Hf. rewrite HC, FLOOKUP_FUPDATE_LIST_ALOOKUP in Hf by exact HdM.
destruct (ALOOKUP M f) as [y|] eqn:EM; [injection Hf as ->|discriminate].
pose proof (evaluate_invariants _ _ _ _ Et2) as (_ & _ & _ & _ & _ & _ & Hct & _).
rewrite Hct. change (code (set_locals FEMPTY T1)) with (code T1).
rewrite HcT1, FLOOKUP_FUPDATE_LIST_ALOOKUP by exact HdL.
unfold L. rewrite ALOOKUP_MAP4. cbn beta. fold M. rewrite EM. reflexivity. }
pose proof (sr_code_locals false nctxt S2 t2 C Hr2 HCrel) as G.
rewrite Hlc2 in G. rewrite Hs1. exact G.
- rewrite <- semantics_empty_locals, Hsf. exact Hsem.
Qed.


End ClockedGlobals.
End Qz28.

Module Qz29.
(** Clock-indexed counterparts of the Galette pan_globalsProof simulation.
    The declaration setup follows compile_top_semantics_decls. *)
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import finite_map alist.
Import llist.
Import lprefix_lub.
Import string.
Import mlstring.
Import misc.
Import ffi.
Import asm.


Import panLang pan_globals.
Import panSem pan_commonProps panProps.
Open Scope N_scope.
Local Open Scope fmap_scope.
Open Scope hol_string_scope.
Import pan_globalsProof.

Import SourceOrder SourceFacts SourceAllocation SourceDeclarations SourceSemantics Parameters.
Import Ast HostMemory.
Import FrontendSimplify FrontendStructs FrontendGlobals.
Import Qz27 Qz28 Qz15 Qz25 Qz26.
Local Opaque structured simplified guestAst sourceDeclarations.

Definition lowered_initial input mem ls :=
let s := sourceInitialState input in
set_locals ls (set_memory mem (set_memaddrs (memaddrs s UNION addresses (top_addr s) globalsWords)
(set_top_addr (top_addr s+bytes_in_word*n2w globalsWords)%w s))).
Lemma structured_nonfail input : sourceBehaviour input<>Fail ->
semantics_decls (sourceInitialState input) (strlit "main") structured<>Fail.
Proof.
intro src. rewrite guest_struct_elimination,<-simplified_eq.
set (s := sourceInitialState input). assert (rel : pan_simpProof.state_rel s s (code s)).
{ split; [reflexivity|]. split; [auto|]. intros f vs p sh E; discriminate E. }
rewrite <- (pan_simpProof.state_rel_imp_semantics_decls s s sourceDeclarations (strlit "main")).
- rewrite source_declarations_semantics; exact src.
- split; [exact rel|]. split; [exact source_distinct_names|]. split; [reflexivity|]. split; [reflexivity|].
rewrite source_declarations_semantics; exact src.
Qed.
Example structured_global_words : SUM (MAP size_of_shape (dec_shapes structured))=globalsWords.
Proof. vm_compute; reflexivity. Qed.
Lemma structured_names : ALL_DISTINCT (MAP FST (functions structured)).
Proof. rewrite guest_struct_elimination,<-simplified_eq,pan_to_wordProof.function_names_compile_prog. exact source_distinct_names. Qed.
Theorem guest_globals_observe input mem ls k :
(forall addr, ordinaryDomain addr -> sourceMemory addr = mem addr) ->
sourceBehaviour input<>Fail ->
observe_decls k (sourceInitialState input) (strlit "main") structured =
observe_decls (SUC k) (lowered_initial input mem ls) (strlit "main") FrontendGlobals.globals.
Proof.
intros memory_ok src. rewrite <-globals_eq.
pose proof (source_globals_allocatable input) as alloc. unfold pan_to_wordProof.globals_allocatable in alloc.
rewrite source_structs_empty in alloc; cbn [THE] in alloc. rewrite source_globals_size in alloc.
destruct alloc as (_ & disjoint & outside & fits).
apply (globals_clock_transfer k _ _ _ _ (bytes_in_word*n2w globalsWords)%w
(addresses (top_addr (sourceInitialState input)) globalsWords) mem ls).
split; [exact structured_names|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
split; [vm_compute; reflexivity|]. split; [vm_compute; intuition congruence|].
split; [now rewrite structured_global_words|]. split; [now rewrite structured_global_words|].
split; [exact disjoint|]. split; [exact memory_ok|]. split; [exact outside|].
split; [rewrite structured_global_words,N.mul_comm; exact fits|]. split.
- rewrite <-structured_eq; apply pan_structsProof.compile_top_no_names.
- apply structured_nonfail; exact src.
Qed.
Lemma extract_clocked_run {a F} k (s : state a F) start ds r events :
observe_decls k s start ds=Some (r,events) ->
exists ctx entry t, decs_stcnames [] ds=Some ctx /\
evaluate_decls (set_structs ctx s) ds=Some entry /\
evaluate (TailCall start [],set_clock k entry)=(r,t) /\ io_events (ffi t)=events.
Proof.
unfold observe_decls,observe_clock. destruct (decs_stcnames [] ds) as [c|]; [|discriminate].
destruct (evaluate_decls _ ds) as [u|] eqn:D; [|discriminate]. destruct (evaluate _) as [q t] eqn:E.
intro eq; injection eq as <- <-. exists c,u,t; repeat split; assumption.
Qed.
End Qz29.

Module Qz2a.
(** Clock-indexed counterparts of the Galette pan_globalsProof simulation.
    The declaration setup follows compile_top_semantics_decls. *)
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import finite_map alist.
Import llist.
Import lprefix_lub.
Import string.
Import mlstring.
Import misc.
Import ffi.
Import asm.


Import panLang pan_globals.
Import panSem pan_commonProps panProps.
Open Scope N_scope.
Local Open Scope fmap_scope.
Open Scope hol_string_scope.
Import pan_globalsProof.

Import SourceOrder SourceFacts SourceAllocation SourceDeclarations SourceSemantics Parameters.
Import Ast HostMemory.
Import FrontendSimplify FrontendStructs FrontendGlobals.
Import Qz27 Qz28 Qz15 Qz25 Qz26.
Import pair.
Import pan_to_crep crepLang.
Import crepSem.
Import pan_to_crepProof.
Import semanticsProps.
Import FrontendCrep.
Import Qz29.
Lemma guest_uninlined : FrontendCrep.crep=pan_to_crep.compile_to_crep FrontendGlobals.globals.
Proof. vm_cast_no_check (eq_refl FrontendCrep.crep). Qed.

Definition crep_outcome (r : option (crepSem.result 64)) (out : outcome) :=
match r with Some (crepSem.FinalFFI f) => out=FFI_outcome f
| Some (crepSem.Return _) => out=Success | _ => False end.
Section Entry.
Context {F : Type}.
Lemma crep_run k (s : panSem.state 64 F) (t : crepSem.state 64 F) ds start r final out :
state_rel s t -> ALL_DISTINCT (MAP FST (functions ds)) ->
panSem.code s=alist_to_fmap (functions ds) -> code t=alist_to_fmap (compile_to_crep ds) ->
panSem.locals s=FEMPTY -> EVERY (panProps.localised_prog ∘ FST ∘ SND ∘ SND) (functions ds) ->
size_of_eids ds<dimword 64 -> FDOM (panSem.eshapes s)=FDOM (get_eids_from_decls ds) ->
panSem.evaluate (panLang.Call None start [],panSem.set_clock k s)=(r,final) -> source_outcome r out ->
exists res u, evaluate (Call None start [],set_clock k t)=(res,u) /\ crep_outcome res out /\
panSem.clock final=clock u /\ panSem.ffi final=ffi u.
Proof.
intros Hs Hd Hsc Htc Hsl Hloc Hsz Hfd E O.
set (ctx := mk_ctxt FEMPTY (make_funcs (functions ds)) 0 (get_eids_from_decls ds)).
assert (Hcr : code_rel ctx (panSem.code s) (code t)) by
(rewrite Hsc,Htc; apply mk_ctxt_code_imp_code_rel; split; assumption).
assert (Her : excp_rel (eids ctx) (panSem.eshapes s)) by (apply get_eids_imp_excp_rel; split; assumption).
assert (Hlr : locals_rel ctx (panSem.locals s) (locals t)) by (rewrite Hsl; apply mk_ctxt_imp_locals_rel).
destruct (pc_compile_correct (panLang.Call None start []) (panSem.set_clock k s) r final (set_clock k t) ctx)
as (res & u & run & rel & _ & _ & post).
{ split; [exact E|]. split; [intros ->; exact O|]. split; [unfold state_rel in *; cbn; intuition|].
split; [exact Hcr|]. split; [exact Her|]. split; [exact Hlr|reflexivity]. }
exists res,u. split; [exact run|]. destruct rel as (_ & _ & _ & _ & _ & C & _ & ff & _).
split; [|auto]. destruct r as [[| | | |v|tag value|io]|]; try contradiction; subst res; exact O.
Qed.

Lemma crep_decls_at k (s : panSem.state 64 F) (t : crepSem.state 64 F) ds start ctx s0 r final out :
state_rel (panSem.set_structs [] s) t -> ALL_DISTINCT (MAP FST (functions ds)) ->
panSem.code s=FEMPTY -> code t=alist_to_fmap (compile_to_crep ds) ->
panSem.locals s=FEMPTY -> panSem.eshapes s=FEMPTY ->
EVERY (panProps.localised_prog ∘ FST ∘ SND ∘ SND) (functions ds) ->
EVERY (fun d => is_function d || is_exn_decl d) ds -> size_of_eids ds<dimword 64 ->
panSem.decs_stcnames [] ds=Some ctx -> panSem.evaluate_decls (panSem.set_structs ctx s) ds=Some s0 ->
panSem.evaluate (panLang.Call None start [],panSem.set_clock k s0)=(r,final) -> source_outcome r out ->
exists res u, evaluate (Call None start [],set_clock k t)=(res,u) /\ crep_outcome res out /\
panSem.clock final=clock u /\ panSem.ffi final=ffi u.
Proof.
intros Hs Hd Hsc Htc Hl Hse Hloc Hfe Hsz names D E O.
assert (C : ctx=[]).
{ rewrite panProps.decs_stcnames_only_functions in names; [congruence|].
unfold is_true in *; rewrite EVERY_Forall in *; eapply Forall_impl; [|exact Hfe].
intros []; cbn; congruence. }
subst ctx. pose proof (panProps.evaluate_decls_only_funs_and_exn_decls _ _ _ (conj Hfe D)) as shape.
apply (crep_run k s0 t ds start r final out); try assumption.
all: rewrite shape; cbn [panSem.set_structs panSem.eshapes panSem.code panSem.locals panSem.set_code panSem.set_eshapes]; rewrite ?Hsc,?Hse.
- exact Hs.
- apply fmap_ext; intro name. rewrite FLOOKUP_FEMPTY_FUPDATE_LIST_distinct,FLOOKUP_alist_to_fmap; [reflexivity|].
apply ALL_DISTINCT_iff; exact Hd.
- exact Hl.
- apply functional_extensionality; intro key; apply propositional_extensionality.
rewrite FDOM_FEMPTY_FUPDATE_LIST. unfold get_eids_from_decls; cbv zeta; unfold FDOM.
rewrite FLOOKUP_alist_to_fmap. split.
+ intros Hin E0; apply ALOOKUP_None_iff in E0; apply E0.
rewrite map_fst_MAP2_pair by (rewrite LENGTH_GENLIST'; reflexivity); exact Hin.
+ intro Hn. destruct (in_dec (fun x y => decide (x=y)) key (map fst (exceptions ds))) as [yes|no]; [exact yes|].
exfalso; apply Hn,ALOOKUP_None_iff. rewrite map_fst_MAP2_pair by (rewrite LENGTH_GENLIST'; reflexivity); exact no.
Qed.
End Entry.

Definition guest_crep_initial input mem :=
pan_to_wordProof.crep_state (lowered_initial input mem FEMPTY) FrontendGlobals.globals mem.
Lemma guest_crep_code input mem : code (guest_crep_initial input mem)=alist_to_fmap FrontendCrep.crep.
Proof. unfold guest_crep_initial,pan_to_wordProof.crep_state; cbn [code]; rewrite crep_eq; reflexivity. Qed.
Lemma global_shape_limit : size_of_eids FrontendGlobals.globals < dimword 64.
Proof. vm_compute; reflexivity. Qed.
Local Opaque FrontendGlobals.globals FrontendCrep.crep structured.
End Qz2a.

Module Qz2b.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import Qz1.

Import Qz2.
Import Qz9 Qz2a Qz25 Qz15 Qz26.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Definition priced_crep_state {a F} (s : crepSem.state a F) :=
crepSem.set_code (FMAP_MAP2 (fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (crepSem.code s)) s.
Definition guest_loop_context := crep_to_loop.mk_ctxt (ISA riscv_config) FEMPTY (make_funcs FrontendCrep.crep) 0.
Lemma entry_label : find_lab guest_loop_context (strlit "main")=first_name.
Proof. vm_compute; reflexivity. Qed.
Lemma entry_code_relation : code_rel2 guest_loop_context (alist_to_fmap FrontendCrep.crep) (fromAList FrontendLoops.loops).
Proof.
rewrite <-loops_eq. apply (mk_ctxt_code_imp_code_rel2 _ _ (strlit "main") (match ALOOKUP FrontendCrep.crep (strlit "main") with Some (_,p)=>p|_=>crepLang.Skip end)).
split; vm_compute; reflexivity.
Qed.
Definition guest_loop_initial input mem k target_mem :=
loop_state (guest_crep_initial input mem) (ISA riscv_config) FrontendCrep.crep k target_mem.
Definition guest_entry_grade input mem k := crep_steps (crepLang.Call None (strlit "main") [])
(priced_crep_state (crepSem.set_clock k (guest_crep_initial input mem))).
Definition loop_outcome (r : option (loopSem.result 64)) (out : outcome) :=
match r with Some (loopSem.FinalFFI f)=>out=FFI_outcome f | Some (loopSem.Result _)=>out=Success | _=>False end.
End Qz2b.

Module Qz2c.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import Qz1.

Import Qz2.
Import Qz3 Qz4 Qz5 Qz6 Qz7 Qz8.
Local Open Scope fmap_scope.
Import Qz9.
Section Segments.
Context {a : N}.
Fixpoint segment_cost (p : crepLang.prog a) : N :=
match p with
| crepLang.Dec _ e q => comparison_cost e + segment_cost q
| crepLang.Seq q r => segment_cost q + segment_cost r
| crepLang.If e q r => comparison_cost e + N.max (segment_cost q) (segment_cost r) + 1
| crepLang.While e q => comparison_cost e + 2
| crepLang.Call k name es => comparisons es + match k with
| None=>0 | Some (_,None)=>1 | Some (_,Some (_,h))=>segment_cost h+3 end
| _ => match crep_block_ticks p with Some x=>x|None=>0 end end.
Fixpoint loop_rate (p : crepLang.prog a) : N :=
match p with
| crepLang.Dec _ _ q => loop_rate q
| crepLang.Seq q r | crepLang.If _ q r => N.max (loop_rate q) (loop_rate r)
| crepLang.While e q => N.max (comparison_cost e+segment_cost q) (loop_rate q)
| crepLang.Call (Some (_,Some (_,h))) _ _ => loop_rate h
| _=>0 end.
Context {F : Type}.
Variable code0 : fmap funname (list N * crepLang.prog a).
Variable rate : N.
Definition table_rate := forall name ns p, FLOOKUP code0 name=Some (ns,p) ->
segment_cost p<=rate /\ loop_rate p<=rate.
Definition segment_bound (g : @grader a F) cap := forall p s r u,
crepSem.code s=code0 -> loop_rate p<=rate -> crepSem.clock s < cap ->
crepSem.evaluate (p,s)=(r,u) -> r<>Some crepSem.Error ->
g p s <= segment_cost p + rate*(crepSem.clock s-crepSem.clock u).
Lemma cost_chain x y b1 b2 k m n :
m<=k -> n<=m -> x<=b1+rate*(k-m) -> y<=b2+rate*(m-n) ->
x+y<=b1+b2+rate*(k-n).
Proof. intros; replace (k-n) with ((k-m)+(m-n)) by lia; rewrite N.mul_add_distr_l; lia. Qed.
Lemma call_segment lower cap s k name es r u :
table_rate -> segment_bound lower cap -> crepSem.code s=code0 -> loop_rate (crepLang.Call k name es)<=rate ->
crepSem.clock s<=cap -> crepSem.evaluate (crepLang.Call k name es,s)=(r,u) -> r<>Some crepSem.Error ->
grade_layer lower (crepLang.Call k name es) s <= segment_cost (crepLang.Call k name es)+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros tab small C loop_ok lim E ok.
cbn [grade_layer]; unfold call_parts; cbn [segment_cost].
rewrite crepSem.evaluate_eqn in E; cbn [crepSem.evaluate_body] in E.
destruct (OPT_MMAP (crepSem.eval s) es) as [args|] eqn:args_ok; [|injection E as <- _; congruence].
unfold crepSem.lookup_code in E.
destruct (FLOOKUP (crepSem.code s) name) as [[ns p]|] eqn:L; [|injection E as <- _; congruence].
destruct (andb _ _) eqn:valid; [|injection E as <- _; congruence].
cbv beta iota in E; rewrite ?crepSem.fix_clock_evaluate in E.
destruct (match k with None=>false|Some (rts,_)=>negb (ALL_DISTINCT rts) end) eqn:ret_ok; [injection E as <- _; congruence|].
destruct (crepSem.clock s=?0) eqn:fuel.
{ destruct k as [[vs [[eid h]|]]|]; cbn [call_exit_price]; generalize (rate*(crepSem.clock s-crepSem.clock u)); lia. }
apply N.eqb_neq in fuel.
set (sb:=crepSem.set_locals (FEMPTY |++ ZIP(ns,args)) (crepSem.dec_clock s)) in *.
rewrite crepSem.fcl_evaluate in E. destruct (crepSem.evaluate (p,sb)) as [br mid] eqn:body_run.
assert (body_ok : br<>Some crepSem.Error) by (intros ->; injection E as <- _; congruence).
rewrite C in L; destruct (tab _ _ _ L) as [base_p loops_p].
assert (clock_b : crepSem.clock sb=crepSem.clock s-1) by reflexivity.
pose proof (crepSem.evaluate_clock _ _ _ _ body_run) as monotone.
pose proof (small p sb br mid C loops_p ltac:(lia) body_run body_ok) as bound.
assert (paid : lower p sb <= rate*(crepSem.clock s-crepSem.clock mid)).
{ replace (crepSem.clock s-crepSem.clock mid) with (1+(crepSem.clock sb-crepSem.clock mid)) by lia.
rewrite N.mul_add_distr_l,N.mul_1_r; lia. }
destruct br as [[ | | n | n | vs | eid | f]|]; try (injection E as <- _; congruence).
all: destruct k as [[rts [[tag h]|]]|]; cbn [call_exit_price] in *.
all: repeat match type of E with context [if ?test then _ else _] => destruct test eqn:? in E |- * end.
all: repeat match type of E with context [match OPT_MMAP ?f ?xs with _=>_ end] => destruct (OPT_MMAP f xs) eqn:? in E |- * end.
all: try solve [injection E as <- _; congruence].
all: try solve [injection E as <- <-; cbn [crepSem.empty_locals crepSem.set_locals crepSem.clock]; lia].
set (sh:=crepSem.set_locals (crepSem.locals s) mid) in *.
assert (Cmid : crepSem.code sh=code0) by (rewrite <-C; exact (crepProps.evaluate_code_invariant _ _ _ _ body_run)).
pose proof (small h sh r u Cmid loop_ok ltac:(change (crepSem.clock mid<cap); lia) E ok) as bound_h.
pose proof (crepSem.evaluate_clock _ _ _ _ E) as left_h.
change (crepSem.clock sh) with (crepSem.clock mid) in *.
replace (crepSem.clock s-crepSem.clock u) with ((crepSem.clock s-crepSem.clock mid)+(crepSem.clock mid-crepSem.clock u)) by lia.
rewrite N.mul_add_distr_l; lia.
Qed.
Lemma layer_segment lower cap : table_rate -> segment_bound lower cap ->
forall p s r u, crepSem.code s=code0 -> loop_rate p<=rate -> crepSem.clock s<=cap ->
crepSem.evaluate (p,s)=(r,u) -> r<>Some crepSem.Error ->
grade_layer lower p s <= segment_cost p+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros table small p. induction p using crepProps.cprog_nested_ind; intros s outcome u C R cap_ok E ok;
try solve [cbn [segment_cost grade_layer crep_block_ticks]; apply N.le_add_r];
try solve [eapply call_segment; eassumption].
all: cbn [segment_cost grade_layer loop_rate] in *; rewrite crepSem.evaluate_eqn in E; cbn [crepSem.evaluate_body] in E;
rewrite ?crepSem.fcl_evaluate in E.
- unfold declaration_price. destruct (crepSem.eval s e) as [w|]; [|injection E as <- _; congruence].
set (st:=crepSem.set_locals (crepSem.locals s |+ (v,w)) s) in *.
destruct (crepSem.evaluate (p,st)) as [x t] eqn:run. injection E as <- <-.
specialize (IHp st x t C R cap_ok run ok). change (crepSem.clock st) with (crepSem.clock s) in IHp.
cbn [crepSem.clock crepSem.set_locals]; lia.
- unfold sequence_price. destruct (crepSem.evaluate (p1,s)) as [o st] eqn:A.
assert (okay : o<>Some crepSem.Error) by (intros ->; injection E as <- _; congruence).
pose proof (IHp1 _ _ _ C ltac:(lia) cap_ok A okay) as left.
destruct o; [injection E as <- <-; lia|].
pose proof (crepSem.evaluate_clock _ _ _ _ A).
pose proof (crepSem.evaluate_clock _ _ _ _ E).
assert (cs : crepSem.code st=code0) by (rewrite <-C; exact (crepProps.evaluate_code_invariant _ _ _ _ A)).
specialize (IHp2 _ _ _ cs ltac:(lia) ltac:(lia) E ok). eapply cost_chain; eassumption.
- unfold branch_price. destruct (crepSem.eval s e) as [[w]|]; [|injection E as <- _; congruence].
destruct (negb _) eqn:T; [specialize (IHp1 _ _ _ C ltac:(lia) cap_ok E ok)|specialize (IHp2 _ _ _ C ltac:(lia) cap_ok E ok)]; lia.
- unfold loop_grade. destruct (crepSem.eval s e) as [[w]|]; [|injection E as <- _; congruence].
destruct (negb _) eqn:guard; [|generalize (rate*(crepSem.clock s-crepSem.clock u)); lia].
destruct (crepSem.clock s=?0) eqn:fuel; [apply N.le_0_l|]. apply N.eqb_neq in fuel.
set (entry:=crepSem.dec_clock s) in *.
destruct (crepSem.evaluate (p,entry)) as [x st] eqn:body.
assert (body_ok : x<>Some crepSem.Error) by (intros ->; injection E as <- _; congruence).
assert (entry_clock : crepSem.clock entry=crepSem.clock s-1) by reflexivity.
pose proof (crepSem.evaluate_clock _ _ _ _ body) as monotone.
pose proof (IHp entry x st C ltac:(lia) ltac:(lia) body body_ok) as body_bound.
assert (paid : comparison_cost e+grade_layer lower p entry <= rate*(crepSem.clock s-crepSem.clock st)).
{ replace (crepSem.clock s-crepSem.clock st) with (1+(crepSem.clock entry-crepSem.clock st)) by lia.
rewrite N.mul_add_distr_l,N.mul_1_r; lia. }
assert (cs : crepSem.code st=code0) by (rewrite <-C; exact (crepProps.evaluate_code_invariant _ _ _ _ body)).
destruct x as [[ | | [|j] | [|j] | | | ]|]; cbn [loop_rest]; try solve [injection E as <- <-; lia].
all: pose proof (small (crepLang.While e p) _ _ _ cs R ltac:(lia) E ok) as more;
cbn [segment_cost] in more; pose proof (crepSem.evaluate_clock _ _ _ _ E) as monotone2;
replace (crepSem.clock s-crepSem.clock u) with ((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u)) by lia;
rewrite N.mul_add_distr_l; lia.
Qed.
Theorem crep_steps_bound : table_rate -> forall p (s : crepSem.state a F) r u, crepSem.code s=code0 -> loop_rate p<=rate ->
crepSem.evaluate (p,s)=(r,u) -> r<>Some crepSem.Error ->
crep_steps p s<=segment_cost p+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intro tab. assert (all : forall n, segment_bound (execution_grade n) (N.of_nat (Datatypes.S n))).
{ induction n as [|n IH]; intros p s r u C R cap_ok E ok; cbn [execution_grade].
- eapply (layer_segment _ 0 tab); try eassumption; [intros p0 st rr t H1 H2 H3; lia|lia].
- eapply (layer_segment _ _ tab IH); try eassumption; lia. }
intros p s r u C R E ok; eapply all; try eassumption; lia.
Qed.
End Segments.
End Qz2c.

Module Qz2d.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import Qz1.

Import Qz2.
Import Qz9 Qz2a Qz25 Qz15 Qz26.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qz2b Qz2c.
Definition normalized_rate (ds : list (funname * (list N * crepLang.prog 64))) :=
List.fold_right (fun f acc => let p:=crep_arith.simp_prog (snd (snd f)) in
N.max (N.max (segment_cost p) (loop_rate p)) acc) 0 ds.
Lemma normalized_rate_sound ds :
table_rate (FMAP_MAP2 (fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap ds)) (normalized_rate ds).
Proof.
intros name ns p H; rewrite FLOOKUP_FMAP_MAP2,FLOOKUP_alist_to_fmap in H.
destruct (ALOOKUP ds name) as [[args body]|] eqn:L; [|discriminate]. injection H as <- <-.
apply ALOOKUP_In in L. induction ds as [|[f [xs q]] ds IH]; [contradiction|].
destruct L as [A|L]; cbn [normalized_rate List.fold_right snd].
- injection A as _ -> ->; lia.
- specialize (IH L); fold (normalized_rate ds); lia.
Qed.
Theorem guest_loop_rate_value : normalized_rate FrontendCrep.crep=185.
Proof. vm_compute; reflexivity. Qed.
Theorem guest_entry_grade_bound input mem k r u :
crepSem.evaluate (crepLang.Call None (strlit "main") [],crepSem.set_clock k (guest_crep_initial input mem))=(r,u) ->
r<>Some crepSem.Error -> guest_entry_grade input mem k<=185*(k-crepSem.clock u).
Proof.
intros E ok. set (s:=crepSem.set_clock k (guest_crep_initial input mem)) in *.
pose proof (crep_arithProof.simp_prog_correct _ _ _ _ E ok) as run.
change (crepSem.evaluate (crepLang.Call None (strlit "main") [],priced_crep_state s)=(r,priced_crep_state u)) in run.
pose proof (normalized_rate_sound FrontendCrep.crep) as table.
rewrite guest_loop_rate_value in table.
eapply (crep_steps_bound _ _ table (crepLang.Call None (strlit "main") []) (priced_crep_state s) r (priced_crep_state u)); [|apply N.le_0_l|exact run|exact ok].
unfold priced_crep_state; cbn [crepSem.code crepSem.set_code]. change (crepSem.code s) with (crepSem.code (guest_crep_initial input mem)).
rewrite guest_crep_code; reflexivity.
Qed.
End Qz2d.

Module Qz2e.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import Qz1.

Import Qz2.
Import Qz9 Qz2a Qz25 Qz15 Qz26.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qz2d Qz2b.



Import FrontendWords.
Definition word_outcome (r : option (wordSem.result 64)) (out : outcome) :=
match r with Some (wordSem.FinalFFI f)=>out=FFI_outcome f
| Some (wordSem.Result ret _)=>ret=Loc 1 0 /\ out=Success | _=>False end.
Lemma word_guest_code :
loop_to_wordProof.code_rel (fromAList FrontendLoops.loops) (fromAList FrontendWords.words).
Proof.
intros name pars p L; split.
- rewrite <-words_eq; unfold loop_to_word.compile. apply loop_to_wordProof.lookup_prog_some_lookup_compile_prog,L.
- assert (ok : EVERY (fun f => ALL_DISTINCT (fst (snd f))) FrontendLoops.loops).
{ vm_compute; reflexivity. }
rewrite lookup_fromAList in L; apply ALOOKUP_In in L. unfold is_true in ok.
rewrite EVERY_Forall,Forall_forall in ok. exact (ok _ L).
Qed.
Lemma guest_word_state_rel {c} input mem (w : wordSem.state 64 c HostMemory) len :
let s:=guest_loop_initial input mem (wordSem.clock w) (wordSem.memory w) in
wordSem.mdomain w=loopSem.mdomain s -> wordSem.sh_mdomain w=loopSem.sh_mdomain s ->
wordSem.be w=loopSem.be s -> wordSem.ffi w=loopSem.ffi s ->
FLOOKUP (wordSem.store w) stackLang.CurrHeap=Some (Word (loopSem.base_addr s)) ->
FLOOKUP (wordSem.store w) stackLang.HeapLength=Some (Word len) ->
loopSem.top_addr s=(loopSem.base_addr s+n2w 2*len)%w ->
wordSem.code w=fromAList FrontendWords.words -> loop_to_wordProof.state_rel s w.
Proof.
intros s md sh endian ff base size top code. exists len.
split; [reflexivity|]. split; [exact md|]. split; [exact sh|]. split; [reflexivity|].
split; [exact endian|]. split; [exact ff|]. rewrite !ALOOKUP_fmap_to_alist.
split; [exact base|]. split; [exact size|]. split; [exact top|].
split; [intros key value bad; discriminate|]. rewrite code.
change (loop_to_wordProof.code_rel (fromAList (compile_prog (ISA riscv_config) FrontendCrep.crep)) (fromAList FrontendWords.words)).
rewrite loops_eq; exact word_guest_code.
Qed.
End Qz2e.

Module Qz2f.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import list_to_set.
Import lastn.
Import option pair.
Import combin.
Import words byte.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import mlstring.
Import ffi.
Import asm.
Import reg_alloc.
Import backend_common stackLang wordLang word_alloc word_simp word_inst word_cse word_copy word_unreach word_remove word_to_word.
Import wordSem wordConvs.
Import consts consts_with clock dec_clock code permute_swap stack_swap.
Import word_simpProof word_instProof word_cseProof word_copyProof word_unreachProof word_removeProof wordConvsProof word_allocProof.
Open Scope N_scope.
Import word_to_wordProof.

Import FrontendWords.
Open Scope N_scope.
Lemma optimized_domains {a} wconf (co : asm_config a) w0 col w :
word_to_word.compile wconf co w0=(col,w) -> domain (fromAList w0)=domain (fromAList w).
Proof.
intro Hc. unfold word_to_word.compile in Hc.
pose proof (LENGTH_next_n_oracle (LENGTH w0) (col_oracle wconf)) as Hl.
destruct (next_n_oracle (LENGTH w0) (col_oracle wconf)) as [orc col0]; cbn [fst] in Hl.
assert (Hw : w=MAP (full_compile_single (two_reg_arith co) (reg_count co-(5+LENGTH (avoid_regs co)))
(reg_alg wconf) co) (ZIP(w0,orc))).
{ change (pair col0 (MAP (full_compile_single (two_reg_arith co) (reg_count co-(5+LENGTH (avoid_regs co)))
(reg_alg wconf) co) (ZIP(w0,orc)))=(col,w)) in Hc; congruence. }
rewrite Hw,!domain_fromAList; apply functional_extensionality; intro x; rewrite MAP_fst_compile_ZIP by exact Hl; reflexivity.
Qed.
Theorem optimized_word_run {c F} wconf co col optimized (s : wordSem.state 64 c F) start k r u :
word_to_word.compile wconf co FrontendWords.words=(col,optimized) ->
wordSem.code s=fromAList FrontendWords.words -> wordSem.stack s=[] -> gc_fun_const_ok (gc_fun s) ->
let p:=@wordLang.Call 64 None (Some start) [0] None in
evaluate (p,set_clock k s)=(r,u) -> r<>Some Error ->
exists v, evaluate (p,set_clock k (set_code (fromAList optimized) s))=(r,v) /\
clock v=clock u /\ ffi v=ffi u /\ stack_max v=stack_max u.
Proof.
intros compiled source empty gc p run ok.
assert (Hi : no_install_code (fromAList FrontendWords.words)) by (rewrite <-words_eq; apply loop_to_wordProof.loop_compile_no_install_code).
assert (Ha : no_alloc_code (fromAList FrontendWords.words)) by (rewrite <-words_eq; apply loop_to_wordProof.loop_compile_no_alloc_code).
assert (Hm : no_mt_code (fromAList FrontendWords.words)) by (rewrite <-words_eq; apply loop_to_wordProof.loop_compile_no_mt_code).
pose proof (no_mt_code_rel_ext _ _ (conj Hm (code_rel_ext_word_to_word _ _ _ _ _ compiled))) as R.
pose proof (optimized_domains _ _ _ _ _ compiled) as dom.
destruct (panLang_compile_word_to_word_thm (set_clock k s) (fromAList optimized) start) as (perm & ignored & H).
{ cbn [code set_clock gc_fun]; rewrite source; repeat (split; [assumption|]); exact gc. }
cbv zeta in H; fold p in H.
pose proof (permute_swap_lemma3 p (set_clock k s) perm) as swap; rewrite run in swap.
destruct swap as (perm' & stack' & permuted & _).
{ split; [exact ok|]. cbn [code set_clock wordSem.stack]; rewrite empty,source.
repeat split; try assumption; unfold p,no_alloc,no_install; cbn [not_created_subprogs]; repeat split; discriminate. }
rewrite permuted in H. destruct (bool_decide (r=Some Error)) eqn:err; [apply bool_decide_spec in err; contradiction|].
change (set_clock k (set_code (fromAList optimized) s)) with (set_code (fromAList optimized) (set_clock k s)).
destruct (evaluate (p,set_code (fromAList optimized) (set_clock k s))) as [r' v] eqn:target.
destruct H as (-> & clocks & trace & depth). exists v; auto.
Qed.
End Qz2f.

Module Qz30.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import Qz1.

Import Qz2.
Import Qz9 Qz2a Qz25 Qz15 Qz26.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qz2d Qz2b.



Import FrontendWords.
Import Qz2e Qz2f.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
End Qz30.

Module Qz31.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.

Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_call.
Fixpoint block_ticks {a} (p : stackLang.prog a) : option N :=
match p with
| Seq x y => match block_ticks x,block_ticks y with Some m,Some n=>Some (m+n)|_,_=>None end
| If _ _ _ x y => match block_ticks x,block_ticks y with Some m,Some n=>Some (N.max m n)|_,_=>None end
| Loop _ | Call _ _ _ | RawCall _ | JumpLower _ _ _ | Alloc _ | Install _ _ _ _ _
| StoreConsts _ _ _ | StackAlloc _ | stackLang.Halt _ => None
| Tick | ShMemOp _ _ _ => Some 1
| _ => Some 0 end.

Lemma sh_mem_no_halt {a c F} op reg addr (s t : stackSem.state a c F) r :
sh_mem_op op reg addr s=(r,t) -> forall w, r<>Some (Halt w).
Proof.
intros E w; destruct op; cbn [sh_mem_op] in E;
unfold sh_mem_load,sh_mem_load_byte,sh_mem_load16,sh_mem_load32,
sh_mem_store,sh_mem_store_byte,sh_mem_store16,sh_mem_store32 in E;
stk_split E; injection E as <- <-; discriminate.
Qed.
Theorem block_ticks_sound {a c F} (p : stackLang.prog a) b :
block_ticks p=Some b -> forall (s : stackSem.state a c F) r t,
evaluate (p,s)=(r,t) -> clock s<=b+clock t /\ (forall w, r<>Some (Halt w)).
Proof.
revert b; induction p; intros price B input r0 t E; cbn [block_ticks] in B; try discriminate B.
all: try match type of B with Some _=Some _=>injection B as <- end.
all: rewrite evaluate_eqn in E; cbn [evaluate_body] in E.
all: try solve [stk_split E; injection E as <- <-;
try match goal with H : inst _ _=Some _ |- _ => pose proof (proj1 (proj2 (stackProps.inst_const _ _ _ H))) end;
stackProps.stk_fields; (split; [lia|discriminate])].
- destruct (block_ticks p1) as [x|],(block_ticks p2) as [y|]; try discriminate B.
injection B as <-. rewrite fix_clock_evaluate in E.
destruct (evaluate (p1,input)) as [r u] eqn:A; destruct (IHp1 _ eq_refl input _ _ A) as [left no_halt].
destruct r; [injection E as <- <-; split; [lia|exact no_halt]|].
destruct (IHp2 _ eq_refl _ _ _ E) as [right safe]; split; [lia|exact safe].
- destruct (block_ticks p1) as [x|],(block_ticks p2) as [y|]; try discriminate B. injection B as <-.
destruct (get_var n input) as [v|], (get_var_imm r input) as [j|]; try (injection E as <- <-; split; [lia|discriminate]).
destruct (wordSem.word_cmp _ v j) as [[|]|]; [apply (IHp1 _ eq_refl) in E|apply (IHp2 _ eq_refl) in E|injection E as <- <-]; intuition (try discriminate; lia).
- destruct a0. destruct (word_exp _ _) eqn:S; [|injection E as <- <-; split; [lia|discriminate]].
destruct (clock input=?0); [injection E as <- <-; split; [stk_fields; lia|discriminate]|].
split; [pose proof (proj1 (sh_mem_op_const _ _ _ _ _ _ E)); stk_fields; lia|exact (sh_mem_no_halt _ _ _ _ _ _ E)].
Qed.

Definition direct_ticks {a} (p : stackLang.prog a) :=
match p with
| Call None (inl n) None => if n=?wordLang.raise_stub_location then Some 1 else None
| _=>block_ticks p end.
Lemma direct_ticks_sound {a c F} (p : stackLang.prog a) b k (s : stackSem.state a c F) r t :
direct_ticks p=Some b -> lookup wordLang.raise_stub_location (code s)=Some (raise_stub false k) ->
evaluate (p,s)=(r,t) -> clock s<=b+clock t /\ (forall w, r<>Some (Halt w)).
Proof.
destruct p; try solve [intros B _; apply block_ticks_sound; exact B].
destruct o as [ret|],s0 as [name|reg],o0 as [handler|]; try discriminate.
cbn [direct_ticks]. destruct (N.eqb_spec name wordLang.raise_stub_location); [subst|discriminate].
intros [= <-] stub E. rewrite ev_call_none in E; cbn [find_code] in E; rewrite stub in E.
destruct (clock s=?0); [injection E as <- <-; stk_fields; split; [lia|discriminate]|].
rewrite fix_clock_evaluate in E. destruct (evaluate (raise_stub false k,dec_clock s)) as [x u] eqn:run.
assert (B : block_ticks (@raise_stub a false k)=Some 0) by (rewrite raise_stub_F; reflexivity).
destruct (block_ticks_sound _ _ B _ _ _ run) as [spent safe].
destruct (bad_fun_return x); injection E as <- <-; stk_fields; (split; [lia|first [exact safe|discriminate]]).
Qed.

Section CompiledBlocks.
Context {a : N} {c ffi_t : Type}.
Definition bounded_goal (b : N) (ac : asm_config a) (x : wordLang.prog a * wordSem.state a (N*c) ffi_t) : Prop :=
let '(prog0, s) := x in
forall k f f' res s1 (t : stackSem.state a c ffi_t) bs n bs' n' sprog lens,
wordSem.evaluate (prog0, s) = (res, s1) /\ res <> SOME wordSem.Error /\
state_rel ac k f f' s t lens 0 /\
post_alloc_conventions k prog0 /\
flat_exp_conventions prog0 /\
comp ac false prog0 (bs, n) (k, (f, f')) = (sprog, (bs', n')) /\
LENGTH (append bs) <= n /\ n - LENGTH (append bs) <= LENGTH (bitmaps t) /\
isPREFIX (append bs') (DROP (n - LENGTH (append bs)) (bitmaps t)) /\
get_labels sprog SUBSET loc_check (code t) /\
wordLang.max_var prog0 < 2 * f' + 2 * k ->
exists ck (t1 : stackSem.state a c ffi_t) res1,
ck<=b /\ evaluate (sprog, set_clock (clock t + ck) t) = (res1, t1) /\
comp_res ac k f f' s res s1 t1 res1 lens.
Lemma compiled_block_budget b ac (p : wordLang.prog a) (s : wordSem.state a (N*c) ffi_t) :
(forall bs n k f fs sp bs' n', comp ac false p (bs,n) (k,(f,fs))=(sp,(bs',n')) ->
exists d, direct_ticks sp=Some d /\ d<=b) -> bounded_goal b ac (p,s).
Proof.
intros priced k f f' r u t bs n bs' n' sp lens pre.
destruct (comp_correct ac p s k f f' r u t bs n bs' n' sp lens pre) as (ck & v & q & run & post).
destruct pre as (E & ok & R & pac & flat & build & rest).
destruct (priced _ _ _ _ _ _ _ _ build) as (d & calc & B).
assert (stub : lookup wordLang.raise_stub_location (code t)=Some (raise_stub false k)) by (sr_destr R; assumption).
destruct (direct_ticks_sound sp d k (set_clock (clock t+ck) t) q v calc stub run) as [ticks safe].
assert (same : wordSem.clock u=clock v).
{ destruct (bool_decide _) eqn:unequal.
- destruct post as [halt _]; exfalso; eapply safe; exact halt.
- destruct r as [[ret ys|lab value| | | | | | ]|]; cbn in post;
first [exact (proj1 post)|exact (proj1 (proj1 post))|exact (proj2 post)|
destruct post as (x & y & related & rest'); exact (proj1 related)]. }
pose proof (proj1 R) as entry. pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ E)).
exists ck,v,q; split; [cbn [clock set_clock] in ticks; lia|auto].
Qed.
End CompiledBlocks.
End Qz31.

Module Qz32.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.
Import Qz31.
Lemma block_direct {a} (p : stackLang.prog a) n : block_ticks p=Some n -> direct_ticks p=Some n.
Proof. destruct p; cbn [block_ticks direct_ticks]; auto; discriminate. Qed.
Lemma stack_load_ticks {a} regs (p : stackLang.prog a) n :
block_ticks p=Some n -> block_ticks (wStackLoad regs p)=Some n.
Proof. intro Hp; induction regs as [|[r i] rs IH]; [exact Hp|]. cbn [wStackLoad block_ticks]; now rewrite IH,N.add_0_l. Qed.
Lemma register_write1_ticks {a} (g : N->stackLang.prog a) r k f fs n :
(forall v,block_ticks (g v)=Some n) -> block_ticks (wRegWrite1 g r (k,(f,fs)))=Some n.
Proof. intros H; unfold wRegWrite1; destruct (_ <? _); [apply H|]. cbn [block_ticks]; rewrite H,N.add_0_r; reflexivity. Qed.
Lemma register_write2_ticks {a} (g : N->stackLang.prog a) r k f fs n :
(forall v,block_ticks (g v)=Some n) -> block_ticks (wRegWrite2 g r (k,(f,fs)))=Some n.
Proof. intros H; unfold wRegWrite2; destruct (_ <? _); [apply H|]. cbn [block_ticks]; rewrite H,N.add_0_r; reflexivity. Qed.
Lemma move_single_ticks a xy k f fs : block_ticks (@wMoveSingle a xy (k,(f,fs)))=Some 0.
Proof. destruct xy as [[x|x] [y|y]]; reflexivity. Qed.
Lemma move_aux_ticks a xs k f fs : block_ticks (@wMoveAux a xs (k,(f,fs)))=Some 0.
Proof. induction xs as [|x xs IH]; [reflexivity|]. destruct xs; [apply move_single_ticks|].
change (@block_ticks a (Seq (wMoveSingle x (k,(f,fs))) (wMoveAux (p::xs) (k,(f,fs))))=Some 0).
cbn [block_ticks]; rewrite move_single_ticks,IH; reflexivity.
Qed.
Ltac price_registers :=
repeat match goal with
| |- context [let '(_,_) := wReg1 ?r ?kf in _] => destruct (wReg1 r kf) as [? ?]
| |- context [let '(_,_) := wReg2 ?r ?kf in _] => destruct (wReg2 r kf) as [? ?]
| |- context [if ?test then _ else _] => destruct test
end;
repeat first [apply stack_load_ticks | apply register_write1_ticks; intro | apply register_write2_ticks; intro]; reflexivity.
Lemma inst_ticks {a} (i : asm.inst a) k f fs : block_ticks (wInst i (k,(f,fs)))=Some 0.
Proof.
destruct i; cbn [wInst]; try price_registers.
all: repeat match goal with
| x : asm.arith _ |- _ => destruct x
| x : asm.fp |- _ => destruct x
| x : asm.reg_imm _ |- _ => destruct x
| x : asm.addr _ |- _ => destruct x
| x : asm.memop |- _ => destruct x
end; cbn [wInst]; price_registers.
Qed.
Lemma shared_ticks {a} op r (addr : asm.addr a) k f fs : block_ticks (wShareInst op r addr (k,(f,fs)))=Some 1.
Proof. destruct addr; destruct op; cbn [wShareInst]; price_registers. Qed.
Definition primitive_price {a} (p : wordLang.prog a) :=
match p with
| wordLang.Call _ _ _ _ | wordLang.Loop _ _ _ | wordLang.Seq _ _ | wordLang.If _ _ _ _ _
| wordLang.Alloc _ _ | wordLang.Install _ _ _ _ _ | wordLang.StoreConsts _ _ _ _ _
| wordLang.MustTerminate _ =>None
| wordLang.Tick | wordLang.Raise _ | wordLang.ShareInst _ _ _ =>Some 1
| _ =>Some 0 end.
Lemma primitive_translation {a} (ac : asm_config a) p b : primitive_price p=Some b ->
forall bs k f fs, exists d, direct_ticks (fst (comp ac false p bs (k,(f,fs))))=Some d /\ d<=b.
Proof.
destruct p; cbn [primitive_price]; intros H bs k f fs; try discriminate; injection H as <-;
cbn [comp]; try solve [eexists; split; [reflexivity|lia]].
all: repeat match goal with
| |- context [let '(_,_) := wReg1 ?r ?kf in _]=>destruct (wReg1 r kf) as [? ?]
| |- context [let '(_,_) := wReg2 ?r ?kf in _]=>destruct (wReg2 r kf) as [? ?]
| |- context [if ?test then _ else _]=>destruct test
| |- context [match wordLang.exp_to_addr ?e with _=>_ end] => destruct (wordLang.exp_to_addr e)
end; cbn [fst].
all: try solve [eexists; split; [reflexivity|lia]].
all: try solve [exists 0; split; [apply block_direct; first [apply inst_ticks|apply move_aux_ticks|price_registers]|lia]].
- destruct e; cbn [fst]; try solve [exists 0; split; [reflexivity|lia]].
destruct (wReg1 _ _) as [rs r]; exists 0; split; [apply block_direct,stack_load_ticks; reflexivity|lia].
- exists 0; split; [apply block_direct,stack_load_ticks; unfold SeqStackFree; destruct (_=?_); reflexivity|lia].
- exists 1; split; [apply block_direct,shared_ticks|lia].
Qed.
Theorem primitive_simulation {a c F} ac p (s : wordSem.state a (N*c) F) b :
primitive_price p=Some b -> bounded_goal b ac (p,s).
Proof.
intro P; apply compiled_block_budget; intros bs n k f fs sp bs' n' build.
destruct (primitive_translation ac p b P (bs,n) k f fs) as (d & price & B); rewrite build in price; eauto.
Qed.
End Qz32.

Module Qz33.
(** Quantitative counterparts of the Galette Word-to-Stack call simulations. *)
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_call.
Import Qz31.
Section Calls.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : wordSem.state a (N*c) ffi_t).
Definition call_child (ret : (option (list N * (wordLang.cutsets * (wordLang.prog a * (N*N)))))) dest args (h : (option (N * (wordLang.prog a * (N*N))))) s :=
match wordSem.get_vars args s with
| Some xs=>match wordSem.find_code dest (wordSem.add_ret_loc ret xs) (wordSem.code s) (wordSem.state_stack_size s) with
| Some (ys,(p,ss))=>match ret with
| None =>Some (p,wordSem.call_env ys ss (wordSem.dec_clock s))
| Some (_, (live,_))=>match wordSem.cut_envs live (wordSem.locals s) with
| Some envs=>Some (p,wordSem.call_env ys ss (wordSem.push_env envs h (wordSem.dec_clock s)))
| None=>None end end
| None=>None end | None=>None end.
Definition call_follow (ret : (option (list N * (wordLang.cutsets * (wordLang.prog a * (N*N)))))) (h : (option (N * (wordLang.prog a * (N*N))))) (r : option (wordSem.result a)) s :=
match ret,r with
| Some (vs,(_, (q,_))), Some (wordSem.Result _ ys)=>match wordSem.pop_env s with
| Some u=>Some (q,wordSem.set_vars vs ys u) | None=>None end
| Some _, Some (wordSem.Exception _ y)=>match h with
| Some (v,(q,_))=>Some(q,wordSem.set_var v y s)|None=>None end
| _,_=>None end.

Theorem tail_price ac dest args h s b :
(forall p st, call_child None dest args h s=Some(p,st) -> wordSem.clock s<>0 -> bounded_goal b ac (p,st)) ->
bounded_goal b ac (wordLang.Call None dest args h,s).
Proof.
intros child. goal_intro. cbn [comp] in Hcomp.
destruct (call_dest dest args (k, (f, f'))) as [q0 dest'] eqn:Ecd. injection Hcomp as <- <- <-.
wev Hev.
destruct (wordSem.get_vars args s) as [xs|] eqn:Egv; [|injection Hev as <- _; congruence].
destruct (wordSem.bad_dest_args dest args) eqn:Ebd; [injection Hev as <- _; congruence|].
destruct (wordSem.find_code dest (wordSem.add_ret_loc NONE xs) (wordSem.code s) (wordSem.state_stack_size s))
as [[args1 [prog ss]]|] eqn:Efc; [|injection Hev as <- _; congruence].
destruct (bool_decide (h = NONE)) eqn:Eh; [apply bool_decide_spec in Eh; subst h|injection Hev as <- _; congruence].
pose proof H as HS0. sr_destr HS0.
destruct (call_dest_lemma ac k f f' s t lens dest args q0 dest' xs NONE) as (t4 & E4 & H4 & HL4 & HS4 & Hfc).
{ split; [rewrite Ebd; discriminate|]. split; [exact H|]. split; [exact Ecd|exact Egv]. }
destruct (Hfc args1 prog ss Efc) as (bs0 & i0 & bs2 & i2 & fs & sp & Ecp & Hi1 & Hi2 & Hi3 & Hthe & Hfind).
cbn [wordSem.add_ret_loc] in Efc.
destruct (wfind_code_props _ _ _ _ _ _ _ Efc) as ((p & ar & Elk) & (lx & Hxs) & HLa1 & Hne).
destruct (Hcode p prog ar Elk) as (Hpac1 & Hflat1 & _).
pose proof (dec_clock.get_vars_length_lemma _ _ _ Egv) as HLxs.
(* argument conventions *)
unfold post_alloc_conventions in Hpac. cbn [wordLang.every_var wordLang.every_stack_var call_arg_convention] in Hpac.
assert (Hargs : args = GENLIST (fun x => 2 * x) (LENGTH args)).
{ unfold is_true in Hpac. rewrite !andb_true_iff in Hpac. destruct Hpac as [_ Hp]. apply bool_decide_spec in Hp. exact Hp. }
cbn [wordLang.max_var] in Hmax. rewrite Hargs, MAX_LIST_GENLIST_evens in Hmax.
set (sac := LENGTH args1 - k).
assert (Hsac : stack_arg_count dest' (LENGTH args) k = sac).
{ unfold sac. destruct dest as [pos|]; cbn [call_dest] in Ecd.
- injection Ecd as <- <-. cbn in HLa1 |- *. rewrite HLa1, HLxs. reflexivity.
- destruct (LENGTH args =? 0) eqn:E0.
+ apply N.eqb_eq in E0. exfalso. apply (Hne eq_refl). destruct xs; [reflexivity|]. cbn in HLxs. lia.
+ apply N.eqb_neq in E0. destruct (wReg2 (LAST args) (k, (f, f'))) as [x1 r]. injection Ecd as <- <-. cbn in HLa1 |- *. lia. }
assert (HLa2 : LENGTH args1 <= LENGTH args) by (rewrite <- HLxs; destruct dest; lia).
assert (Hsf' : sac <= f') by (unfold sac; lia).
assert (Hsf : sac <= f) by (revert Hff; destruct (f' =? 0) eqn:E; [apply N.eqb_eq in E|apply N.eqb_neq in E]; lia).
unfold compile_prog in Ecp. cbv zeta in Ecp.
match type of Ecp with context [comp ?A ?B ?C ?D ?E] => destruct (comp A B C D E) as [q1 [bs3 i3]] eqn:Eq1 end.
injection Ecp as Esp Efs Ebs2 Ei2. subst sp bs2 i2.
set (svc := MAX (wordLang.max_var prog DIV 2 + 1 - k) (LENGTH args1 - k)) in *.
assert (Hsv : sac <= svc) by (unfold svc, sac, MAX; destruct (_ <? _) eqn:E; [apply N.ltb_lt in E|apply N.ltb_ge in E]; lia).
assert (Hfs2 : sac <= fs) by (rewrite <- Efs; destruct (svc =? 0) eqn:E; [apply N.eqb_eq in E|]; lia).
rewrite Efs in Hfind, Eq1. change (LENGTH args1 - k) with sac in Hfind.
pose proof H4 as HS4'. sr_destr HS4'.
rewrite Hsac.
pose proof (evaluate_mono _ _ _ _ E4) as [Hbm4 Hcd4]. pose proof (isPREFIX_LENGTH' _ _ Hbm4) as Hlbm4.
destruct (wordSem.clock s =? 0) eqn:Ec0.
- injection Hev as <- <-. apply N.eqb_eq in Ec0.
exists 0, (empty_env (set_stack_space (stack_space t4 + (f - sac)) t4)), (SOME TimeOut). split; [apply N.le_0_l|]. split.
{ rewrite set_clock_add0, (ev_seq_none _ _ _ _ E4), (ev_call_tail (f - sac) dest' _ t4 Hus0 ltac:(lia) Hfind).
rewrite <- Hclock0, Ec0. reflexivity. }
cbn [option_map compile_result]. rewrite bd_neq_false.
unfold wordSem.flush_state, empty_env. ws_fields. stk_fields. split; [symmetry; exact Hffi0|congruence].
- apply N.eqb_neq in Ec0.
destruct (wordSem.evaluate (prog, wordSem.call_env args1 ss (wordSem.dec_clock s))) as [res' s'] eqn:Ep.
destruct (wordSem.bad_fun_return res') eqn:Ebf; injection Hev as <- <-; [congruence|].
assert (E4c : forall ck, evaluate (q0, set_clock (clock t + ck) t) = (NONE, set_clock (clock t + ck) t4)).
{ intros ck. rewrite (evaluate_call_dest_clock _ _ _ _ _ _ _ _ _ Ecd), E4. reflexivity. }
assert (Ect : clock t = clock t4) by congruence.
destruct (stack_space t4 + (f - sac) <? fs - sac) eqn:Eov.
+ apply N.ltb_lt in Eov. exists 0. eexists. eexists. split; [apply N.le_0_l|]. split.
{ rewrite (ev_seq_none _ _ _ _ (E4c 0)).
rewrite (ev_call_tail (f - sac) dest' _ (set_clock (clock t + 0) t4) Hus0 ltac:(stk_fields; lia) Hfind).
stk_fields. replace (clock t + 0 =? 0) with false by (symmetry; apply N.eqb_neq; lia).
rewrite ev_seq, ev_stackalloc. unfold dec_clock. stk_fields. rewrite Hus0. cbn [negb].
replace (stack_space t4 + (f - sac) <? fs - sac) with true by (symmetry; apply N.ltb_lt; lia).
reflexivity. }
rewrite bd_true' by (destruct res' as [r0|]; [cbn; intros E; injection E as E; apply (compile_result_NOT_2 r0 Hgd), E|discriminate]).
split; [reflexivity|]. unfold empty_env. stk_fields. split.
{ rewrite Hffi0. exact (clock.evaluate_io_events_mono _ _ _ _ Ep). }
pose proof (stack_max.evaluate_stack_limit _ _ _ _ Ep) as Hsl'. pose proof (stack_max.evaluate_stack_max _ _ _ _ Ep) as Hsm'.
unfold wordSem.call_env, wordSem.dec_clock in Hsl', Hsm'. ws_fields. rewrite Hsl'.
destruct Hssr0 as (A1 & A2 & A3). rewrite A2.
destruct (wordSem.stack_max s) as [m|] eqn:Esm.
* destruct (A3 m eq_refl) as (B1 & B2 & z & B3 & B4). rewrite B3 in Hsm'. destruct ss as [x|]; cbn in Hsm'.
-- cbn in Hthe. subst x. destruct (wordSem.stack_max s') as [y|]; cbn in Hsm' |- *; [|lia].
unfold MAX in Hsm'. destruct (m <? z + fs) eqn:E; [apply N.ltb_lt in E|apply N.ltb_ge in E]; lia.
-- rewrite Hsm'. cbn. lia.
* rewrite Hsm'. cbn. lia.
+ apply N.ltb_ge in Eov.
assert (Hargsl : forall n0 v, lookup n0 (fromList2 args1) = SOME v -> lookup n0 (wordSem.locals s) = SOME v).
{ intros n0 v Hl. apply (get_vars_fromList2_eq args s xs n0 v). split; [rewrite <- Hargs; exact Egv|].
apply (lookup_fromList2_prefix n0 args1 xs v). split; [apply isPREFIX_iff; exists lx; exact Hxs|exact Hl]. }
pose proof (state_rel_call_env ac k f f' fs svc s t4 lens args1 ss sac H4 Hargsl eq_refl Hsf Hsv (eq_sym Efs) Hthe Eov) as H5.
set (T5 := set_stack_space (stack_space t4 + (f - sac) - (fs - sac)) (dec_clock (set_stack_space (stack_space t4 + (f - sac)) t4))) in H5.
assert (reached : call_child None dest args None s=Some(prog,wordSem.call_env args1 ss (wordSem.dec_clock s))) by (unfold call_child; rewrite Egv; cbn [wordSem.add_ret_loc]; rewrite Efc; reflexivity).
destruct (child _ _ reached Ec0 k fs svc res' s' T5 bs0 i0 bs3 i3 q1 lens)
as (ck & t1 & res1 & B & Eq & HR).
{ split; [exact Ep|]. split; [exact Hres|]. split; [exact H5|]. split; [exact Hpac1|]. split; [exact Hflat1|].
split; [exact Eq1|]. split; [exact Hi1|]. split; [unfold T5, dec_clock; stk_fields; lia|].
split; [unfold T5, dec_clock; stk_fields; eapply isPREFIX_TRANS; split; [exact Hi3|apply isPREFIX_DROP; exact Hbm4]|].
split.
- pose proof (find_code_IMP_get_labels _ _ _ _ Hfind) as Hgl. intros z Hz. unfold T5, dec_clock. stk_fields.
apply Hgl. cbn [get_labels]. right. exact Hz.
- unfold svc. pose proof (N.div_mod (wordLang.max_var prog) 2 ltac:(lia)) as D1.
pose proof (N.mod_lt (wordLang.max_var prog) 2 ltac:(lia)) as D2.
unfold MAX. destruct (_ <? _) eqn:E; [apply N.ltb_lt in E|apply N.ltb_ge in E]; lia. }
exists ck, t1, res1. split; [exact B|]. split.
{ rewrite (ev_seq_none _ _ _ _ (E4c ck)).
rewrite (ev_call_tail (f - sac) dest' _ (set_clock (clock t + ck) t4) Hus0 ltac:(stk_fields; lia) Hfind).
stk_fields. replace (clock t + ck =? 0) with false by (symmetry; apply N.eqb_neq; lia).
rewrite ev_seq, ev_stackalloc.
assert (ES : set_stack_space (stack_space (dec_clock (set_stack_space (stack_space t4 + (f - sac)) (set_clock (clock t + ck) t4))) - (fs - sac))
(dec_clock (set_stack_space (stack_space t4 + (f - sac)) (set_clock (clock t + ck) t4))) = set_clock (clock T5 + ck) T5).
{ rewrite Ect. unfold T5, dec_clock, set_clock, set_stack_space. cbn. f_equal. lia. }
replace (use_stack (dec_clock (set_stack_space (stack_space t4 + (f - sac)) (set_clock (clock t + ck) t4)))) with true by (symmetry; exact Hus0).
replace (stack_space (dec_clock (set_stack_space (stack_space t4 + (f - sac)) (set_clock (clock t + ck) t4))) <? fs - sac)
with false by (symmetry; apply N.ltb_ge; unfold dec_clock; stk_fields; lia).
cbn [negb]. rewrite ES, Eq.
destruct (decide (OPTION_MAP compile_result res' = res1)) as [<-|Hne1].
- rewrite bad_fun_return_compile_result, Ebf. reflexivity.
- rewrite bd_true' in HR by exact Hne1. destruct HR as (-> & _). reflexivity. }
destruct res' as [[]|]; cbn [wordSem.bad_fun_return] in Ebf; try discriminate Ebf; exact HR.
Qed.
End Calls.
End Qz33.

Module Qz34.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.
Import Qz31.
Section Sequence.
Context {a : N} {c F : Type}.
Definition sequence_grade (q : wordLang.prog a) (s : wordSem.state a (N*c) F) (first : N)
(next : wordSem.state a (N*c) F->N) :=
match wordSem.evaluate (q,s) with (None,u)=>first+next u|_=>first end.
Theorem sequence_simulation ac p q (s : wordSem.state a (N*c) F) m next_cost :
bounded_goal m ac (p,s) -> (forall u, wordSem.evaluate (p,s)=(None,u) -> bounded_goal (next_cost u) ac (q,u)) ->
bounded_goal (sequence_grade p s m next_cost) ac (wordLang.Seq p q,s).
Proof.
intros first next. goal_intro. unfold sequence_grade. rewrite wev_seq in Hev.
destruct (wordSem.evaluate (p, s)) as [res' s1'] eqn:E1.
pose proof (wordSem.evaluate_clock _ _ _ _ E1) as [Hp Ht1].
destruct (pac_seq _ _ _ Hpac) as [Hpap Hpaq]. cbn [flat_exp_conventions] in Hflat. apply andb_prop in Hflat as [Hfl1 Hfl2].
cbn [wordLang.max_var] in Hmax. rewrite MAX_lt_iff in Hmax. destruct Hmax as [Hm1 Hm2].
cbn [comp] in Hcomp.
destruct (comp ac false p (bs, n) (k, (f, f'))) as [q1 [bs1 n1]] eqn:Ep.
destruct (comp ac false q (bs1, n1) (k, (f, f'))) as [q2 [bs2 n2]] eqn:Eq.
injection Hcomp as <- <- <-.
pose proof (comp_IMP_isPREFIX _ _ _ _ _ _ _ Ep) as Hp1. pose proof (comp_IMP_isPREFIX _ _ _ _ _ _ _ Eq) as Hp2.
cbn [FST fst] in Hp1, Hp2.
destruct (comp_IMP_LENGTH _ _ _ _ _ _ _ (conj Ep Hbs1)) as [HL1 HE1]. cbn [FST SND fst snd] in HL1, HE1.
cbn [get_labels] in Hlab.
assert (Hlab1 : get_labels q1 SUBSET loc_check (code t)) by (intros x Hx; apply Hlab; left; exact Hx).
assert (Hlab2 : get_labels q2 SUBSET loc_check (code t)) by (intros x Hx; apply Hlab; right; exact Hx).
pose proof H as HS0. sr_destr HS0.
destruct (first k f f' res' s1' t bs n bs1 n1 q1 lens) as (ck & t1 & res1 & B1 & Eq1 & HR1).
{ split; [exact E1|]. split; [destruct (bool_decide (res' = NONE)) eqn:Eb; [apply bool_decide_spec in Eb; congruence|injection Hev as <- _; exact Hres]|].
split; [exact H|]. split; [exact Hpap|]. split; [exact Hfl1|]. split; [exact Ep|].
split; [exact Hbs1|]. split; [exact Hbs2|]. split; [eapply isPREFIX_TRANS; split; eassumption|].
split; [exact Hlab1|exact Hm1]. }
destruct (bool_decide (res' = NONE)) eqn:Eb.
- apply bool_decide_spec in Eb. subst res'.
destruct (decide (res1 = NONE)) as [->|Hr1].
+ cbn [option_map] in HR1. rewrite bd_neq_false in HR1.
pose proof (stack_swap.evaluate_stack_swap p s) as Hsw. rewrite E1 in Hsw. destruct Hsw as (_ & Hhnd & _).
pose proof (evaluate_mono _ _ _ _ Eq1) as [Hbm Hcd]. stk_fields.
pose proof HR1 as HS1. sr_destr HS1.
destruct (next s1' eq_refl k f f' res s1 t1 bs1 n1 bs2 n2 q2 lens) as (ck' & t2 & res2 & B2 & Eq2 & HR2).
{ split; [exact Hev|]. split; [exact Hres|]. split; [exact HR1|]. split; [exact Hpaq|]. split; [exact Hfl2|].
split; [exact Eq|]. split; [exact HL1|].
pose proof (isPREFIX_LENGTH' _ _ Hbm) as Hlbm.
split; [lia|]. split.
- rewrite <- HE1. eapply isPREFIX_TRANS; split; [exact Hpre|]. apply isPREFIX_DROP. exact Hbm.
- split; [|exact Hm2]. intros x Hx. apply (loc_check_SUBSET _ _ Hcd), Hlab2, Hx. }
exists (ck + ck'), t2, res2. split; [lia|]. split.
{ rewrite ev_seq. rewrite N.add_assoc.
assert (Hnt : (NONE : option (stackSem.result a)) <> SOME TimeOut) by discriminate.
pose proof (evaluate_add_clock ck' q1 (set_clock (clock t + ck) t) NONE t1 (conj Eq1 Hnt)) as Ea.
stk_fields. rewrite set_clock_set_clock in Ea. rewrite Ea. exact Eq2. }
rewrite Hhnd in HR2. exact HR2.
+ destruct (bool_decide (OPTION_MAP compile_result NONE <> res1)) eqn:Ec;
[|apply bdf in Ec; exfalso; apply Ec; cbn [option_map]; intros E; apply Hr1; symmetry; exact E].
destruct HR1 as (-> & Hio & Hslim).
exists ck, t1, (SOME (Halt (Word (n2w 2)))). split; [lia|]. split; [rewrite ev_seq, Eq1; reflexivity|].
rewrite bd_true' by (destruct res as [r|]; [cbn; intros E; injection E as E; apply (compile_result_NOT_2 r Hgd), E|discriminate]).
split; [reflexivity|]. split.
* eapply isPREFIX_TRANS; split; [exact Hio|]. eapply clock.evaluate_io_events_mono; exact Hev.
* eapply stack_max.evaluate_stack_limit_stack_max; split; eassumption.
- injection Hev as <- <-. exists ck, t1, res1. split; [destruct res'; cbn [option_map] in *; try lia; discriminate|]. split; [|exact HR1].
rewrite ev_seq, Eq1. destruct res1 as [r1|]; [reflexivity|].
exfalso. apply bdf in Eb.
destruct (bool_decide (OPTION_MAP compile_result res' <> NONE)) eqn:Ec.
+ destruct HR1 as [HH1 _]. discriminate.
+ apply bdf in Ec. apply Ec. destruct res'; [discriminate|congruence].
Qed.
End Sequence.
Section Branch.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : wordSem.state a (N*c) ffi_t) (t : stackSem.state a c ffi_t).
Lemma priced_branch left right ac c1 c2 s k f f' lens (T : stackSem.state a c ffi_t) bs n bs1 n1 bs2 n2 q1 q2 (b : bool) res s1 :
bounded_goal left ac (c1, s) -> bounded_goal right ac (c2, s) ->
wordSem.evaluate (if b then c1 else c2, s) = (res, s1) -> res <> SOME wordSem.Error ->
state_rel ac k f f' s T lens 0 ->
is_true (post_alloc_conventions k c1) -> is_true (post_alloc_conventions k c2) ->
is_true (flat_exp_conventions c1) -> is_true (flat_exp_conventions c2) ->
comp ac false c1 (bs, n) (k, (f, f')) = (q1, (bs1, n1)) ->
comp ac false c2 (bs1, n1) (k, (f, f')) = (q2, (bs2, n2)) ->
LENGTH (append bs) <= n -> n - LENGTH (append bs) <= LENGTH (bitmaps T) ->
is_true (isPREFIX (append bs2) (DROP (n - LENGTH (append bs)) (bitmaps T))) ->
get_labels q1 SUBSET loc_check (code T) -> get_labels q2 SUBSET loc_check (code T) ->
wordLang.max_var c1 < 2 * f' + 2 * k -> wordLang.max_var c2 < 2 * f' + 2 * k ->
exists ck (t1 : stackSem.state a c ffi_t) res1,
ck<=(if b then left else right) /\ evaluate (if b then q1 else q2, set_clock (clock T + ck) T) = (res1, t1) /\
comp_res ac k f f' s res s1 t1 res1 lens.
Proof.
intros IH1 IH2 Hev Hres H Hp1 Hp2 Hf1 Hf2 Ec1 Ec2 Hb1 Hb2 Hpre Hl1 Hl2 Hm1 Hm2.
pose proof (comp_IMP_isPREFIX _ _ _ _ _ _ _ Ec2) as Hp. cbn [FST fst] in Hp.
destruct (comp_IMP_LENGTH _ _ _ _ _ _ _ (conj Ec1 Hb1)) as [HL1 HE1]. cbn [FST SND fst snd] in HL1, HE1.
destruct b.
- apply (IH1 k f f' res s1 T bs n bs1 n1 q1 lens).
split; [exact Hev|]. split; [exact Hres|]. split; [exact H|]. split; [exact Hp1|]. split; [exact Hf1|].
split; [exact Ec1|]. split; [exact Hb1|]. split; [exact Hb2|].
split; [eapply isPREFIX_TRANS; split; eassumption|]. split; [exact Hl1|exact Hm1].
- apply (IH2 k f f' res s1 T bs1 n1 bs2 n2 q2 lens).
split; [exact Hev|]. split; [exact Hres|]. split; [exact H|]. split; [exact Hp2|]. split; [exact Hf2|].
split; [exact Ec2|]. split; [exact HL1|]. split; [lia|].
split; [rewrite <- HE1; exact Hpre|]. split; [exact Hl2|exact Hm2].
Qed.


Definition branch_grade cmp r ri s (left right : N) :=
match wordSem.get_var r s,wordSem.get_var_imm ri s with
| Some x,Some y=>match wordSem.word_cmp cmp x y with Some true=>left|Some false=>right|None=>0 end
| _,_=>0 end.
Lemma branch_simulation ac cmp r1 ri c1 c2 s left right :
bounded_goal left ac (c1,s) -> bounded_goal right ac (c2,s) ->
bounded_goal (branch_grade cmp r1 ri s left right) ac (wordLang.If cmp r1 ri c1 c2,s).
Proof.
intros IH1 IH2. goal_intro. unfold branch_grade.
wev Hev.
destruct (wordSem.get_var r1 s) as [x|] eqn:Ex; [|injection Hev as <- _; congruence].
destruct (wordSem.get_var_imm ri s) as [y|] eqn:Ey; [|injection Hev as <- _; congruence].
destruct (wordSem.word_cmp cmp x y) as [b|] eqn:Ecmp; [|injection Hev as <- _; congruence].
assert (Hevb : wordSem.evaluate (if b then c1 else c2, s) = (res, s1)) by (destruct b; exact Hev).
destruct (pac_if _ _ _ _ _ _ Hpac) as (He1 & Hei & Hp1 & Hp2).
cbn [flat_exp_conventions] in Hflat. apply andb_prop in Hflat as [Hf1 Hf2].
cbn [wordLang.max_var] in Hmax. rewrite max3_lt_iff in Hmax. destruct Hmax as (Hmr & Hm1 & Hm2).
cbn [comp] in Hcomp.
destruct (wReg1 r1 (k, (f, f'))) as [x1 r'] eqn:Ew1.
destruct (comp ac false c1 (bs, n) (k, (f, f'))) as [q1 [bs1 n1]] eqn:Ec1.
destruct (comp ac false c2 (bs1, n1) (k, (f, f'))) as [q2 [bs2 n2]] eqn:Ec2.
assert (Hlab' : forall X : prog a, get_labels X SUBSET loc_check (code t) ->
forall t', is_true (sptree.subspt (code t) (code t')) -> get_labels X SUBSET loc_check (code t'))
by (intros X HX t' Hs z Hz; apply (loc_check_SUBSET _ _ Hs), HX, Hz).
destruct ri as [r|imm].
- destruct (wReg2 r (k, (f, f'))) as [x2 nn] eqn:Ew2. injection Hcomp as <- <- <-.
cbn [wordSem.get_var_imm] in Ey.
destruct (evaluate_wStackLoad_wReg1 ac k f f' r1 x1 r' s t lens x) as (T1 & E1 & Hc1 & HT1 & HL1 & HS1 & HB1 & HR1 & Hr'k & G1);
[split; [exact Ew1|]; split; [exact He1|]; split; [exact Ex|exact H]|].
destruct (evaluate_wStackLoad_wReg2 ac k f f' r x2 nn s T1 lens y) as (T2 & E2 & Hc2 & HB2 & HT2 & HL2 & HS2 & HR2 & _ & G2);
[split; [exact Ew2|]; split; [apply Hei; reflexivity|]; split; [exact Ey|exact HT1]|].
rewrite get_labels_wStackLoad in Hlab. cbn [get_labels] in Hlab.
pose proof (evaluate_mono _ _ _ _ E1) as [_ Hcd1]. pose proof (evaluate_mono _ _ _ _ E2) as [_ Hcd2].
edestruct (priced_branch left right ac c1 c2 s k f f' lens T2 bs n bs1 n1 bs2 n2 q1 q2 b res s1 IH1 IH2 Hevb Hres HT2 Hp1 Hp2 Hf1 Hf2 Ec1 Ec2 Hbs1)
as (ck & t1 & res1 & bound & Eq & HR).
+ rewrite <- HB2, HB1. exact Hbs2.
+ rewrite <- HB2, HB1. exact Hpre.
+ apply (Hlab' _ (fun x0 Hx0 => Hlab x0 (or_introl Hx0))). apply (subspt_trans _ _ _ (conj Hcd1 Hcd2)).
+ apply (Hlab' _ (fun x0 Hx0 => Hlab x0 (or_intror Hx0))). apply (subspt_trans _ _ _ (conj Hcd1 Hcd2)).
+ exact Hm1.
+ exact Hm2.
+ exists ck, t1, res1. split; [exact bound|]. split; [|exact HR].
rewrite wStackLoad_append, (load_clock _ _ _ _ _ E1), (load_clock _ _ _ _ _ E2), ev_if.
unfold stackSem.get_var in *. stk_fields. rewrite (HR2 r' Hr'k), G1. cbn [get_var_imm]. unfold stackSem.get_var. stk_fields.
rewrite G2, Ecmp. rewrite Hc1, Hc2 in *. destruct b; exact Eq.
- cbn [wordSem.get_var_imm] in Ey. injection Ey as <-.
destruct (valid_imm ac (inr cmp) imm) eqn:Ev; injection Hcomp as <- <- <-.
+ destruct (evaluate_wStackLoad_wReg1 ac k f f' r1 x1 r' s t lens x) as (T1 & E1 & Hc1 & HT1 & HL1 & HS1 & HB1 & HR1 & Hr'k & G1);
[split; [exact Ew1|]; split; [exact He1|]; split; [exact Ex|exact H]|].
rewrite get_labels_wStackLoad in Hlab. cbn [get_labels] in Hlab.
pose proof (evaluate_mono _ _ _ _ E1) as [_ Hcd1].
edestruct (priced_branch left right ac c1 c2 s k f f' lens T1 bs n bs1 n1 bs2 n2 q1 q2 b res s1 IH1 IH2 Hevb Hres HT1 Hp1 Hp2 Hf1 Hf2 Ec1 Ec2 Hbs1)
as (ck & t1 & res1 & bound & Eq & HR).
* rewrite HB1. exact Hbs2.
* rewrite HB1. exact Hpre.
* apply (Hlab' _ (fun x0 Hx0 => Hlab x0 (or_introl Hx0))). exact Hcd1.
* apply (Hlab' _ (fun x0 Hx0 => Hlab x0 (or_intror Hx0))). exact Hcd1.
* exact Hm1.
* exact Hm2.
* exists ck, t1, res1. split; [exact bound|]. split; [|exact HR].
rewrite (load_clock _ _ _ _ _ E1), ev_if.
unfold stackSem.get_var in *. stk_fields. rewrite G1. cbn [get_var_imm].
rewrite Ecmp. rewrite Hc1 in *. destruct b; exact Eq.
+ cbn [fst] in *.
destruct (evaluate_const_inst ac k f f' s t lens 0 imm H) as (T0 & E0 & Hc0 & HT0 & HL0 & HS0' & G0).
destruct (evaluate_wStackLoad_wReg1 ac k f f' r1 x1 r' s T0 lens x) as (T1 & E1 & Hc1 & HT1 & HL1 & HS1 & HB1 & HR1 & Hr'k & G1);
[split; [exact Ew1|]; split; [exact He1|]; split; [exact Ex|exact HT0]|].
cbn [get_labels] in Hlab. rewrite get_labels_wStackLoad in Hlab. cbn [get_labels] in Hlab.
pose proof (evaluate_mono _ _ _ _ E0) as [HB0 Hcd0]. pose proof (evaluate_mono _ _ _ _ E1) as [_ Hcd1].
assert (HB0' : bitmaps T0 = bitmaps t) by (rewrite ev_inst, inst_const in E0; injection E0 as <-; reflexivity).
edestruct (priced_branch left right ac c1 c2 s k f f' lens T1 bs n bs1 n1 bs2 n2 q1 q2 b res s1 IH1 IH2 Hevb Hres HT1 Hp1 Hp2 Hf1 Hf2 Ec1 Ec2 Hbs1)
as (ck & t1 & res1 & bound & Eq & HR).
* rewrite HB1, HB0'. exact Hbs2.
* rewrite HB1, HB0'. exact Hpre.
* apply (Hlab' _ (fun x0 Hx0 => Hlab x0 (or_intror (or_introl Hx0)))). apply (subspt_trans _ _ _ (conj Hcd0 Hcd1)).
* apply (Hlab' _ (fun x0 Hx0 => Hlab x0 (or_intror (or_intror Hx0)))). apply (subspt_trans _ _ _ (conj Hcd0 Hcd1)).
* exact Hm1.
* exact Hm2.
* exists ck, t1, res1. split; [exact bound|]. split; [|exact HR].
rewrite ev_seq, evaluate_const_inst_clock, E0. cbn [PAIR_MAP I FST SND fst snd].
rewrite (load_clock _ _ _ _ _ E1), ev_if.
unfold stackSem.get_var in *. stk_fields. rewrite G1. cbn [get_var_imm]. unfold stackSem.get_var. stk_fields.
pose proof (HR1 (k + 1) ltac:(lia)) as G0'. unfold stackSem.get_var in G0'. rewrite G0', G0.
rewrite Ecmp. rewrite Hc0, Hc1 in *. destruct b; exact Eq.
Qed.

End Branch.

Section Loop.
Context {a : N} {c F : Type}.
Implicit Types (s : wordSem.state a (N*c) F).
Definition loop_step_grade names p s (body again : wordSem.state a (N*c) F -> N) :=
match wordSem.cut_state (names,LN) s with
| None=>0
| Some x=>let '(r,u):=wordSem.evaluate (p,x) in
body x + if wordSem.cont_loop r then if wordSem.clock u=?0 then 0 else again (wordSem.dec_clock u) else 0 end.
Lemma loop_step ac names c0 en s body again :
(forall x, wordSem.cut_state (names,LN) s=Some x -> bounded_goal (body x) ac (c0,x)) ->
(forall x q r, wordSem.cut_state (names,LN) s=Some x -> wordSem.evaluate (c0,x)=(q,r) ->
wordSem.cont_loop q=true -> wordSem.clock r<>0 -> bounded_goal (again (wordSem.dec_clock r)) ac (wordLang.Loop names c0 en,wordSem.dec_clock r)) ->
bounded_goal (loop_step_grade names c0 s body again) ac (wordLang.Loop names c0 en,s).
Proof.
intros body_ok again_ok. goal_intro. unfold loop_step_grade. pose proof Hcomp as Hcomp0. cbn [comp] in Hcomp.
destruct (comp ac false c0 (bs, n) (k, (f, f'))) as [q1 [bs1 n1]] eqn:Ec. injection Hcomp as <- <- <-.
pose proof Hev as Hev0. rewrite wev_loop in Hev.
destruct (wordSem.cut_state (names, LN) s) as [x|] eqn:Ecut; [|injection Hev as <- _; congruence].
destruct (wcut_state_fields _ _ _ Ecut) as (Xc & Xt & Xh & Xf & Xsl & Xsm).
destruct (wordSem.evaluate (c0, x)) as [q r] eqn:Eb.
destruct (wordSem.evaluate_clock _ _ _ _ Eb) as [Rc Rt].
pose proof (state_rel_cut_state _ _ _ _ _ _ _ _ _ (conj H Ecut)) as Hx.
pose proof (pac_loop _ _ _ _ Hpac) as Hpac1. cbn [flat_exp_conventions] in Hflat.
pose proof Hmax as Hmax0. cbn [wordLang.max_var] in Hmax. rewrite max3_lt_iff in Hmax. destruct Hmax as (_ & Hm1 & _).
cbn [get_labels] in Hlab.
pose proof H as HS0. sr_destr HS0.
assert (Hq : q <> SOME wordSem.Error).
{ intros ->. cbn [wordSem.cont_loop] in Hev. rewrite bool_decide_eq_false_2 in Hev by discriminate.
injection Hev as <- _. congruence. }
destruct (body_ok x eq_refl k f f' q r t bs n bs1 n1 q1 lens) as (ck & t1 & res1 & B1 & Eq1 & HR1).
{ split; [exact Eb|]. split; [exact Hq|]. split; [exact Hx|]. split; [exact Hpac1|]. split; [exact Hflat|].
split; [exact Ec|]. split; [exact Hbs1|]. split; [exact Hbs2|]. split; [exact Hpre|]. split; [exact Hlab|exact Hm1]. }
destruct (decide (OPTION_MAP compile_result q = res1)) as [<-|Hne].
2:{
rewrite bd_true' in HR1 by exact Hne. destruct HR1 as (-> & Hio & Hslim).
exists ck, t1, (SOME (Halt (Word (n2w 2)))). split; [apply (N.le_trans _ _ _ B1),N.le_add_r|]. split; [rewrite ev_loop, Eq1; reflexivity|].
rewrite bd_true' by (destruct res as [r0|]; [cbn; intros E; injection E as E; apply (compile_result_NOT_2 r0 Hgd), E|discriminate]).
split; [reflexivity|].
assert (Hfin : isPREFIX (io_events (wordSem.ffi r)) (io_events (wordSem.ffi s1)) /\
the (wordSem.stack_limit s1 + 1) (wordSem.stack_max s1) > wordSem.stack_limit s1).
{ destruct (wordSem.cont_loop q).
- destruct (wordSem.clock r =? 0).
+ injection Hev as <- <-. unfold wordSem.flush_state. ws_fields. split; [apply isPREFIX_REFL|exact Hslim].
+ split; [exact (clock.evaluate_io_events_mono _ _ _ _ Hev)|].
exact (stack_max.evaluate_stack_limit_stack_max _ _ _ _ (conj Hev Hslim)).
- destruct (bool_decide (q = SOME (wordSem.Break 0))).
+ destruct (wordSem.cut_state (en, LN) r) as [s2|] eqn:Ec2; injection Hev as <- <-.
* destruct (wcut_state_fields _ _ _ Ec2) as (_ & _ & _ & -> & -> & ->). split; [apply isPREFIX_REFL|exact Hslim].
* congruence.
+ injection Hev as <- <-. split; [apply isPREFIX_REFL|exact Hslim]. }
destruct Hfin as [Hio2 Hsl2]. split; [eapply isPREFIX_TRANS; split; eassumption|exact Hsl2]. }
rewrite bd_neq_false in HR1. rewrite Xh in HR1.
pose proof (cont_loop_compile_result q) as Hclc.
destruct (wordSem.cont_loop q) eqn:Ecl.
- assert (HRr : state_rel ac k f f' r t1 lens 0 /\ OPTION_MAP compile_result q <> SOME TimeOut).
{ destruct q as [rq|]; [destruct rq|]; cbn [wordSem.cont_loop] in Ecl; try discriminate Ecl;
(split; [exact HR1|discriminate]). }
destruct HRr as [HRr HnT]. pose proof HRr as HS1. sr_destr HS1.
destruct (wordSem.clock r =? 0) eqn:Erc.
+ injection Hev as <- <-. exists ck, (empty_env t1), (SOME TimeOut). split; [lia|]. split.
{ rewrite ev_loop, Eq1, Hclc, <- Hclock0, Erc. reflexivity. }
cbn [option_map compile_result]. rewrite bd_neq_false.
unfold wordSem.flush_state, empty_env. ws_fields. stk_fields. split; [symmetry; exact Hffi0|exact Hclock0].
+ apply N.eqb_neq in Erc.
pose proof (evaluate_mono _ _ _ _ Eq1) as [Hbm Hcd]. stk_fields.
pose proof (isPREFIX_LENGTH' _ _ Hbm) as Hlbm.
destruct (again_ok x q r eq_refl Eb Ecl Erc k f f' res s1 (dec_clock t1) bs n bs1 n1 (Loop q1) lens) as (ck' & t2 & res2 & B2 & Eq2 & HR2).
{ split; [exact Hev|]. split; [exact Hres|]. split; [apply state_rel_dec_clock; exact HRr|].
split; [exact Hpac|]. split; [exact Hflat|]. split; [exact Hcomp0|]. split; [exact Hbs1|].
unfold dec_clock. stk_fields. split; [lia|].
split; [eapply isPREFIX_TRANS; split; [exact Hpre|apply isPREFIX_DROP; exact Hbm]|].
split; [intros z Hz; apply (loc_check_SUBSET _ _ Hcd), Hlab, Hz|exact Hmax0]. }
exists (ck + ck'), t2, res2. split; [lia|]. split.
{ rewrite ev_loop, N.add_assoc.
pose proof (evaluate_add_clock ck' q1 (set_clock (clock t + ck) t) _ t1 (conj Eq1 HnT)) as Ea.
stk_fields. rewrite set_clock_set_clock in Ea. rewrite Ea, Hclc. stk_fields.
replace (clock t1 + ck' =? 0) with false by (symmetry; apply N.eqb_neq; lia).
rewrite dec_clock_set_clock_add by lia. exact Eq2. }
assert (Hh2 : wordSem.handler (wordSem.dec_clock r) = wordSem.handler s).
{ unfold wordSem.dec_clock. ws_fields. rewrite (evaluate_cont_loop_handler _ _ _ _ (conj Eb Ecl)). exact Xh. }
rewrite Hh2 in HR2. exact HR2.
- destruct (bool_decide (q = SOME (wordSem.Break 0))) eqn:Ebk.
+ apply bool_decide_spec in Ebk. subst q.
destruct (wordSem.cut_state (en, LN) r) as [s2|] eqn:Ec2; injection Hev as <- <-; [|congruence].
exists ck, t1, NONE. split; [lia|]. split; [rewrite ev_loop, Eq1; reflexivity|].
cbn [option_map]. rewrite bd_neq_false. eapply state_rel_cut_state; split; [exact HR1|exact Ec2].
+ apply bdf in Ebk. injection Hev as <- <-.
exists ck, t1, (exit_loop (OPTION_MAP compile_result q)). split; [lia|]. split; [rewrite ev_loop, Eq1, Hclc; reflexivity|].
rewrite <- (exit_loop_compile_result q Ebk), bd_neq_false.
destruct q as [rq|]; [destruct rq|]; cbn [wordSem.exit_loop]; try exact HR1; discriminate Ecl.
Qed.

End Loop.
End Qz34.

Module Qz35.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.
Import Qz32 Qz33 Qz34.
Section Segments.
Context {a : N}.
Definition combine (f:N->N->N) l r :=
match l,r with Some x,Some y=>Some (f x y)|_,_=>None end.
Fixpoint segment_price (p : wordLang.prog a) :=
match p with
| wordLang.Seq l r =>combine N.add (segment_price l) (segment_price r)
| wordLang.If _ _ _ l r=>combine N.max (segment_price l) (segment_price r)
| wordLang.Loop _ body _=>segment_price body
| wordLang.Call None _ _ None=>Some 0
| wordLang.Call None _ _ (Some _)=>None
| wordLang.Call (Some (_,(_, (ret,_)))) _ _ h=>combine N.max (segment_price ret)
(match h with Some (_, (q,_))=>segment_price q|None=>Some 0 end)
| _=>primitive_price p end.
Definition program_rate (ds : list (N*(N*wordLang.prog a))) :=
List.fold_right (fun f acc=>combine N.max (segment_price (snd(snd f))) acc) (Some 0) ds.
Definition priced_code (code0 : num_map (N*wordLang.prog a)) rate := forall idx ns p, lookup idx code0=Some(ns,p) ->
exists b, segment_price p=Some b /\ b<=rate.
Lemma program_rate_sound ds rate : program_rate ds=Some rate -> priced_code (fromAList ds) rate.
Proof.
intros computed idx ns p L. rewrite lookup_fromAList in L; apply ALOOKUP_In in L.
induction ds as [|[i [m q]] ds IH] in rate,computed,L|-*; [contradiction|].
change (combine N.max (segment_price q) (program_rate ds)=Some rate) in computed.
destruct (segment_price q) as [x|] eqn:X,(program_rate ds) as [y|] eqn:Y; try discriminate computed.
injection computed as <-. destruct L as [E|L].
- injection E as _ _ <-; eexists; split; [exact X|lia].
- destruct (IH _ eq_refl L) as [b [B le]]; exists b; split; [exact B|lia].
Qed.
Lemma priced_no_install p : forall b, segment_price p=Some b -> wordConvs.no_install p.
Proof.
revert p; fix IH 1; intros p b B; destruct p; cbn [segment_price primitive_price] in B;
unfold wordConvs.no_install; cbn [wordConvs.not_created_subprogs]; try discriminate B; try exact Logic.I; try discriminate.
- destruct o as [[vs [live [ret labels]]]|],o1 as [[v [handler [l1 l2]]]|]; cbn [combine] in B; try discriminate.
all: try unfold combine in B; repeat match type of B with context [match segment_price ?q with _=>_ end]=>destruct (segment_price q) eqn:? end; try discriminate.
all: repeat split; try discriminate; first [eapply IH; eassumption|exact Logic.I].
- unfold combine in B; destruct (segment_price p1) eqn:X,(segment_price p2) eqn:Y; try discriminate.
split; [eapply IH; exact X|eapply IH; exact Y].
- unfold combine in B; destruct (segment_price p1) eqn:X,(segment_price p2) eqn:Y; try discriminate.
split; [eapply IH; exact X|eapply IH; exact Y].
- eapply IH; exact B.
Qed.
End Segments.
End Qz35.

Module Qz36.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.
Import Qz31 Qz35 Qz34.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.
Import code.
Section Amortized.
Context {a:N} {c F:Type}.
Implicit Types (p q:wordLang.prog a) (s:wordSem.state a (N*c) F).
Definition budget rate base p s := base + rate * (wordSem.clock s - wordSem.clock (snd (wordSem.evaluate (p,s)))).
Lemma widen b d ac p s : b<=d -> bounded_goal b ac (p,s) -> bounded_goal d ac (p,s).
Proof.
intros le sim k f fs r u t bs n bs' n' sp ls pre.
destruct (sim _ _ _ _ _ _ _ _ _ _ _ _ pre) as (ck & v & z & bound & run).
exists ck,v,z; split; [lia|exact run].
Qed.
Lemma priced_code_preserved R b p s r u : priced_code (wordSem.code s) R ->
segment_price p=Some b -> wordSem.evaluate (p,s)=(r,u) -> wordSem.code u=wordSem.code s.
Proof.
intros table price run. symmetry. eapply no_install_evaluate_const_code; split; [exact run|].
split; [eapply priced_no_install; exact price|]. intros i n q found.
destruct (table i n q found) as [d [D _]]; eapply priced_no_install; exact D.
Qed.
Lemma budget_sequence R b d ac p q s :
bounded_goal (budget R b p s) ac (p,s) ->
(forall u, wordSem.evaluate (p,s)=(None,u) -> bounded_goal (budget R d q u) ac (q,u)) ->
bounded_goal (budget R (b+d) (wordLang.Seq p q) s) ac (wordLang.Seq p q,s).
Proof.
intros first next. eapply widen; [|exact (sequence_simulation ac p q s _ (budget R d q) first next)].
unfold sequence_grade,budget. rewrite wev_seq. destruct (wordSem.evaluate (p,s)) as [r u] eqn:E.
pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ E)) as le1.
destruct r as [r|]; cbn [snd].
- rewrite bool_decide_eq_false_2 by discriminate; cbn [snd]; lia.
- rewrite bool_decide_eq_true_2 by reflexivity.
destruct (wordSem.evaluate (q,u)) as [z v] eqn:D. cbn [snd].
pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ D)) as le2.
replace (wordSem.clock s-wordSem.clock v) with
((wordSem.clock s-wordSem.clock u)+(wordSem.clock u-wordSem.clock v)) by lia.
rewrite N.mul_add_distr_l; lia.
Qed.
Lemma budget_branch R b d ac cmp r ri p q s :
bounded_goal (budget R b p s) ac (p,s) -> bounded_goal (budget R d q s) ac (q,s) ->
bounded_goal (budget R (N.max b d) (wordLang.If cmp r ri p q) s) ac (wordLang.If cmp r ri p q,s).
Proof.
intros P Q. eapply widen; [|exact (branch_simulation ac cmp r ri p q s _ _ P Q)].
unfold branch_grade,budget. rewrite (wordSem.evaluate_eqn (wordLang.If cmp r ri p q) s).
cbn [wordSem.evaluate_body]. destruct (wordSem.get_var r s) as [x|]; [|apply N.le_0_l].
destruct (wordSem.get_var_imm ri s) as [y|]; [|apply N.le_0_l].
destruct (wordSem.word_cmp cmp x y) as [[|]|]; [apply N.add_le_mono_r,N.le_max_l|apply N.add_le_mono_r,N.le_max_r|apply N.le_0_l].
Qed.
Lemma budget_loop R b ac names p en s : b<=R ->
(forall x, wordSem.cut_state (names,LN) s=Some x -> bounded_goal (budget R b p x) ac (p,x)) ->
(forall x r u, wordSem.cut_state (names,LN) s=Some x -> wordSem.evaluate (p,x)=(r,u) ->
wordSem.cont_loop r=true -> wordSem.clock u<>0 -> bounded_goal (budget R b (wordLang.Loop names p en) (wordSem.dec_clock u))
ac (wordLang.Loop names p en,wordSem.dec_clock u)) ->
bounded_goal (budget R b (wordLang.Loop names p en) s) ac (wordLang.Loop names p en,s).
Proof.
intros cap body again.
eapply widen; [|exact (loop_step ac names p en s (budget R b p) (budget R b (wordLang.Loop names p en)) body again)].
unfold loop_step_grade,budget. rewrite (wev_loop names p en s).
destruct (wordSem.cut_state (names,LN) s) as [x|] eqn:X; [|apply N.le_0_l].
pose proof (proj1 (wcut_state_fields _ _ _ X)) as Xc. rewrite Xc.
destruct (wordSem.evaluate (p,x)) as [r u] eqn:U. cbn [snd].
pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ U)) as Uc. rewrite Xc in Uc.
destruct (wordSem.cont_loop r).
- destruct (wordSem.clock u=?0) eqn:H.
+ unfold wordSem.flush_state; cbn [snd]; ws_fields; rewrite N.add_0_r; reflexivity.
+ apply N.eqb_neq in H.
destruct (wordSem.evaluate (wordLang.Loop names p en,wordSem.dec_clock u)) as [z v] eqn:V. cbn [snd].
pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ V)) as Vc.
unfold wordSem.dec_clock in Vc |- *; ws_fields.
replace (wordSem.clock s-wordSem.clock v) with
((wordSem.clock s-wordSem.clock u)+1+((wordSem.clock u-1)-wordSem.clock v)) by lia.
rewrite !N.mul_add_distr_l,N.mul_1_r; lia.
- rewrite N.add_0_r. destruct (bool_decide (r=Some (wordSem.Break 0))); [|reflexivity].
destruct (wordSem.cut_state (en,LN) u) as [v|] eqn:V; [|reflexivity].
cbn [snd]. rewrite (proj1 (wcut_state_fields _ _ _ V)); reflexivity.
Qed.
End Amortized.
End Qz36.

Module Qz37.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_call.
Import Qz31 Qz33.
Section Returning.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : wordSem.state a (N*c) ffi_t).
Lemma returning_price ac vs live ret_code l1 l2 dest args h s bc kc :
let ret := Some (vs,(live,(ret_code,(l1,l2)))) in
(forall p st, call_child ret dest args h s=Some (p,st) -> wordSem.clock s<>0 -> bounded_goal bc ac (p,st)) ->
(forall p st r u q y, call_child ret dest args h s=Some (p,st) -> wordSem.clock s<>0 ->
wordSem.evaluate (p,st)=(r,u) -> call_follow ret h r u=Some(q,y) -> bounded_goal kc ac (q,y)) ->
bounded_goal (bc+kc) ac (wordLang.Call ret dest args h,s).
Proof.
cbv zeta. intros child follow. goal_intro. cbn [comp] in Hcomp.
destruct (call_dest dest args (k, (f, f'))) as [q0 dest'] eqn:Ecd.
destruct (wLive live (bs, n) (k, (f, f'))) as [q1 [bs1 n1]] eqn:Ewl.
destruct (comp ac false ret_code (bs1, n1) (k, (f, f'))) as [q2 [bs2 n2]] eqn:Ec2.
pose proof (call_ret_convs k f' vs live ret_code l1 l2 dest args h Hpac Hflat Hmax)
as (Hargs & Hvs & Hpac2 & Hflat2 & Hmax2 & Hlive & Hla & Hlv & Hhcl).
wev Hev.
destruct (wordSem.get_vars args s) as [xs|] eqn:Egv; [|injection Hev as <- _; congruence].
destruct (wordSem.bad_dest_args dest args) eqn:Ebd; [injection Hev as <- _; congruence|].
cbn [wordSem.add_ret_loc] in Hev.
destruct (wordSem.find_code dest (Loc l1 l2 :: xs) (wordSem.code s) (wordSem.state_stack_size s))
as [[args1 [prog ss]]|] eqn:Efc; [|injection Hev as <- _; congruence].
destruct (⌜domain (FST live) = {}⌝ || negb (ALL_DISTINCT vs)) eqn:Elv; [injection Hev as <- _; congruence|].
apply orb_false_iff in Elv as [Elv _].
destruct (wordSem.cut_envs live (wordSem.locals s)) as [envs|] eqn:Ecut; [|injection Hev as <- _; congruence].
pose proof H as HS0. sr_destr HS0.
assert (Hf'0 : f' <> 0).
{ destruct (domain_nonempty _ Elv) as [x Hx]. destruct (Hlive x (or_introl Hx)) as (_ & Hx1 & Hx2).
intros ->. assert (x DIV 2 < k) by (apply N.Div0.div_lt_upper_bound; lia). lia. }
assert (Hf : f = f' + 1) by (revert Hff; rewrite (proj2 (N.eqb_neq f' 0) Hf'0); auto).
destruct (call_dest_lemma ac k f f' s t lens dest args q0 dest' xs (SOME (vs, (live, (ret_code, (l1, l2))))))
as (t4 & E4 & H4 & HL4 & HS4 & Hfc).
{ split; [rewrite Ebd; discriminate|]. split; [exact H|]. split; [exact Ecd|exact Egv]. }
destruct (Hfc args1 prog ss Efc) as (bs0 & i0 & bs3 & i3 & fs & sp & Ecp & Hi1 & Hi2 & Hi3 & Hthe & Hfind).
destruct (wfind_code_props _ _ _ _ _ _ _ Efc) as ((p & ar & Elk) & (lx & Hxs) & HLa1 & Hne).
destruct (Hcode p prog ar Elk) as (Hpac1 & Hflat1 & _).
pose proof (dec_clock.get_vars_length_lemma _ _ _ Egv) as HLxs.
pose proof (evaluate_mono _ _ _ _ E4) as [Hbm4 Hcd4]. pose proof (isPREFIX_LENGTH' _ _ Hbm4) as Hlbm4.
pose proof (comp_IMP_isPREFIX _ _ _ _ _ _ _ Ec2) as Hp2. cbn [FST fst] in Hp2.
destruct (wLive_LENGTH live (bs, n) (k, (f, f')) q1 (bs1, n1)) as [HLw1 HLw2]; [split; [exact Ewl|exact Hbs1]|].
cbn [FST SND fst snd] in HLw1, HLw2.
destruct (comp_IMP_LENGTH _ _ _ _ _ _ _ (conj Ec2 HLw1)) as [HLc1 HLc2]. cbn [FST SND fst snd] in HLc1, HLc2.
(* the callee *)
unfold compile_prog in Ecp. cbv zeta in Ecp.
match type of Ecp with context [comp ?A ?B ?C ?D ?E] => destruct (comp A B C D E) as [qb [bs4 i4]] eqn:Eqb end.
injection Ecp as Esp Efs Ebs3 Ei3. subst sp bs3 i3.
set (sac := LENGTH args1 - k) in *.
set (svc := MAX (wordLang.max_var prog DIV 2 + 1 - k) sac) in *.
rewrite Efs in Hfind, Eqb.
assert (Hsv : sac <= svc) by (unfold svc; rewrite MAX_max; lia).
assert (Hfs2 : sac <= fs) by (rewrite <- Efs; destruct (svc =? 0) eqn:E; [apply N.eqb_eq in E|]; lia).
assert (Hsac : stack_arg_count dest' (LENGTH args + 1) k = sac).
{ unfold sac. destruct dest as [pos|]; cbn [call_dest] in Ecd.
- injection Ecd as <- <-. cbn in HLa1 |- *. lia.
- destruct (LENGTH args =? 0) eqn:E0.
+ apply N.eqb_eq in E0. injection Ecd as <- <-. cbn in HLa1 |- *. lia.
+ destruct (wReg2 (LAST args) (k, (f, f'))) as [x1 r]. injection Ecd as <- <-. cbn in HLa1 |- *.
lia. }
assert (HLa2 : LENGTH args1 <= LENGTH args + 1) by (destruct dest; cbn in HLa1; lia).
assert (HsF : sac <= f) by (unfold sac; lia).
assert (Hdr : forall r, dest' = inr r -> r <> 0 /\ r <> k).
{ intros r Er. destruct dest as [pos|]; cbn [call_dest] in Ecd; [injection Ecd as _ <-; discriminate|].
destruct (LENGTH args =? 0) eqn:E0; [injection Ecd as _ <-; discriminate|]. apply N.eqb_neq in E0.
unfold wReg2 in Ecd. destruct (LAST args DIV 2 <? k) eqn:Ek; injection Ecd as _ <-; injection Er as <-; [|lia].
apply N.ltb_lt in Ek. split; [|lia].
rewrite Hargs in Ek |- *. destruct (LAST_GENLIST_evens (LENGTH args) E0) as [Hl0 Hle].
pose proof (even_div2 _ Hle). lia. }
assert (Hnt : (NONE : option (stackSem.result a)) <> SOME TimeOut) by discriminate.
rewrite wordSem.fix_clock_evaluate in Hev.
destruct h as [[hv [hc [h1 h2]]]|].
1:{
destruct (comp ac false hc (bs2, n2) (k, (f, f'))) as [q4 [bs3 n3]] eqn:Ec4.
injection Hcomp as <- <- <-.
destruct Hhcl as (-> & Hpac4 & Hflat4 & Hmax4).
pose proof (comp_IMP_isPREFIX _ _ _ _ _ _ _ Ec4) as Hp4. cbn [FST fst] in Hp4.
destruct (comp_IMP_LENGTH _ _ _ _ _ _ _ (conj Ec4 HLc1)) as [HLd1 HLd2]. cbn [FST SND fst snd] in HLd1, HLd2.
destruct (evaluate_wLive ac k f f' lens live bs n q1 bs1 n1 s t4 envs) as (t5 & E5 & HP5 & H5 & HL5 & HS5 & HG5).
{ split; [exact Ewl|]. split; [intros x Hx; destruct (Hlive x (or_introl Hx)) as (? & ? & _); split; assumption|].
split; [intros x Hx; destruct (Hlive x (or_intror Hx)) as (? & ? & _); split; assumption|].
split; [exact H4|]. split; [lia|]. split; [exact Ecut|]. split; [exact Hbs1|]. split; [lia|].
eapply isPREFIX_TRANS; split; [exact Hp2|]. eapply isPREFIX_TRANS; split; [exact Hp4|].
eapply isPREFIX_TRANS; split; [exact Hpre|]. apply isPREFIX_DROP; exact Hbm4. }
pose proof H5 as H5'. sr_destr H5'.
pose proof (evaluate_mono _ _ _ _ E5) as [Hbm5 Hcd5]. pose proof (isPREFIX_LENGTH' _ _ Hbm5) as Hlbm5.
cbn [StackHandlerArgs StackArgs handler_slots]. rewrite Hsac.
(* space for the handler *)
destruct (stack_space t5 <? 3) eqn:Eov1.
{ apply N.ltb_lt in Eov1. exists 0, (empty_env t5), (SOME (Halt (Word (n2w 2)))). split; [apply N.le_0_l|]. split.
- rewrite set_clock_add0, (ev_seq_none _ _ _ _ E4), (ev_seq_none _ _ _ _ E5), ev_seq, ev_seq, ev_stackalloc, Hus0.
cbn [negb]. rewrite (proj2 (N.ltb_lt _ _) Eov1). reflexivity.
- apply (call_ret_overflow ac k f f' s t5 lens envs (SOME (2, (hc, (h1, h2)))) args1 ss fs prog vs ret_code l1 l2 res s1 _ HP5 Hthe ltac:(cbn; lia) Hgd Hres Hev).
unfold empty_env. stk_fields. exact Hffi0. }
apply N.ltb_ge in Eov1.
assert (Hlc : loc_check (code t5) (h1, h2)).
{ apply (loc_check_SUBSET _ _ (subspt_trans _ _ _ (conj Hcd4 Hcd5))), Hlab. cbn [get_labels].
cbv [pred_set.UNION pred_set.INSERT pred_set.IN pred_set.EMPTY]. tauto. }
destruct (evaluate_PushHandler ac k f f' s t5 lens envs 2 hc h1 h2) as (tp & Ep' & Etp & HELp & HGp & HSp & HLp & HPp).
{ split; [exact Eov1|]. split; [exact HP5|exact Hlc]. }
assert (Htp : clock tp = clock t5 /\ code tp = code t5 /\ bitmaps tp = bitmaps t5 /\ use_stack tp = use_stack t5 /\ ffi tp = ffi t5).
{ rewrite Etp. stk_fields. repeat split. }
destruct Htp as (Hctp & Hcodetp & Hbmtp & Hustp & Hffitp).
destruct (stack_space tp <? sac) eqn:Eov2.
{ apply N.ltb_lt in Eov2. exists 0, (empty_env tp), (SOME (Halt (Word (n2w 2)))). split; [apply N.le_0_l|]. split.
- rewrite set_clock_add0, (ev_seq_none _ _ _ _ E4), (ev_seq_none _ _ _ _ E5), (ev_seq_none _ _ _ _ Ep'), ev_seq.
rewrite (ev_stackargs _ _ _ _ ltac:(rewrite Hustp; exact Hus0)).
rewrite (proj2 (N.ltb_lt _ _) Eov2). reflexivity.
- apply (call_ret_overflow ac k f f' s t5 lens envs (SOME (2, (hc, (h1, h2)))) args1 ss fs prog vs ret_code l1 l2 res s1 _ HP5 Hthe ltac:(cbn; lia) Hgd Hres Hev).
unfold empty_env. stk_fields. rewrite Hffitp. exact Hffi0. }
apply N.ltb_ge in Eov2.
assert (Hustp' : use_stack tp) by (rewrite Hustp; exact Hus0).
destruct (evaluate_stack_move k sac 0 (set_stack_space (stack_space tp - sac) tp) (f + 3))
as (T7 & E7 & S7 & R7 & ET7 & HG7 & HL7 & HS7 & HD7 & HEL7).
{ stk_fields. split; [exact Hustp'|]. split; [lia|lia]. }
cbv zeta in HEL7. stk_fields. subst T7.
set (T7 := set_regs R7 (set_stack S7 (set_stack_space (stack_space tp - sac) tp))) in *.
assert (E7' : evaluate (stack_move sac 0 (f + 3) k (StackAlloc sac), tp) = (NONE, T7))
by (rewrite (ev_stackargs _ _ _ _ Hustp'), (proj2 (N.ltb_ge _ _) Eov2); exact E7).
assert (HR7 : forall i, i <> k -> FLOOKUP R7 i = FLOOKUP (regs tp) i).
{ intros i Hi. pose proof (HG7 i Hi) as G. unfold stackSem.get_var, T7 in G. stk_fields. exact G. }
assert (Hfind7 : find_code dest' (regs T7 \\ 0) (code T7) = SOME (Seq (StackAlloc (fs - sac)) qb)).
{ apply (find_code_preserve dest' (regs t4) _ (code t4)); [exact Hfind|unfold T7; stk_fields; rewrite Hcodetp; exact Hcd5|].
intros r Er. destruct (Hdr r Er) as [Hr0 Hrk]. unfold T7. stk_fields. rewrite DOMSUB_FLOOKUP_THM.
rewrite decide_False by congruence. rewrite HR7 by exact Hrk.
pose proof (HGp r Hrk) as G. unfold stackSem.get_var in G. rewrite G.
pose proof (HG5 r Hrk) as G2. unfold stackSem.get_var in G2. exact G2. }
assert (Hc7 : clock T7 = wordSem.clock s) by (unfold T7; stk_fields; congruence).
set (CALL := Call (SOME (Seq Skip (copy_ret false true (k, (f, f')) vs (PopHandler false (k, (f, f')) q2)), (0, (l1, l2)))) dest' (SOME (q4, (h1, h2)))).
assert (Epre : forall ck, evaluate (Seq q0 (Seq q1 (Seq (PushHandler false h1 h2 (k, (f, f'))) (Seq (stack_move sac 0 (f + 3) k (StackAlloc sac))
(Seq Skip CALL)))), set_clock (clock t + ck) t) =
evaluate (CALL, set_clock (clock T7 + ck) T7)).
{ intros ck. rewrite (ev_seq_none _ _ _ _ (evaluate_add_clock ck _ _ _ _ (conj E4 Hnt))).
rewrite (ev_seq_none _ _ _ _ (evaluate_add_clock ck _ _ _ _ (conj E5 Hnt))).
rewrite (ev_seq_none _ _ _ _ (evaluate_add_clock ck _ _ _ _ (conj Ep' Hnt))).
rewrite (ev_seq_none _ _ _ _ (evaluate_add_clock ck _ _ _ _ (conj E7' Hnt))).
rewrite (ev_seq_none _ _ _ _ (ev_skip _)). reflexivity. }
destruct (wordSem.clock s =? 0) eqn:Ec0.
{ injection Hev as <- <-. apply N.eqb_eq in Ec0.
exists 0, (empty_env (set_clock (clock T7 + 0) T7)), (SOME TimeOut). split; [apply N.le_0_l|]. split.
- rewrite Epre. unfold CALL. rewrite (ev_call_ret _ _ _ _ _ _ (set_clock (clock T7 + 0) T7) Hfind7). stk_fields.
rewrite Hc7, Ec0. reflexivity.
- cbn [option_map compile_result]. rewrite bd_neq_false.
unfold wordSem.flush_state, empty_env, T7. ws_fields. stk_fields. split; [rewrite Hffitp; symmetry; exact Hffi0|lia]. }
apply N.eqb_neq in Ec0.
set (hnd := SOME (2, (hc, (h1, h2)))) in *.
destruct (wordSem.evaluate (prog, wordSem.call_env args1 ss (wordSem.push_env envs hnd (wordSem.dec_clock s)))) as [r s2] eqn:Ep.
change (wret_cont vs envs ret_code l1 l2 hnd r s2 = (res, s1)) in Hev.
assert (Hev' : (if wordSem.clock s =? 0 then
(SOME wordSem.TimeOut, wordSem.flush_state true
(wordSem.set_stack_max (wordSem.stack_max (wordSem.call_env args1 ss (wordSem.push_env envs hnd s))) (wordSem.set_stack [] s)))
else let '(r, s2) := wordSem.evaluate (prog, wordSem.call_env args1 ss (wordSem.push_env envs hnd (wordSem.dec_clock s))) in
wret_cont vs envs ret_code l1 l2 hnd r s2) = (res, s1))
by (rewrite (proj2 (N.eqb_neq _ _) Ec0), Ep; exact Hev).
assert (Ecall : forall ck, evaluate (CALL, set_clock (clock T7 + ck) T7) =
match evaluate (Seq (StackAlloc (fs - sac)) qb, dec_clock (set_var 0 (Loc l1 l2) (set_clock (clock T7 + ck) T7))) with
| (SOME (Result x), s2) => if negb (bool_decide (x = Loc l1 l2)) then (SOME Error, s2)
else evaluate (Seq Skip (copy_ret false true (k, (f, f')) vs (PopHandler false (k, (f, f')) q2)), s2)
| (SOME (Exception x), s2) => if negb (bool_decide (x = Loc h1 h2)) then (SOME Error, s2) else evaluate (q4, s2)
| (NONE, s) => (SOME Error, s)
| (SOME (Break _), s) => (SOME Error, s)
| (SOME (Continue _), s) => (SOME Error, s)
| (res, s) => (res, s)
end).
{ intros ck. unfold CALL. rewrite (ev_call_ret _ _ _ _ _ _ (set_clock (clock T7 + ck) T7) Hfind7). stk_fields.
replace (clock T7 + ck =? 0) with false by (symmetry; apply N.eqb_neq; lia). reflexivity. }
assert (HsT7 : stack_space T7 = stack_space tp - sac) by (unfold T7; stk_fields; reflexivity).
destruct (stack_space T7 <? fs - sac) eqn:Eov3.
{ apply N.ltb_lt in Eov3. exists 0. eexists. eexists. split; [apply N.le_0_l|]. split.
- rewrite Epre, Ecall, ev_seq, ev_stackalloc. unfold dec_clock, set_var. stk_fields.
unfold T7 at 1. stk_fields. rewrite Hustp'. cbn [negb].
replace (stack_space T7 <? fs - sac) with true by (symmetry; apply N.ltb_lt; exact Eov3). reflexivity.
- apply (call_ret_overflow ac k f f' s t5 lens envs hnd args1 ss fs prog vs ret_code l1 l2 res s1 _ HP5 Hthe ltac:(cbn; lia) Hgd Hres Hev').
unfold empty_env, dec_clock, set_var, T7. stk_fields. rewrite Hffitp. exact Hffi0. }
apply N.ltb_ge in Eov3.
set (T8 := set_stack_space (stack_space T7 - (fs - sac)) (dec_clock (set_var 0 (Loc l1 l2) T7))).
assert (HT8 : state_rel ac k fs svc (wordSem.call_env args1 ss (wordSem.push_env envs hnd (wordSem.dec_clock s))) T8 (f' :: lens) 0).
{ apply (state_rel_callee ac k f' s tp lens envs hnd args1 ss fs svc sac (f + 3) S7 R7 xs l1 l2 args HPp HR7).
- intros n0 v Hl Hkn. destruct (Hloc0 n0 v Hl) as [_ G]. rewrite (proj2 (N.ltb_lt _ _) Hkn) in G.
pose proof (HGp (n0 DIV 2) ltac:(lia)) as G2. unfold stackSem.get_var in G2. rewrite G2. exact G.
- intros n0 v Hl Hkn. destruct (Hloc0 n0 v Hl) as [_ G]. rewrite (proj2 (N.ltb_ge _ _) Hkn) in G.
destruct G as [G Gk]. apply oEL_TAKE_SOME in G. rewrite N.add_0_r in G.
pose proof (oEL_SOME_lt _ _ _ G) as Gb. rewrite LENGTH_DROP' in Gb.
rewrite oEL_EL in G by (rewrite LENGTH_DROP'; lia).
rewrite HELp in G by lia. rewrite <- oEL_EL in G by (rewrite LENGTH_DROP'; lia).
replace (f + 3 - 1 - (n0 DIV 2 - k)) with (f - 1 - (n0 DIV 2 - k) + 3) by lia. exact G.
- rewrite HL7. reflexivity.
- rewrite HS7 in HD7. stk_fields. replace (stack_space tp - sac + 0 + sac) with (stack_space tp) in HD7 by lia. exact HD7.
- intros x Hx. rewrite HS7 in HEL7. stk_fields. rewrite !N.add_0_r in HEL7.
rewrite !oEL_EL by (rewrite LENGTH_DROP'; try rewrite <- HL7; stk_fields; lia). rewrite HEL7 by exact Hx. reflexivity.
- lia.
- exact Egv.
- exact Hargs.
- exists lx. exact Hxs.
- reflexivity.
- exact Hsv.
- exact Eov2.
- symmetry. exact Efs.
- exact Hthe.
- rewrite <- HsT7. exact Eov3. }
assert (Hr : r <> SOME wordSem.Error) by (intros ->; injection Hev as <- _; congruence).
pose proof (evaluate_mono _ _ _ _ Ep') as [Hbmp Hcdp].
pose proof (evaluate_mono _ _ _ _ E7') as [Hbm7 Hcd7].
assert (Hbm8 : bitmaps T8 = bitmaps T7) by reflexivity.
assert (Hcd8 : code T8 = code T7) by reflexivity.
assert (reached : call_child (Some(vs,(live,(ret_code,(l1,l2))))) dest args hnd s=Some(prog,wordSem.call_env args1 ss (wordSem.push_env envs hnd (wordSem.dec_clock s)))).
{ unfold call_child; rewrite Egv; cbn [wordSem.add_ret_loc]; rewrite Efc,Ecut; reflexivity. }
destruct (child _ _ reached Ec0 k fs svc r s2 T8 bs0 i0 bs4 i4 qb (f' :: lens)) as (ck & t1 & res1 & B & Eq1 & HRc).
{ split; [exact Ep|]. split; [exact Hr|]. split; [exact HT8|]. split; [exact Hpac1|]. split; [exact Hflat1|].
split; [exact Eqb|]. split; [exact Hi1|].
pose proof (isPREFIX_LENGTH' _ _ Hbm7) as Hlbm7. pose proof (isPREFIX_LENGTH' _ _ Hbmp) as Hlbmp.
rewrite Hbm8. split; [lia|]. split.
- eapply isPREFIX_TRANS; split; [exact Hi3|]. apply isPREFIX_DROP.
eapply isPREFIX_TRANS; split; [exact Hbm4|]. eapply isPREFIX_TRANS; split; [exact Hbm5|].
eapply isPREFIX_TRANS; split; [exact Hbmp|exact Hbm7].
- split.
+ pose proof (find_code_IMP_get_labels _ _ _ _ Hfind) as Hgl. intros z Hz. rewrite Hcd8.
apply (loc_check_SUBSET _ _ Hcd7), (loc_check_SUBSET _ _ Hcdp), (loc_check_SUBSET _ _ Hcd5), Hgl. cbn [get_labels]. right. exact Hz.
+ unfold svc. pose proof (N.div_mod (wordLang.max_var prog) 2 ltac:(lia)) as D1.
pose proof (N.mod_lt (wordLang.max_var prog) 2 ltac:(lia)) as D2. rewrite MAX_max. lia. }
assert (Ecb : forall ck', evaluate (Seq (StackAlloc (fs - sac)) qb, dec_clock (set_var 0 (Loc l1 l2) (set_clock (clock T7 + ck') T7))) =
evaluate (qb, set_clock (clock T8 + ck') T8)).
{ intros ck'. rewrite ev_seq, ev_stackalloc. unfold dec_clock at 1, set_var at 1. stk_fields.
unfold T7 at 1. stk_fields. rewrite Hustp'. cbn [negb].
replace (stack_space T7 <? fs - sac) with false by (symmetry; apply N.ltb_ge; exact Eov3).
unfold T8. rewrite <- call_state_eq by lia. reflexivity. }
assert (Hhcall : wordSem.handler (wordSem.call_env args1 ss (wordSem.push_env envs hnd (wordSem.dec_clock s))) = LENGTH (wordSem.stack s))
by (unfold hnd, wordSem.call_env, wordSem.push_env, wordSem.env_to_list, wordSem.dec_clock; ws_fields; reflexivity).
destruct (decide (OPTION_MAP compile_result r = res1)) as [<-|Hne1].
2:{ rewrite bd_true' in HRc by exact Hne1. destruct HRc as (-> & Hio1 & Hsl1).
exists ck, t1, (SOME (Halt (Word (n2w 2)))). split; [eapply N.le_trans; [exact B|apply N.le_add_r]|]. split.
- rewrite Epre, Ecall, Ecb, Eq1. reflexivity.
- rewrite bd_true' by (destruct res as [r0|]; [cbn; intros E; injection E as E; apply (compile_result_NOT_2 r0 Hgd), E|discriminate]).
destruct (wret_cont_mono _ _ _ _ _ _ _ _ _ _ Hev Hres) as [M1 M2].
split; [reflexivity|]. split; [eapply isPREFIX_TRANS; split; [exact Hio1|exact M1]|apply M2; exact Hsl1]. }
rewrite bd_neq_false in HRc.
destruct r as [[x ys|x y|bn|cn| | |fe|]|]; unfold wret_cont in Hev;
try (injection Hev as <- _; congruence);
try (match type of Hev with (SOME ?R, _) = _ =>
injection Hev as <- <-; exists ck, t1, (OPTION_MAP compile_result (SOME R)); split; [eapply N.le_trans; [exact B|apply N.le_add_r]|]; split;
[rewrite Epre, Ecall, Ecb, Eq1; reflexivity|rewrite bd_neq_false; exact HRc] end).
- (* Result *)
destruct (negb ⌜x = Loc l1 l2⌝ || negb (LENGTH ys =? LENGTH vs)) eqn:Ex; [injection Hev as <- _; congruence|].
apply orb_false_iff in Ex as [Ex1 Ex2]. apply negb_false_iff in Ex1, Ex2. apply bool_decide_spec in Ex1. subst x.
apply N.eqb_eq in Ex2.
pose proof (stack_swap.evaluate_stack_swap prog (wordSem.call_env args1 ss (wordSem.push_env envs hnd (wordSem.dec_clock s)))) as Hsw.
rewrite Ep in Hsw. destruct Hsw as (Hkey & Hhnd & _). rewrite Hhcall in Hhnd.
unfold hnd, wordSem.call_env, wordSem.push_env, wordSem.env_to_list, wordSem.dec_clock in Hkey. ws_fields.
destruct (wordSem.stack s2) as [|[m l0' el' hnd'] st] eqn:Est2; [cbn in Hkey; contradiction|].
destruct hnd' as [hnd'|]; cbn [stack_swap.s_key_eq stack_swap.s_frame_key_eq] in Hkey; [|tauto].
destruct Hkey as (_ & Hmf & <- & <- & <-).
destruct (wordSem.pop_env s2) as [s3|] eqn:Epop; [|injection Hev as <- _; congruence].
pose proof Epop as pop. unfold wordSem.pop_env in Epop. rewrite Est2 in Epop. injection Epop as <-.
destruct (⌜_⌝) eqn:Edom in Hev; [|injection Hev as <- _; congruence].
set (s3 := wordSem.set_vars vs ys _) in Hev.
cbn [option_map compile_result] in HRc. destruct HRc as [HR1 Hys].
replace (LENGTH ys - (k - 1)) with (LENGTH vs + 1 - k) in HR1 by lia.
pose proof HR1 as HS1. sr_destr HS1. rewrite Est2 in Hsr1.
pose proof (stack_rel_cons_LEN_SOME _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hsr1) as HLEN. rewrite !LENGTH_DROP' in HLEN.
destruct (evaluate_copy_ret_aux k (f + 3) (LENGTH vs + 1 - k) t1) as (t' & Ecr & S' & R' & Et' & HLS' & HSS' & HDS' & HG' & Hkeep & Hcp).
{ split; [exact Hus1|]. split; [lia|lia]. }
cbv zeta in Hcp. subst t'. stk_fields.
set (T9 := set_stack_space (stack_space t1 + (LENGTH vs + 1 - k) + 3)
(set_store Handler (EL (stack_space t1 + (LENGTH vs + 1 - k) + 2) S')
(set_var k (EL (stack_space t1 + (LENGTH vs + 1 - k) + 2) S')
(set_stack_space (stack_space t1 + (LENGTH vs + 1 - k)) (set_regs R' (set_stack S' t1)))))).
assert (HT9 : state_rel ac k f f' s3 T9 lens 0).
{ apply (state_rel_return_SOME ac k f f' s2 t1 lens _ _ el' _ h1 h2 st ys vs R' S' HR1 Hys Est2 Ex2 Hvs ltac:(clear - Hlv;lia) Hf'0 Hf).
- intros n0 Hn0. destruct (Hlive n0 (cut_envs_frame_dom _ _ _ _ _ _ Ecut (eq_sym Hmf) Hn0)) as (? & ? & _). split; assumption.
- exact HLS'.
- exact HDS'.
- intros i Hi. pose proof (HG' i Hi) as G. unfold stackSem.get_var in G. stk_fields. exact G.
- exact Hkeep.
- exact Hcp. }
pose proof (evaluate_mono _ _ _ _ Eq1) as [Hbmq Hcdq]. stk_fields.
pose proof (wordSem.evaluate_clock _ _ _ _ Ep) as [Hck2 Htd2].
assert (Hcd9 : is_true (subspt (code t) (code T9))).
{ unfold T9. stk_fields. rewrite <- Hcodetp in Hcd5.
apply (subspt_trans _ _ _ (conj Hcd4 (subspt_trans _ _ _ (conj Hcd5 (subspt_trans _ _ _ (conj Hcd7 Hcdq)))))). }
assert (Hbm9 : is_true (isPREFIX (bitmaps t) (bitmaps T9))).
{ unfold T9. stk_fields. eapply isPREFIX_TRANS; split; [exact Hbm4|]. eapply isPREFIX_TRANS; split; [exact Hbm5|].
eapply isPREFIX_TRANS; split; [exact Hbmp|]. eapply isPREFIX_TRANS; split; [exact Hbm7|exact Hbmq]. }
destruct (follow _ _ _ _ ret_code s3 reached Ec0 Ep ltac:(cbn [call_follow]; rewrite pop; reflexivity) k f f' res s1 T9 bs1 n1 bs2 n2 q2 lens) as (ck' & t2 & res2 & B' & Eq2 & HR2).
{ split; [exact Hev|]. split; [exact Hres|]. split; [exact HT9|]. split; [exact Hpac2|]. split; [exact Hflat2|].
split; [exact Ec2|]. split; [exact HLw1|]. pose proof (isPREFIX_LENGTH' _ _ Hbm9) as Hlbm9. split; [lia|].
split; [rewrite <- HLw2; eapply isPREFIX_TRANS; split; [exact Hp4|]; eapply isPREFIX_TRANS; split; [exact Hpre|apply isPREFIX_DROP; exact Hbm9]|].
split; [|exact Hmax2].
intros z Hz. apply (loc_check_SUBSET _ _ Hcd9), Hlab.
assert (Hz2 : get_labels (copy_ret false true (k, (f, f')) vs (PopHandler false (k, (f, f')) q2)) z)
by (rewrite get_labels_copy_ret; unfold PopHandler; cbn [get_labels]; cbv [pred_set.UNION pred_set.INSERT pred_set.IN pred_set.EMPTY] in *; tauto).
cbn [get_labels] in Hz2 |- *. cbv [pred_set.UNION pred_set.INSERT pred_set.IN pred_set.EMPTY] in *. tauto. }
exists (ck + ck'), t2, res2. split; [apply N.add_le_mono; assumption|]. split.
+ rewrite Epre, Ecall, Ecb.
assert (HnT1 : SOME (Result (Loc l1 l2 : word_loc a)) <> SOME TimeOut) by discriminate.
pose proof (evaluate_add_clock ck' _ _ _ _ (conj Eq1 HnT1)) as Ea. stk_fields.
rewrite set_clock_set_clock, <- N.add_assoc in Ea. rewrite Ea. cbn [option_map compile_result]. cbv iota beta.
rewrite bool_decide_eq_true_2 by reflexivity. cbn [negb].
rewrite (ev_seq_none _ _ _ _ (ev_skip _)), (evaluate_copy_ret_Seq' true k f f' vs (PopHandler false (k, (f, f')) q2)).
cbv zeta. unfold num_stack_ret.
rewrite ev_seq, evaluate_copy_ret_aux_clock, Ecr. cbn [PAIR_MAP I FST SND fst snd]. cbv iota beta.
rewrite evaluate_SeqStackFree by (stk_fields; split; [exact Hus1|clear - HLS' HLEN Hlv Hf Hf'0;lia]).
rewrite ev_seq, ev_stackfree. stk_fields. rewrite Hus1. cbn [negb].
replace (LENGTH S' <? stack_space t1 + (LENGTH vs + 1 - k)) with false by (symmetry; apply N.ltb_ge; clear - HLS' HLEN Hlv Hf Hf'0;lia).
cbv iota beta. unfold PopHandler. cbn [handler_slots].
rewrite ev_pophandler_q by (stk_fields; first [exact Hus1|exact Hust1|clear - HLS' HLEN Hlv Hf Hf'0;lia]).
exact Eq2.
+ assert (Hh3 : wordSem.handler s3 = wordSem.handler s) by (unfold s3, wordSem.set_vars; ws_fields; reflexivity).
rewrite Hh3 in HR2. exact HR2.
- (* Exception *)
unfold hnd in Hev. cbv iota beta in Hev.
destruct (negb ⌜x = Loc h1 h2⌝) eqn:Ex; [injection Hev as <- _; congruence|].
apply negb_false_iff, bool_decide_spec in Ex. subst x.
destruct (⌜_⌝) eqn:Edom in Hev; [|injection Hev as <- _; congruence].
cbn [option_map compile_result] in HRc. destruct HRc as (l0 & l & HR0 & HRl & HRy).
rewrite Hhcall, <- (state_rel_IMP_LENGTH _ _ _ _ _ _ _ _ H) in HR0.
rewrite LASTN_MORE in HR0 by (rewrite LENGTH_cons'; lia).
pose proof (stack_swap.evaluate_stack_swap prog (wordSem.call_env args1 ss (wordSem.push_env envs hnd (wordSem.dec_clock s)))) as Hsw.
rewrite Ep in Hsw. destruct Hsw as (_ & e0 & e & nn & ls & m & lss & Hlast & _ & (Hmf & Hloc2) & _ & Hhnd & _).
rewrite Hhcall in Hlast. unfold hnd, wordSem.call_env, wordSem.push_env, wordSem.env_to_list, wordSem.dec_clock in Hlast.
ws_fields. rewrite LASTN_MORE in Hlast by (rewrite LENGTH_cons'; lia).
injection Hlast as Em Ee0 Ee Enn Els. subst e0 e nn. cbn in Hhnd.
assert (HT1 : state_rel ac k f f' (wordSem.set_var 2 y s2) t1 lens 0).
{ apply (state_rel_exc_handler ac k f f' s2 t1 lens l0 l y HR0 HRl HRy Hf'0 Hf).
intros n0 Hn0. rewrite Hloc2 in Hn0.
destruct (Hlive n0 (cut_envs_frame_dom _ _ _ _ _ _ Ecut (eq_sym Hmf) Hn0)) as (? & ? & _). split; assumption. }
pose proof (evaluate_mono _ _ _ _ Eq1) as [Hbmq Hcdq]. stk_fields.
pose proof (wordSem.evaluate_clock _ _ _ _ Ep) as [Hck2 Htd2].
assert (Hcd1 : is_true (subspt (code t) (code t1))).
{ rewrite <- Hcodetp in Hcd5.
apply (subspt_trans _ _ _ (conj Hcd4 (subspt_trans _ _ _ (conj Hcd5 (subspt_trans _ _ _ (conj Hcd7 Hcdq)))))). }
assert (Hbm1' : is_true (isPREFIX (bitmaps t) (bitmaps t1))).
{ eapply isPREFIX_TRANS; split; [exact Hbm4|]. eapply isPREFIX_TRANS; split; [exact Hbm5|].
eapply isPREFIX_TRANS; split; [exact Hbmp|]. eapply isPREFIX_TRANS; split; [exact Hbm7|exact Hbmq]. }
destruct (follow _ _ _ _ hc (wordSem.set_var 2 y s2) reached Ec0 Ep eq_refl k f f' res s1 t1 bs2 n2 bs3 n3 q4 lens) as (ck' & t2 & res2 & B' & Eq2 & HR2).
{ split; [exact Hev|]. split; [exact Hres|]. split; [exact HT1|]. split; [exact Hpac4|]. split; [exact Hflat4|].
split; [exact Ec4|]. split; [exact HLc1|]. pose proof (isPREFIX_LENGTH' _ _ Hbm1') as Hlbm1. split; [lia|].
split; [rewrite <- HLc2, <- HLw2; eapply isPREFIX_TRANS; split; [exact Hpre|apply isPREFIX_DROP; exact Hbm1']|].
split; [|exact Hmax4].
intros z Hz. apply (loc_check_SUBSET _ _ Hcd1), Hlab.
cbn [get_labels]. cbv [pred_set.UNION pred_set.INSERT pred_set.IN pred_set.EMPTY] in *. tauto. }
exists (ck + ck'), t2, res2. split; [apply N.add_le_mono; assumption|]. split.
+ rewrite Epre, Ecall, Ecb.
assert (HnT1 : SOME (Exception (Loc h1 h2 : word_loc a)) <> SOME TimeOut) by discriminate.
pose proof (evaluate_add_clock ck' _ _ _ _ (conj Eq1 HnT1)) as Ea. stk_fields.
rewrite set_clock_set_clock, <- N.add_assoc in Ea. rewrite Ea. cbn [option_map compile_result]. cbv iota beta.
rewrite bool_decide_eq_true_2 by reflexivity. cbn [negb]. exact Eq2.
+ assert (Hh3 : wordSem.handler (wordSem.set_var 2 y s2) = wordSem.handler s) by (unfold wordSem.set_var; ws_fields; exact Hhnd).
rewrite Hh3 in HR2. exact HR2.
}
injection Hcomp as <- <- <-.
destruct (evaluate_wLive ac k f f' lens live bs n q1 bs1 n1 s t4 envs) as (t5 & E5 & HP5 & H5 & HL5 & HS5 & HG5).
{ split; [exact Ewl|]. split; [intros x Hx; destruct (Hlive x (or_introl Hx)) as (? & ? & _); split; assumption|].
split; [intros x Hx; destruct (Hlive x (or_intror Hx)) as (? & ? & _); split; assumption|].
split; [exact H4|]. split; [lia|]. split; [exact Ecut|]. split; [exact Hbs1|]. split; [lia|].
eapply isPREFIX_TRANS; split; [exact Hp2|]. eapply isPREFIX_TRANS; split; [exact Hpre|]. apply isPREFIX_DROP; exact Hbm4. }
pose proof H5 as H5'. sr_destr H5'.
pose proof (evaluate_mono _ _ _ _ E5) as [Hbm5 Hcd5]. pose proof (isPREFIX_LENGTH' _ _ Hbm5) as Hlbm5.
cbn [StackArgs]. rewrite Hsac.
destruct (stack_space t5 <? sac) eqn:Eov2.
{ apply N.ltb_lt in Eov2. exists 0, (empty_env t5), (SOME (Halt (Word (n2w 2)))). split; [apply N.le_0_l|]. split.
- rewrite set_clock_add0, (ev_seq_none _ _ _ _ E4), (ev_seq_none _ _ _ _ E5), ev_seq, (ev_stackargs _ _ _ _ Hus0).
rewrite (proj2 (N.ltb_lt _ _) Eov2). reflexivity.
- apply (call_ret_overflow ac k f f' s t5 lens envs NONE args1 ss fs prog vs ret_code l1 l2 res s1 _ HP5 Hthe ltac:(cbn; lia) Hgd Hres Hev).
unfold empty_env. stk_fields. exact Hffi0. }
apply N.ltb_ge in Eov2.
destruct (evaluate_stack_move k sac 0 (set_stack_space (stack_space t5 - sac) t5) f)
as (T7 & E7 & S7 & R7 & ET7 & HG7 & HL7 & HS7 & HD7 & HEL7).
{ stk_fields. split; [exact Hus0|]. split; [lia|exact HsF]. }
cbv zeta in HEL7. stk_fields. subst T7.
set (T7 := set_regs R7 (set_stack S7 (set_stack_space (stack_space t5 - sac) t5))) in *.
assert (E7' : evaluate (stack_move sac 0 f k (StackAlloc sac), t5) = (NONE, T7))
by (rewrite (ev_stackargs _ _ _ _ Hus0), (proj2 (N.ltb_ge _ _) Eov2); exact E7).
assert (HR7 : forall i, i <> k -> FLOOKUP R7 i = FLOOKUP (regs t5) i).
{ intros i Hi. pose proof (HG7 i Hi) as G. unfold stackSem.get_var, T7 in G. stk_fields. exact G. }
assert (Hfind7 : find_code dest' (regs T7 \\ 0) (code T7) = SOME (Seq (StackAlloc (fs - sac)) qb)).
{ apply (find_code_preserve dest' (regs t4) _ (code t4)); [exact Hfind|unfold T7; stk_fields; exact Hcd5|].
intros r Er. destruct (Hdr r Er) as [Hr0 Hrk]. unfold T7. stk_fields. rewrite DOMSUB_FLOOKUP_THM.
rewrite decide_False by congruence. rewrite HR7 by exact Hrk.
pose proof (HG5 r Hrk) as G. unfold stackSem.get_var in G. exact G. }
assert (Hc7 : clock T7 = wordSem.clock s) by (unfold T7; stk_fields; congruence).
assert (Epre : forall ck, evaluate (Seq q0 (Seq q1 (Seq (stack_move sac 0 f k (StackAlloc sac))
(Seq Skip (Call (SOME (Seq Skip (copy_ret false false (k, (f, f')) vs q2), (0, (l1, l2)))) dest' NONE)))),
set_clock (clock t + ck) t) =
evaluate (Call (SOME (Seq Skip (copy_ret false false (k, (f, f')) vs q2), (0, (l1, l2)))) dest' NONE,
set_clock (clock T7 + ck) T7)).
{ intros ck. rewrite (ev_seq_none _ _ _ _ (evaluate_add_clock ck _ _ _ _ (conj E4 Hnt))).
rewrite (ev_seq_none _ _ _ _ (evaluate_add_clock ck _ _ _ _ (conj E5 Hnt))).
rewrite (ev_seq_none _ _ _ _ (evaluate_add_clock ck _ _ _ _ (conj E7' Hnt))).
rewrite (ev_seq_none _ _ _ _ (ev_skip _)). reflexivity. }
destruct (wordSem.clock s =? 0) eqn:Ec0.
{ injection Hev as <- <-. apply N.eqb_eq in Ec0.
exists 0, (empty_env (set_clock (clock T7 + 0) T7)), (SOME TimeOut). split; [apply N.le_0_l|]. split.
- rewrite Epre, (ev_call_ret _ _ _ _ _ _ (set_clock (clock T7 + 0) T7) Hfind7). stk_fields.
rewrite Hc7, Ec0. reflexivity.
- cbn [option_map compile_result]. rewrite bd_neq_false.
unfold wordSem.flush_state, empty_env, T7. ws_fields. stk_fields. split; [symmetry; exact Hffi0|lia]. }
apply N.eqb_neq in Ec0.
destruct (wordSem.evaluate (prog, wordSem.call_env args1 ss (wordSem.push_env envs NONE (wordSem.dec_clock s)))) as [r s2] eqn:Ep.
change (wret_cont vs envs ret_code l1 l2 NONE r s2 = (res, s1)) in Hev.
assert (Hev' : (if wordSem.clock s =? 0 then
(SOME wordSem.TimeOut, wordSem.flush_state true
(wordSem.set_stack_max (wordSem.stack_max (wordSem.call_env args1 ss (wordSem.push_env envs NONE s))) (wordSem.set_stack [] s)))
else let '(r, s2) := wordSem.evaluate (prog, wordSem.call_env args1 ss (wordSem.push_env envs NONE (wordSem.dec_clock s))) in
wret_cont vs envs ret_code l1 l2 NONE r s2) = (res, s1))
by (rewrite (proj2 (N.eqb_neq _ _) Ec0), Ep; exact Hev).
assert (Ecall : forall ck, evaluate (Call (SOME (Seq Skip (copy_ret false false (k, (f, f')) vs q2), (0, (l1, l2)))) dest' NONE,
set_clock (clock T7 + ck) T7) =
match evaluate (Seq (StackAlloc (fs - sac)) qb, dec_clock (set_var 0 (Loc l1 l2) (set_clock (clock T7 + ck) T7))) with
| (SOME (Result x), s2) => if negb (bool_decide (x = Loc l1 l2)) then (SOME Error, s2)
else evaluate (Seq Skip (copy_ret false false (k, (f, f')) vs q2), s2)
| (SOME (Exception x), s2) => (SOME (Exception x), s2)
| (NONE, s) => (SOME Error, s)
| (SOME (Break _), s) => (SOME Error, s)
| (SOME (Continue _), s) => (SOME Error, s)
| (res, s) => (res, s)
end).
{ intros ck. rewrite (ev_call_ret _ _ _ _ _ _ (set_clock (clock T7 + ck) T7) Hfind7). stk_fields.
replace (clock T7 + ck =? 0) with false by (symmetry; apply N.eqb_neq; lia). reflexivity. }
assert (HsT7 : stack_space T7 = stack_space t5 - sac) by (unfold T7; stk_fields; reflexivity).
destruct (stack_space T7 <? fs - sac) eqn:Eov3.
{ apply N.ltb_lt in Eov3. exists 0. eexists. eexists. split; [apply N.le_0_l|]. split.
- rewrite Epre, Ecall, ev_seq, ev_stackalloc. unfold dec_clock, set_var. stk_fields.
unfold T7 at 1. stk_fields. rewrite Hus0. cbn [negb].
replace (stack_space T7 <? fs - sac) with true by (symmetry; apply N.ltb_lt; exact Eov3). reflexivity.
- apply (call_ret_overflow ac k f f' s t5 lens envs NONE args1 ss fs prog vs ret_code l1 l2 res s1 _ HP5 Hthe ltac:(cbn; lia) Hgd Hres Hev').
unfold empty_env, dec_clock, set_var, T7. stk_fields. exact Hffi0. }
apply N.ltb_ge in Eov3.
set (T8 := set_stack_space (stack_space T7 - (fs - sac)) (dec_clock (set_var 0 (Loc l1 l2) T7))).
assert (HT8 : state_rel ac k fs svc (wordSem.call_env args1 ss (wordSem.push_env envs NONE (wordSem.dec_clock s))) T8 (f' :: lens) 0).
{ apply (state_rel_callee ac k f' s t5 lens envs NONE args1 ss fs svc sac f S7 R7 xs l1 l2 args HP5 HR7).
- intros n0 v Hl Hkn. destruct (Hloc0 n0 v Hl) as [_ G]. rewrite (proj2 (N.ltb_lt _ _) Hkn) in G. exact G.
- intros n0 v Hl Hkn. destruct (Hloc0 n0 v Hl) as [_ G]. rewrite (proj2 (N.ltb_ge _ _) Hkn) in G.
destruct G as [G _]. apply oEL_TAKE_SOME in G. rewrite N.add_0_r in G. exact G.
- rewrite HL7. reflexivity.
- rewrite HS7 in HD7. stk_fields. replace (stack_space t5 - sac + 0 + sac) with (stack_space t5) in HD7 by lia. exact HD7.
- intros x Hx. rewrite HS7 in HEL7. stk_fields. rewrite !N.add_0_r in HEL7.
rewrite !oEL_EL by (rewrite LENGTH_DROP'; try rewrite <- HL7; stk_fields; lia). rewrite HEL7 by exact Hx. reflexivity.
- exact HsF.
- exact Egv.
- exact Hargs.
- exists lx. exact Hxs.
- reflexivity.
- exact Hsv.
- exact Eov2.
- symmetry. exact Efs.
- exact Hthe.
- rewrite <- HsT7. exact Eov3. }
assert (Hr : r <> SOME wordSem.Error) by (intros ->; injection Hev as <- _; congruence).
pose proof (evaluate_mono _ _ _ _ E7') as [Hbm7 Hcd7].
assert (Hbm8 : bitmaps T8 = bitmaps T7) by reflexivity.
assert (Hcd8 : code T8 = code T7) by reflexivity.
assert (reached : call_child (Some(vs,(live,(ret_code,(l1,l2))))) dest args None s=Some(prog,wordSem.call_env args1 ss (wordSem.push_env envs NONE (wordSem.dec_clock s)))).
{ unfold call_child; rewrite Egv; cbn [wordSem.add_ret_loc]; rewrite Efc,Ecut; reflexivity. }
destruct (child _ _ reached Ec0 k fs svc r s2 T8 bs0 i0 bs4 i4 qb (f' :: lens)) as (ck & t1 & res1 & B & Eq1 & HRc).
{ split; [exact Ep|]. split; [exact Hr|]. split; [exact HT8|]. split; [exact Hpac1|]. split; [exact Hflat1|].
split; [exact Eqb|]. split; [exact Hi1|].
pose proof (isPREFIX_LENGTH' _ _ Hbm7) as Hlbm7.
rewrite Hbm8. split; [lia|]. split.
- eapply isPREFIX_TRANS; split; [exact Hi3|]. apply isPREFIX_DROP.
eapply isPREFIX_TRANS; split; [exact Hbm4|]. eapply isPREFIX_TRANS; split; [exact Hbm5|exact Hbm7].
- split.
+ pose proof (find_code_IMP_get_labels _ _ _ _ Hfind) as Hgl. intros z Hz. rewrite Hcd8.
apply (loc_check_SUBSET _ _ Hcd7), (loc_check_SUBSET _ _ Hcd5), Hgl. cbn [get_labels]. right. exact Hz.
+ unfold svc. pose proof (N.div_mod (wordLang.max_var prog) 2 ltac:(lia)) as D1.
pose proof (N.mod_lt (wordLang.max_var prog) 2 ltac:(lia)) as D2. rewrite MAX_max. lia. }
assert (Ecb : forall ck', evaluate (Seq (StackAlloc (fs - sac)) qb, dec_clock (set_var 0 (Loc l1 l2) (set_clock (clock T7 + ck') T7))) =
evaluate (qb, set_clock (clock T8 + ck') T8)).
{ intros ck'. rewrite ev_seq, ev_stackalloc. unfold dec_clock at 1, set_var at 1. stk_fields.
unfold T7 at 1. stk_fields. rewrite Hus0. cbn [negb].
replace (stack_space T7 <? fs - sac) with false by (symmetry; apply N.ltb_ge; exact Eov3).
unfold T8. rewrite <- call_state_eq by lia. reflexivity. }
assert (Hhcall : wordSem.handler (wordSem.call_env args1 ss (wordSem.push_env envs NONE (wordSem.dec_clock s))) = wordSem.handler s)
by (unfold wordSem.call_env, wordSem.push_env, wordSem.env_to_list, wordSem.dec_clock; ws_fields; reflexivity).
destruct (decide (OPTION_MAP compile_result r = res1)) as [<-|Hne1].
2:{ rewrite bd_true' in HRc by exact Hne1. destruct HRc as (-> & Hio1 & Hsl1).
exists ck, t1, (SOME (Halt (Word (n2w 2)))). split; [eapply N.le_trans; [exact B|apply N.le_add_r]|]. split.
- rewrite Epre, Ecall, Ecb, Eq1. reflexivity.
- rewrite bd_true' by (destruct res as [r0|]; [cbn; intros E; injection E as E; apply (compile_result_NOT_2 r0 Hgd), E|discriminate]).
destruct (wret_cont_mono _ _ _ _ _ _ _ _ _ _ Hev Hres) as [M1 M2].
split; [reflexivity|]. split; [eapply isPREFIX_TRANS; split; [exact Hio1|exact M1]|apply M2; exact Hsl1]. }
rewrite bd_neq_false in HRc.
destruct r as [[x ys|x y|bn|cn| | |fe|]|]; unfold wret_cont in Hev;
try (injection Hev as <- _; congruence);
try (match type of Hev with (SOME ?R, _) = _ =>
injection Hev as <- <-; exists ck, t1, (OPTION_MAP compile_result (SOME R)); split; [eapply N.le_trans; [exact B|apply N.le_add_r]|]; split;
[rewrite Epre, Ecall, Ecb, Eq1; reflexivity|rewrite bd_neq_false; exact HRc] end).
- (* Result *)
destruct (negb ⌜x = Loc l1 l2⌝ || negb (LENGTH ys =? LENGTH vs)) eqn:Ex; [injection Hev as <- _; congruence|].
apply orb_false_iff in Ex as [Ex1 Ex2]. apply negb_false_iff in Ex1, Ex2. apply bool_decide_spec in Ex1. subst x.
apply N.eqb_eq in Ex2.
pose proof (stack_swap.evaluate_stack_swap prog (wordSem.call_env args1 ss (wordSem.push_env envs NONE (wordSem.dec_clock s)))) as Hsw.
rewrite Ep in Hsw. destruct Hsw as (Hkey & Hhnd & _). rewrite Hhcall in Hhnd.
unfold wordSem.call_env, wordSem.push_env, wordSem.env_to_list, wordSem.dec_clock in Hkey. ws_fields.
destruct (wordSem.stack s2) as [|[m l0' el' hnd'] st] eqn:Est2; [cbn in Hkey; contradiction|].
destruct hnd' as [hnd'|]; cbn [stack_swap.s_key_eq stack_swap.s_frame_key_eq] in Hkey; [tauto|].
destruct Hkey as (_ & Hmf & <- & <-).
destruct (wordSem.pop_env s2) as [s3|] eqn:Epop; [|injection Hev as <- _; congruence].
pose proof Epop as pop. unfold wordSem.pop_env in Epop. rewrite Est2 in Epop. injection Epop as <-.
destruct (⌜_⌝) eqn:Edom in Hev; [|injection Hev as <- _; congruence].
set (s3 := wordSem.set_vars vs ys _) in Hev.
cbn [option_map compile_result] in HRc. destruct HRc as [HR1 Hys].
replace (LENGTH ys - (k - 1)) with (LENGTH vs + 1 - k) in HR1 by lia.
pose proof HR1 as HS1. sr_destr HS1. rewrite Est2 in Hsr1.
pose proof (stack_rel_cons_LEN_NONE _ _ _ _ _ _ _ _ _ _ _ _ Hsr1) as HLEN. rewrite !LENGTH_DROP' in HLEN.
destruct (evaluate_copy_ret_aux k f (LENGTH vs + 1 - k) t1) as (t' & Ecr & S' & R' & Et' & HLS' & HSS' & HDS' & HG' & Hkeep & Hcp).
{ split; [exact Hus1|]. split; [lia|lia]. }
cbv zeta in Hcp. subst t'. stk_fields.
set (T9 := set_stack_space (stack_space t1 + (LENGTH vs + 1 - k)) (set_regs R' (set_stack S' t1))).
assert (HT9 : state_rel ac k f f' s3 T9 lens 0).
{ apply (state_rel_return_NONE ac k f f' s2 t1 lens _ _ el' st ys vs R' S' HR1 Hys Est2 Ex2 Hvs ltac:(clear - Hlv;lia) Hf'0 Hf).
- intros n0 Hn0. destruct (Hlive n0 (cut_envs_frame_dom _ _ _ _ _ _ Ecut (eq_sym Hmf) Hn0)) as (? & ? & _). split; assumption.
- exact HLS'.
- exact HDS'.
- intros i Hi. pose proof (HG' i Hi) as G. unfold stackSem.get_var in G. stk_fields. exact G.
- exact Hkeep.
- exact Hcp. }
pose proof (evaluate_mono _ _ _ _ Eq1) as [Hbmq Hcdq]. stk_fields.
pose proof (wordSem.evaluate_clock _ _ _ _ Ep) as [Hck2 Htd2].
assert (Hcd9 : is_true (subspt (code t) (code T9))).
{ unfold T9. stk_fields. apply (subspt_trans _ _ _ (conj Hcd4 (subspt_trans _ _ _ (conj Hcd5 (subspt_trans _ _ _ (conj Hcd7 Hcdq)))))). }
assert (Hbm9 : is_true (isPREFIX (bitmaps t) (bitmaps T9))).
{ unfold T9. stk_fields. eapply isPREFIX_TRANS; split; [exact Hbm4|]. eapply isPREFIX_TRANS; split; [exact Hbm5|].
eapply isPREFIX_TRANS; split; [exact Hbm7|exact Hbmq]. }
destruct (follow _ _ _ _ ret_code s3 reached Ec0 Ep ltac:(cbn [call_follow]; rewrite pop; reflexivity) k f f' res s1 T9 bs1 n1 bs2 n2 q2 lens) as (ck' & t2 & res2 & B' & Eq2 & HR2).
{ split; [exact Hev|]. split; [exact Hres|]. split; [exact HT9|]. split; [exact Hpac2|]. split; [exact Hflat2|].
split; [exact Ec2|]. split; [exact HLw1|]. pose proof (isPREFIX_LENGTH' _ _ Hbm9) as Hlbm9. split; [lia|].
split; [rewrite <- HLw2; eapply isPREFIX_TRANS; split; [exact Hpre|apply isPREFIX_DROP; exact Hbm9]|].
split; [|exact Hmax2].
intros z Hz. apply (loc_check_SUBSET _ _ Hcd9), Hlab.
assert (Hz2 : get_labels (if num_stack_ret k vs =? 0 then q2 else Seq (copy_ret_aux k f (num_stack_ret k vs)) (SeqStackFree (num_stack_ret k vs) q2)) z)
by (change (get_labels (copy_ret false false (k, (f, f')) vs q2) z); rewrite get_labels_copy_ret; exact Hz).
cbn [get_labels]. cbv [pred_set.UNION pred_set.INSERT pred_set.IN pred_set.EMPTY] in *. tauto. }
exists (ck + ck'), t2, res2. split; [apply N.add_le_mono; assumption|]. split.
+ rewrite Epre, Ecall, Ecb.
assert (HnT1 : SOME (Result (Loc l1 l2 : word_loc a)) <> SOME TimeOut) by discriminate.
pose proof (evaluate_add_clock ck' _ _ _ _ (conj Eq1 HnT1)) as Ea. stk_fields.
rewrite set_clock_set_clock, <- N.add_assoc in Ea. rewrite Ea. cbn [option_map compile_result]. cbv iota beta.
rewrite bool_decide_eq_true_2 by reflexivity. cbn [negb].
rewrite (ev_seq_none _ _ _ _ (ev_skip _)), evaluate_copy_ret_Seq'. cbv zeta. unfold num_stack_ret.
rewrite ev_seq, evaluate_copy_ret_aux_clock, Ecr. cbn [PAIR_MAP I FST SND fst snd]. cbv iota beta.
rewrite evaluate_SeqStackFree by (stk_fields; split; [exact Hus1|clear - HLS' HLEN Hlv Hf Hf'0;lia]).
rewrite ev_seq, ev_stackfree. stk_fields. rewrite Hus1. cbn [negb].
replace (LENGTH S' <? stack_space t1 + (LENGTH vs + 1 - k)) with false by (symmetry; apply N.ltb_ge; clear - HLS' HLEN Hlv Hf Hf'0;lia).
cbv iota beta. exact Eq2.
+ assert (Hh3 : wordSem.handler s3 = wordSem.handler s).
{ unfold s3, wordSem.set_vars. ws_fields. rewrite Hhnd. reflexivity. }
rewrite Hh3 in HR2. exact HR2.
- (* Exception *)
injection Hev as <- <-. exists ck, t1, (SOME (Exception x)). split; [eapply N.le_trans; [exact B|apply N.le_add_r]|]. split; [rewrite Epre, Ecall, Ecb, Eq1; reflexivity|].
cbn [option_map compile_result]. rewrite bd_neq_false. destruct HRc as (l0 & l & HR0 & HR1 & HR2).
exists l0, l. split; [|split; [exact HR1|exact HR2]].
rewrite Hhcall in HR0.
assert (Hhl : wordSem.handler s + 1 <= LENGTH lens).
{ pose proof (stack_swap.evaluate_stack_swap prog (wordSem.call_env args1 ss (wordSem.push_env envs NONE (wordSem.dec_clock s)))) as Hsw.
rewrite Ep in Hsw. destruct Hsw as (Hlt & e0 & e & nn & ls & m & lss & Hlast & _).
rewrite Hhcall in Hlt, Hlast. unfold wordSem.call_env, wordSem.push_env, wordSem.env_to_list, wordSem.dec_clock in Hlt, Hlast.
ws_fields. rewrite LENGTH_cons' in Hlt. rewrite (state_rel_IMP_LENGTH _ _ _ _ _ _ _ _ H).
destruct (decide (wordSem.handler s = LENGTH (wordSem.stack s))) as [E|E]; [|lia].
rewrite E in Hlast. rewrite LASTN_MORE in Hlast by (rewrite LENGTH_cons'; lia). discriminate. }
rewrite LASTN_cons_lt in HR0 by lia. exact HR0.
Qed.
End Returning.
End Qz37.

Module Qz38.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.
Import Qz33 Qz35 Qz37 Qz36 Qz31.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.
Import consts.
Section Calls.
Context {a:N} {c F:Type}.
Implicit Types (s x u y:wordSem.state a (N*c) F).
Lemma child_fields ret dest args h s p x :
call_child ret dest args h s=Some(p,x) ->
wordSem.code x=wordSem.code s /\ wordSem.clock x=wordSem.clock s-1 /\
exists idx n, lookup idx (wordSem.code s)=Some(n,p).
Proof.
unfold call_child. destruct (wordSem.get_vars args s) as [xs|]; [|discriminate].
destruct (wordSem.find_code _ _ _ _) as [[ys [q ss]]|] eqn:D; [|discriminate].
destruct (proj1 (wfind_code_props _ _ _ _ _ _ _ D)) as (idx & n & found).
destruct ret as [[vs [live labels]]|].
- destruct (wordSem.cut_envs live (wordSem.locals s)) as [envs|]; [|discriminate].
intros E; injection E as <- <-. split.
+ unfold wordSem.call_env; cbn. pose proof (push_env_const envs h (wordSem.dec_clock s)) as A; intuition.
+ split; [unfold wordSem.call_env; cbn; rewrite wordSem.push_env_clock; reflexivity|eauto].
- intros E; injection E as <- <-. split; [reflexivity|split; [reflexivity|eauto]].
Qed.
Lemma follow_fields ret h r u p y : call_follow ret h r u=Some(p,y) ->
wordSem.code y=wordSem.code u /\ wordSem.clock y=wordSem.clock u.
Proof.
unfold call_follow. destruct ret as [[vs [live [q labels]]]|],r as [[| | | | | | |]|]; try discriminate.
all: repeat match goal with |- context[match ?t with _=>_ end]=>destruct t eqn:? end; try discriminate;
intros E; injection E as <- <-.
all: try (split; reflexivity).
all: match goal with H:wordSem.pop_env _=Some _ |- _=>pose proof (pop_env_code_gc_fun_clock _ _ H) as A end.
all: unfold wordSem.set_vars; cbn; intuition.
Qed.
Lemma call_path ret dest args h s p x r u z v :
call_child ret dest args h s=Some(p,x) -> wordSem.clock s<>0 ->
wordSem.evaluate(p,x)=(r,u) -> wordSem.evaluate(wordLang.Call ret dest args h,s)=(z,v) ->
z<>Some wordSem.Error ->
match call_follow ret h r u with
| None=>v=u
| Some(q,y)=>wordSem.evaluate(q,y)=(z,v)
end.
Proof.
intros C nz body parent ok. unfold call_child in C. wev parent.
destruct (wordSem.get_vars args s) as [xs|]; [|discriminate C].
destruct (wordSem.bad_dest_args dest args); [injection parent as <- _; contradiction|].
destruct (wordSem.find_code _ _ _ _) as [[ys [q ss]]|]; [|discriminate C].
destruct ret as [[vs [live [ret [l1 l2]]]]|].
- destruct (_ || _)%bool; [injection parent as <- _; contradiction|].
destruct (wordSem.cut_envs live (wordSem.locals s)) as [envs|]; [|discriminate C].
injection C as <- <-. rewrite (proj2 (N.eqb_neq _ _) nz),wordSem.fix_clock_evaluate,body in parent.
destruct r as [[loc vals|loc val| | | | | |]|]; cbn [call_follow]; try (injection parent as <- <-; first [contradiction|reflexivity]).
+ destruct (_ || _)%bool; [injection parent as <- _; contradiction|].
destruct (wordSem.pop_env u) as [y|]; [|injection parent as <- _; contradiction].
destruct (bool_decide _); [exact parent|injection parent as <- _; contradiction].
+ destruct h as [[hv [handler [lab1 lab2]]]|]; [|injection parent as <- <-; reflexivity].
destruct (negb _); [injection parent as <- _; contradiction|].
destruct (bool_decide _); [exact parent|injection parent as <- _; contradiction].
- injection C as <- <-. destruct (bool_decide _); [|injection parent as <- _; contradiction].
rewrite (proj2 (N.eqb_neq _ _) nz),body in parent.
destruct (wordSem.bad_fun_return r); injection parent as <- <-; reflexivity.
Qed.
Lemma call_components ac ret dest args h s bc kc :
(forall p x, call_child ret dest args h s=Some(p,x) -> wordSem.clock s<>0 -> bounded_goal bc ac (p,x)) ->
(forall p x r u q y, call_child ret dest args h s=Some(p,x) -> wordSem.clock s<>0 ->
wordSem.evaluate(p,x)=(r,u) -> call_follow ret h r u=Some(q,y) -> bounded_goal kc ac (q,y)) ->
bounded_goal (bc+kc) ac (wordLang.Call ret dest args h,s).
Proof.
destruct ret as [[vs [live [q [l1 l2]]]]|].
- apply returning_price.
- intros body _. eapply widen; [apply N.le_add_r|now apply tail_price].
Qed.
Lemma budget_call ac R b ret dest args h s :
(forall p x, call_child ret dest args h s=Some(p,x) -> wordSem.clock s<>0 -> bounded_goal (budget R R p x) ac (p,x)) ->
(forall p x r u q y, call_child ret dest args h s=Some(p,x) -> wordSem.clock s<>0 ->
wordSem.evaluate(p,x)=(r,u) -> call_follow ret h r u=Some(q,y) -> bounded_goal (budget R b q y) ac (q,y)) ->
bounded_goal (budget R b (wordLang.Call ret dest args h) s) ac (wordLang.Call ret dest args h,s).
Proof.
intros body cont.
destruct (wordSem.clock s=?0) eqn:zero.
{ apply N.eqb_eq in zero. eapply widen; [apply (N.le_0_l)|].
change (bounded_goal (0+0) ac (wordLang.Call ret dest args h,s)).
apply call_components; intros; contradiction. }
apply N.eqb_neq in zero. destruct (call_child ret dest args h s) as [[p x]|] eqn:C.
2:{ eapply widen; [apply N.le_0_l|]. change (bounded_goal (0+0) ac (wordLang.Call ret dest args h,s)).
apply call_components; intros; congruence. }
destruct (wordSem.evaluate(p,x)) as [r u] eqn:E.
destruct (wordSem.evaluate(wordLang.Call ret dest args h,s)) as [z v] eqn:D.
destruct (decide (z=Some wordSem.Error)) as [err|ok].
{ intros k f fs r' u' t bs n bs' n' sp ls [run [good _]]. congruence. }
pose proof (call_path _ _ _ _ _ _ _ _ _ _ _ C zero E D ok) as path.
pose proof (proj1 (proj2 (child_fields _ _ _ _ _ _ _ C))) as Xc.
pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ E)) as Uc.
assert (B : forall q y, call_child ret dest args h s=Some(q,y) -> wordSem.clock s<>0 -> bounded_goal (budget R R p x) ac (q,y)).
{ intros q y found nz. rewrite C in found; injection found as <- <-. exact (body p x eq_refl nz). }
destruct (call_follow ret h r u) as [[q y]|] eqn:K.
- pose proof (proj2 (follow_fields _ _ _ _ _ _ K)) as Yc.
pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ path)) as Vc.
eapply widen with (b:=budget R R p x + budget R b q y).
+ unfold budget. rewrite E,D,path; cbn [snd]. rewrite Xc,Yc.
replace (wordSem.clock s-wordSem.clock v) with (1+((wordSem.clock s-1)-wordSem.clock u)+(wordSem.clock u-wordSem.clock v)) by lia.
rewrite !N.mul_add_distr_l,N.mul_1_r; lia.
+ apply call_components; [exact B|]. intros p' x' r' u' q' y' found nz run next.
rewrite C in found; injection found as <- <-. rewrite E in run; injection run as <- <-.
rewrite K in next; injection next as <- <-. exact (cont _ _ _ _ _ _ eq_refl nz E K).
- subst v. eapply widen with (b:=budget R R p x + 0).
+ unfold budget. rewrite E,D; cbn [snd]. rewrite Xc.
replace (wordSem.clock s-wordSem.clock u) with (1+((wordSem.clock s-1)-wordSem.clock u)) by lia.
rewrite N.mul_add_distr_l,N.mul_1_r; lia.
+ apply call_components; [exact B|]. intros p' x' r' u' q' y' found nz run next.
rewrite C in found; injection found as <- <-. rewrite E in run; injection run as <- <-. congruence.
Qed.
End Calls.
End Qz38.

Module Qz39.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.
Import Qz32 Qz35 Qz34 Qz33 Qz36 Qz38 Qz31.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.
Section Soundness.
Context {a:N} {c F:Type}.
Implicit Types (s x u y:wordSem.state a (N*c) F).
Lemma continuation_price ret dest args h b r u q y :
segment_price (wordLang.Call ret dest args h)=Some b -> call_follow ret h r u=Some(q,y) ->
exists d, segment_price q=Some d /\ d<=b.
Proof.
destruct ret as [[vs [live [p labels]]]|]; [|destruct h; simpl; discriminate].
destruct h as [[v [handler labels']]|]; cbn [segment_price call_follow]; unfold combine;
destruct (segment_price p) eqn:P; try discriminate.
all: repeat match goal with |- context[match segment_price ?t with _=>_ end] => destruct (segment_price t) eqn:? end; try discriminate.
all: intros E; injection E as <-; destruct r as [[| | | | | | |]|]; try discriminate;
repeat match goal with |- context[match wordSem.pop_env ?st with _=>_ end]=>destruct (wordSem.pop_env st) end; try discriminate;
intros E; injection E as <- <-; eexists; split; first [eassumption|lia].
Qed.
Lemma cut_code names s x : wordSem.cut_state names s=Some x -> wordSem.code x=wordSem.code s.
Proof. unfold wordSem.cut_state; destruct (wordSem.cut_env _ _); [|discriminate]; intros E; injection E as <-; reflexivity. Qed.
Theorem segment_simulation ac rate cap : forall p s b,
wordSem.clock s<=cap -> priced_code (wordSem.code s) rate ->
segment_price p=Some b -> b<=rate -> bounded_goal (budget rate b p s) ac (p,s).
Proof.
induction cap as [cap lower] using (well_founded_induction N.lt_wf_0).
induction p using wordConvs.prog_nested_ind; intros st0 base S table price within;
try solve [eapply widen; [unfold budget; apply N.le_add_r|apply primitive_simulation; exact price]].
- apply budget_call.
+ intros q x C nz. destruct (child_fields _ _ _ _ _ _ _ C) as (code & clk & idx & n & found).
destruct (table _ _ _ found) as (d & D & le). eapply widen with (b:=budget rate d q x).
* unfold budget; now apply N.add_le_mono_r.
* eapply (lower (wordSem.clock x)); [lia|apply N.le_refl|now rewrite code|exact D|exact le].
+ intros p x r u q y C nz E K. destruct (child_fields _ _ _ _ _ _ _ C) as (code & clk & idx & n & found).
destruct (table _ _ _ found) as (d & D & le). destruct (continuation_price _ _ _ _ _ _ _ _ _ price K) as (e & Q & bound).
destruct (follow_fields _ _ _ _ _ _ K) as [Yc Yk]. pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ E)) as Uc.
assert (T : priced_code (wordSem.code x) rate) by now rewrite code.
pose proof (priced_code_preserved _ _ _ _ _ _ T D E) as Ucode.
eapply widen with (b:=budget rate e q y); [unfold budget; now apply N.add_le_mono_r|].
eapply (lower (wordSem.clock y)); [lia|apply N.le_refl|now rewrite Yc,Ucode|exact Q|lia].
- cbn [segment_price] in price. unfold combine in price.
destruct (segment_price p1) as [b|] eqn:B,(segment_price p2) as [d|] eqn:D; try discriminate.
injection price as <-. apply budget_sequence.
+ apply IHp1; try assumption; auto; lia.
+ intros u E. pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ E)). apply IHp2; try exact eq_refl; try lia.
now rewrite (priced_code_preserved _ _ _ _ _ _ table B E).
- cbn [segment_price] in price. unfold combine in price.
destruct (segment_price p1) as [b|] eqn:B,(segment_price p2) as [d|] eqn:D; try discriminate.
injection price as <-. apply budget_branch; [apply IHp1|apply IHp2]; try assumption; try reflexivity; lia.
- apply budget_loop; [exact within| |].
+ intros x C. apply IHp; [rewrite (proj1 (wcut_state_fields _ _ _ C)); exact S|now rewrite (cut_code _ _ _ C)|exact price|exact within].
+ intros x r u C E again nz. pose proof (proj1 (wcut_state_fields _ _ _ C)) as clk.
pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ E)) as Uc.
assert (T : priced_code (wordSem.code x) rate) by now rewrite (cut_code _ _ _ C).
pose proof (priced_code_preserved _ base p _ _ _ T price E) as Ucode.
apply (lower (wordSem.clock (wordSem.dec_clock u))); [unfold wordSem.dec_clock; ws_fields; lia|apply N.le_refl|change (priced_code (wordSem.code u) rate); now rewrite Ucode|exact price|exact within].
Qed.
Corollary entry_simulation ac ds rate dest args s :
program_rate ds=Some rate -> wordSem.code s=fromAList ds ->
bounded_goal (rate*wordSem.clock s) ac (wordLang.Call None dest args None,s).
Proof.
intros score table. eapply widen with (b:=budget rate 0 (wordLang.Call None dest args None) s).
- unfold budget; rewrite N.add_0_l; apply N.mul_le_mono_l; lia.
- eapply (segment_simulation ac rate (wordSem.clock s)); [apply N.le_refl|rewrite table; exact (program_rate_sound ds rate score)|reflexivity|apply N.le_0_l].
Qed.
End Soundness.
End Qz39.

Module Qz3a.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.
Import llist.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_semantics.
Import Qz39 Qz35.
Section Run.
Context {a:N} {c ffi_t:Type}.
Theorem priced_entry : forall ds rate ac start (s : wordSem.state a (N * c) ffi_t) k res s1 (t : stackSem.state a c ffi_t) lens,
program_rate ds=Some rate -> wordSem.code s=fromAList ds ->
wordSem.evaluate (wordLang.Call NONE (SOME start) [0] NONE, s) = (res, s1) /\
res <> SOME wordSem.Error /\ state_rel ac k 0 0 s t lens 0 ->
exists ck (t1 : stackSem.state a c ffi_t) res1,
ck<=rate*wordSem.clock s /\
evaluate (Call NONE (inl start) NONE, set_clock (clock t + ck) t) = (res1, t1) /\
(n2w 1 : word a) <> n2w 0 /\ (n2w 2 : word a) <> n2w 0 /\
if ⌜OPTION_MAP compile_result res = res1⌝ then
wordSem.ffi s1 = ffi t1 /\ wordSem.clock s1 = clock t1
else
res1 = SOME (Halt (Word (n2w 2))) /\
isPREFIX (io_events (ffi t1)) (io_events (wordSem.ffi s1)) /\
the (wordSem.stack_limit s1 + 1) (wordSem.stack_max s1) > wordSem.stack_limit s1.
Proof.
intros ds rate ac start s k res s1 t lens price code (Hev & Hres & H).
pose proof H as HS. sr_destr HS.
destruct (entry_simulation ac ds rate (SOME start) [0] s price code k 0 0 res s1 t Nil (LENGTH (bitmaps t)) Nil
(LENGTH (bitmaps t)) (Seq Skip (Call NONE (inl start) NONE)) lens) as (ck & t1 & res1 & bound & Ev & HR).
{ split; [exact Hev|]. split; [exact Hres|]. split; [exact H|]. split; [reflexivity|]. split; [reflexivity|].
split; [cbn; reflexivity|]. split; [cbn; lia|]. split; [cbn; lia|]. split; [cbn; reflexivity|].
split; [intros z Hz; cbn in Hz; cbv [pred_set.IN pred_set.UNION pred_set.EMPTY] in Hz; tauto|]. cbn [wordLang.max_var MAX_LIST]. rewrite ?MAX_max. lia. }
exists ck, t1, res1. split; [exact bound|]. rewrite evaluate_Seq_Skip in Ev. split; [exact Ev|].
split; [apply n2w_neq0; [exact Hgd|lia|lia]|]. split; [apply n2w_neq0; [exact Hgd|lia|lia]|].
destruct (decide (OPTION_MAP compile_result res = res1)) as [E|E].
- rewrite bd_true' by exact E. rewrite bd_false' in HR by (intros C; exact (C E)).
destruct res as [[x ys|x y|bn|cn| | |fe|]|];
first [ exact HR
| exact (state_rel_ffi_clock _ _ _ _ _ _ _ _ HR)
| exact (state_rel_ffi_clock _ _ _ _ _ _ _ _ (proj1 HR))
| destruct HR as (l0 & l & HR0 & _); exact (state_rel_ffi_clock _ _ _ _ _ _ _ _ HR0) ].
- rewrite bd_false' by exact E. rewrite bd_true' in HR by exact E. exact HR.
Qed.

End Run.
End Qz3a.

Module Qz3b.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import pred_set.
Import finite_map alist.

Import llist.
Import lprefix_lub.
Import misc.
Import ffi.
Import asm.
Import backend_common stackLang.


Import stackSem stackProps.
Import stack_rawcall.
Import wordLang (word_loc, Word, Loc).
Import sptree (spt, LN, lookup, domain, fromAList, toAList, insert, union, subspt).
Open Scope N_scope.

Import stack_rawcallProof.
Section Raw.
Context {a:N} {c ffi_t:Type}.
Implicit Types s t : state a c ffi_t.
Lemma with_stack_space (t : state a c ffi_t) : set_stack_space (stack_space t) t=t.
Proof. destruct t; reflexivity. Qed.
Lemma related_clock i s t : state_rel i s t -> clock t=clock s.
Proof. intros (cd & _ & -> & _); reflexivity. Qed.
Ltac raw_bound :=
try solve [apply N.le_0_l];
repeat match goal with H : state_rel ?i ?u ?v |- _ =>
let X:=fresh in pose proof (related_clock i u v H) as X; clear H end;
repeat match goal with H:evaluate (_,?u)=(_,?v) |- _ =>
let X:=fresh in pose proof (evaluate_clock _ _ _ _ H) as X; clear H end;
unfold dec_clock,empty_env in *; stk_fields; cbn [clock set_code set_clock set_stack_space set_var set_regs] in *; lia.
Definition raw_post (i : spt N) (r : option (result a)) (s1 t : state a c ffi_t) (q : prog a) : Prop :=
exists ck t1 k1,
ck<=clock t-clock s1 /\ state_rel i s1 t1 /\
evaluate (q, set_clock (clock t + ck) t) = (r, set_stack_space k1 t1) /\
(r <> SOME TimeOut /\ r <> SOME (Halt (Word (n2w 2))) -> k1 = stack_space t1).

Lemma simple_price i (p : prog a) s t r s1 :
simple p = true -> evaluate (p, s) = (r, s1) -> state_rel i s t -> raw_post i r s1 t p.
Proof.
intros Hs He Hr. destruct (state_rel_inv _ _ _ Hr) as (c0 & -> & Hr').
destruct (evaluate_simple_set_code p s r s1 c0 Hs He) as [Ec E].
exists 0, (set_code c0 s1), (stack_space s1). split; [raw_bound|]. split; [|split].
- exact (state_rel_same_code _ _ _ _ Hr' Ec).
- rewrite N.add_0_r, set_clock_clock, E. f_equal.
- intros _; reflexivity.
Qed.
Lemma same_code_price i (q : prog a) s s1 c0 r :
state_rel i s (set_code c0 s) -> code s1 = code s ->
evaluate (q, set_code c0 s) = (r, set_code c0 s1) ->
raw_post i r s1 (set_code c0 s) q.
Proof.
intros Hr Ec E. exists 0, (set_code c0 s1), (stack_space s1). split; [raw_bound|]. split; [|split].
- exact (state_rel_same_code _ _ _ _ Hr Ec).
- rewrite N.add_0_r, set_clock_clock, E. reflexivity.
- intros _; reflexivity.
Qed.
Theorem raw_simulation : forall (x : prog a * state a c ffi_t) t i r s1,
evaluate x = (r, s1) -> r <> SOME Error -> state_rel i (snd x) t ->
raw_post i r s1 t (comp_top i (fst x)) /\ raw_post i r s1 t (comp i (fst x)).
Proof.
intros x; induction x as [[p s] IH] using (well_founded_induction eval_lt_wf).
intros t i r s1 He Hr Hrel; cbn [fst snd] in *.
destruct (simple p) eqn:Hs.
{ destruct (simple_comp i p Hs) as [E1 E2]; rewrite E1, E2; split; eapply simple_price; eauto. }
destruct p; try discriminate Hs.
- (* Call *)
destruct (state_rel_inv _ _ _ Hrel) as (cd & -> & Hr').
pose proof Hr' as (c1 & D & Ec1 & O & L). apply (f_equal code) in Ec1; cbn in Ec1; subst c1.
rewrite evaluate_eqn in He; cbn [evaluate_body] in He.
destruct o as [[rh [lr [l1 l2]]]|].
2: { (* no return handler: comp is the identity *)
cbn [comp_top comp]; enough (G : raw_post i r s1 (set_code cd s) (Call NONE s0 o0)) by (split; exact G).
destruct (find_code s0 (regs s) (code s)) as [prog0|] eqn:Ef; [|injection He as <- <-; congruence].
destruct (find_code_rel _ _ _ _ _ _ Hr' Ef) as (i' & Oi' & Ef').
destruct (negb (bool_decide (o0 = NONE))) eqn:Eh; [injection He as <- <-; congruence|].
destruct (clock s =? 0) eqn:Ez.
{ injection He as <- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn; cbn [evaluate_body]; autorewrite with stkcode. rewrite Ef', Eh, Ez; reflexivity. }
apply N.eqb_neq in Ez. rewrite fix_clock_evaluate in He.
destruct (evaluate (prog0, dec_clock s)) as [res s'] eqn:Ev.
destruct (bad_fun_return res) eqn:Eb; injection He as <- <-; [congruence|].
assert (Hlt : eval_lt (prog0, dec_clock s) (Call NONE s0 o0, s))
by (apply eval_lt_clock; unfold dec_clock; rewrite clock_set_clock'; lia).
assert (Hd : state_rel i' (dec_clock s) (set_code cd (dec_clock s)))
by (apply (state_rel_reindex i); [apply (state_rel_same_code _ _ _ _ Hr'); reflexivity|exact Oi']).
destruct (IH _ Hlt _ i' res s' Ev Hr Hd) as [(ck & t1 & k1 & Bk1 & R & E & K) _].
exists ck, t1, k1. split; [raw_bound|]. split; [|split; [|exact K]].
+ apply (state_rel_reindex i'); [exact R|].
apply (state_ok_mono _ (code (dec_clock s))); [exact O|exact (proj2 (evaluate_mono _ _ _ _ Ev))].
+ cbn [FST fst] in E; autorewrite with stkcode in E.
rewrite evaluate_eqn; cbn [evaluate_body]; autorewrite with stkcode.
rewrite regs_set_clock, Ef', Eh, clock_set_clock'.
replace (clock s + ck =? 0) with false by (symmetry; apply N.eqb_neq; lia).
rewrite dec_clock_add by exact Ez. rewrite fix_clock_evaluate, E, Eb. reflexivity. }
set (h' := match o0 with None => None | Some (p2, (k1, k2)) => Some (comp i p2, (k1, k2)) end).
enough (G : raw_post i r s1 (set_code cd s) (Call (Some (comp i rh, (lr, (l1, l2)))) s0 h'))
by (assert (Hc : comp i (Call (Some (rh, (lr, (l1, l2)))) s0 o0) =
Call (Some (comp i rh, (lr, (l1, l2)))) s0 h')
by (subst h'; destruct o0 as [[? [? ?]]|]; reflexivity);
cbn [comp_top]; rewrite Hc; split; exact G).
destruct (find_code s0 (regs s \\ lr) (code s)) as [prog0|] eqn:Ef; [|injection He as <- <-; congruence].
destruct (find_code_rel _ _ _ _ _ _ Hr' Ef) as (i' & Oi' & Ef').
destruct (clock s =? 0) eqn:Ez.
{ injection He as <- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn; cbn [evaluate_body]; autorewrite with stkcode. rewrite Ef', Ez; reflexivity. }
apply N.eqb_neq in Ez. rewrite fix_clock_evaluate in He.
destruct (evaluate (prog0, dec_clock (set_var lr (Loc l1 l2) s))) as [res s2] eqn:Ev.
assert (Hres : res <> SOME Error) by (intros ->; injection He as <- <-; congruence).
assert (Hcs : clock (dec_clock (set_var lr (Loc l1 l2) s)) < clock s)
by (unfold dec_clock; rewrite clock_set_clock'; change (clock (set_var lr (Loc l1 l2) s)) with (clock s); lia).
assert (Hlt : eval_lt (prog0, dec_clock (set_var lr (Loc l1 l2) s)) (Call (Some (rh, (lr, (l1, l2)))) s0 o0, s))
by (apply eval_lt_clock; exact Hcs).
assert (Hd : state_rel i' (dec_clock (set_var lr (Loc l1 l2) s)) (set_code cd (dec_clock (set_var lr (Loc l1 l2) s))))
by (apply (state_rel_reindex i); [apply (state_rel_same_code _ _ _ _ Hr'); reflexivity|exact Oi']).
destruct (IH _ Hlt _ i' res s2 Ev Hres Hd) as [(ck & t1 & k1 & Bk1 & R & E & K) _].
cbn [fst FST] in E; autorewrite with stkcode in E.
pose proof (evaluate_clock _ _ _ _ Ev) as Hcl.
assert (O2 : state_ok i (code s2))
by (apply (state_ok_mono _ (code (dec_clock (set_var lr (Loc l1 l2) s)))); [exact O|exact (proj2 (evaluate_mono _ _ _ _ Ev))]).
assert (R' : state_rel i s2 t1) by (apply (state_rel_reindex i'); [exact R|exact O2]).
(* the related run up to the callee's result, with [ck'] extra clock *)
assert (Tcall : forall ck', evaluate (Call (Some (comp i rh, (lr, (l1, l2)))) s0 h',
set_clock (clock (set_code cd s) + ck') (set_code cd s)) =
match evaluate (comp_top i' prog0, set_code cd (set_clock (clock (dec_clock (set_var lr (Loc l1 l2) s)) + ck')
(dec_clock (set_var lr (Loc l1 l2) s)))) with
| (SOME (Result x), s3) =>
if negb (bool_decide (x = Loc l1 l2)) then (SOME Error, s3) else evaluate (comp i rh, s3)
| (SOME (Exception x), s3) =>
match h' with
| NONE => (SOME (Exception x), s3)
| SOME (h, (l1, l2)) => if negb (bool_decide (x = Loc l1 l2)) then (SOME Error, s3) else evaluate (h, s3)
end
| (NONE, s3) => (SOME Error, s3)
| (SOME (Break _), s3) => (SOME Error, s3)
| (SOME (Continue _), s3) => (SOME Error, s3)
| (res, s3) => (res, s3)
end).
{ intros ck'. rewrite evaluate_eqn; cbn [evaluate_body]; autorewrite with stkcode.
rewrite regs_set_clock, Ef', clock_set_clock'.
replace (clock s + ck' =? 0) with false by (symmetry; apply N.eqb_neq; lia).
rewrite call_state by exact Ez. rewrite fix_clock_evaluate. reflexivity. }
destruct res as [[x|x|n|n|w| |f|]|]; try (injection He as <- <-; congruence); try congruence.
+ (* Result *)
destruct (bool_decide (x = Loc l1 l2)) eqn:Ex; cbn [negb] in He; [|injection He as <- <-; congruence].
assert (Hk : k1 = stack_space t1) by (apply K; split; discriminate). subst k1.
rewrite with_stack_space in E.
assert (Hlt2 : eval_lt (rh, s2) (Call (Some (rh, (lr, (l1, l2)))) s0 o0, s)) by (apply eval_lt_clock; lia).
destruct (IH _ Hlt2 _ i r s1 He Hr R') as [_ (ck2 & t2 & k2 & Bk2 & R2 & E2 & K2)].
cbn [fst FST] in E2.
exists (ck + ck2), t2, k2. split; [raw_bound|]. split; [exact R2|split; [|exact K2]].
assert (Hnt : SOME (Result x) <> SOME TimeOut) by discriminate.
pose proof (evaluate_add_clock ck2 _ _ _ _ (conj E Hnt)) as E3.
autorewrite with stkcode in E3. rewrite clock_set_clock', set_clock_set_clock, <- N.add_assoc in E3.
rewrite Tcall, E3, Ex. exact E2.
+ (* Exception *)
subst h'. destruct o0 as [[h [k1' k2']]|]; cbn beta iota in He |- *.
* destruct (bool_decide (x = Loc k1' k2')) eqn:Ex; cbn [negb] in He; [|injection He as <- <-; congruence].
assert (Hk : k1 = stack_space t1) by (apply K; split; discriminate). subst k1.
rewrite with_stack_space in E.
assert (Hlt2 : eval_lt (h, s2) (Call (Some (rh, (lr, (l1, l2)))) s0 (Some (h, (k1', k2'))), s))
by (apply eval_lt_clock; lia).
destruct (IH _ Hlt2 _ i r s1 He Hr R') as [_ (ck2 & t2 & k2 & Bk2 & R2 & E2 & K2)].
cbn [fst FST] in E2.
exists (ck + ck2), t2, k2. split; [raw_bound|]. split; [exact R2|split; [|exact K2]].
assert (Hnt : SOME (Exception x) <> SOME TimeOut) by discriminate.
pose proof (evaluate_add_clock ck2 _ _ _ _ (conj E Hnt)) as E3.
autorewrite with stkcode in E3. rewrite clock_set_clock', set_clock_set_clock, <- N.add_assoc in E3.
rewrite Tcall, E3. cbn beta iota. rewrite Ex. exact E2.
* injection He as <- <-. exists ck, t1, k1. split; [raw_bound|]. split; [exact R'|split; [|exact K]].
rewrite Tcall, E. reflexivity.
+ (* Halt *) injection He as <- <-. exists ck, t1, k1. split; [raw_bound|]. split; [exact R'|split; [|exact K]].
rewrite Tcall, E. reflexivity.
+ (* TimeOut *) injection He as <- <-. exists ck, t1, k1. split; [raw_bound|]. split; [exact R'|split; [|exact K]].
rewrite Tcall, E. reflexivity.
+ (* FinalFFI *) injection He as <- <-. exists ck, t1, k1. split; [raw_bound|]. split; [exact R'|split; [|exact K]].
rewrite Tcall, E. reflexivity.
- (* Seq *)
destruct (state_rel_inv _ _ _ Hrel) as (cd & -> & Hr').
rewrite evaluate_eqn in He; cbn [evaluate_body] in He; rewrite fix_clock_evaluate in He.
destruct (evaluate (p1, s)) as [res s'] eqn:Ev.
assert (Hlt1 : eval_lt (p1, s) (Seq p1 p2, s)) by (apply eval_lt_psize; cbn [psize]; lia).
assert (GA : raw_post i r s1 (set_code cd s) (Seq (comp i p1) (comp i p2))).
{ destruct res as [res0|].
- injection He as <- <-.
destruct (IH _ Hlt1 _ i _ _ Ev Hr Hr') as [_ (ck & t1 & k1 & Bk1 & R & E & K)].
exists ck, t1, k1; split; [raw_bound|]. split; [exact R|split; [|exact K]].
cbn [FST fst] in E. rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate, E. reflexivity.
- destruct (IH _ Hlt1 _ i NONE s' Ev ltac:(discriminate) Hr') as [_ (ck & t1 & k1 & Bk1 & R & E & K)].
assert (Hk : k1 = stack_space t1) by (apply K; split; discriminate). subst k1.
cbn [FST fst] in E; rewrite with_stack_space in E.
pose proof (evaluate_clock _ _ _ _ Ev) as Hcl.
assert (Hlt2 : eval_lt (p2, s') (Seq p1 p2, s)).
{ destruct (N.eq_dec (clock s') (clock s)) as [Ec|Ec];
[right; split; [exact Ec|cbn [psize fst]; lia]|left; cbn [snd]; lia]. }
destruct (IH _ Hlt2 _ i r s1 He Hr R) as [_ (ck2 & t2 & k2 & Bk2 & R2 & E2 & K2)].
cbn [FST fst] in E2.
exists (ck + ck2), t2, k2; split; [raw_bound|]. split; [exact R2|split; [|exact K2]].
assert (Hnt : @NONE (result a) <> SOME TimeOut) by discriminate.
pose proof (evaluate_add_clock ck2 _ _ _ _ (conj E Hnt)) as E3.
rewrite clock_set_clock', set_clock_set_clock, <- N.add_assoc in E3.
rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate, E3. exact E2. }
split; [cbn [comp_top]; exact GA|].
cbn [comp]; unfold comp_seq.
destruct (dest_case p1 p2) as [[k dest]|] eqn:Edc; [|exact GA].
destruct (sptree.lookup dest i) as [l|] eqn:Eli; [|exact GA].
apply dest_case_SOME in Edc as [-> ->]. clear GA Hlt1.
pose proof Hr' as (c1 & D & Ec1 & O & L). apply (f_equal code) in Ec1; cbn in Ec1; subst c1.
destruct (O _ _ Eli) as [q Eq].
destruct (L _ _ Eq) as (i' & Oi' & Eq'). cbn [comp_top comp] in Eq'.
(* the original run: StackFree k *)
rewrite evaluate_eqn in Ev; cbn [evaluate_body] in Ev.
destruct (use_stack s) eqn:Eus; cbn [negb] in Ev; [|injection Ev as <- <-; injection He as <- <-; congruence].
destruct (LENGTH (stack s) <? stack_space s + k) eqn:Elen;
[injection Ev as <- <-; injection He as <- <-; congruence|].
injection Ev as <- <-. apply N.ltb_ge in Elen.
(* then the call *)
rewrite evaluate_eqn in He; cbn [evaluate_body find_code] in He.
change (code (set_stack_space (stack_space s + k) s)) with (code s) in He.
rewrite Eq, (proj2 (bool_decide_spec (@NONE (prog a * (N * N)) = NONE)) eq_refl) in He. cbn [negb] in He.
change (clock (set_stack_space (stack_space s + k) s)) with (clock s) in He.
set (s'' := set_stack_space (stack_space s + k) s) in He.
assert (Hcd : forall X : state a c ffi_t, code X = cd -> sptree.lookup dest (code X) = SOME (Seq (StackAlloc l) (comp i' q)))
by (intros X ->; exact Eq').
destruct (clock s =? 0) eqn:Ez.
{ (* the call times out *)
injection He as <- <-. apply N.eqb_eq in Ez.
destruct (l =? k) eqn:E1; [|destruct (l <? k) eqn:E2].
- exists 0, (set_code cd (empty_env s'')), (stack_space s). split; [raw_bound|]. split; [|split].
+ apply (state_rel_same_code _ _ _ _ Hr'); reflexivity.
+ rewrite N.add_0_r, set_clock_clock; erewrite ev_rawcall by (apply Hcd; reflexivity).
stk_fields; rewrite Ez; reflexivity.
+ intros [H _]; congruence.
- apply N.ltb_lt in E2.
exists 0, (set_code cd (empty_env s'')), (stack_space s + (k - l)). split; [raw_bound|]. split; [|split].
+ apply (state_rel_same_code _ _ _ _ Hr'); reflexivity.
+ rewrite N.add_0_r, set_clock_clock.
rewrite (ev_seq_none _ _ _ _ (ev_stackfree (k - l) (set_code cd s) Eus ltac:(stk_fields; lia))).
erewrite ev_rawcall by (apply Hcd; reflexivity). stk_fields; rewrite Ez; reflexivity.
+ intros [H _]; congruence.
- exists 0, (set_code cd (empty_env s'')), (stack_space s). split; [raw_bound|]. split; [|split].
+ apply (state_rel_same_code _ _ _ _ Hr'); reflexivity.
+ rewrite N.add_0_r, set_clock_clock.
rewrite (ev_seq_some _ _ _ (empty_env (set_code cd s)) TimeOut)
by (rewrite ev_tick; stk_fields; rewrite Ez; reflexivity).
reflexivity.
+ intros [H _]; congruence. }
apply N.eqb_neq in Ez.
rewrite fix_clock_evaluate in He.
rewrite (evaluate_eqn (Seq (StackAlloc l) q)) in He; cbn [evaluate_body] in He; rewrite fix_clock_evaluate in He.
rewrite (ev_stackalloc l (dec_clock s'') Eus) in He.
replace (stack_space (dec_clock s'')) with (stack_space s + k) in He by reflexivity.
destruct (stack_space s + k <? l) eqn:Ea.
{ (* StackAlloc halts *)
cbn beta iota in He; cbn [bad_fun_return] in He. injection He as <- <-.
apply N.ltb_lt in Ea.
replace (l =? k) with false by (symmetry; apply N.eqb_neq; lia).
replace (l <? k) with false by (symmetry; apply N.ltb_ge; lia).
exists 0, (set_code cd (empty_env (dec_clock s''))), (stack_space s). split; [raw_bound|]. split; [|split].
+ apply (state_rel_same_code _ _ _ _ Hr'); reflexivity.
+ rewrite N.add_0_r, set_clock_clock.
rewrite (ev_seq_none _ _ _ (dec_clock (set_code cd s)))
by (rewrite ev_tick; replace (clock (set_code cd s) =? 0) with false
by (symmetry; apply N.eqb_neq; exact Ez); reflexivity).
rewrite (ev_seq_some _ _ _ (empty_env (dec_clock (set_code cd s))) (Halt (Word (n2w 2))))
by (rewrite ev_stackalloc by exact Eus;
replace (stack_space (dec_clock (set_code cd s)) <? l - k) with true
by (symmetry; apply N.ltb_lt; unfold dec_clock; stk_fields; lia);
reflexivity).
reflexivity.
+ intros [_ H]; congruence. }
apply N.ltb_ge in Ea. cbn beta iota in He.
set (s3 := set_stack_space (stack_space s + k - l) (dec_clock s'')) in He.
destruct (evaluate (q, s3)) as [res2 s4] eqn:Eq3.
destruct (bad_fun_return res2) eqn:Eb; injection He as <- <-; [congruence|].
assert (Hc3 : clock s3 = clock s - 1) by reflexivity.
assert (Hlt3 : eval_lt (q, s3) (Seq (StackFree k) (Call NONE (inl dest) NONE), s))
by (apply eval_lt_clock; rewrite Hc3; lia).
assert (Hd3 : state_rel i' s3 (set_code cd s3))
by (apply (state_rel_reindex i); [apply (state_rel_same_code _ _ _ _ Hr'); reflexivity|exact Oi']).
destruct (IH _ Hlt3 _ i' res2 s4 Eq3 Hr Hd3) as [_ (ck2 & t2 & k2 & Bk2 & R2 & E2 & K2)].
cbn [FST fst] in E2. autorewrite with stkcode in E2.
assert (R2' : state_rel i s4 t2).
{ apply (state_rel_reindex i'); [exact R2|].
apply (state_ok_mono _ (code s3)); [exact O|exact (proj2 (evaluate_mono _ _ _ _ Eq3))]. }
destruct (l =? k) eqn:E1; [apply N.eqb_eq in E1; subst l|destruct (l <? k) eqn:E2'].
+ exists ck2, t2, k2. split; [raw_bound|]. split; [exact R2'|split; [|exact K2]].
erewrite ev_rawcall by (apply Hcd; reflexivity).
replace (clock (set_clock (clock (set_code cd s) + ck2) (set_code cd s)) =? 0) with false
by (symmetry; apply N.eqb_neq; stk_fields; lia).
replace (dec_clock (set_clock (clock (set_code cd s) + ck2) (set_code cd s)))
with (set_code cd (set_clock (clock s3 + ck2) s3)).
* rewrite E2, Eb; reflexivity.
* subst s3 s''; unfold dec_clock; apply state_eq_fields; stk_fields; try reflexivity; lia.
+ apply N.ltb_lt in E2'.
exists ck2, t2, k2. split; [raw_bound|]. split; [exact R2'|split; [|exact K2]].
match goal with |- context [evaluate (Seq (StackFree ?n) ?p2, ?X)] =>
rewrite (ev_seq_none _ p2 X _ (ev_stackfree n X Eus
ltac:(unfold set_clock, set_code; cbn [stack_space stack]; lia))) end.
erewrite ev_rawcall by (apply Hcd; reflexivity).
match goal with |- context [(clock ?X =? 0)] =>
replace (clock X =? 0) with false by (symmetry; apply N.eqb_neq; unfold dec_clock, set_clock, set_code, set_stack_space; cbn [clock]; lia) end.
match goal with |- context [evaluate (comp i' q, dec_clock ?X)] =>
replace (dec_clock X) with (set_code cd (set_clock (clock s3 + ck2) s3)) end.
* rewrite E2, Eb; reflexivity.
* subst s3 s''; unfold dec_clock; apply state_eq_fields; stk_fields; try reflexivity; lia.
+ apply N.ltb_ge in E2'. assert (Hlk : k < l) by (apply N.eqb_neq in E1; lia).
exists (ck2 + 1), t2, k2. split; [raw_bound|]. split; [exact R2'|split; [|exact K2]].
rewrite (ev_seq_none _ _ _ (dec_clock (set_clock (clock (set_code cd s) + (ck2 + 1)) (set_code cd s))))
by (rewrite ev_tick; replace (clock (set_clock (clock (set_code cd s) + (ck2 + 1)) (set_code cd s)) =? 0)
with false by (symmetry; apply N.eqb_neq; stk_fields; lia); reflexivity).
match goal with |- context [evaluate (Seq (StackAlloc ?n) _, ?X)] =>
rewrite (ev_seq_none _ _ _ (set_stack_space (stack_space X - n) X))
by (rewrite ev_stackalloc by exact Eus;
replace (stack_space X <? n) with false by (symmetry; apply N.ltb_ge; unfold dec_clock, set_clock, set_code, set_stack_space; cbn [stack_space]; lia);
reflexivity) end.
erewrite ev_rawcall by (apply Hcd; reflexivity).
match goal with |- context [(clock ?X =? 0)] =>
replace (clock X =? 0) with false by (symmetry; apply N.eqb_neq; unfold dec_clock, set_clock, set_code, set_stack_space; cbn [clock]; lia) end.
match goal with |- context [evaluate (comp i' q, dec_clock ?X)] =>
replace (dec_clock X) with (set_code cd (set_clock (clock s3 + ck2) s3)) end.
* rewrite E2, Eb; reflexivity.
* subst s3 s''; unfold dec_clock; apply state_eq_fields; stk_fields; try reflexivity; lia.
- (* If *)
destruct (state_rel_inv _ _ _ Hrel) as (cd & -> & Hr').
rewrite evaluate_eqn in He; cbn [evaluate_body] in He.
destruct (get_var n s) as [x|] eqn:Ex; [|injection He as <- <-; congruence].
destruct (get_var_imm r0 s) as [y|] eqn:Ey; [|injection He as <- <-; congruence].
cbn [comp_top comp].
destruct (wordSem.word_cmp c0 x y) as [[|]|] eqn:Ec; [| |injection He as <- <-; congruence];
[assert (Hlt : eval_lt (p1, s) (If c0 n r0 p1 p2, s)) by (apply eval_lt_psize; cbn [psize]; lia)
|assert (Hlt : eval_lt (p2, s) (If c0 n r0 p1 p2, s)) by (apply eval_lt_psize; cbn [psize]; lia)];
(destruct (IH _ Hlt (set_code cd s) i r s1 He Hr Hr') as [_ (ck & t1 & k1 & Bk1 & R & E & K)];
enough (G : raw_post i r s1 (set_code cd s) (If c0 n r0 (comp i p1) (comp i p2))) by (split; exact G);
exists ck, t1, k1; split; [raw_bound|split; [exact R|split; [|exact K]]];
rewrite evaluate_eqn; cbn [evaluate_body];
rewrite get_var_set_clock, get_var_imm_set_clock, get_var_set_code, get_var_imm_set_code, Ex, Ey, Ec;
exact E).
- (* Loop *)
destruct (state_rel_inv _ _ _ Hrel) as (cd & -> & Hr').
cbn [comp_top comp]; enough (G : raw_post i r s1 (set_code cd s) (Loop (comp i p))) by (split; exact G).
rewrite evaluate_eqn in He; cbn [evaluate_body] in He; rewrite fix_clock_evaluate in He.
destruct (evaluate (p, s)) as [res s'] eqn:Ev.
assert (Hlt : eval_lt (p, s) (Loop p, s)) by (apply eval_lt_psize; cbn [psize]; lia).
assert (Hres : res <> SOME Error) by (intros ->; cbn in He; injection He as <- <-; congruence).
destruct (IH _ Hlt _ i res s' Ev Hres Hr') as [_ (ck & t1 & k1 & Bk1 & R & E & K)].
cbn [fst FST] in E.
destruct (cont_loop res) eqn:Ecl.
2: { injection He as <- <-. exists ck, t1, k1. split; [raw_bound|]. split; [exact R|split].
- rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate, E, Ecl; reflexivity.
- intros [H1 H2]; apply K; split; intros ->; [apply H1|apply H2]; reflexivity. }
assert (Hk : k1 = stack_space t1)
by (apply K; destruct (cont_loop_IMP res Ecl) as [->| ->]; split; discriminate).
subst k1. rewrite with_stack_space in E.
pose proof R as (cd1 & D1 & Et1 & O1 & L1).
destruct (clock s' =? 0) eqn:Ez.
{ injection He as <- <-. exists ck, (empty_env t1), (stack_space (empty_env t1)). split; [raw_bound|]. split; [|split].
- subst t1; rewrite empty_env_set_code; apply (state_rel_same_code _ _ _ _ R); reflexivity.
- rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate, E, Ecl.
replace (clock t1) with (clock s') by (subst t1; reflexivity). rewrite Ez, with_stack_space; reflexivity.
- intros [H _]; congruence. }
apply N.eqb_neq in Ez.
assert (Hcl : clock s' <= clock s) by exact (evaluate_clock _ _ _ _ Ev).
assert (Hlt2 : eval_lt (STOP (Loop p), dec_clock s') (Loop p, s))
by (apply eval_lt_clock; unfold dec_clock; rewrite clock_set_clock'; lia).
assert (Hd : state_rel i (dec_clock s') (dec_clock t1))
by (subst t1; rewrite dec_clock_set_code; apply (state_rel_same_code _ _ _ _ R); reflexivity).
destruct (IH _ Hlt2 _ i r s1 He Hr Hd) as [_ (ck2 & t2 & k2 & Bk2 & R2 & E2 & K2)].
cbn [fst FST] in E2; unfold STOP in E2; cbn [comp] in E2.
exists (ck + ck2), t2, k2. split; [raw_bound|]. split; [exact R2|split; [|exact K2]].
assert (Hnt : res <> SOME TimeOut) by (destruct (cont_loop_IMP res Ecl) as [->| ->]; discriminate).
pose proof (evaluate_add_clock ck2 _ _ _ _ (conj E Hnt)) as E3.
rewrite clock_set_clock', set_clock_set_clock, <- N.add_assoc in E3.
rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate, E3, Ecl, clock_set_clock'.
assert (Hc1 : clock t1 = clock s') by (subst t1; reflexivity).
replace (clock t1 + ck2 =? 0) with false by (symmetry; apply N.eqb_neq; lia).
rewrite dec_clock_add by lia. unfold STOP; exact E2.
- (* JumpLower *)
destruct (state_rel_inv _ _ _ Hrel) as (cd & -> & Hr').
cbn [comp_top comp]; enough (G : raw_post i r s1 (set_code cd s) (JumpLower n n0 n1)) by (split; exact G).
rewrite evaluate_eqn in He; cbn [evaluate_body] in He.
destruct (get_var n s) as [[x|]|] eqn:Ex; try (injection He as <- <-; congruence).
destruct (get_var n0 s) as [[y|]|] eqn:Ey; try (injection He as <- <-; congruence).
destruct (word_cmp Lower x y) eqn:Ec.
2: { injection He as <- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn; cbn [evaluate_body]; autorewrite with stkcode;
rewrite Ex, Ey, Ec; reflexivity. }
cbn [find_code] in He.
destruct (sptree.lookup n1 (code s)) as [prog0|] eqn:El; [|injection He as <- <-; congruence].
pose proof Hr' as (c1 & D & Ec1 & O & L). apply (f_equal code) in Ec1; cbn in Ec1; subst c1.
destruct (L _ _ El) as (i' & Oi' & El').
destruct (clock s =? 0) eqn:Ez.
{ injection He as <- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn; cbn [evaluate_body]; autorewrite with stkcode; rewrite Ex, Ey, Ec.
cbn [find_code]; rewrite El', Ez; reflexivity. }
apply N.eqb_neq in Ez.
destruct (evaluate (prog0, dec_clock s)) as [res s'] eqn:Ev.
destruct (bad_fun_return res) eqn:Eb; injection He as <- <-; [congruence|].
assert (Hlt : eval_lt (prog0, dec_clock s) (JumpLower n n0 n1, s))
by (apply eval_lt_clock; unfold dec_clock; rewrite clock_set_clock'; lia).
assert (Hd : state_rel i' (dec_clock s) (set_code cd (dec_clock s)))
by (apply (state_rel_reindex i); [apply (state_rel_same_code _ _ _ _ Hr'); reflexivity|exact Oi']).
destruct (IH _ Hlt _ i' res s' Ev Hr Hd) as [(ck & t1 & k1 & Bk1 & R & E & K) _].
exists ck, t1, k1. split; [raw_bound|]. split; [|split; [|exact K]].
+ apply (state_rel_reindex i'); [exact R|].
apply (state_ok_mono _ (code (dec_clock s))); [exact O|exact (proj2 (evaluate_mono _ _ _ _ Ev))].
+ cbn [FST fst] in E; autorewrite with stkcode in E.
rewrite evaluate_eqn; cbn [evaluate_body]; autorewrite with stkcode; rewrite ?get_var_set_clock, Ex, Ey, Ec.
cbn [find_code]; rewrite El', clock_set_clock'.
replace (clock s + ck =? 0) with false by (symmetry; apply N.eqb_neq; lia).
rewrite dec_clock_add by exact Ez. rewrite E, Eb. reflexivity.
- (* StoreConsts *)
destruct (state_rel_inv _ _ _ Hrel) as (cd & -> & Hr').
cbn [comp_top comp]; enough (G : raw_post i r s1 (set_code cd s) (StoreConsts n n0 o)) by (split; exact G).
rewrite evaluate_eqn in He; cbn [evaluate_body] in He.
destruct (negb (use_store s)) eqn:E1; [injection He as <- <-; congruence|].
destruct (negb (use_alloc s) && IS_SOME o)%bool eqn:E2; [injection He as <- <-; congruence|].
destruct (check_store_consts_opt n n0 o (code s)) eqn:E3; cbn [negb] in He; [|injection He as <- <-; congruence].
destruct (store_const_sem n n0 s) as [r' s'] eqn:E4; injection He as -> ->.
apply same_code_price; [exact Hr'|apply (store_const_sem_const _ _ _ _ _ E4)|].
rewrite evaluate_eqn; cbn [evaluate_body]; autorewrite with stkcode; rewrite E1, E2.
replace (check_store_consts_opt n n0 o cd) with true.
+ cbn [negb]; rewrite E4; reflexivity.
+ symmetry; destruct o as [m|]; [|reflexivity]. cbn [check_store_consts_opt] in E3 |- *.
apply bool_decide_spec in E3; apply bool_decide_spec.
destruct Hr' as (c1 & _ & Ec1 & _ & L). apply (f_equal code) in Ec1; cbn in Ec1; subst c1.
destruct (L _ _ E3) as (i' & _ & ->). reflexivity.
- (* LocValue *)
destruct (state_rel_inv _ _ _ Hrel) as (cd & -> & Hr').
cbn [comp_top comp]; enough (G : raw_post i r s1 (set_code cd s) (LocValue n n0 n1)) by (split; exact G).
rewrite evaluate_eqn in He; cbn [evaluate_body] in He.
destruct (classical_dec (loc_check (code s) (n0, n1))) as [Hl|]; [|injection He as <- <-; congruence].
injection He as <- <-.
apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn; cbn [evaluate_body]; autorewrite with stkcode.
destruct (classical_dec (loc_check cd (n0, n1))) as [_|Hn]; [reflexivity|exfalso; apply Hn].
destruct Hr' as (c1 & D & Ec1 & _ & L). apply (f_equal code) in Ec1; cbn in Ec1; subst c1.
destruct Hl as [[-> Hd]|(m & e & Hm & Hin)]; [left; split; [reflexivity|rewrite D; exact Hd]|].
right. destruct (L _ _ Hm) as (i' & _ & Hm'). exists m, (comp_top i' e); split; [exact Hm'|].
rewrite (proj2 (get_labels_comp i' e)); exact Hin.
- (* Install *)
destruct (state_rel_inv _ _ _ Hrel) as (cd & -> & Hr').
cbn [comp_top comp]; enough (G : raw_post i r s1 (set_code cd s) (Install n n0 n1 n2 n3)) by (split; exact G).
pose proof (install_set_code n n0 n1 n2 n3 cd s) as Ei. rewrite He in Ei.
destruct (install_result _ _ _ _ _ _ _ _ He) as [[-> Ec]|[-> ->]]; [|congruence].
set (F := sptree.fromAList (FST (SND (compile_oracle s 0)))) in *.
exists 0, (set_code (sptree.union cd F) s1), (stack_space s1). split; [apply N.le_0_l|]. split; [|split].
+ pose proof Hr' as (c1 & D & Ec1 & O & L). apply (f_equal code) in Ec1; cbn in Ec1; subst c1.
exists (sptree.union cd F). rewrite Ec. split; [rewrite !sptree.domain_union, D; reflexivity|].
split; [reflexivity|].
assert (Hsub : sptree.subspt (code s) (sptree.union (code s) F)).
{ apply sptree.subspt_lookup; intros x y Hx; rewrite sptree.lookup_union, Hx; reflexivity. }
split; [exact (state_ok_mono _ _ _ O Hsub)|].
intros m b Hm. rewrite sptree.lookup_union in Hm |- *.
destruct (sptree.lookup m (code s)) as [b0|] eqn:Em.
* injection Hm as <-. destruct (L _ _ Em) as (i' & Oi' & Em').
exists i'; split; [exact (state_ok_mono _ _ _ Oi' Hsub)|rewrite Em'; reflexivity].
* assert (Hn : sptree.lookup m cd = NONE).
{ destruct (sptree.lookup m cd) eqn:Ec'; [|reflexivity]. exfalso.
assert (Hd : sptree.domain cd m) by (apply sptree.domain_lookup; eexists; exact Ec').
rewrite D in Hd; apply sptree.domain_lookup in Hd as [v Hv]; congruence. }
exists LN; split.
-- intros x v Hx; discriminate Hx.
-- rewrite Hn, Hm; f_equal; symmetry; apply (proj1 (comp_LN i b)).
+ rewrite N.add_0_r, set_clock_clock, Ei. reflexivity.
+ intros _; reflexivity.
- (* RawCall *)
destruct (state_rel_inv _ _ _ Hrel) as (cd & -> & Hr').
cbn [comp_top comp]; enough (G : raw_post i r s1 (set_code cd s) (RawCall n)) by (split; exact G).
rewrite evaluate_eqn in He; cbn [evaluate_body] in He.
destruct (sptree.lookup n (code s)) as [prog0|] eqn:El; [|injection He as <- <-; congruence].
destruct (dest_Seq prog0) as [[x body]|] eqn:Eds; [|injection He as <- <-; congruence].
assert (prog0 = Seq x body) as -> by (destruct prog0; cbn in Eds; congruence).
pose proof Hr' as (c1 & D & Ec1 & O & L). apply (f_equal code) in Ec1; cbn in Ec1; subst c1.
destruct (L _ _ El) as (i' & Oi' & El'). cbn [comp_top] in El'.
destruct (clock s =? 0) eqn:Ez.
{ injection He as <- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn; cbn [evaluate_body]; autorewrite with stkcode.
rewrite El'; cbn [dest_Seq]; rewrite Ez; reflexivity. }
apply N.eqb_neq in Ez.
destruct (evaluate (body, dec_clock s)) as [res s'] eqn:Ev.
destruct (bad_fun_return res) eqn:Eb; injection He as <- <-; [congruence|].
assert (Hlt : eval_lt (body, dec_clock s) (RawCall n, s))
by (apply eval_lt_clock; unfold dec_clock; rewrite clock_set_clock'; lia).
assert (Hd : state_rel i' (dec_clock s) (set_code cd (dec_clock s)))
by (apply (state_rel_reindex i); [apply (state_rel_same_code _ _ _ _ Hr'); reflexivity|exact Oi']).
destruct (IH _ Hlt _ i' res s' Ev Hr Hd) as [_ (ck & t1 & k1 & Bk1 & R & E & K)].
exists ck, t1, k1. split; [raw_bound|]. split; [|split; [|exact K]].
+ apply (state_rel_reindex i'); [exact R|].
apply (state_ok_mono _ (code (dec_clock s))); [exact O|exact (proj2 (evaluate_mono _ _ _ _ Ev))].
+ cbn [FST fst] in E; autorewrite with stkcode in E.
rewrite evaluate_eqn; cbn [evaluate_body]; autorewrite with stkcode.
rewrite El'; cbn [dest_Seq]; rewrite clock_set_clock'.
replace (clock s + ck =? 0) with false by (symmetry; apply N.eqb_neq; lia).
rewrite dec_clock_add by exact Ez. rewrite E, Eb. reflexivity.
Qed.

End Raw.
Theorem raw_entry {a c F} ds (s : state a c F) start k r u :
ALL_DISTINCT (MAP FST ds) -> code s=fromAList ds ->
evaluate (Call None (inl start) None,set_clock k s)=(r,u) -> r<>Some Error ->
exists fuel v, fuel<=2*k /\
evaluate (Call None (inl start) None,set_clock fuel (set_code (fromAList (compile ds)) s))=(r,v) /\ ffi v=ffi u.
Proof.
intros HD Hc E Hr.
set (i := collect_info ds LN).
assert (Hrel : state_rel i (set_clock k s) (set_clock k (set_code (fromAList (compile ds)) s))).
{ exists (fromAList (compile ds)). split; [|split; [reflexivity|split]].
- change (code (set_clock k s)) with (code s); rewrite Hc; apply domain_fromAList_compile.
- change (code (set_clock k s)) with (code s); rewrite Hc; apply state_ok_collect_info; exact HD.
- change (code (set_clock k s)) with (code s); rewrite Hc. intros n b Hn.
exists i; split; [apply state_ok_collect_info; exact HD|].
rewrite sptree.lookup_fromAList in Hn |- *. unfold compile; fold i.
rewrite ALOOKUP_MAP; cbv beta; rewrite Hn; reflexivity. }
destruct (raw_simulation (Call NONE (inl start) NONE,set_clock k s) _ i r u E Hr Hrel)
as [(ck & t1 & k1 & B & R & run & _) _].
exists (k+ck),(set_stack_space k1 t1). change (ck<=k-clock u) in B. split; [lia|].
split; [exact run|]. destruct R as (cd & _ & -> & _); reflexivity.
Qed.
End Qz3b.

Module Qz3c.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import Qz1.

Import Qz2.
Import Qz9 Qz2a Qz25 Qz15 Qz26.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qz2d Qz2b.



Import FrontendWords.
Import Qz2e Qz2f.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qz30 Qz3a.
End Qz3c.

Module Qz3d.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import Qz1.

Import Qz2.
Import Qz9 Qz2a Qz25 Qz15 Qz26.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qz2d Qz2b.



Import FrontendWords.
Import Qz2e Qz2f.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qz30 Qz3a.



Import Qz3b Qz3c.

Import stackSem.
Theorem guest_raw_entry {c} (t : stackSem.state 64 c HostMemory) k r u :
stackSem.code t=fromAList (snd (snd (snd Stack.stackResult))) ->
stackSem.evaluate (stackLang.Call None (inl first_name) None,stackSem.set_clock k t)=(r,u) ->
r<>Some stackSem.Error ->
exists fuel v, fuel<=2*k /\ stackSem.evaluate (stackLang.Call None (inl first_name) None,
stackSem.set_clock fuel (stackSem.set_code (fromAList RawCalls.rawCalls) t))=(r,v) /\ stackSem.ffi v=stackSem.ffi u.
Proof.
intros code E ok. rewrite <- RawCalls.rawCalls_eq.
eapply raw_entry; [|exact code|exact E|exact ok]. vm_compute. reflexivity.
Qed.
End Qz3d.

Module Qz3e.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import pred_set.
Import finite_map alist.

Import llist.
Import lprefix_lub.
Import misc.
Import ffi.
Import asm.
Import backend_common stackLang.


Import stackSem stackProps.
Import stack_rawcall.
Import wordLang (word_loc, Word, Loc).
Import sptree (spt, LN, lookup, domain, fromAList, toAList, insert, union, subspt).
Open Scope N_scope.


Fixpoint fixed_program {a} (p : prog a) : bool :=
match p with
| Seq p q | If _ _ _ p q=>fixed_program p && fixed_program q
| Loop p=>fixed_program p
| Call None _ (Some _)=>false
| Call (Some(p,_)) _ h=>fixed_program p && match h with Some(q,_)=>fixed_program q|None=>true end
| Alloc _ | StoreConsts _ _ (Some _) | Install _ _ _ _ _=>false
| _=>true end.
End Qz3e.

Module Qz3f.
Import Base.
Import Qz3e.


Example raw_allocation_free : List.forallb (fun f=>fixed_program (snd f)) RawCalls.rawCalls=true.
Proof. vm_compute. reflexivity. Qed.
End Qz3f.
