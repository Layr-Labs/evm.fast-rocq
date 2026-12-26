From Candidate Require Import ProofBatch0002 ProofBatch0003 ProofBatch0006 ProofBatch0011 ProofBatch0000 ProofBatch0023 ProofBatch0029 ProofBatch0013 ProofBatch0004 ProofBatch0050 ProofBatch0051 ProofBatch0014 ProofBatch0036 ProofBatch0035 ProofBatch0001 ProofBatch0024 ProofBatch0020 ProofBatch0005 ProofBatch0012 ProofBatch0009 ProofBatch0021 ProofBatch0026 ProofBatch0008 ProofBatch0028 ProofBatch0018 ProofBatch0007 ProofBatch0027 ProofBatch0025 ProofBatch0030 ProofBatch0033 ProofBatch0031 ProofBatch0032 ProofBatch0034 ProofBatch0039 ProofBatch0038 ProofBatch0043 ProofBatch0041 ProofBatch0022 ProofBatch0037 ProofBatch0010 ProofBatch0047 ProofBatch0040 ProofBatch0046 ProofBatch0045 ProofBatch0042 ProofBatch0049 ProofBatch0048 ProofBatch0044.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.InitE Require Parameters SourceSemantics.
From InitE.Guest Require Ast.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list.

Module Qzc80.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Definition publication_to_loop:=spine_route block_tx_spine receipt_alloc.
Example array_loop_path:unique_route publication_to_loop block_tx_spine receipt_alloc (Seq tx_loop tx_loop_tail) /\slot_route(strlit "ntx")publication_to_loop receipt_alloc=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma iterations_keep_count {F}(s t:state 64 F) j n:earlier_transactions s t j ->has_word s(strlit "ntx")n ->has_word t(strlit "ntx")n.
Proof.
intro P;induction P;intro Ntx;[exact Ntx|].
pose proof(nested_stride_sound (strlit "ntx") tx_iteration 0 eq_refl (dec_clock prior)n (IHP Ntx)) as Next.
rewrite H0,(proj1 WORD_ADD_0) in Next;exact Next.
Qed.
Lemma active_prefix_ordinal {F}(start init head:state 64 F) j n:mapped start ->
reached Qz1d.entry_call start (Seq tx_loop tx_loop_tail)init ->earlier_transactions init head j ->
has_word init(strlit "ntx")n ->enters_loop tx_guard head=true ->N.of_nat j<w2n n.
Proof.
intros M At Prefix Ntx Guard.
destruct(prefix_rank _ _ _ Prefix (proj2(path_mapped _ _ _ _ M At))) as(_ & Rank);pose proof(transaction_rank_cap init) as Cap;rewrite transaction_capacity_value in Cap.
pose proof(tx_guard_value head _ _ (prefix_ordinal _ _ _ Prefix (reached_first_ordinal _ _ M At)) (iterations_keep_count _ _ _ _ Prefix Ntx)) as G.
unfold enters_loop in Guard;rewrite G in Guard;destruct(Z.ltb_spec(Zs(n2w(N.of_nat j):word 64))(Zs n)) as[L|L];[|discriminate Guard].
unfold Zs in L;rewrite w2n_n2w,N.mod_small in L by(change(dimword 64) with 18446744073709551616;lia).
change(INT_MIN 64) with 9223372036854775808 in L;change(dimword 64) with 18446744073709551616 in L.
assert(Small:(9223372036854775808<=?N.of_nat j)=false) by(apply N.leb_gt;lia).
rewrite Small in L;destruct(9223372036854775808<=?w2n n) in L;lia.
Qed.
Theorem count_publication_origin {F}(start init:state 64 F):mapped start ->
reached Qz1d.entry_call start (Seq tx_loop tx_loop_tail)init ->
exists pub,reached Qz1d.entry_call start receipt_alloc pub /\
follows_route publication_to_loop receipt_alloc pub (Seq tx_loop tx_loop_tail)init /\
FLOOKUP(locals init)(strlit "ntx")=FLOOKUP(locals pub)(strlit "ntx").
Proof.
intros M At;destruct array_loop_path as(Route & Slot).
destruct(recover_route _ _ _ _ start init Route (proj1 M) At) as(pub & Site & Steps).
exists pub;split;[exact Site|split;[exact Steps|exact(lexical_slot _ _ _ _ _ _ _ Route Slot (proj1(path_mapped _ _ _ _ M Site)) Steps)]].
Qed.
End Qzc80.

Module Qzc81.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz29c Qz29b Qza6 Qz5f Qz3 Qz5 Qz17 Qz8c Qza8 Qz29a Qz1 Qzdb Qz7e Qz191 Qz1a2 Qz1c7 Qz131 Qz19b.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz29d Qzc7e Qz4b Qz3a8 Qzc7d Qz4c Qz7f Qz195 Qz46 Qz4d Qz131 Qz2a0 Qz2a5.
Import lemmas.
Lemma allocated_block_frontier {F} (s t:state 64 F) hp fp sp:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(allocate_output,s)=(None,t) ->
FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp) /\
arena_pointers t (heap_next hp(n2w 88)) fp sp /\ordered_arenas (heap_next hp(n2w 88)) fp sp /\
w2n hp+88<=w2n(heap_next hp(n2w 88)).
Proof.
intros M P O E;unfold allocate_output in E;rewrite evaluate_eqn in E;cbn [evaluate_body eval OPT_MMAP] in E.
rewrite (proj1 M) in E;cbn [option.OPTION_BIND] in E;destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as [[r|] z] eqn:B;[destruct r|];try discriminate E.
destruct(negb _);[discriminate E|];destruct(is_valid_value _ _ _ _);[injection E as <-|discriminate E].
destruct(alloc_array_call _ _ _ _ (dec_clock s) z hp fp sp _ (proj1 M) P O L B) as (-> & Room & Ptr & Ok & _).
split;[cbn [set_kvar set_global set_globals set_locals globals];rewrite FLOOKUP_UPDATE;reflexivity|split].
- exact(independent_global_arenas (set_locals(locals s) z) (strlit "bo") (ValWord hp) _ _ _ ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Ptr).
- split;[exact Ok|exact Room].
Qed.
Lemma clearing_block_globals {F} (s t:state 64 F) bo:
code s=guest_table ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
aligned 3 bo ->w2n bo+88<=dimword 64 ->evaluate(clear_output,s)=(None,t) ->globals t=globals s.
Proof.
intros C Ptr A Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & p & ls & sh & ret & mid & Args & Look & Body & _ & ->).
cbn [OPT_MMAP eval] in Args;rewrite Ptr in Args;injection Args as <-.
exact(proj1(clear_word_call s mid 88 bo p ls sh ret ltac:(vm_compute;reflexivity) eq_refl C Look A Room Body)).
Qed.







Import Qzc Qz10 Qzf Qz31 Qz2 Qz1c8 Qz65 Qz6f Qz49.
Import Parameters SourceSemantics.
End Qzc81.

Module Qzc82.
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
Import Qz3c7 ProtectedGlobal Qz3c8 Qz37e.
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
Import Qz62f Qz865 Qz869 Qz1a2 Qz3ad.
Import Qz162 Qz29d Qzc7e Qz1c7 Qzc81 Qz2ff Qz4be Qz4bf Qzc7d Qz4c Qz4d Qz1 Qz7f Qz2a5 Qzdb Qz195 Qza6.
Definition at_receipt_array(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "rcs")&&bool_decide(f=strlit "alloc")|_=>false end.
Definition allocation_route:=[seq_second;seq_second;binding_tail;seq_second].
Example block_array_path:unique_route allocation_route at_receipt_array output_init receipt_alloc.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example output_observer_external:forallb(excluded_entry alloc_output_mark arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example output_observer_init:forallb(excluded_entry alloc_output_mark init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem reached_array_publication_locals {F}(start u:state 64 F):mapped start -> base_addr start=n2w sourceBase ->
checked_live_saved_pairs start ->reached Qz1d.entry_call start receipt_alloc u ->
exists bo array n top,(exists init,reached Qz1d.entry_call start output_init init /\heap_ptr_at init bo) /\has_word u(strlit "txs")array /\has_word u(strlit "ntx")n /\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\
memaddrs u(bo+n2w 24)%w /\gas_cell u bo 24=panSem.Word array /\
w2n bo+88<=w2n array /\w2n array+w2n(array_bytes n)<=w2n top /\heap_ptr_at u top /\w2n top<=w2n heap_limit.
Proof.
intros M B Saved Site.
destruct(recover_route _ _ _ _ start u block_array_path (proj1 M) Site) as(s & Begin & q & a & [= <-] & Ea & q2 & b & [= <-] & Eb & q3 & c & [= <-] & Ec & q4 & d & [= <-] & Ed & _ & <-).
destruct(checked_pair_order _ M B (live_saved_pairs_sound _ (proj1 M) Saved)) as(Stand & Pair).
assert(Arenas:guest_arenas s).
{ refine(paired_source_arena alloc_output_mark start s output_init 0 output_observer_external output_observer_init eq_refl eq_refl _ _ _ M B Stand Pair eq_refl Begin (N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(bo & fp & sp & P & O);pose proof(path_mapped _ _ _ _ M Begin) as Ms.
assert(Alloc:evaluate(allocate_output,s)=(None,a)) by(inversion Ea;subst;assumption).
assert(Clear:evaluate(clear_output,a)=(None,b)) by(inversion Eb;subst;assumption).
destruct(allocated_block_frontier s a bo fp sp Ms P O Alloc) as(Bo & Pa & Oa & Gap).
assert(G:globals b=globals a) by(apply(clearing_block_globals a b bo (proj1(mapped_preserved _ _ _ _ Alloc Ms)) Bo);[exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))|pose proof(w2n_lt(heap_next bo(n2w 88)));lia|exact Clear]).
set(array:=heap_next bo(n2w 88)) in *.
assert(Pb:arena_pointers b array fp sp) by(unfold arena_pointers;rewrite G;exact Pa).
assert(Mb:mapped b) by(exact(mapped_preserved _ _ _ _ Clear (mapped_preserved _ _ _ _ Alloc Ms))).
destruct(installed_binding_edge [seq_second] at_receipt_array _ _ _ _ _ receipt_alloc b c (proj2(proj2 block_array_path)) (proj1 Mb) Ec) as(pc & ls & rt & val & mid & (vs & Args & L & _) & Run & ->).
destruct(count_bytes_read b vs Args) as(n & Ntx & ->);set(top:=heap_next array(array_bytes n)).
rewrite(proj1 Mb) in L;destruct(alloc_array_call _ _ _ _ (dec_clock b) mid array fp sp val (proj1 Mb) Pb Oa L Run) as(-> & Space & Pm & Om & Mem).
assert(Gb:FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo)).
{ rewrite(Qz2a5.preserves_key_sound (strlit "bo") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock b)) mid _ (proj1 Mb) Run);change(globals(set_locals ls(dec_clock b))) with(globals b);rewrite G;exact Bo. }
set(bound:=set_var(strlit "txs")(ValWord array)(set_locals(locals b)mid)) in *.
assert(Wrote:evaluate(tx_store,bound)=(None,d)) by(inversion Ed;subst;assumption).
assert(V:has_word bound(strlit "txs")array) by(unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(stored_word bound d _ (loc "txs") _ array (gas_address_eval bound _ _ 24 Gb) V Wrote) as(D & Value & _).
destruct(store_keeps_bindings _ _ _ _ Wrote) as(Ld & Gd).
exists bo,array,n,top;split;[exists s;exact(conj Begin(proj1 P))|];split;[unfold has_word;rewrite Ld;exact V|];split;[unfold has_word;rewrite Ld;unfold bound;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ntx|].
split;[rewrite Gd;exact Gb|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Wrote));exact D|split;[exact Value|split;[exact Gap|split;[exact Space|split;[unfold heap_ptr_at;rewrite Gd;exact(proj1 Pm)|exact(proj1(proj2 Om))]]]]]].
Qed.
End Qzc82.

Module Qzc83.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b Qz4be.
Import Qz29d Qz384 Qz29f.
Import extra.
Import option.
Import asm.
Import Qz2a0 Qzc81 Qza6 Qz29a Qz131 Qz70 Qz753 Qz2c8 Qz248 Qz511 Qz4d Qz1b.
Lemma environment_block_frontier {F} (s t:state 64 F) hp fp sp:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(env_alloc,s)=(None,t) ->
FLOOKUP(globals t)(strlit "be")=Some(ValWord hp) /\
arena_pointers t (heap_next hp(n2w 120)) fp sp /\ordered_arenas (heap_next hp(n2w 120)) fp sp /\
w2n hp+120<=w2n(heap_next hp(n2w 120)) /\memory t=memory s.
Proof.
intros M P O E;unfold env_alloc in E;rewrite evaluate_eqn in E;cbn [evaluate_body eval OPT_MMAP] in E.
rewrite (proj1 M) in E;cbn [option.OPTION_BIND] in E;destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as [[r|] z] eqn:B;[destruct r|];try discriminate E.
destruct(negb _);[discriminate E|];destruct(is_valid_value _ _ _ _);[injection E as <-|discriminate E].
destruct(alloc_array_call _ _ _ _ (dec_clock s) z hp fp sp _ (proj1 M) P O L B) as (-> & Room & Ptr & Ok & Mem).
split;[cbn [set_kvar set_global set_globals set_locals globals];rewrite FLOOKUP_UPDATE;reflexivity|split].
- exact(independent_global_arenas (set_locals(locals s) z) (strlit "be") (ValWord hp) _ _ _ ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Ptr).
- split;[exact Ok|split;[exact Room|exact Mem]].
Qed.

Definition environment_stores:=match setup_after_alloc with Seq _ q=>q|_=>panLang.Skip end.
Definition clear_environment:prog 64:=panLang.Call(Some(None,None))(strlit "memzero")[Var Global(strlit "be");panLang.Const(n2w 120)].
Definition earlier_environment_words(p:prog 64):=forall F(s t:state 64 F) be,mapped s ->
FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->w2n be+120<dimword 64 ->evaluate(p,s)=(None,t) ->
globals t=globals s /\forall a,w2n a+8<=w2n be ->memory t a=memory s a.
Lemma environment_store_words off e:off<120 ->earlier_environment_words(panLang.Store(be_address off)e).
Proof. intros K F s t be M B Fit Run;split;[exact(proj2(store_keeps_bindings _ _ _ _ Run))|].
intros a Low;apply(store_above s t (be_address off) e (be+n2w off)%w (w2n be) M (eval_be_address s be off B));[rewrite frame_slot_offset by lia;lia|exact Run|lia]. Qed.
Lemma environment_seq_words p q:earlier_environment_words p ->earlier_environment_words q ->earlier_environment_words(Seq p q).
Proof. intros P Q F s t be M B Fit Run;destruct(seq_done _ _ _ _ Run) as(u & X & Y).
destruct(P F s u be M B Fit X) as(G & W);destruct(Q F u t be (mapped_preserved _ _ _ _ X M) ltac:(rewrite G;exact B) Fit Y) as(G' & W').
split;[congruence|intros a Low;rewrite W',W by exact Low;reflexivity]. Qed.
Definition environment_prefix:=before_mark(before_call "execute_block")environment_stores.
Lemma environment_prefix_words:earlier_environment_words environment_prefix.
Proof. repeat first[apply environment_seq_words|apply environment_store_words;lia|solve[intros F s t be M B Fit E;change(evaluate(panLang.Skip,s)=(None,t)) in E;rewrite evaluate_eqn in E;injection E as <-;auto]]. Qed.
Theorem before_execute_words {F}(s t:state 64 F) be fp sp:mapped s ->arena_pointers s be fp sp ->ordered_arenas be fp sp ->
evaluate(before_mark(before_call "execute_block")environment_setup,s)=(None,t) ->
forall a,w2n a+8<=w2n be ->memory t a=memory s a.
Proof.
intros M P O Run a Low.
change(evaluate(Seq panLang.Skip(Seq env_alloc(Seq clear_environment environment_prefix)),s)=(None,t)) in Run.
destruct(seq_done _ _ _ _ Run) as(i & S & R);rewrite evaluate_eqn in S;injection S as <-.
destruct(seq_done _ _ _ _ R) as(b & Alloc & Rest).
destruct(seq_done _ _ _ _ Rest) as(c & Clear & Writes).
destruct(environment_block_frontier s b be fp sp M P O Alloc) as(B & _ & _ & Fit & Mem).
assert(Mb:=mapped_preserved _ _ _ _ Alloc M).
destruct(ordinary_call_exit _ _ _ _ _ Clear Logic.I) as(vs & pc & ls & sh & val & mid & Args & Look & Body & _ & ->).
cbn [OPT_MMAP eval] in Args;rewrite B in Args;injection Args as <-.
destruct(clear_word_call b mid 120 be pc ls sh val ltac:(vm_compute;reflexivity) eq_refl (proj1 Mb) Look (proj1(proj2(proj2(proj2(proj2(proj2 O)))))) ltac:(pose proof(w2n_lt(heap_next be(n2w 120)));lia) Body) as(G & W).
destruct(environment_prefix_words F (set_locals(locals b)mid)t be (mapped_preserved _ _ _ _ Clear Mb) ltac:(change(FLOOKUP(globals mid)(strlit "be")=Some(ValWord be));rewrite G;exact B) ltac:(pose proof(w2n_lt(heap_next be(n2w 120)));lia) Writes) as(_ & Win).
rewrite Win by exact Low;change(memory mid a=memory s a);rewrite W,Mem;[reflexivity|left;lia].
Qed.
End Qzc83.

Module Qzc84.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import extra.
Import Qz31f Qz320 Qz2f4 Qz1c7 Qzc7b Qz34f Qz195.
Import Qz2a0 Qzc82 Qz4be Qzc7e.
Definition execute_body_mark:=path_mark [declaration_tail;declaration_tail](path_mark allocation_route at_receipt_array).
Definition execute_name(f:mlstring):=bool_decide(f=strlit "execute_block").
Definition other_execute_call(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>execute_name f &&negb(bool_decide(p=exec_call))|_=>false end.
Example execute_entry_origins:
forallb(declaration_origin execute_body_mark execute_name)(functions guestAst)=true /\
forallb(excluded_entry (disallowed_parent execute_body_mark no_origin)(fun _=>true))(functions guestAst)=true /\
forallb(excluded_entry other_execute_call(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;repeat split;try reflexivity;match goal with |-context[?d (?left = ?right)] => let P := constr:(left = right) in destruct (d P);[reflexivity|congruence] end. Qed.
Lemma only_execute_call p args:calls_here p (strlit "execute_block") args ->
other_execute_call p=false ->p=exec_call /\args=[loc "si";loc "hdr"].
Proof.
destruct p;cbn [calls_here];try contradiction;intros [-> <-] Check;
unfold other_execute_call,execute_name in Check;change(bool_decide(strlit "execute_block"=strlit "execute_block")) with true in Check;rewrite Bool.andb_true_l in Check;
apply Bool.negb_false_iff in Check;apply bool_decide_spec in Check;first [discriminate Check|split;[exact Check|injection Check;auto]].
Qed.
End Qzc84.

Module Qzc85.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b Qz4be.
Import Qz29d Qz384 Qz29f.
Example count_read_path:unique_route [declaration_tail;declaration_tail] (path_mark allocation_route at_receipt_array) block_body output_init /\
slot_route(strlit "ntx")[seq_second;binding_tail;seq_second](Seq clear_output output_tail)=true.
Proof. split.
- vm_compute;repeat split;reflexivity.
- reflexivity.
Qed.
End Qzc85.

Module Qzc86.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b Qz4be.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Definition execute_mark(p:prog 64):=match p with panLang.Call _ f _=>bool_decide(f=strlit "execute_block")|_=>false end.
Definition execute_suffix:=Seq exec_call exec_tail.
Definition to_execute:=spine_route(before_call "execute_block")environment_setup.
Definition after_alloc_to_execute:=spine_route(before_call "execute_block")setup_after_alloc.
Example execute_from_setup:
unique_route [seq_first] execute_mark execute_suffix exec_call /\
unique_route to_execute (before_call "execute_block") environment_setup execute_suffix /\
spine_check to_execute (before_call "execute_block")(before_call "execute_block")environment_setup=true /\
slot_route(strlit "si")after_alloc_to_execute setup_after_alloc=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qzc86.

Module Qzc87.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b Qz4be.












Lemma active_loop_edges {F}(start head:state 64 F):reached Qz1d.entry_call start tx_loop head ->
enters_loop tx_guard head=true ->reached Qz1d.entry_call start tx_iteration (dec_clock head) /\
forall u,evaluate(tx_iteration,dec_clock head)=(None,u) ->reached Qz1d.entry_call start tx_loop u.
Proof.
intros Site G;unfold enters_loop in G;destruct(eval head tx_guard) as [[[w]| | ]|] eqn:E;try discriminate G.
apply Bool.andb_true_iff in G as(Nz & Tick);apply Bool.negb_true_iff in Nz,Tick;apply N.eqb_neq in Tick.
assert(W:w<>n2w 0) by(intro Eq;subst;discriminate Nz).
split;[eapply reached_child;[exact Site|eapply while_body_run;eassumption]|intros u Run;eapply reached_child;[exact Site|eapply while_next_run;[exact E|exact W|exact Tick|exact Run|now left]]].
Qed.
End Qzc87.

Module Qzc88.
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
Import Qz62f Qz865 Qz869 Qz1a2 Qz3ad.
Import Qz3a6.
Definition decoder_entry_observer(p:prog 64):=match p with Dec k _ _ (Dec r _ _ _) =>bool_decide(k=strlit "tx") && bool_decide(r=strlit "rc")|_=>false end.
Example decoder_entry_external:forallb(excluded_entry decoder_entry_observer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_entry_after_entry:forallb(excluded_entry decoder_entry_observer init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem decoder_entry_arenas {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
checked_live_saved_pairs start ->reached Qz1d.entry_call start tx_decoder_body u ->guest_arenas u.
Proof.
intros M B Saved Site;destruct(checked_pair_order _ M B (live_saved_pairs_sound _ (proj1 M) Saved)) as(Standalone & Pairs).
refine(paired_source_arena decoder_entry_observer start u tx_decoder_body 0 decoder_entry_external decoder_entry_after_entry eq_refl eq_refl _ _ _ M B Standalone Pairs eq_refl Site (N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Qzc88.

Module Qzc89.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz39b Qz3a1.
Lemma before_tx_offset (tx a:word 64) d:
w2n tx+400<=dimword 64 ->w2n a+8<=w2n tx ->d<400 ->a<>(tx+n2w d)%w.
Proof. intros Fit Low Small Eq;subst a;rewrite frame_slot_offset in Low by lia;lia. Qed.

Lemma installed_access_frame {F} (s t:state 64 F) tx hp fp sp:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "tx")tx ->
w2n tx+400<=w2n hp ->evaluate(access_binding,s)=(None,t) ->
forall a,w2n a+8<=w2n tx ->memory t a=memory s a.
Proof.
intros M P O Tx Fit E a Low.
destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & ret & mid & last & _ & L & Call & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "decode_access_list")=Some([(strlit "p",One);(strlit "len",One)],(access_decoder,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L) as ->.
destruct(decoded_access_frame (set_locals ls(dec_clock s)) mid _ hp fp sp M P O Call) as (Frame & p & n & ws & -> & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Tb:has_word bound(strlit "tx")tx) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
assert(Pair:FLOOKUP(locals bound)(strlit "acc")=Some(panSem.RStruct[ValWord p;ValWord n])) by (unfold bound;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(install_access_result _ _ _ _ _ Tb Pair Body) as (_ & _ & _ & Clean).
change(memory last a=memory s a);rewrite(Clean a);try (apply before_tx_offset;[pose proof(w2n_lt hp);lia|exact Low|lia]).
apply(Frame (word_points_to a(memory s a)));[intros b ->;lia|reflexivity].
Qed.
End Qzc89.

Module Qzc8a.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz4b Qz63 Qz194 Qz390 Qz2a5 Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f.
Import Qz18f Qz17e Qz15f Qz14f Qza4 Qz3d ProtectedGlobal Qz3e Qz1 Qz31.
Definition blob_row:=list_decoder_body guestFn_decode_blob_hashes.
Definition blob_count:exp 64:=RField 1(loc "lst").
Definition blob_loop:=While(Cmp asm.Lower(loc "i")blob_count)blob_row.
Lemma blob_row_frame {F} (s t:state 64 F) buf i a:
code s=guest_table ->has_word s(strlit "buf")buf ->has_word s(strlit "i")i ->
w2n buf+32*w2n i+32<=dimword 64 ->w2n a+8<=w2n buf ->
evaluate(blob_row,s)=(None,t) -> globals t=globals s /\memory t a=memory s a.
Proof.
intros C Buf Idx Room Below E;destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & mid & last & _ & L & Call & Body & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C fixed_bytes_lookup L) as ->.
pose proof(fixed_bytes_frame (set_locals ls(dec_clock s)) _ _ C Call) as Data.
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st) in * end.
destruct(seq_done _ _ _ _ Body) as (u & Copy & Advance);destruct(assignment_state _ _ _ _ Advance) as (x & _ & ->).
assert(B:has_word start(strlit "buf")buf) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf).
assert(I:has_word start(strlit "i")i) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Idx).
assert(Cs:code start=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call) C).
assert(Addr:w2n(indexed_word buf i 32)=w2n buf+32*w2n i).
{ unfold indexed_word,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 32:word 64)) with 32;rewrite (N.mod_small(w2n i*32)) by lia;rewrite N.mod_small by lia;lia. }
pose proof(Qz15f.copy_call_range start u (indexed_address(strlit "buf")(strlit "i")32) (loc "h") (Const(n2w 32))
(indexed_word buf i 32) 32 Cs (indexed_eval _ _ _ _ _ _ B I) eq_refl ltac:(vm_compute;reflexivity) ltac:(rewrite Addr;lia) Copy) as [_ Clean].
lazymatch type of Copy with evaluate(?pr,_)=_=>pose proof(Qz93.globals_check_sound _ copy_globals_env pr eq_refl start u _ Cs Copy) as G end.
split;[exact(eq_trans G (f_equal snd Data))|exact(eq_trans(Clean a ltac:(left;rewrite Addr;lia)) (f_equal(fun mg=>fst mg a)Data))].
Qed.

Lemma blob_loop_frame {F} (s t:state 64 F) buf i count a:
code s=guest_table ->has_word s(strlit "buf")buf ->has_word s(strlit "i")i ->
eval s blob_count=Some(ValWord count) ->w2n buf+32*w2n count<=dimword 64 ->
w2n a+8<=w2n buf ->evaluate(blob_loop,s)=(None,t) ->globals t=globals s /\ memory t a=memory s a.
Proof.
remember(clock s) as fuel;revert s t i Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t i -> C Buf I Count Room Below E;unfold blob_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body loc eval] in E;rewrite I in E;fold(eval s blob_count) in E;rewrite Count in E.
cbn [ValWord asm.word_cmp] in E;rewrite word_lo_w2n in E;destruct(N.ltb_spec(w2n i)(w2n count)) as [Lt|Ge];[|injection E as <-;auto].
destruct(clock s=?0) eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock;rewrite fix_clock_evaluate in E.
destruct(evaluate(blob_row,dec_clock s)) as [[res|] u] eqn:Step.
{ pose proof(ordinary_or_raise_sound blob_row eq_refl _ _ _ Step) as Flow;destruct res;contradiction || discriminate E. }
destruct(blob_row_frame (dec_clock s) u buf i a C Buf I ltac:(lia) Below Step) as [G Mem].
pose proof(nested_stride_sound (strlit "i") blob_row 1 eq_refl (dec_clock s) i I) as Next;rewrite Step in Next.
assert(Bu:has_word u(strlit "buf")buf) by (unfold has_word;rewrite(Qz3e.framed_sound (strlit "buf") blob_row eq_refl _ _ _ Step Logic.I);exact Buf).
assert(Cu:eval u blob_count=Some(ValWord count)).
{ change(eval (dec_clock s) blob_count=Some(ValWord count)) in Count;cbn [blob_count loc eval] in Count|-*.
rewrite(Qz3e.framed_sound (strlit "lst") blob_row eq_refl _ _ _ Step Logic.I);exact Count. }
pose proof(evaluate_clock _ _ _ _ Step) as Used;cbn [clock set_clock dec_clock] in Used.
destruct(IH(clock u) ltac:(lia) u t _ eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Step) C) Bu Next Cu Room Below E) as [G' Mem'].
exact(conj(eq_trans G' G)(eq_trans Mem' Mem)).
Qed.

Definition blob_return:prog 64:=panLang.Return(panLang.RStruct[loc "buf";blob_count]).
Theorem blob_decoder_frame {F} (s t:state 64 F) ret hp fp sp a:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->w2n a+8<=w2n hp ->
evaluate(function_body guestFn_decode_blob_hashes,s)=(Some(panSem.Return ret),t) ->
exists p count next,ret=panSem.RStruct[ValWord p;ValWord count] /\w2n hp<=w2n p /\
w2n p+32*w2n count<=w2n next /\arena_pointers t next fp sp /\ordered_arenas next fp sp /\memory t a=memory s a.
Proof.
intros M P0 O0 Low E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & slices & mid & last & A & L & Call & Body & ->).
assert(Fn:FLOOKUP guest_table slices_name=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L) as ->.
destruct(bounded_slices_frame (set_locals ls(dec_clock s)) mid _ _ _ _ M P0 O0 Call) as (n & -> & Bnd & Start & At & Ord & (_ & _ & SlicesLow) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(C:code bound=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as (args & pc' & ls' & sh & array & allocated & last' & Args & Look & Alloc & Tail & ->).
change(OPT_MMAP(eval bound)[Panop Mul[blob_count;Const(n2w 32)]]=Some args) in Args;cbn [OPT_MMAP eval] in Args;destruct(eval bound blob_count) as [[[count]| |]|] eqn:Cnt;try discriminate Args;injection Args as <-.
assert(Eq:eval bound blob_count=Some(ValWord n)) by (unfold bound,blob_count,loc;cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Cnt in Eq;injection Eq as <-.
rewrite C in Look;set(p:=heap_next hp(n2w(w2n count*16))) in *.
destruct(alloc_array_call _ _ _ _ (dec_clock bound) allocated p fp sp array C At Ord Look Alloc) as (-> & Room & Ptr & Ok & AllocMem).
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (v & end_ & [= <-] & B & ->).
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st) in * end.
change(evaluate(Seq blob_loop blob_return,entry)=(Some(panSem.Return ret),end_)) in B.
assert(No:@return_spec F (fun _=>False) blob_loop) by (intros st fin val Q;exact(ordinary_or_raise_sound blob_loop eq_refl _ _ _ Q)).
destruct(seq_return_after blob_loop blob_return entry end_ ret No B) as (finish & Loop & Done).
assert(P:has_word entry(strlit "buf")p) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I:has_word entry(strlit "i")(n2w 0)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).

assert(MapB:mapped bound) by exact(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Call M).
assert(Map:mapped entry) by exact(mapped_preserved _ (set_locals ls'(dec_clock bound)) _ _ Alloc MapB).
assert(Ne:eval entry blob_count=Some(ValWord count)) by (unfold blob_count,loc in *;unfold entry;cbn [eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt).
assert(Pf:has_word finish(strlit "buf")p) by (unfold has_word;rewrite(Qz3e.framed_sound (strlit "buf") blob_loop eq_refl _ _ _ Loop Logic.I);exact P).
assert(Nf:eval finish blob_count=Some(ValWord count)).
{ unfold blob_count,loc in *;cbn [eval] in Cnt |- *;rewrite(Qz3e.framed_sound (strlit "lst") blob_loop eq_refl _ _ _ Loop Logic.I);unfold entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt. }
pose proof(returned_expression _ _ _ _ Done) as V;cbn [blob_return eval OPT_MMAP loc] in V;fold(eval finish blob_count) in V;rewrite Pf,Nf in V;injection V as <-.
assert(Size:w2n(count*n2w 32)%w=w2n count*32).
{ unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n count*32<18446744073709551616);change(w2n count<=1944059872) in Bnd;lia. }
rewrite Size in Room.
pose proof(w2n_lt (heap_next p(count*n2w 32)%w)) as Max.
destruct(blob_loop_frame entry finish p (n2w 0) count a (proj1 Map) P I Ne ltac:(lia) ltac:(lia) Loop) as (G & Stable).
assert(Mem:memory_globals end_=memory_globals finish).
{ rewrite evaluate_eqn in Done;cbn [blob_return evaluate_body] in Done;destruct(eval finish _) in Done;[|discriminate Done];destruct(_ <=? _) in Done;[injection Done as _ <-;reflexivity|discriminate Done]. }
exists p,count,(heap_next p(count*n2w 32)%w);split;[reflexivity|split;[lia|split;[lia|split;[|split;[exact Ok|]]]]].
- change(arena_pointers end_ (heap_next p(count*n2w 32)%w) fp sp);unfold arena_pointers;rewrite(f_equal snd Mem : globals end_=globals finish),G;exact Ptr.
- change(memory end_ a=memory s a);rewrite(f_equal fst Mem:memory end_=memory finish),Stable.
change(memory allocated a=memory s a);rewrite AllocMem;apply SlicesLow;lia.
Qed.
End Qzc8a.

Module Qzc8b.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f.
Theorem nonzero_access_arm {F} (s t:state 64 F) hp fp sp tx tag:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "tx")tx ->
has_word s(strlit "t")tag ->tag<>n2w 0 ->w2n tx+400<=w2n hp ->evaluate(optional_access,s)=(None,t) ->
installed_table t tx hp fp sp.
Proof.
intros M P O Tx Tag Nonzero Before E;unfold optional_access in E;rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite Tag in E.
cbn [ValWord asm.word_cmp] in E;rewrite (bool_decide_eq_false_2 _ Nonzero) in E.
change(evaluate(access_list_arm,s)=(None,t)) in E.
destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & ret & mid & last & _ & L & Call & Body & ->).
rewrite(proj1 M) in L.
assert(Pre:Qz97.framed (set_locals ls(dec_clock s)) (set_locals ls(dec_clock s)) hp fp sp) by
(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(list_item_frame _ _ _ _ L _ _ _ _ _ _ _ Pre Call) as (_ & _ & Pm & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Tb:has_word bound(strlit "tx")tx) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
exact(access_binding_table bound last _ _ _ _ (mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Call M) Pm O Tb Before Body).
Qed.





Import Qz3a1 Qz3e.
Lemma other_tag_skips {F} (s:state 64 F) tag value arm:
has_word s(strlit "t")tag ->tag<>value ->
evaluate(If (Cmp asm.Equal(Var Local(strlit "t"))(Const value)) arm Skip,s)=(None,s).
Proof.
intros T Other;rewrite evaluate_eqn;cbn [evaluate_body eval];rewrite T;cbn [ValWord asm.word_cmp].
rewrite (bool_decide_eq_false_2 _ Other);change(evaluate(Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity.
Qed.
End Qzc8b.

Module Qzc8c.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz4b Qz63 Qz194 Qz390 Qz2a5 Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c.
Import Qz39f.
Import Qz18f Qz17e Qz15f Qz14f Qza4 Qz3d ProtectedGlobal Qz3e Qz1 Qz31.
Import Qzc8a Qz3a1 Qz39e Qz2b7.
Definition blob_fields:prog 64:=Seq(Store(tx_slot 256)(RField 0(loc "bh")))
(Seq(Store(tx_slot 264)(RField 1(loc "bh")))(Assign Local(strlit "k")(increment(strlit "k")(n2w 2)))).
Lemma blob_fields_frame {F} (s t:state 64 F) tx p n a:
has_word s(strlit "tx")tx ->FLOOKUP(locals s)(strlit "bh")=Some(panSem.RStruct[ValWord p;ValWord n]) ->
a<>(tx+n2w 256)%w ->a<>(tx+n2w 264)%w ->evaluate(blob_fields,s)=(None,t) ->
globals t=globals s /\memory t a=memory s a.
Proof.
intros Tx Pair N1 N2 E;destruct(seq_done _ _ _ _ E) as (u & A & Tail);destruct(seq_done _ _ _ _ Tail) as (v & B & End).
destruct(assignment_state _ _ _ _ End) as (x & _ & ->).
destruct(store_keeps_bindings _ _ _ _ A) as (Lu & Gu);destruct(store_keeps_bindings _ _ _ _ B) as (_ & Gv).
assert(V:eval s (RField 0(loc "bh"))=Some(ValWord p)) by (cbn [eval loc];rewrite Pair;reflexivity).
assert(Tu:has_word u(strlit "tx")tx) by (unfold has_word;rewrite Lu;exact Tx).
assert(W:eval u (RField 1(loc "bh"))=Some(ValWord n)) by (cbn [eval loc];rewrite Lu,Pair;reflexivity).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Tx) V A) as (_ & _ & Af).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Tu) W B) as (_ & _ & Bf).
exact(conj(eq_trans Gv Gu)(eq_trans(Bf a N2)(Af a N1))).
Qed.
Theorem blob_arm_preserves {F} (s t:state 64 F) cell tx:
mapped s ->has_word s(strlit "tx")tx ->has_word s(strlit "t")(n2w 3) ->
(forall d,224<=d<=264 ->cell<>(tx+n2w d)%w) -> evaluate(blob_arm,s)=(None,t) ->
protected_transition s t cell.
Proof.
intros M Tx Tag Outside E hp fp sp Ptr O Low.
change(evaluate(If(Cmp asm.Equal(loc "t")(Const(n2w 3)))(match blob_arm with If _ a _=>a|_=>Skip end) Skip,s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body eval loc] in E;rewrite Tag in E.
change(evaluate(match blob_arm with If _ a _=>a|_=>Skip end,s)=(None,t)) in E.
destruct(seq_done _ _ _ _ E) as (a & Scalar & Tail).
destruct(seq_done _ _ _ _ Tail) as (b & Put & Rest).
destruct(signature_value _ _ _ _ (proj1 M) Tx Scalar) as (Ta & MG & val & V & Len).
assert(Tb:has_word b(strlit "tx")tx) by (unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Put));exact Ta).
assert(Gb:globals b=globals s) by exact(eq_trans(proj2(store_keeps_bindings _ _ _ _ Put))(f_equal snd MG)).
assert(Mb:mapped b) by exact(mapped_preserved _ _ _ _ Put (mapped_preserved _ _ _ _ Scalar M)).
assert(CleanB:memory b cell=memory s cell).
{ change(evaluate(signature_write 224,a)=(None,b)) in Put;unfold signature_write,tx_slot in Put;rewrite evaluate_eqn in Put;cbn [evaluate_body] in Put;rewrite(increment_eval _ _ _ _ Ta),V in Put.
cbn [ValWord] in Put;destruct(mem_stores (tx+n2w 224)%w (flatten val) (memaddrs a) (memory a)) as [m|] eqn:Write;[injection Put as <-|discriminate Put].
cbn [set_memory memory];rewrite(misses_words_sound _ _ _ _ _ _ (outside_words_miss tx 224 (flatten val) cell ltac:(rewrite Len;intros;apply Outside;lia)) Write);exact(f_equal(fun mg=>fst mg cell) MG). }
destruct(normal_bind _ _ _ _ _ _ _ Rest) as (vs & pc & ls & rt & val' & mid & last & _ & L & Call & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(bl:=st) in * end.
assert(Mbl:mapped bl) by exact(mapped_preserved _ (set_locals ls(dec_clock b)) _ _ Call Mb).
assert(Pb:arena_pointers b hp fp sp) by (unfold arena_pointers;rewrite Gb;exact Ptr).
rewrite(proj1 Mb) in L;destruct(protected_callee (strlit "tx_list_item") _ _ _ _ (set_locals ls(dec_clock b)) mid _ cell ltac:(unfold prefix_callee;apply bool_decide_spec;auto) L Mb Call hp fp sp Pb O Low)
as (q & Pq & Oq & Grow & CleanL).
destruct(normal_bind _ _ _ _ _ _ _ Body) as (args & fn & ls' & sh & pair & z & u & _ & Look & Decode & Writes & ->).
assert(Fn:FLOOKUP guest_table(strlit "decode_blob_hashes")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_decode_blob_hashes,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mbl) Fn Look) as ->.
destruct(blob_decoder_frame (set_locals ls'(dec_clock bl)) z pair q fp sp cell Mbl Pq Oq ltac:(lia) Decode)
as (p & n & next & -> & Mid & End & Pz & Oz & CleanD).
lazymatch type of Writes with evaluate(_,?st)=_=>set(bh:=st) in * end.
assert(TxH:has_word bh(strlit "tx")tx) by (unfold bh,bl,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(Pair:FLOOKUP(locals bh)(strlit "bh")=Some(panSem.RStruct[ValWord p;ValWord n])) by (unfold bh;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(blob_fields_frame bh u tx p n cell TxH Pair (Outside 256 ltac:(lia))(Outside 264 ltac:(lia)) Writes) as [Gu Cu].
exists next;split;[change(arena_pointers u next fp sp);unfold arena_pointers;rewrite Gu;exact Pz|split;[exact Oz|split;[lia|]]].
exact(eq_trans Cu(eq_trans CleanD(eq_trans CleanL CleanB))).
Qed.

Import Qzc8b.
Lemma installed_after_blob {F} (s t:state 64 F) tx hp fp sp:
mapped s ->has_word s(strlit "tx")tx ->has_word s(strlit "t")(n2w 3) ->w2n tx+400<=w2n hp ->
installed_table s tx hp fp sp ->evaluate(blob_arm,s)=(None,t) ->installed_table t tx hp fp sp.
Proof.
intros M Tx Tag Before (p & n & ws & B & Nn & Len & Size & Stored & next & Ptr & Ord & Start & Region) E.
assert(Preserve:forall cell,w2n cell+8<=w2n next ->(forall d,224<=d<=264 ->cell<>(tx+n2w d)%w) ->
exists q,arena_pointers t q fp sp /\ordered_arenas q fp sp /\w2n next<=w2n q /\memory t cell=memory s cell).
{ intros cell Low Outside;exact(blob_arm_preserves s t cell tx M Tx Tag Outside E next fp sp Ptr Ord Low). }
assert(Field:forall k,k<224 ->exists q,arena_pointers t q fp sp /\ordered_arenas q fp sp /\w2n next<=w2n q /\gas_cell t tx k=gas_cell s tx k).
{ intros k K;apply Preserve.
- rewrite frame_slot_offset by (pose proof(w2n_lt hp);lia);lia.
- intros d Hd Eq;apply(proj1(offset_equal tx k d ltac:(change(k<18446744073709551616);lia) ltac:(change(d<18446744073709551616);lia))) in Eq;lia. }
destruct(Field 208 ltac:(lia)) as (q & Q & Ok & Grow & F1);destruct(Field 216 ltac:(lia)) as (_ & _ & _ & _ & F2).
exists p,n,ws;split;[congruence|split;[congruence|split;[exact Len|split;[exact Size|split]]]].
- apply(transport_widths(memory s));[exact Stored|intros j J].
assert(Id:w2n(n2w j:word 64)=j) by (rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt n);lia).
pose proof(Region(n2w j) ltac:(rewrite Id;lia)) as (Lo & Hi).
assert(Ne:forall d,224<=d<=264 ->row_field p(n2w j)<>(tx+n2w d)%w) by (intros d D Eq;rewrite Eq in Lo;rewrite frame_slot_offset in Lo by (pose proof(w2n_lt hp);lia);lia).
destruct(Preserve _ Hi Ne) as (_ & _ & _ & _ & Clean);exact Clean.
- exists q;split;[exact Q|split;[exact Ok|split;[lia|intros j J;specialize(Region j J);lia]]].
Qed.
End Qzc8c.

Module Qzc8d.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz4b Qz63 Qz194 Qz390 Qz2a5 Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c.
Import Qz39f.
Import Qz18f Qz17e Qz15f Qz14f Qza4 Qz3d ProtectedGlobal Qz3e Qz1 Qz31.
Import Qzc8a Qz3a1 Qz39e Qz2b7.
Import Qzc8c Qzc8b.
Definition located_widths {F} (s:state 64 F) tx:=exists p n ws,
gas_cell s tx 208=panSem.Word p /\gas_cell s tx 216=panSem.Word n /\
list.LENGTH ws=w2n n /\slots ws<=92274688 /\stored_widths(memory s)p 0 ws /\table_heap_location s tx p n /\
(forall j,w2n j<w2n n ->w2n tx+400<=w2n(row_field p j)).


Lemma same_located_widths {F} (s t:state 64 F) tx:memory_globals t=memory_globals s ->
located_widths s tx ->located_widths t tx.
Proof. intro MG;unfold located_widths,table_heap_location,arena_pointers,gas_cell;
rewrite(f_equal fst MG:memory t=memory s),(f_equal snd MG:globals t=globals s);auto. Qed.

Lemma typed_exit_located {F} (pre post last:state 64 F) ret hp fp sp tx tag:
mapped pre ->arena_pointers pre hp fp sp ->ordered_arenas hp fp sp ->
has_word pre(strlit "tx")tx ->has_word pre(strlit "t")tag ->tag<>n2w 0 ->w2n tx+400<=w2n hp ->
evaluate(optional_access,pre)=(None,post) ->evaluate(after_access,post)=(Some(panSem.Return ret),last) ->
ret=ValWord tx /\located_widths last tx.
Proof.
intros M P O Tx Tag Typed Size Arm Run.
pose proof(nonzero_access_arm _ _ _ _ _ _ _ M P O Tx Tag Typed Size Arm) as Table.
pose proof(mapped_preserved _ _ _ _ Arm M) as Mp.
assert(Tp:has_word post(strlit "tx")tx) by (unfold has_word;rewrite(Qz3e.framed_sound (strlit "tx") optional_access eq_refl _ _ _ Arm Logic.I);exact Tx).
assert(Tagp:has_word post(strlit "t")tag) by (unfold has_word;rewrite(Qz3e.framed_sound (strlit "t") optional_access eq_refl _ _ _ Arm Logic.I);exact Tag).
rewrite following_access in Run;destruct(returning_sequence blob_arm _ _ _ _ eq_refl Run) as (b & Blob & Tail).
assert(Tb:has_word b(strlit "tx")tx) by (unfold has_word;rewrite(Qz3e.framed_sound (strlit "tx") blob_arm eq_refl _ _ _ Blob Logic.I);exact Tp).
assert(Tagb:has_word b(strlit "t")tag) by (unfold has_word;rewrite(Qz3e.framed_sound (strlit "t") blob_arm eq_refl _ _ _ Blob Logic.I);exact Tagp).
assert(B:installed_table b tx hp fp sp).
{ destruct(classical_dec(tag=n2w 3)) as [->|Other];[exact(installed_after_blob _ _ _ _ _ _ Mp Tp Tagp Size Table Blob)|].
assert(SkipB:evaluate(blob_arm,post)=(None,post)) by (apply(other_tag_skips post tag (n2w 3));assumption);rewrite SkipB in Blob;injection Blob as <-;exact Table. }
destruct(returning_sequence tagged_arm _ _ _ _ eq_refl Tail) as (z & Auth & Done).
assert(Tz:has_word z(strlit "tx")tx) by (unfold has_word;rewrite(Qz3e.framed_sound (strlit "tx") tagged_arm eq_refl _ _ _ Auth Logic.I);exact Tb).
pose proof(mapped_preserved _ _ _ _ Blob Mp) as Mb.
assert(Z:installed_table z tx hp fp sp).
{ destruct(classical_dec(tag=n2w 4)) as [->|Other];[exact(authorized_table _ _ _ _ _ _ Mb Tb Tagb Size B Auth)|].
assert(SkipA:evaluate(tagged_arm,b)=(None,b)) by (apply(other_tag_skips b tag (n2w 4));assumption);rewrite SkipA in Auth;injection Auth as <-;exact B. }
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Auth)(proj1 Mb)) as Cz.
destruct(signed_access_table z last tx hp fp sp ret Cz Tz Size Z Done) as (Val & _ & p & n & ws & Base & Count & Len & Bound & Stored).
destruct Z as (p0 & n0 & ws0 & P0 & N0 & _ & _ & _ & next & Ptr & Ord & Start & Region).
assert(Field:forall k,k<288 ->gas_cell last tx k=gas_cell z tx k).
{ intros k K;eapply(proj2(signature_record_outside z last tx ret (tx+n2w k)%w _ Cz Tz Done)).
Unshelve. intros d D Eq;apply(proj1(offset_equal tx k d ltac:(change(k<18446744073709551616);lia) ltac:(change(d<18446744073709551616);lia))) in Eq;lia. }
rewrite(Field 208 ltac:(lia)),P0 in Base;injection Base as <-.
rewrite(Field 216 ltac:(lia)),N0 in Count;injection Count as <-.
split;[exact Val|exists p0,n0,ws;split;[rewrite Field by lia;exact P0|split;[rewrite Field by lia;exact N0|split;[exact Len|split;[exact Bound|split;[exact Stored|]]]]]].
split;[|intros j J;specialize(Region j J);lia].
exists next,fp,sp;split;[unfold arena_pointers;rewrite(signature_globals _ _ _ _ Cz Tz Done);exact Ptr|split;[exact Ord|split;[lia|intros;apply Region;assumption]]].
Qed.
End Qzc8d.

Module Qzc8e.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz4b Qz63 Qz194 Qz390 Qz2a5 Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c.
Import Qz39f.
Import Qz18f Qz17e Qz15f Qz14f Qza4 Qz3d ProtectedGlobal Qz3e Qz1 Qz31.
Import Qzc8a Qz3a1 Qz39e Qz2b7.
Import Qzc8c Qzc8b Qzc8d Qz3a6.
Lemma access_dispatch_word {F} (s t:state 64 F):
evaluate(optional_access,s)=(None,t) ->exists tag,has_word s(strlit "t")tag.
Proof.
unfold optional_access;rewrite evaluate_eqn;cbn [evaluate_body eval];destruct(FLOOKUP(locals s)(strlit "t")) as [[[w]| |]|] eqn:T;try discriminate.
intros _;exists w;exact T.
Qed.
End Qzc8e.

Module Qzc8f.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz4b8.
Import Qzb2 Qz71 Qz2c8 Qz29a Qz29c Qz70 Qzca Qz3e.
Import alignment.
Definition tx_region_step {F} (pr:prog 64):=forall(s t:state 64 F) tx hp fp sp,
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s tx_key tx ->aligned 3 tx ->w2n tx+400<=w2n hp ->
evaluate(pr,s)=(None,t) ->arena_pointers t hp fp sp /\
forall a,w2n a+8<=w2n tx ->memory t a=memory s a.
Lemma region_read {F} p:read_only no_reads p=true ->@tx_region_step F p.
Proof.
intros Q s t tx hp fp sp M P O T A Room E;pose proof(read_only_sound _ (@no_reads_sound F) _ Q _ _ _ (proj1 M) E) as Same.
unfold arena_pointers;rewrite(f_equal snd Same:globals t=globals s),(f_equal fst Same:memory t=memory s);auto.
Qed.
Lemma region_store {F} off e:off<400 ->
@tx_region_step F (Store(Op asm.Add[Var Local tx_key;Const(n2w off)])e).
Proof.
intros Off s t tx hp fp sp M P O T A Room E;split;[unfold arena_pointers;rewrite(proj2(store_keeps_bindings _ _ _ _ E));exact P|].
intros a Low;eapply(store_above s t _ _ (tx+n2w off)%w (w2n tx) M (increment_eval _ _ _ _ T));[rewrite frame_slot_offset by (pose proof(w2n_lt hp);lia);lia|exact E|lia].
Qed.
Lemma region_clear {F}:@tx_region_step F (Call(Some(None,None))(strlit "memzero")[Var Local tx_key;Const(n2w 400)]).
Proof.
intros s t tx hp fp sp M P O T A Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & val & mid & Args & L & Run & _ & ->).
cbn [OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
destruct(clear_word_call s mid 400 tx pc ls sh val ltac:(vm_compute;reflexivity) eq_refl (proj1 M) L A ltac:(pose proof(w2n_lt hp);lia) Run) as (G & Cells).
split;[change(arena_pointers mid hp fp sp);unfold arena_pointers;rewrite G;exact P|].
intros a Low;apply Cells;left;lia.
Qed.
Lemma region_seq {F} p q:Qz3e.framed tx_key p=true ->
@tx_region_step F p ->@tx_region_step F q ->@tx_region_step F (Seq p q).
Proof.
intros K L R s t tx hp fp sp M P O T A Room E;destruct(seq_done _ _ _ _ E) as (u & Part & End).
destruct(L _ _ _ _ _ _ M P O T A Room Part) as (Pu & Cu).
assert(Tu:has_word u tx_key tx) by (unfold has_word;rewrite(framed_sound _ _ K _ _ _ Part Logic.I);exact T).
destruct(R _ _ _ _ _ _ (mapped_preserved _ _ _ _ Part M) Pu O Tu A Room End) as (Pt & Ct).
split;[exact Pt|intros a Low;rewrite(Ct a Low);apply Cu;exact Low].
Qed.
Lemma region_decl {F} key sh e p:key<>tx_key ->@tx_region_step F p ->@tx_region_step F(Dec key sh e p).
Proof.
intros Ne IH s t tx hp fp sp M P O T A Room E;destruct(normal_decl _ _ _ _ _ _ E) as (v & u & _ & Run & ->).
apply(IH (set_var key v s) u tx hp fp sp M P O);[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact T|exact A|exact Room|exact Run].
Qed.
Lemma region_if {F} e p q:@tx_region_step F p ->@tx_region_step F q ->@tx_region_step F(If e p q).
Proof.
intros L R s t tx hp fp sp M P O T A Room E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e) as [[[w]| |]|];try discriminate E;destruct(negb _);[apply(L _ _ _ _ _ _ M P O T A Room E)|apply(R _ _ _ _ _ _ M P O T A Room E)].
Qed.
Lemma region_framed_call {F} key f args:@frame_call F f ->
@tx_region_step F(Call(Some(Some(Local,key),None)) f args).
Proof.
intros Pure s t tx hp fp sp M P O T A Room E;destruct(assignment_call _ _ _ _ _ E) as (vs & pc & ls & sh & val & mid & _ & L & Run & ->);rewrite(proj1 M) in L.
set(entry:=set_locals ls(dec_clock s)) in *.
assert(Pre:Qz97.framed entry entry hp fp sp) by (split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Pure _ _ _ _ L entry entry mid hp fp sp val Pre Run) as (_ & _ & Q & (_ & _ & Below) & _).
split;[exact Q|intros a Low;apply Below;destruct O as (_ & H & H' & _);lia].
Qed.

Theorem checked_transaction_header {F}:@tx_region_step F (before_mark(binding_name "lst") after_tx_alloc).
Proof.
cbv [after_tx_alloc binding_continuation transaction_alloc prefix_target binding_name rlp_decoder function_body guestFn_decode_transaction_rlp body before_mark].
repeat first [apply region_read;reflexivity|apply region_store;vm_compute;reflexivity|apply region_clear|
apply region_seq;[reflexivity| |]|apply region_if|apply region_decl;[discriminate|]|apply region_framed_call;exact(@full_framed F)].
Qed.

Lemma field_read_frame {F} f args body rt:
FLOOKUP guest_table f=Some(args,(body,rt)) ->
(forall(s t:state 64 F) v,code s=guest_table ->evaluate(body,s)=(Some(panSem.Return v),t) ->memory_globals t=memory_globals s) ->
@frame_call F f.
Proof.
intros Fn Pure vs pc ls sh L orig s t hp fp sp v (M & O & P & Low & High) E.
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
destruct(evaluate_invariants _ _ _ _ E) as (Dom & _ & Be & _).
pose proof(Pure _ _ _ (proj1 M) E) as Same;unfold memory_globals in Same;injection Same as Mem G.
split;[exact(mapped_preserved _ _ _ _ E M)|split;[exact O|split;[unfold arena_pointers;rewrite G;exact P|split]]].
- apply(region_chain _ s _ _ Low);repeat split;try assumption;intros;rewrite Mem;reflexivity.
- intros a H;rewrite Mem;exact(High a H).
Qed.
Import Qz39d.
Lemma scalar_value_frame {F}:@frame_call F(strlit "tx_scalar_u256").
Proof. eapply(field_read_frame _ [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (function_body guestFn_tx_scalar_u256)(Comb[One;One;One;One]));[vm_compute;reflexivity|exact signature_scalar_preserves]. Qed.
Lemma scalar_word_frame {F}:@frame_call F(strlit "tx_scalar_word").
Proof.
assert(S:@frame_call F(strlit "tx_scalar_item")).
{ eapply(field_read_frame _ [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (function_body guestFn_tx_scalar_item)(Comb[One;One]));[vm_compute;reflexivity|exact scalar_decoder_preserves]. }
apply(frame_entry _ [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One);(strlit "envcode",One)] (function_body guestFn_tx_scalar_word) One);[vm_compute;reflexivity|].
unfold function_body;cbn [guestFn_tx_scalar_word body];rlp_frame_effect S.
Qed.
Lemma to_item_frame {F}:@frame_call F(strlit "tx_to_item").
Proof.
apply(frame_entry _ [(strlit "arr",One);(strlit "i",One)] (function_body guestFn_tx_to_item) One);[vm_compute;reflexivity|].
unfold function_body;cbn [guestFn_tx_to_item body];rlp_frame_effect (@item_framed F).
Qed.
Lemma bytes_item_frame {F}:@frame_call F(strlit "tx_bytes_item").
Proof.
apply(frame_entry _ [(strlit "arr",One);(strlit "i",One)] (function_body guestFn_tx_bytes_item) (Comb[One;One]));[vm_compute;reflexivity|].
unfold function_body;cbn [guestFn_tx_bytes_item body];rlp_frame_effect (@item_framed F).
Qed.
Lemma region_bind {F} key shape f args q:key<>tx_key ->@frame_call F f ->@tx_region_step F q ->
@tx_region_step F(DecCall key shape f args q).
Proof.
intros Ne Callee IH s t tx hp fp sp M P O T A Room E.
destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & mid & last & _ & L & Call & Body & ->);rewrite(proj1 M) in L.
set(entry:=set_locals ls(dec_clock s)) in *.
assert(Pre:Qz97.framed entry entry hp fp sp) by (split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Callee _ _ _ _ L entry entry mid hp fp sp val Pre Call) as (Mm & _ & Q & (_ & _ & Below) & _).
set(bound:=set_var key val(set_locals(locals s)mid)) in *.
assert(Tb:has_word bound tx_key tx) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact T).
destruct(IH bound last tx hp fp sp Mm Q O Tb A Room Body) as (Pt & Clean).
split;[exact Pt|intros a Low;change(memory last a=memory s a);rewrite(Clean a Low);apply Below;destruct O as (_ & H & H' & _);lia].
Qed.
Theorem checked_transaction_fields {F}:@tx_region_step F (before_mark mark_access after_slices).
Proof.
cbv [after_slices slices_binding after_tx_alloc binding_continuation transaction_alloc prefix_target binding_name mark_access rlp_decoder function_body guestFn_decode_transaction_rlp body before_mark].
repeat first [apply region_read;reflexivity|apply region_store;vm_compute;reflexivity|
apply region_seq;[reflexivity| |]|apply region_if|apply region_decl;[discriminate|]|
apply region_framed_call;first [exact(@scalar_word_frame F)|exact(@scalar_value_frame F)|exact(@fixed_item_frame F)|exact(@to_item_frame F)]|
apply region_bind;[discriminate|exact(@bytes_item_frame F)|]].
Qed.
End Qzc8f.

Module Qzc90.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz4b8.
Import Qzb2 Qz71 Qz2c8 Qz29a Qz29c Qz70 Qzca Qz3e.
Import alignment.
Import Qzc8f Qz39b.
Lemma region_at_mark {F} mark q (u:state 64 F) p s tx hp fp sp:
caller_path mark q u p s ->@tx_region_step F(before_mark mark p) ->
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s tx_key tx ->aligned 3 tx ->w2n tx+400<=w2n hp ->
arena_pointers u hp fp sp /\forall a,w2n a+8<=w2n tx ->memory u a=memory s a.
Proof.
intros Path Check M P O Tx A Room;destruct(before_mark_state _ _ _ _ _ Path) as (t & E & Mg).
destruct(Check _ _ _ _ _ _ M P O Tx A Room E) as (Pt & Cells).
unfold arena_pointers in *;rewrite <-(f_equal snd Mg:globals t=globals u),<-(f_equal fst Mg:memory t=memory u);auto.
Qed.
Theorem rlp_fields_frame {F} (s t:state 64 F) tx fp sp ret:
mapped s ->arena_pointers s tx fp sp ->ordered_arenas tx fp sp ->
evaluate(rlp_decoder,s)=(Some(panSem.Return ret),t) ->
exists pre last hp,reached rlp_decoder s (Seq optional_access after_access) pre /\
evaluate(Seq optional_access after_access,pre)=(Some(panSem.Return ret),last) /\
memory_globals t=memory_globals last /\has_word pre tx_key tx /\arena_pointers pre hp fp sp /\
ordered_arenas hp fp sp /\w2n tx+400<=w2n hp /\
forall frame,owned_below frame tx ->holds frame(memory s) ->holds frame(memory pre).
Proof.
intros M P O E.
destruct(checked_prefix_path _ _ _ _ tx_alloc_path _ _ _ _ _ (reached_root _ s) E) as (a & z & Path1 & R1 & _ & Bind1).
destruct(before_mark_state _ _ _ _ _ Path1) as (at_alloc & Cut & MG).
assert(Pure:read_only no_reads(before_mark(binding_name "tx")rlp_decoder)=true) by reflexivity.
pose proof(eq_trans(eq_sym MG)(read_only_sound _ (@no_reads_sound F) _ Pure _ _ _ (proj1 M) Cut)) as Ma0.
assert(Ma:mapped a) by (split;[rewrite(reached_code _ _ _ _ R1);apply M|rewrite(reached_domain _ _ _ _ R1);apply M]).
assert(Pa:arena_pointers a tx fp sp) by (unfold arena_pointers;rewrite(f_equal snd Ma0:globals a=globals s);exact P).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ R1 Bind1) as (vs & pc & ls & rt & v & allocated & z1 & Args & L & _ & Alloc & R2 & Tail).
cbn [OPT_MMAP eval] in Args;injection Args as <-;rewrite(proj1 Ma) in L.
destruct(alloc_array_call _ _ _ _ (dec_clock a) allocated tx fp sp v (proj1 Ma) Pa O L Alloc) as (-> & Room & P1 & O1 & AllocMem).
change(w2n tx+400<=w2n(heap_next tx(n2w 400))) in Room.
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 O)))))) as Align.
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st) in * end.
assert(M1:mapped first) by exact(mapped_preserved _ (set_locals ls(dec_clock a)) _ _ Alloc Ma).
assert(T1:has_word first tx_key tx) by (unfold first,has_word,tx_key;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(checked_prefix_path _ _ _ _ slices_decoder_path _ _ _ _ _ R2 Tail) as (b & z2 & Path2 & Rb & Slots & Bind2).
destruct(region_at_mark _ _ _ _ _ _ _ _ _ Path2 checked_transaction_header M1 P1 O1 T1 Align Room) as (Pb & Low1).
assert(Tb:has_word b tx_key tx) by (unfold has_word,tx_key;rewrite(Slots _ (or_introl eq_refl));exact T1).
assert(Mb:mapped b) by (split;[rewrite(reached_code _ _ _ _ Rb);apply M|rewrite(reached_domain _ _ _ _ Rb);apply M]).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ Rb Bind2) as (args & fn & params & sh & out & mid & z3 & SliceArgs & Look & _ & Slices & R3 & Body).
assert(Fn:FLOOKUP guest_table slices_name=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mb) Fn Look) as ->.
destruct(bounded_slices_frame (set_locals params(dec_clock b)) mid _ _ _ out Mb Pb O1 Slices) as (n & -> & _ & SliceRoom & P2 & O2 & (_ & _ & Low2) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(second:=st) in * end.
assert(M2:mapped second) by exact(mapped_preserved _ (set_locals params(dec_clock b)) _ _ Slices Mb).
assert(T2:has_word second tx_key tx) by (unfold second,has_word,tx_key;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
destruct(checked_prefix_path _ _ _ _ after_slices_path _ _ _ _ _ R3 Body) as (pre & last & Path3 & R & Slots3 & End).
destruct(region_at_mark _ _ _ _ _ _ _ _ _ Path3 checked_transaction_fields M2 P2 O2 T2 Align ltac:(lia)) as (P3 & Low3).
assert(Tp:has_word pre tx_key tx) by (unfold has_word,tx_key;rewrite(Slots3 _ (or_introl eq_refl));exact T2).
exists pre,last,(heap_next (heap_next tx(n2w 400))(n2w(w2n n*16)));split;[exact R|split;[exact End|split]].
- destruct(caller_path_exit_memory _ _ _ _ _ Path1 _ _ Bind1) as (end1 & End1 & Mem1);rewrite E in End1;injection End1 as <-.
destruct(caller_path_exit_memory _ _ _ _ _ Path2 _ _ Bind2) as (end2 & End2 & Mem2);rewrite Tail in End2;injection End2 as <-.
destruct(caller_path_exit_memory _ _ _ _ _ Path3 _ _ End) as (end3 & End3 & Mem3);rewrite Body in End3;injection End3 as <-.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind1) as (vs' & pc' & ls' & rt' & v' & mid' & z' & A' & L' & Call' & Tail' & ->).
cbn [OPT_MMAP eval] in A';injection A' as <-;rewrite(proj1 Ma),L in L';injection L' as <- <- <-;rewrite Alloc in Call';injection Call' as <- <-;fold first in Tail';rewrite Tail in Tail';injection Tail' as <-.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind2) as (args' & fn' & params' & rt' & v' & mid' & z' & A' & L' & Call' & Tail' & ->).
rewrite SliceArgs in A';injection A' as <-.
assert(fn'=function_body guestFn_rlp_list_to_slices) by congruence;assert(params'=params) by congruence;subst fn' params';rewrite Slices in Call';injection Call' as <- <-;fold second in Tail';rewrite Body in Tail';injection Tail' as <-.
exact(eq_trans Mem1(eq_trans Mem2 Mem3)).
- split;[exact Tp|split;[exact P3|split;[exact O2|split;[lia|]]]].
intros frame Fitted;apply(frame_below frame tx);[|exact Fitted];intros addr Low.
rewrite(Low3 addr Low);change(memory mid addr=memory s addr);rewrite(Low2 addr ltac:(lia)).
change(memory b addr=memory s addr);rewrite(Low1 addr Low);change(memory allocated addr=memory s addr).
rewrite AllocMem;exact(f_equal(fun mg=>fst mg addr)Ma0).
Qed.
End Qzc90.

Module Qzc91.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz39b Qz3a1.
Import Qzc89 Qzc8c Qzc8b Qzc8e Qzc90.
Lemma nonzero_access_frame {F} (s t:state 64 F) hp fp sp tx tag:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "tx")tx ->
has_word s(strlit "t")tag ->tag<>n2w 0 ->w2n tx+400<=w2n hp ->evaluate(optional_access,s)=(None,t) ->
forall a,w2n a+8<=w2n tx ->memory t a=memory s a.
Proof.
intros M P O Tx Tag Nz Fit E a Low;unfold optional_access in E;rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite Tag in E.
cbn [ValWord asm.word_cmp] in E;rewrite (bool_decide_eq_false_2 _ Nz) in E.
change(evaluate(access_list_arm,s)=(None,t)) in E.
destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & ret & mid & last & _ & L & Call & Body & ->).
rewrite(proj1 M) in L.
assert(Pre:Qz97.framed (set_locals ls(dec_clock s)) (set_locals ls(dec_clock s)) hp fp sp) by
(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(list_item_frame _ _ _ _ L _ _ _ _ _ _ _ Pre Call) as (_ & _ & Pm & (_ & _ & Below) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Tb:has_word bound(strlit "tx")tx) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
change(memory last a=memory s a);rewrite(installed_access_frame bound last _ _ _ _ (mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Call M) Pm O Tb Fit Body a Low).
apply Below;destruct O as (_ & H & H' & _);lia.
Qed.

Theorem decoder_suffix_cell {F} (s t:state 64 F) tx hp fp sp ret a:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "tx")tx ->
w2n tx+400<=w2n hp ->w2n a+8<=w2n tx ->
evaluate(Seq optional_access after_access,s)=(Some(panSem.Return ret),t) ->
exists final,arena_pointers t final fp sp /\ordered_arenas final fp sp /\w2n hp<=w2n final /\memory t a=memory s a.
Proof.
intros M P O Tx Fit Low E;destruct(returning_sequence optional_access after_access s t ret eq_refl E) as(post & Arm & End).
destruct(access_dispatch_word _ _ Arm) as(tag & Tag).
assert(Pass:exists next,arena_pointers post next fp sp /\ordered_arenas next fp sp /\w2n hp<=w2n next /\memory post a=memory s a).
{ destruct(classical_dec(tag=n2w 0)) as[->|Nz].
- unfold optional_access in Arm;rewrite evaluate_eqn in Arm;cbn [evaluate_body eval] in Arm;rewrite Tag in Arm.
change(evaluate(Skip,s)=(None,post)) in Arm;rewrite evaluate_eqn in Arm;injection Arm as <-;exists hp;split;[assumption|split;[assumption|split;reflexivity]].
- destruct(nonzero_access_arm _ _ _ _ _ _ _ M P O Tx Tag Nz Fit Arm) as(p & n & ws & _ & _ & _ & _ & _ & next & Ptr & Ord & Start & _).
exists next;split;[exact Ptr|split;[exact Ord|split;[lia|exact(nonzero_access_frame _ _ _ _ _ _ _ M P O Tx Tag Nz Fit Arm a Low)]]]. }
destruct Pass as(next & Ptr & Ord & Grow & A).
assert(Away:forall d,d<400 ->a<>(tx+n2w d)%w) by(intros;apply before_tx_offset;[pose proof(w2n_lt hp);lia|exact Low|assumption]).
assert(Mp:=mapped_preserved _ _ _ _ Arm M).
assert(Tp:has_word post(strlit "tx")tx) by(unfold has_word;rewrite(Qz3e.framed_sound (strlit "tx") optional_access eq_refl _ _ _ Arm Logic.I);exact Tx).
assert(Tagp:has_word post(strlit "t")tag) by(unfold has_word;rewrite(Qz3e.framed_sound (strlit "t") optional_access eq_refl _ _ _ Arm Logic.I);exact Tag).
rewrite following_access in End;destruct(returning_sequence blob_arm _ post t ret eq_refl End) as(b & Blob & Tail).
assert(B:exists q,arena_pointers b q fp sp /\ordered_arenas q fp sp /\w2n next<=w2n q /\memory b a=memory post a).
{ destruct(classical_dec(tag=n2w 3)) as[->|Other].
- exact(blob_arm_preserves _ _ _ _ Mp Tp Tagp ltac:(intros;apply Away;lia) Blob next fp sp Ptr Ord ltac:(lia)).
- change(evaluate(If(Cmp asm.Equal(loc "t")(Const(n2w 3)))(match blob_arm with If _ arm _=>arm|_=>Skip end) Skip,post)=(None,b)) in Blob;rewrite(other_tag_skips post tag (n2w 3) _ Tagp Other) in Blob;injection Blob as <-;exists next;split;[assumption|split;[assumption|split;reflexivity]]. }
destruct B as(q & Q & Ok & Gq & MemB).
assert(Tb:has_word b(strlit "tx")tx) by(unfold has_word;rewrite(Qz3e.framed_sound (strlit "tx") blob_arm eq_refl _ _ _ Blob Logic.I);exact Tp).
assert(Tagb:has_word b(strlit "t")tag) by(unfold has_word;rewrite(Qz3e.framed_sound (strlit "t") blob_arm eq_refl _ _ _ Blob Logic.I);exact Tagp).
destruct(returning_sequence tagged_arm signature_fields b t ret eq_refl Tail) as(u & Auth & Sig).
assert(U:exists final,arena_pointers u final fp sp /\ordered_arenas final fp sp /\w2n q<=w2n final /\memory u a=memory b a).
{ destruct(classical_dec(tag=n2w 4)) as[->|Other].
- exact(authorizations_preserve_cell _ _ _ _ (mapped_preserved _ _ _ _ Blob Mp) Tb Tagb (Away 272 ltac:(lia)) (Away 280 ltac:(lia)) Auth q fp sp Q Ok ltac:(lia)).
- unfold tagged_arm,tag_test in Auth;rewrite(other_tag_skips b tag (n2w 4) _ Tagb Other) in Auth;injection Auth as <-;exists q;split;[assumption|split;[assumption|split;reflexivity]]. }
assert(Tu:has_word u(strlit "tx")tx) by(unfold has_word;rewrite(Qz3e.framed_sound (strlit "tx") tagged_arm eq_refl _ _ _ Auth Logic.I);exact Tb).
assert(Mu:=mapped_preserved _ _ _ _ Auth (mapped_preserved _ _ _ _ Blob Mp)).
destruct U as(final & Pf & Ofn & Growth & U);exists final;split;[unfold arena_pointers;rewrite(signature_globals _ _ _ _ (proj1 Mu) Tu Sig);exact Pf|split;[exact Ofn|split;[lia|]]].
rewrite(proj2(signature_record_outside _ _ _ _ a ltac:(intros;apply Away;lia) (proj1 Mu) Tu Sig)),U,MemB,A;reflexivity.
Qed.
End Qzc91.

Module Qzc92.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b Qz4be.
Import Qzc87 Qzc88 Qzc91 Qzc90 Qz39f Qz399 Qz97 ProtectedGlobal Qz2a5 Qz3e Qz17.
Import Qz3c Qz1c7 Qzc Qz10 Qz1a3.


Local Lemma normal_entry_checks {F} key sh f args tail (s t:state 64 F) vs body ls rt val z:
evaluate(DecCall key sh f args tail,s)=(None,t) ->extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
Qz7e.entry_call s f args body ls rt /\shape_of val=sh /\shape_of val=rt.
Proof.
intros E Args L D;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Args,L in E.
destruct(clock s=?0) eqn:T;[discriminate E|];rewrite fix_clock_evaluate,D in E.
destruct(_ && _)%bool eqn:B;[|discriminate E];apply Bool.andb_true_iff in B as(X & Y);apply bool_decide_spec in X,Y.
split;[exists vs;split;[exact Args|split;[exact L|now apply N.eqb_neq]]|exact(conj X Y)].
Qed.
End Qzc92.

Module Qzc93.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b Qz4be.
Import Qzc87 Qzc88 Qzc91 Qzc90 Qz39f Qz399 Qz97 ProtectedGlobal Qz2a5 Qz3e Qz17.
Theorem decoder_prior_word {F}(s t:state 64 F) tx fp sp ret a:
mapped s ->arena_pointers s tx fp sp ->ordered_arenas tx fp sp ->w2n a+8<=w2n tx ->
evaluate(tx_decoder_body,s)=(Some(panSem.Return ret),t) ->
exists final,arena_pointers t final fp sp /\ordered_arenas final fp sp /\w2n tx+400<=w2n final /\memory t a=memory s a.
Proof.
intros Ms P O Low Run.
destruct(transaction_decoder_call_frame _ _ _ Ms Run) as(entry & finish & Call & Me & Mi & Mo).
assert(Pe:arena_pointers entry tx fp sp) by(unfold arena_pointers;rewrite(f_equal snd Mi:globals entry=globals s);exact P).
destruct(rlp_fields_frame _ _ _ _ _ _ Me Pe O Call) as(pre & last & hp & At & Tail & Mg & Tx & Pp & Op & Fit & Frame).
pose proof(path_mapped _ _ _ _ Me At) as Mp.
destruct(decoder_suffix_cell _ _ _ _ _ _ _ a Mp Pp Op Tx Fit Low Tail) as(final & Pf & Ofn & Grow & Clean).
assert(Head:holds(word_points_to a(memory s a))(memory pre)).
{ apply Frame;[intros addr ->;exact Low|exact(f_equal(fun x=>fst x a) Mi)]. }
exists final;split;[unfold arena_pointers;rewrite(f_equal snd Mo:globals t=globals finish),(f_equal snd Mg:globals finish=globals last);exact Pf|].
split;[exact Ofn|split;[lia|rewrite(f_equal fst Mo:memory t=memory finish),(f_equal fst Mg:memory finish=memory last),Clean;exact Head]].
Qed.
End Qzc93.

Module Qzc94.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz39b Qz3a1.
Import Qzc89 Qzc8c Qzc8b Qzc8e Qzc90.
Import Qzc93 Qz3a6 Qz71 Qz52.
Definition prior_heap {F}(orig s:state 64 F)(floor fp sp:word 64):=mapped s /\
exists hp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\w2n floor<=w2n hp /\
forall a,w2n a+8<=w2n floor ->memory s a=memory orig a.
Definition prefix_program {F}(p:prog 64):=forall (orig s t:state 64 F) floor fp sp r,
prior_heap orig s floor fp sp ->evaluate(p,s)=(r,t) ->successful r ->prior_heap orig t floor fp sp.
Definition prefix_call {F} f:=forall (vs:list(panSem.v 64)) p ls rt,lookup_code guest_table f vs=Some(p,(ls,rt)) ->
forall (orig s t:state 64 F) floor fp sp ret,prior_heap orig s floor fp sp ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->prior_heap orig t floor fp sp.
Lemma prefix_read {F} p:@preserves_data F p ->@prefix_program F p.
Proof.
intros Read orig s t floor fp sp r (M & hp & P & O & G & Cells) E _.
pose proof(Read _ _ _ (proj1 M) E) as Mg;split;[exact(mapped_preserved _ _ _ _ E M)|exists hp].
split;[unfold arena_pointers;rewrite(f_equal snd Mg:globals t=globals s);exact P|].
split;[exact O|split;[exact G|intros a Low;rewrite(f_equal fst Mg:memory t=memory s);apply Cells,Low]].
Qed.
Lemma prefix_seq {F} p q : @prefix_program F p -> @prefix_program F q -> @prefix_program F (Seq p q).
Proof.
intros P Q orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p,s)) as [o u] eqn:A;destruct o;[injection E as <- <-;exact (P _ _ _ _ _ _ _ Pre A ok)|exact (Q _ _ _ _ _ _ _ (P _ _ _ _ _ _ _ Pre A Logic.I) E ok)].
Qed.
Lemma prefix_dec {F} key shape e p : @prefix_program F p -> @prefix_program F (Dec key shape e p).
Proof.
intros P orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s e) as [v|];[|injection E as <- <-;contradiction];destruct (bool_decide _);[|injection E as <- <-;contradiction].
destruct (evaluate(p,_)) as [o u] eqn:A;injection E as <- <-.
match type of A with evaluate(_,?st)=_=>exact (P orig st u hp fp cap o Pre A ok) end.
Qed.
Lemma prefix_bind_read {F} key shape fn args p :
@prefix_call F fn -> @prefix_program F p -> @prefix_program F (DecCall key shape fn args p).
Proof.
intros Read P orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|];[|injection E as <- <-;contradiction].
rewrite (proj1 (proj1 Pre)) in E;destruct (lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|injection E as <- <-;contradiction].
destruct (clock s=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[res|] z] eqn:B;[destruct res|];try solve [injection E as <- <-;contradiction].
destruct (_ && _)%bool;[|injection E as <- <-;contradiction];destruct (evaluate(p,_)) as [o u] eqn:A;injection E as <- <-.
pose proof (Read _ _ _ _ L orig (set_locals ls (dec_clock s)) z hp fp cap _ Pre B) as Post.
match type of A with evaluate(_,?st)=_=>exact (P orig st u hp fp cap o Post A ok) end.
Qed.
Lemma prefix_while {F} g p : @prefix_program F p -> @prefix_program F (While g p).
Proof.
intros P orig s;remember (clock s) as fuel;revert s Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]|fs|n fs]|];try solve [injection E as <- <-;contradiction].
destruct (negb _);[|injection E as <- <-;exact Pre].
destruct (clock s=?0) eqn:Z;[injection E as <- <-;contradiction|apply N.eqb_neq in Z];rewrite fix_clock_evaluate in E.
destruct (evaluate(p,dec_clock s)) as [o u] eqn:A;pose proof (evaluate_clock _ _ _ _ A) as spent;cbn [clock dec_clock set_clock] in spent.
destruct o as [res|];[destruct res|];try solve [injection E as <- <-;contradiction].
all: first [injection E as <- <-;exact (P orig (dec_clock s) u hp fp cap _ Pre A Logic.I)|apply (IH (clock u) ltac:(lia) u eq_refl t hp fp cap r (P orig (dec_clock s) u hp fp cap _ Pre A Logic.I) E ok)].
Qed.
Lemma decoder_prefix_call {F}:@prefix_call F (strlit "decode_transaction").
Proof.
intros vs p ls rt L orig s t floor fp sp ret (M & hp & P & O & G & Cells) D.
assert(Fn:FLOOKUP guest_table(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(tx_decoder_body,One))) by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 M) Fn ltac:(rewrite(proj1 M);exact L)) as ->.
assert(Z:w2n(n2w 0:word 64)+8<=w2n hp) by(destruct O as(Low & _);change sourceBase with 2701131776 in Low;change(8<=w2n hp);lia).
destruct(decoder_prior_word s t hp fp sp ret (n2w 0) M P O Z D) as(final & Pf & Ofn & Grow & _).
split;[exact(mapped_preserved _ _ _ _ D M)|exists final;split;[exact Pf|split;[exact Ofn|split;[lia|]]]].
intros a Low;destruct(decoder_prior_word s t hp fp sp ret a M P O ltac:(lia) D) as(_ & _ & _ & _ & W);rewrite W;apply Cells,Low.
Qed.
Definition version_read_env:=grant(strlit "tx_is_blob")(grant(strlit "memeq")no_reads).
Lemma version_read_sound {F}:@read_env F version_read_env.
Proof.
assert(M:@preserves_call F (strlit "memeq")) by(eapply(read_only_entry no_reads (strlit "memeq") [(strlit "a",One);(strlit "b",One);(strlit "n",One)] (function_body guestFn_memeq) One);[vm_compute;reflexivity|apply no_reads_sound|reflexivity]).
assert(B:@preserves_call F (strlit "tx_is_blob")) by(eapply(read_only_entry no_reads (strlit "tx_is_blob") [(strlit "tx",One)] (function_body guestFn_tx_is_blob) One);[vm_compute;reflexivity|apply no_reads_sound|reflexivity]).
exact(grant_sound _ _ (grant_sound _ _ no_reads_sound M) B).
Qed.
Theorem versioned_prefix {F}:@prefix_program F (function_body guestFn_is_valid_versioned_hashes).
Proof.
do 7 apply prefix_dec;apply prefix_seq.
- apply prefix_while,prefix_bind_read;[apply decoder_prefix_call|apply prefix_read,(read_only_sound version_read_env version_read_sound);vm_compute;reflexivity].
- apply prefix_read,(read_only_sound no_reads no_reads_sound);reflexivity.
Qed.
End Qzc94.

Module Qzc95.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qzc94 Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Definition input_count_layout {F}(s:state 64 F)(si:word 64):=exists hp fp sp pl,
arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\w2n si+8<=w2n hp /\memory s si=panSem.Word pl /\
w2n(pl+n2w 40)%w+8<=w2n hp /\payload_count_at(memory s)pl 40.




Definition vvh_site:=match find_binding(strlit "vvh")attempt_body with Some b=>b|_=>panLang.Skip end.
Definition env_after_header_mark(p:prog 64):=match p with Seq panLang.Skip (Seq(panLang.Call(Some(Some(Global,k),None)) f _) _)=>bool_decide(k=strlit "be") &&bool_decide(f=strlit "alloc")|_=>false end.
Definition vvh_to_header:=[binding_tail;seq_second;seq_second;seq_second].
Definition vvh_cont:=match vvh_site with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example count_validation_path:
unique_route [seq_second] env_after_header_mark validation_site environment_setup /\
unique_route vvh_to_header (before_call "validate_header") vvh_site validation_site /\
slot_route(strlit "si")vvh_to_header vvh_site=true /\
spine_check [seq_second;seq_second;seq_second](before_call "validate_header")(before_call "validate_header")vvh_cont=true /\
read_only no_reads (before_mark(before_call "validate_header")vvh_cont)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qzc95.

Module Qzc96.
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
Import Qz5 Qz3 Qz1 Qz195 Qz17 Qz3ac Qz3b5 Qz3b1 Qza4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import Qz38c Qz602 Qz600 Qz603 Qz3b4 Qz3ad Qz3a1 Qz7e Qz1c8 Qz19b Qz46 Qz131 Qz1b.
Import Qz604 Qz3b3 Qz605 Qz4b Qz3e.
Import Qz606 Qz5ff Qz5fe Qz287 Qz3ae Qz3c Qz60 Qz18 Qz140 Qz63.
Import Qz607.
Import Qz608 Qz3b6 Qz3a9 Qza5 Qz8c Qz49 Qz396 Qz2a0 Qz14f Qz19 Qz51.
Import Qz1c7 Qz194 Qz609.
Import Qz3b0 Qz3da Qz29f Qz60a.
Import Qza0d Qza0f Qz393 Qz162 Qza6 Qz2f9.
Import alignment.
Import Qz1a2 Qza10 Qz3fa Qz6a3 Qz400 Qz3fc Qz748 Qz39b Qz1ad Qz50e Qz50f Qz7.
Import Qza13 ProtectedGlobal Qz2a5 Qz5f Qz7f Qz3 Qz3e Qz8c.
Example header_frame_keys key:List.In key [strlit "frame_mem_ptr";strlit "scratch_ptr";strlit "keccak_st";strlit "keccak_pad"] ->
call_global_check key (preserves_key key 12)(function_body guestFn_header_hash)=true.
Proof. intros[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. Qed.
Theorem hash_header_call_frame {F}(s t:state 64 F) hdr dst hp fp sp st pad frontier out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
keccak_scratch_layout s st pad frontier ->eval s dst=Some(ValWord out) ->w2n out+32<=dimword 64 ->
evaluate(discard "header_hash"[hdr;dst],s)=(None,t) ->
arena_pointers t hp fp sp /\keccak_scratch_layout t st pad frontier /\
forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n out ->memory t a=memory s a.
Proof.
intros M Ptr O Scratch Dest Ro Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & rt & ret & mid & Args & Look & Call & _ & ->).
cbn [OPT_MMAP] in Args;destruct(eval s hdr) as[v|] in Args;[|discriminate Args];rewrite Dest in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "header_hash")=Some([(strlit "h",One);(strlit "out",One)],(function_body guestFn_header_hash,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(Out:has_word entry(strlit "out")out) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(returning_header_hash entry mid hp st pad frontier out ret M (proj1 Ptr) (proj1(proj2 O)) Scratch Out Ro Call) as(Hp & Frame).
assert(Keys:forall key,List.In key[strlit "frame_mem_ptr";strlit "scratch_ptr";strlit "keccak_st";strlit "keccak_pad"] ->FLOOKUP(globals mid)key=FLOOKUP(globals s)key)
by(intros key K;exact(full_globals_sound key _ (@preserves_key_sound F key 12) _ (header_frame_keys key K) entry mid _ (proj1 M) Call)).
destruct Ptr as(_ & Fp & Sp);destruct Scratch as(St & Pad & As & Ap & Gap & Room).
split;[split;[exact Hp|change(globals(set_locals(locals s)mid)) with(globals mid);rewrite !Keys by(simpl;auto);auto]|split].
- unfold keccak_scratch_layout;change(globals(set_locals(locals s)mid)) with(globals mid);rewrite !Keys by(simpl;auto);auto 8.
- intros a Above Low OutLow;apply(Frame(word_points_to a(memory s a)));[intros b ->;exact Low| |reflexivity].
unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn [cells word_points_to];repeat split;intros b ->;lia.
Qed.
End Qzc96.

Module Qzc97.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9e2 Qz46b Qz996 Qz9e3 Qz9b5.
Example block_pointer_after_init:
forallb(Qz2f5.entry_ok(strlit "bs")after_init_name)(functions guestAst)=true /\keeps_key(strlit "bs")after_init_name initialized_attempt_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qzc97.

Module Qzc98.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Import Qz195 Qz2a5 Qz7 Qzc95 Qzc96 Qz400 Qzc94 Qza6 Qz2f9 Qz2ff Qz72.
Import extra.
Definition block_hash_allocation:=match find_binding(strlit "bh")attempt_body with Some p=>p|_=>panLang.Skip end.
Definition to_versioned:=[binding_tail;seq_second;binding_tail;seq_second;seq_second].
Definition compare_header_hash:=match block_hash_allocation with DecCall _ _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Definition versioned_binding_mark(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "vvh")&&bool_decide(f=strlit "is_valid_versioned_hashes")|_=>false end.
Example allocated_hash_route:
unique_route to_versioned versioned_binding_mark block_hash_allocation vvh_site /\
slot_route(strlit "si")to_versioned block_hash_allocation=true /\
spine_check [binding_tail;seq_second;seq_second] versioned_binding_mark versioned_binding_mark compare_header_hash=true /\
read_only version_read_env(before_mark versioned_binding_mark compare_header_hash)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition pre_hash_count {F}(s:state 64 F) si:=exists hp fp sp pl st pad frontier,
arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\keccak_scratch_layout s st pad frontier /\
w2n frontier<=w2n si /\w2n si+8<=w2n hp /\memory s si=panSem.Word pl /\
w2n frontier<=w2n(pl+n2w 40)%w /\w2n(pl+n2w 40)%w+8<=w2n hp /\payload_count_at(memory s)pl 40.



Lemma layout_implies_input_count {F}(s:state 64 F) si:pre_hash_count s si ->input_count_layout s si.
Proof. intros(hp & fp & sp & pl & st & pad & fr & P & O & _ & _ & Hi & Obj & _ & Pi & Cell).
exists hp,fp,sp,pl;auto 7. Qed.
End Qzc98.

Module Qzc99.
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
Import Qz5e2 Qz436 Qz435 Qz43a.
Import Qz74c Qz1a2 Qz40a Qz400 Qz5dc Qz5db.
Import Qz384.
Import Qzc98 Qz62f Qz60f Qz611 Qz440 Qz323 Qz2f7.
Definition header_buffer_mark(p:prog 64):=match p with
|DecCall k One f _ (Seq (panLang.Call _ h _) _) =>bool_decide(k=strlit "bh" /\f=strlit "alloc" /\h=strlit "header_hash")|_=>false end.
Example early_buffer_exclusion:forallb(excluded_entry header_buffer_mark early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma before_header_buffer {F} a b(s u:state 64 F):code s=guest_table ->excludes_site header_buffer_mark early_calls a=true ->
reached(Seq a b)s block_hash_allocation u ->exists t,evaluate(a,s)=(None,t) /\reached b t block_hash_allocation u.
Proof.
intros C Clean Path;destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)];[discriminate Eq|].
inversion Edge;subst;[pose proof(excluded_reach _ _ early_buffer_exclusion _ _ _ _ C Clean Rest)as Bad;discriminate Bad|eauto].
Qed.
Theorem header_buffer_scratch_layout {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->
reached Qz1d.entry_call s block_hash_allocation u ->keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Path;destruct(reach_first _ _ _ _ Path) as [(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x block_hash_allocation u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_header_buffer first_initializer _ entry u C eq_refl Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(before_header_buffer sha_start _ a u Ca eq_refl T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(before_header_buffer sponge_start _ b u Cb eq_refl T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge _ u T3).
Qed.
Theorem header_buffer_arenas {F}(start s:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start block_hash_allocation s ->lower<=clock s ->guest_arenas s.
Proof.
intros M B Prior Saved At Cut.
eapply(paired_source_arena header_buffer_mark start s block_hash_allocation lower);try eassumption;try reflexivity;
try solve[intros;reflexivity|vm_compute;reflexivity].
Qed.
End Qzc99.

Module Qzc9a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2a0 Qza01 Qzc98 Qz4be Qzc95.
Definition system_route_through(ds:list lexical_edge)(from target:prog 64):=forall F(s sys:state 64 F),
code s=guest_table ->reached from s sysbody sys ->
exists t,follows_route ds from s target t /\reached target t sysbody sys.
Lemma system_route_seq ds a b target:system_body_marker(Seq a b)=false ->excludes_site system_body_marker outside_system a=true ->
system_route_through ds b target ->system_route_through(seq_second::ds)(Seq a b)target.
Proof.
intros Off Ex Next F s sys C R;destruct(reach_first _ _ _ _ R)as[(Eq & _)|(q & t & Edge & Tail)].
{ assert(M:system_body_marker sysbody=true)by reflexivity;congruence. }
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 header_excludes_system) _ _ _ _ C Ex Tail);discriminate|].
destruct(Next F _ sys (child_code _ _ _ _ C Edge) Tail)as(last & Path & Rest).
exists last;split;[eexists; eexists;split;[reflexivity|split;[exact Edge|exact Path]]|exact Rest].
Qed.
Lemma system_route_bound ds key sh f args q target:outside_system f=true ->
system_route_through ds q target ->system_route_through(binding_tail::ds)(DecCall key sh f args q)target.
Proof.
intros Allowed Next F s sys C R;destruct(reach_first _ _ _ _ R)as[(Eq & _)|(cmd & t & Edge & Tail)];[discriminate Eq|].
inversion Edge;subst.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ (proj1 header_excludes_system) _ _ _ _ _ _ C E Allowed)as No end.
pose proof(excluded_reach _ _ (proj1 header_excludes_system) _ _ _ _ (child_code _ _ _ _ C Edge) No Tail);discriminate.
- destruct(Next F _ sys (child_code _ _ _ _ C Edge) Tail)as(last & Path & Rest).
exists last;split;[eexists;eexists;split;[reflexivity|split;[exact Edge|exact Path]]|exact Rest].
Qed.
Lemma system_route_stop p:system_route_through [] p p.
Proof. intros F s sys C R;exists s;split;[split;reflexivity|exact R]. Qed.
Theorem system_crosses_versioned:system_route_through to_versioned block_hash_allocation vvh_site.
Proof. unfold to_versioned;repeat first[apply system_route_stop|apply system_route_seq;[reflexivity|vm_compute;reflexivity|]|apply system_route_bound;[reflexivity|]]. Qed.
Theorem system_crosses_validation:system_route_through vvh_to_header vvh_site validation_site.
Proof. unfold vvh_to_header;repeat first[apply system_route_stop|apply system_route_seq;[reflexivity|vm_compute;reflexivity|]|apply system_route_bound;[reflexivity|]]. Qed.
End Qzc9a.

Module Qzc9b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Import Qz195 Qz2a5 Qz7 Qzc95 Qzc96 Qz400 Qzc94 Qza6 Qz2f9 Qz2ff Qz72.
Import extra.
Import Qza13 Qz50f Qz3fa.
Import Qz684 Qz50e Qz3e Qz7f Qz1ad.
Definition validation_buffer:=match find_binding(strlit "tmp")header_body with Some p=>p|_=>panLang.Skip end.
Definition parent_digest_suffix:=match validation_buffer with
|DecCall _ _ _ _ (Seq _ (Seq _ (Seq _ (Seq _ q))))=>q|_=>panLang.Skip end.
Definition digest_compare:=match parent_digest_suffix with Seq _ (Seq q _)=>q|_=>panLang.Skip end.
Example validation_digest_checks:
framed(strlit "mark")digest_compare=true.
Proof. vm_compute;auto. Qed.
Theorem parent_digest_exit {F}(s t:state 64 F) hp fp sp st pad frontier tmp mark ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
keccak_scratch_layout s st pad frontier ->has_word s(strlit "tmp")tmp ->
has_word s(strlit "mark")mark ->w2n tmp+32<=dimword 64 ->
evaluate(parent_digest_suffix,s)=(Some(panSem.Return ret),t) ->
arena_pointers t mark fp sp /\keccak_scratch_layout t st pad frontier /\
forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n tmp ->memory t a=memory s a.
Proof.
intros M P O Sc Tmp Mark Fit Run.
destruct(returning_sequence (discard "header_hash"[loc "parent";loc "tmp"]) _ s t ret eq_refl Run) as(u & Hash & Rest).
destruct(hash_header_call_frame s u (loc "parent")(loc "tmp") hp fp sp st pad frontier tmp M P O Sc Tmp Fit Hash) as(Pu & Su & Words).
destruct(returning_sequence digest_compare _ u t ret eq_refl Rest) as(v & Cmp & After).
destruct(returning_sequence (discard "heap_release"[loc "mark"]) _ v t ret eq_refl After) as(r & Release & Exit).
destruct(after_raise_guard _ _ _ _ _ _ _ Exit) as(_ & End).
apply returned_empty_locals in End;subst t.
assert(C:code u=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Hash)(proj1 M))).
destruct(returning_local_call u v (Some(strlit "eq")) (strlit "memeq") _ Cmp) as(pc & ls & sh & val & mid & (vs & _ & L & _) & Eval & Frame & _).
rewrite C in L.
pose proof(version_read_sound (strlit "memeq") eq_refl vs pc ls sh L (set_locals ls(dec_clock u)) mid _ C Eval) as Data.
assert(Same:memory_globals v=memory_globals u) by(exact(eq_trans(f_equal (@memory_globals F) Frame) Data)).
assert(Mv:has_word v(strlit "mark")mark) by(unfold has_word;rewrite(framed_sound _ _ validation_digest_checks _ _ _ Cmp Logic.I),(proj1(discard_done _ _ _ _ Hash));exact Mark).
destruct(release_mark_effect _ _ mark (eq_trans(evaluate_code_invariant _ _ _ _ Cmp)C) Mv Release) as(_ & Mem & Gr).
pose proof(f_equal fst Same) as Vm;pose proof(f_equal snd Same) as Vg;change(memory v=memory u) in Vm;change(globals v=globals u) in Vg.
destruct Pu as(_ & Fp & Sp);destruct Su as(St & Pad & Geom).
split;[unfold arena_pointers;change(globals(empty_locals r)) with(globals r);rewrite Gr,Vg,!FLOOKUP_UPDATE;auto|split].
- unfold keccak_scratch_layout;change(globals(empty_locals r)) with(globals r);rewrite Gr,Vg,!FLOOKUP_UPDATE;auto.
- intros a A B D;change(memory r a=memory s a);rewrite Mem,Vm;auto.
Qed.
End Qzc9b.

Module Qzc9c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Import Qz195 Qz2a5 Qz7 Qzc95 Qzc96 Qz400 Qzc94 Qza6 Qz2f9 Qz2ff Qz72.
Import extra.
Import Qza13 Qz50f Qz3fa.
Import Qz684 Qz50e Qz3e Qz7f Qz1ad.
Import Qzc9b.
Definition empty_digest_suffix:=match validation_buffer with DecCall _ _ _ _ (Seq _ (Seq _ p))=>p|_=>panLang.Skip end.
Definition empty_compare:=match empty_digest_suffix with Seq c _=>c|_=>panLang.Skip end.
Lemma release_raise_guard_skipped {F} g p eid arg (s t:state 64 F):
evaluate(If g (Seq p (Raise eid arg)) panLang.Skip,s)=(None,t) ->t=s.
Proof.
rewrite (evaluate_eqn (If _ _ _));cbn [evaluate_body];destruct(eval s g) as[[[w]| |]|];try discriminate.
destruct(negb _);[intro Run;destruct(seq_done _ _ _ _ Run) as(u & _ & Bad);rewrite evaluate_eqn in Bad;cbn [evaluate_body] in Bad;destruct(FLOOKUP _ _),(eval u arg);try discriminate Bad;destruct(_ && _)%bool;discriminate Bad|rewrite (evaluate_eqn panLang.Skip);intro E;injection E as <-;reflexivity].
Qed.
Lemma returning_release_guard {F} g eid arg tail (s t:state 64 F) ret:
evaluate(Seq(If g (Seq(discard "heap_release"[loc "mark"])(Raise eid arg)) panLang.Skip) tail,s)=(Some(panSem.Return ret),t) ->
evaluate(tail,s)=(Some(panSem.Return ret),t).
Proof.
intro E;rewrite (evaluate_eqn(Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(If _ _ _,s)) as[[res|] u] eqn:B.
- injection E as -> ->;rewrite (evaluate_eqn(If _ _ _)) in B;cbn [evaluate_body] in B.
destruct(eval s g) as[[[w]| |]|];try discriminate B.
destruct(negb _);[|rewrite(evaluate_eqn panLang.Skip) in B;discriminate B].
destruct(returning_sequence (discard "heap_release"[loc "mark"]) _ _ _ _ eq_refl B) as(z & _ & Bad).
rewrite evaluate_eqn in Bad;cbn [evaluate_body] in Bad;destruct(FLOOKUP _ _),(eval z arg);try discriminate Bad;destruct(_ && _)%bool;discriminate Bad.
- apply release_raise_guard_skipped in B;subst;exact E.
Qed.
Theorem empty_comparison_exit {F}(s t:state 64 F) hp fp sp st pad frontier tmp mark ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
keccak_scratch_layout s st pad frontier ->has_word s(strlit "tmp")tmp ->
has_word s(strlit "mark")mark ->w2n tmp+32<=dimword 64 ->
evaluate(empty_digest_suffix,s)=(Some(panSem.Return ret),t) ->
arena_pointers t mark fp sp /\keccak_scratch_layout t st pad frontier /\
forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n tmp ->memory t a=memory s a.
Proof.
intros M P O Sc Tmp Mark Fit Run.
destruct(returning_sequence empty_compare _ s t ret eq_refl Run) as(u & Cmp & Rest).
pose proof(returning_release_guard _ _ _ parent_digest_suffix u t ret Rest) as Tail.
destruct(returning_local_call s u (Some(strlit "eq")) (strlit "memeq") _ Cmp) as(pc & ls & sh & val & mid & (vs & _ & L & _) & Eval & Frame & Loc).
rewrite(proj1 M) in L.
pose proof(version_read_sound (strlit "memeq") eq_refl vs pc ls sh L (set_locals ls(dec_clock s)) mid _ (proj1 M) Eval) as Data.
assert(Same:memory_globals u=memory_globals s) by(exact(eq_trans(f_equal (@memory_globals F) Frame) Data)).
pose proof(f_equal fst Same) as Mem;pose proof(f_equal snd Same) as Gr;change(memory u=memory s) in Mem;change(globals u=globals s) in Gr.
destruct(parent_digest_exit u t hp fp sp st pad frontier tmp mark ret (mapped_preserved _ _ _ _ Cmp M) ltac:(unfold arena_pointers;rewrite Gr;exact P) O ltac:(unfold keccak_scratch_layout;rewrite Gr;exact Sc) ltac:(unfold has_word;rewrite Loc;cbn [restored_bindings];rewrite FLOOKUP_UPDATE;exact Tmp) ltac:(unfold has_word;rewrite Loc;cbn [restored_bindings];rewrite FLOOKUP_UPDATE;exact Mark) Fit Tail) as(A & B & W).
split;[exact A|split;[exact B|intros;rewrite W by assumption;rewrite Mem;reflexivity]].
Qed.
End Qzc9c.

Module Qzc9d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Import Qz195 Qz2a5 Qz7 Qzc95 Qzc96 Qz400 Qzc94 Qza6 Qz2f9 Qz2ff Qz72.
Import extra.
Import Qza13 Qz50f.
Import Qz684 Qz50e Qz3e Qz7f Qz1ad.
Import Qzc9b Qzc9c Qza4 Qza3 Qz3c Qz748 Qz3fc Qz6a2 Qz39b Qz6a3 Qz3fa Qz4c.
Definition validation_writes:=match validation_buffer with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition empty_hash_op:prog 64:=discard "keccak256"[loc "tmp";Const(n2w 1);Op asm.Add [loc "tmp";Const(n2w 32)]].
Definition buffer_globals:=List.map strlit ["heap_ptr";"frame_mem_ptr";"scratch_ptr";"keccak_st";"keccak_pad"].
Example empty_hash_keys key:List.In key buffer_globals -> call_global_check key (preserves_key key 8) empty_hash_op=true.
Proof. intros[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. Qed.
Theorem validation_buffer_frame {F}(s t:state 64 F) hp fp sp st pad frontier tmp mark ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "tmp")tmp ->has_word s(strlit "mark")mark ->w2n tmp+64<=dimword 64 ->
evaluate(validation_writes,s)=(Some(panSem.Return ret),t) ->
arena_pointers t mark fp sp /\keccak_scratch_layout t st pad frontier /\
forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n tmp ->memory t a=memory s a.
Proof.
intros M P O Sc Tmp Mark Fit Run.
destruct(seq_return_after _ _ s t ret (fun a b v R=>byte_assign_exit (StoreByte(loc "tmp")(Const(n2w 192))) eq_refl a b _ R) Run) as(u & Store & Rest).
destruct(returning_sequence empty_hash_op empty_digest_suffix u t ret eq_refl Rest) as(v & Hash & Tail).
destruct(byte_write_range (loc "tmp") _ s u tmp (w2n tmp) 1 Tmp ltac:(lia) Store) as(Lu & Gu & Byte).
assert(Mu:mapped u) by exact(mapped_preserved _ _ _ _ Store M).
assert(Mv:mapped v) by exact(mapped_preserved _ _ _ _ Hash Mu).
assert(Keys:forall key,List.In key buffer_globals ->FLOOKUP(globals v)key=FLOOKUP(globals s)key)
by(intros key K;rewrite(full_globals_sound key _ (@Qz2a5.preserves_key_sound F key 8) empty_hash_op (empty_hash_keys key K) u v _ (proj1 Mu) Hash),Gu;reflexivity).
assert(Pv:arena_pointers v hp fp sp) by(unfold arena_pointers;rewrite !Keys by(simpl;auto);exact P).
assert(Sv:keccak_scratch_layout v st pad frontier) by(unfold keccak_scratch_layout;rewrite !Keys by(simpl;auto 6);exact Sc).
assert(Lv:locals v=locals s) by(exact(eq_trans(discard_call_locals _ _ _ _ Hash) Lu)).
destruct(empty_comparison_exit v t hp fp sp st pad frontier tmp mark ret Mv Pv O Sv ltac:(unfold has_word;rewrite Lv;exact Tmp) ltac:(unfold has_word;rewrite Lv;exact Mark) ltac:(lia) Tail) as(A & B & W).
split;[exact A|split;[exact B|]];intros a High Low Old;rewrite W by assumption.
transitivity(memory u a);[|apply Byte;left;exact Old].
destruct Sc as(St & Pad & As & Ap & Gap & Room).
set(out:=(tmp+n2w 32)%w).
assert(Pos:w2n out=w2n tmp+32) by(unfold out;apply frame_slot_offset;lia).
assert(Tu:has_word u(strlit "tmp")tmp) by(unfold has_word;rewrite Lu;exact Tmp).
apply(hash_call_word_length u v (loc "tmp")(Const(n2w 1))(Op asm.Add [loc "tmp";Const(n2w 32)]) st pad out 1 (proj1 Mu) ltac:(rewrite Gu;exact St) ltac:(rewrite Gu;exact Pad) (increment_eval _ _ _ _ Tu) eq_refl ltac:(vm_compute;reflexivity) As Ap ltac:(pose proof(w2n_lt pad);lia) ltac:(pose proof(w2n_lt frontier);lia) ltac:(lia) Hash (word_points_to a(memory u a))).
- unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn [cells word_points_to];repeat split;intros b ->;lia.
- reflexivity.
Qed.
End Qzc9d.

Module Qzc9e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Import Qz195 Qz2a5 Qz7 Qzc95 Qzc96 Qz400 Qzc94 Qza6 Qz2f9 Qz2ff Qz72.
Import extra.
Import Qza13 Qz50f Qz3fa.
Import Qz684 Qz50e Qz3e Qz7f Qz1ad.
Import Qzc9b Qzc9d Qz3ac Qz1a2 Qz63 Qz162 Qza10 Qz31c.
Definition validation_mark:=match find_binding(strlit "mark")header_body with Some p=>p|_=>panLang.Skip end.
Theorem marked_validation_frame {F}(s t:state 64 F) hp fp sp st pad frontier ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->keccak_scratch_layout s st pad frontier ->
evaluate(validation_mark,s)=(Some(panSem.Return ret),t) ->
arena_pointers t hp fp sp /\keccak_scratch_layout t st pad frontier /\
forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M P O Sc Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & mark & z & last & _ & L & Read & Body & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) heap_mark_entry L) as ->.
destruct(encoding_return (set_locals ls(dec_clock s)) z (Var Global(strlit "heap_ptr")) hp mark (proj1 P) Read) as(-> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(marked:=en) in * end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as(args & alloc & ps & sh & val & mid & end_ & Args & Find & Allocate & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;injection Args as <-;change(code marked) with(code s) in Find;rewrite(proj1 M) in Find.
destruct(alloc_array_call _ _ _ _ (dec_clock marked) mid hp fp sp val (proj1 M) P O Find Allocate) as(-> & Fit & Pm & Om & Mem).
lazymatch type of Tail with evaluate(_,?en)=_=>set(b:=en) in * end.
assert(Mb:mapped b) by exact(mapped_preserved _ (set_locals ps(dec_clock marked)) _ _ Allocate M).
assert(Tmp:has_word b(strlit "tmp")hp) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Mark:has_word b(strlit "mark")hp) by(unfold b,marked,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Sb:keccak_scratch_layout b st pad frontier).
{ destruct Sc as(St & Pad & Rest);split;[|split;[|exact Rest]];change(globals b) with(globals mid);
[rewrite(Qz2a5.preserves_key_sound (strlit "keccak_st") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ Find (set_locals ps(dec_clock marked)) mid _ (proj1 M) Allocate);exact St
|rewrite(Qz2a5.preserves_key_sound (strlit "keccak_pad") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ Find (set_locals ps(dec_clock marked)) mid _ (proj1 M) Allocate);exact Pad]. }
set(next:=heap_next hp(n2w 64)) in *;change(w2n hp+64<=w2n next) in Fit.
destruct(validation_buffer_frame b end_ next fp sp st pad frontier hp hp ret Mb Pm Om Sb Tmp Mark ltac:(pose proof(w2n_lt next);lia) Tail) as(A & B & W).
split;[exact A|split;[exact B|]];intros a High Low;change(memory end_ a=memory s a);rewrite W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity.
Qed.
End Qzc9e.

Module Qzc9f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Import Qz195 Qz2a5 Qz7 Qzc95 Qzc96 Qz400 Qzc94 Qza6 Qz2f9 Qz2ff Qz72.
Import extra.
Import Qza13 Qz50f Qz3fa.
Import Qz684 Qz50e Qz3e Qz7f Qz1ad.
Import Qzc9b Qzc9d Qz3ac Qz1a2 Qz63 Qz162 Qza10 Qz31c.
Import Qz65a Qz659 Qz19d Qz50 Qz45 Qzc9e.
Definition division_writer f:=bool_decide(f=strlit "u256_to_digits") || bool_decide(f=strlit "digits_divmod").
Definition fee_primitive(p:prog 64):=match p with panLang.Primitive _ _ _|panLang.Break|panLang.Continue=>true|_=>false end.
Lemma primitive_frame_control {F} root(start:state 64 F) P p:fee_primitive p=true ->normal_frame root start P p.
Proof. destruct p;try discriminate;intros _ s t r R E Good Init;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
try solve[injection E as <- <-;exact Init];destruct(extra.OPT_MMAP _ _);[destruct(pan_primop _ _);[destruct(is_valid_value _ _ _ _)|]|];injection E as <- <-;exact Init. Qed.
Fixpoint fees_checked (depth:nat)(f:mlstring):bool:=
if division_writer f || bool_decide(f=strlit "trap_with") then true else match depth with O=>false|S d=>
match FLOOKUP guest_table f with Some(_,(p,_))=>checked_frame_control fee_primitive (fees_checked d)p|None=>false end end.
Definition digest_mark(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "mark") && bool_decide(f=strlit "heap_mark")|_=>false end.


Lemma fees_checked_sound {F} root(start:state 64 F) P d:
code start=guest_table ->returning_frame_calls root start P division_writer ->returning_frame_calls root start P (fees_checked d).
Proof.
intros C Writes;induction d as[|d IH];intros f vs p ls rt Safe L;cbn [fees_checked] in Safe;
destruct(division_writer f || bool_decide(f=strlit "trap_with")) eqn:Leaf.
1,3:apply Bool.orb_true_iff in Leaf as[W|T];[exact(Writes _ _ _ _ _ W L)|apply bool_decide_spec in T;subst f;unfold lookup_code in L;rewrite trap_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];intros s t ret R Run;exact(False_rect _ (trap_excludes_return _ _ _ Run))].
- discriminate Safe.
- destruct(FLOOKUP guest_table f) as[[args [b sh]]|] eqn:D;[|discriminate Safe].
unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
intros s t ret R Run;exact(checked_normal_frame_control root start P C fee_primitive (fees_checked d) IH (primitive_frame_control root start P) b Safe s t _ R Run Logic.I).
Qed.
End Qzc9f.

Module Qzca0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Import Qz195 Qz2a5 Qz7 Qzc95 Qzc96 Qz400 Qzc94 Qza6 Qz2f9 Qz2ff Qz72.
Import extra.
Import Qza13 Qz50f Qz3fa.
Import Qz684 Qz50e Qz3e Qz7f Qz1ad.
Import Qzc9b Qzc9d Qz3ac Qz1a2 Qz63 Qz162 Qza10 Qz31c.
Import Qz65a Qz659 Qz19d Qz50 Qz45 Qzc9e.
Import Qzc9f.
Lemma fee_prefix_frame {F} (root:prog 64)(start:state 64 F) P:
code start=guest_table ->returning_frame_calls root start P division_writer ->
forall target u p s,caller_path digest_mark target u p s ->
reached root start p s ->checked_frame_control fee_primitive (fees_checked 9)(before_mark digest_mark p)=true ->
P(state_frame s) ->P(state_frame u).
Proof.
intros C Writers target u p s Path;induction Path;intros Reach Safe Initial;[exact Initial| | |].
- apply IHPath;[eapply reached_child;[exact Reach|eapply dec_run;eassumption]| |exact Initial].
cbn [before_mark] in Safe;rewrite H in Safe;exact Safe.
- cbn [before_mark] in Safe;rewrite H in Safe;cbn [checked_frame_control fee_primitive] in Safe;apply andb_true_iff in Safe as(A & B).
apply IHPath;[eapply reached_child;[exact Reach|eapply seq_right_run;eassumption]|exact B|].
eapply(checked_normal_frame_control root start P C fee_primitive (fees_checked 9) (fees_checked_sound root start P 9 C Writers)(primitive_frame_control root start P) a A s mid None);[eapply reached_child;[exact Reach|apply seq_left_run]|exact H0|exact Logic.I|exact Initial].
- cbn [before_mark] in Safe;rewrite H in Safe;cbn [checked_frame_control fee_primitive] in Safe;apply andb_true_iff in Safe as(A & B).
apply IHPath;[eapply reached_child;[exact Reach|eapply continuation_run;eassumption]|exact B|].
destruct H0 as(vs & Args & L & Cl);pose proof(path_code _ _ C _ _ Reach) as Code;rewrite Code in L.
eapply(fees_checked_sound root start P 9 C Writers f vs pc ls rt A L (set_locals ls(dec_clock s)) mid v);[eapply reached_child;[exact Reach|eapply bound_run with (rt:=rt);exists vs;rewrite Code;repeat split;assumption]|exact H1|exact Initial].
Qed.
Example installed_header_fee_prefix:
prefix_target digest_mark [] header_body=Some validation_mark /\
checked_frame_control fee_primitive (fees_checked 9)(before_mark digest_mark header_body)=true.
Proof. vm_compute;auto. Qed.
End Qzca0.

Module Qzca1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Import Qz195 Qz2a5 Qz7 Qzc95 Qzc96 Qz400 Qzc94 Qza6 Qz2f9 Qz2ff Qz72.
Import extra.
Import Qza13 Qz50f Qz3fa.
Import Qz684 Qz50e Qz3e Qz7f Qz1ad.
Import Qzc9b Qzc9d Qz3ac Qz1a2 Qz63 Qz162 Qza10 Qz31c.
Import Qz65a Qz659 Qz19d Qz50 Qz45 Qzc9e.
Import Qzc9f.
Import Qzca0 Qzc98.
Import ProtectedGlobal Qz2a5.
Lemma versioned_keccak_slots key:List.In key [strlit "keccak_st";strlit "keccak_pad"] ->
call_global_check key (preserves_key key 14)(function_body guestFn_is_valid_versioned_hashes)=true.
Proof. intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
End Qzca1.

Module Qzca2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Import Qz195 Qz2a5 Qz7 Qzc95 Qzc96 Qz400 Qzc94 Qza6 Qz2f9 Qz2ff Qz72.
Import extra.
Import Qz2f5 Qz99a Qzc97 Qz1a3 ProtectedGlobal Qz436 Qzc98 Qzc99 Qzc9a Qz9ed Qz60f Qz611 Qz31c Qzca1.
Theorem system_versioned_table_frame_with_route {F}(start s sys:state 64 F)hdr lower:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start block_hash_allocation s ->
reached block_hash_allocation s (function_body guestFn_process_unchecked_system_transaction)sys ->
allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock sys ->
exists t,reached Qz1d.entry_call start vvh_site t /\reached block_hash_allocation s vvh_site t /\reached vvh_site t (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas t /\allocated_through(w2n hdr)(globals t) /\FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si") /\
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a) /\sponge_block_table t hdr.
Proof.
intros M Base At Sys (floor & Ptr & Low & Cap) Tab Prior Saved Cut.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(system_crosses_versioned F s sys (proj1 Ms) Sys)as(t & Path & End).
assert(To:reached block_hash_allocation s vvh_site t).
{ destruct Path as(q1 & t1 & _ & E1 & q2 & t2 & _ & E2 & q3 & t3 & _ & E3 & q4 & t4 & _ & E4 & q5 & t5 & _ & E5 & Eq & Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]|exact E5]. }
destruct(header_buffer_arenas start s lower M Base Prior Saved At ltac:(pose proof(path_clock_bound _ _ _ _ Sys);lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
pose proof(header_buffer_scratch_layout start s M Base At)as Scratch.
destruct allocated_hash_route as(U & Slot & Check & Pure).
pose proof(lexical_slot _ _ _ _ (strlit "si") s t U eq_refl (proj1 Ms) Path)as Si.
destruct Path as(q & b & [= <-] & Al & q2 & u & [= <-] & Ha & Steps).
destruct(installed_binding_edge [seq_second;binding_tail;seq_second;seq_second] versioned_binding_mark _ _ _ _ _ vvh_site s b U (proj1 Ms) Al)
as(pc & ls & rt & ret & mid & (vs & Args & L & _) & Run & ->).
cbn [extra.OPT_MMAP eval] in Args;injection Args as <-;rewrite(proj1 Ms) in L.
destruct(alloc_array_call _ _ _ _ (dec_clock s) mid hp fp sp ret (proj1 Ms) P O L Run) as(-> & Fit & Pm & Om & Mem).
lazymatch type of Ha with child_run _ ?en _ _=>set(b:=en) in * end.
assert(Hash:evaluate(discard "header_hash"[loc "hdr";loc "bh"],b)=(None,u)) by(inversion Ha;subst;assumption).
assert(Mb:mapped b) by(exact(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Run Ms)).
assert(Sc:keccak_scratch_layout b sponge_state_address sponge_pad_address sponge_frontier).
{ destruct Scratch as(S & Pa & Rest);split;[|split;[|exact Rest]];change(globals b) with(globals mid);
[rewrite(Qz2a5.preserves_key_sound (strlit "keccak_st") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 Ms) Run);exact S |rewrite(Qz2a5.preserves_key_sound (strlit "keccak_pad") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 Ms) Run);exact Pa]. }
assert(Bh:has_word b(strlit "bh")hp) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=heap_next hp(n2w 32)) in *;change(w2n hp+32<=w2n next) in Fit.
destruct(hash_header_call_frame b u (loc "hdr")(loc "bh")next fp sp sponge_state_address sponge_pad_address sponge_frontier hp Mb Pm Om Sc Bh ltac:(pose proof(w2n_lt next);lia) Hash) as(Pu & Su & W).
assert(Tail:unique_route [binding_tail;seq_second;seq_second] versioned_binding_mark compare_header_hash vvh_site) by(exact(proj2(proj2 U))).
pose proof(mapped_preserved _ _ _ _ Hash Mb) as Mu.
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ Tail Check (proj1 Mu) Steps)) as(end_ & Prefix & Mg).
assert(Same:memory_globals t=memory_globals u) by(rewrite <-Mg;exact(read_only_sound _ version_read_sound _ Pure u end_ _ (proj1 Mu) Prefix)).
pose proof(f_equal fst Same) as Mt;pose proof(f_equal snd Same) as Gt;change(memory t=memory u) in Mt;change(globals t=globals u) in Gt.
assert(Keep:forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a A B;rewrite Mt,W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity).
exists t;split;[exact(reached_trans _ _ _ _ _ _ At To)|split;[exact To|split;[exact End|split]]].
- exists next,fp,sp;split;[unfold arena_pointers;rewrite Gt;exact Pu|exact Om].
- split.
+ exists next;rewrite Gt;split;[exact(proj1 Pu)|split;[lia|exact(proj1(proj2 Om))]].
+ split;[exact Si|split;[exact Keep|]].
apply(sponge_block_table_frame s t hdr hdr Tab (N.le_refl _));[|rewrite(proj2(path_mapped _ _ _ _ Ms To));exact(eq_sym(proj2 Ms))|exact Keep].
rewrite Gt;transitivity(FLOOKUP(globals b)(strlit "bs")).
* exact(run_keeps_key _ _ (proj1 block_pointer_after_init)(discard "header_hash"[loc "hdr";loc "bh"],b)(proj1 Mb) eq_refl _ _ Hash).
* change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
exact(Qz2a5.preserves_key_sound (strlit "bs") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 Ms) Run).
Qed.

Theorem system_versioned_table_frame {F}(start s sys:state 64 F)hdr lower:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start block_hash_allocation s ->
reached block_hash_allocation s (function_body guestFn_process_unchecked_system_transaction)sys ->
allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock sys ->
exists t,reached Qz1d.entry_call start vvh_site t /\reached vvh_site t (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas t /\allocated_through(w2n hdr)(globals t) /\FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si") /\
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a) /\sponge_block_table t hdr.
Proof.
intros M Base At Sys Floor Tab Prior Saved Cut.
destruct(system_versioned_table_frame_with_route start s sys hdr lower M Base At Sys Floor Tab Prior Saved Cut)
as(t & Reach & _ & Path & Arenas & Credit & Si & Keep & Table).
exists t;exact(conj Reach(conj Path(conj Arenas(conj Credit(conj Si(conj Keep Table)))))).
Qed.

Theorem system_versioned_table {F}(start s sys:state 64 F)hdr lower:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start block_hash_allocation s ->
reached block_hash_allocation s (function_body guestFn_process_unchecked_system_transaction)sys ->
allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock sys ->
exists t,reached Qz1d.entry_call start vvh_site t /\reached vvh_site t (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas t /\allocated_through(w2n hdr)(globals t) /\sponge_block_table t hdr.
Proof.
intros M Base At Sys Floor Tab Prior Saved Cut.
destruct(system_versioned_table_frame start s sys hdr lower M Base At Sys Floor Tab Prior Saved Cut)as(t & Reach & Path & Arenas & Fw & _ & _ & Result);exists t;auto 8.
Qed.
End Qzca2.

Module Qzca3.
Import Qz436 Qz4bf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Import Qz195 Qz2a5 Qz7 Qzc95 Qzc96 Qz400 Qzc94 Qza6 Qz2f9 Qz2ff Qz72.
Import extra.
Import Qz2f5 Qz99a Qzc97 Qz1a3 ProtectedGlobal Qzc9a Qz9ed.
Theorem system_validation_table_frame_with_route {F}(start b sys:state 64 F)hdr:
mapped start ->reached Qz1d.entry_call start vvh_site b ->reached vvh_site b (function_body guestFn_process_unchecked_system_transaction)sys ->
guest_arenas b ->allocated_through(w2n hdr)(globals b) ->sponge_block_table b hdr ->
exists s,reached Qz1d.entry_call start validation_site s /\reached vvh_site b validation_site s /\reached validation_site s (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas s /\allocated_through(w2n hdr)(globals s) /\FLOOKUP(locals s)(strlit "si")=FLOOKUP(locals b)(strlit "si") /\
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory s a=memory b a) /\sponge_block_table s hdr.
Proof.
intros M V Sys (hp & fp & sp & Ptr & Order) (floor & Hp & Low & High) Table;rewrite(proj1 Ptr)in Hp;injection Hp as <-.
pose proof(path_mapped _ _ _ _ M V)as Mb.
destruct(system_crosses_validation F b sys (proj1 Mb) Sys)as(s & Steps & End).
assert(To:reached vvh_site b validation_site s).
{ destruct Steps as(q1 & t1 & _ & E1 & q2 & t2 & _ & E2 & q3 & t3 & _ & E3 & q4 & t4 & _ & E4 & Eq & Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]. }
destruct count_validation_path as(_ & U & Slot & Spine & Pure).
pose proof(lexical_slot _ _ _ _ (strlit "si") b s U eq_refl (proj1 Mb) Steps)as Si.
destruct Steps as(q & c & [= <-] & Bound & Rest).
destruct(installed_binding_edge [seq_second;seq_second;seq_second] (before_call "validate_header") _ _ _ _ _ validation_site b c U (proj1 Mb) Bound) as(pc & ls & rt & rv & mid & (vs & Args & Look & _) & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(function_body guestFn_is_valid_versioned_hashes,One))) by(vm_compute;reflexivity).
pose proof(mapped_body b _ _ _ _ _ _ _ _ (proj1 Mb) Fn Look) as ->.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Init:prior_heap entry entry hp fp sp)by(split;[exact Mb|exists hp;split;[exact Ptr|split;[exact Order|split;[lia|intros;reflexivity]]]]).
destruct(versioned_prefix entry entry mid hp fp sp _ Init Run Logic.I)as(_ & fin & Pf & Ofn & Gr & Cells).
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont) in * end.
assert(Mc:mapped c) by(exact(mapped_preserved _ (set_locals ls(dec_clock b)) _ _ Run Mb)).
assert(Tail:unique_route [seq_second;seq_second;seq_second] (before_call "validate_header") vvh_cont validation_site) by(exact(proj2 U)).
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ Tail Spine (proj1 Mc) Rest)) as(last & Prefix & Mg).
assert(Same:memory_globals s=memory_globals mid) by(rewrite <-Mg;exact(read_only_sound no_reads no_reads_sound _ Pure c last _ (proj1 Mc) Prefix)).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gl;change(memory s=memory mid)in Mem;change(globals s=globals mid)in Gl.
exists s;split;[exact(reached_trans _ _ _ _ _ _ V To)|split;[exact To|split;[exact End|split]]].
- exists fin,fp,sp;split;[unfold arena_pointers;rewrite Gl;exact Pf|exact Ofn].
- split;[exists fin;rewrite Gl;split;[exact(proj1 Pf)|split;[lia|exact(proj1(proj2 Ofn))]]|].
split;[exact Si|split;[intros;rewrite Mem;apply Cells;lia|]].
apply(sponge_block_table_frame b s hdr hdr Table (N.le_refl _));[|rewrite(proj2(path_mapped _ _ _ _ Mb To));exact(eq_sym(proj2 Mb))|intros;rewrite Mem;apply Cells;lia].
rewrite Gl;exact(run_keeps_key _ _ (proj1 block_pointer_after_init)(function_body guestFn_is_valid_versioned_hashes,entry)(proj1 Mb) eq_refl _ _ Run).
Qed.

Theorem system_validation_table_frame {F}(start b sys:state 64 F)hdr:
mapped start ->reached Qz1d.entry_call start vvh_site b ->reached vvh_site b (function_body guestFn_process_unchecked_system_transaction)sys ->
guest_arenas b ->allocated_through(w2n hdr)(globals b) ->sponge_block_table b hdr ->
exists s,reached Qz1d.entry_call start validation_site s /\reached validation_site s (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas s /\allocated_through(w2n hdr)(globals s) /\FLOOKUP(locals s)(strlit "si")=FLOOKUP(locals b)(strlit "si") /\
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory s a=memory b a) /\sponge_block_table s hdr.
Proof.
intros M V Sys Arenas Floor Tab.
destruct(system_validation_table_frame_with_route start b sys hdr M V Sys Arenas Floor Tab)
as(s & Reach & _ & Path & A & Credit & Si & Keep & Table).
exists s;exact(conj Reach(conj Path(conj A(conj Credit(conj Si(conj Keep Table)))))).
Qed.

Theorem system_validation_table {F}(start b sys:state 64 F)hdr:
mapped start ->reached Qz1d.entry_call start vvh_site b ->reached vvh_site b (function_body guestFn_process_unchecked_system_transaction)sys ->
guest_arenas b ->allocated_through(w2n hdr)(globals b) ->sponge_block_table b hdr ->
exists s,reached Qz1d.entry_call start validation_site s /\reached validation_site s (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas s /\allocated_through(w2n hdr)(globals s) /\sponge_block_table s hdr.
Proof.
intros M V Sys A Floor Tab.
destruct(system_validation_table_frame start b sys hdr M V Sys A Floor Tab)as(t & Reach & Path & Arenas & Fw & _ & _ & Result);exists t;auto 8.
Qed.
End Qzca3.

Module Qzca4.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza01 Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qz5f Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0 Qzc6c.
Theorem initialized_system_validation_table input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
exists s hdr,reached Qz1d.entry_call start validation_site s /\reached validation_site s (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas s /\allocated_through(w2n hdr)(globals s) /\sponge_block_table s hdr.
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(initialized_validated_header_return input ctxt s0 k sys D Sys)as(h & hdr & ret & fin & Bind & At & End & Floor & Produce).
specialize(Produce lower Cut Prior Saved).
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in *.
change(reached(Seq panLang.Skip block_hash_allocation)out (function_body guestFn_process_unchecked_system_transaction)sys)in End.
destruct(system_scan_sequence panLang.Skip block_hash_allocation out sys eq_refl eq_refl (proj1(path_mapped _ _ _ _ M At)) End)as(s & Skip & Hit & Next).
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(system_versioned_table start out sys hdr lower M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At Hit) Next Floor Produce Prior Saved Cut)as(v & Visit & Rest & Av & Fv & Tv).
destruct(system_validation_table start v sys hdr M Visit Rest Av Fv Tv)as(last & Reach & Tail & A & F & T).
exists last,hdr;auto 8.
Qed.
End Qzca4.

Module Qzca5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz5 Qz7e Qz19d Qz123 Qz51 Qz52 Qz19e Qz45 Qz19f Qz1 Qz3d Qz72.
Open Scope N_scope.

Import lemmas.
Import extra.
Import Qz1a0.
Import Qz4c3 Qz1a3 Qz2fe Qz46 Qz4c4.






Section Workspace.
Context {F:Type} (root:prog 64) (start:state 64 F) (ws:N).






End Workspace.
End Qzca5.

Module Qzca6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Import Qz195 Qz2a5 Qz7 Qzc95 Qzc96 Qz400 Qzc94 Qza6 Qz2f9 Qz2ff Qz72.
Import extra.
Import Qza13 Qz50f Qz3fa.
Import Qz684 Qz50e Qz3e Qz7f Qz1ad.
Import Qzc9b Qz3ac Qz1a2 Qz63 Qz162 Qza10 Qz31c.
Import Qz65a Qz659 Qz50 Qz45 Qzc9e.
Import Qzc9f.
Import Qzca0 Qzc98.
Import Qzca5 Qz19d Qzc9d.


Example digit_writer_keys f key:division_writer f=true ->List.In key buffer_globals ->preserves_key key 9 f=true.
Proof. unfold division_writer;intros A K;apply Bool.orb_true_iff in A as[A|A];apply bool_decide_spec in A;subst;
destruct K as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. Qed.
End Qzca6.

Module Qzca7.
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
Import Qz69d Qz684 Qz5d1 Qz685 Qz69e.
Import Qz6af Qz183.
Import Qz6b0.
Import Qz2a0 Qz7f Qz6b1 Qz2f5 Qz6ad Qz6ae.
Import Qz6b2 Qz6b3 Qz6b4 Qz657.
Import Qz6b5 Qz682 Qzdb.
Import Qz9c9 Qz9ca.
Import Qz9cb Qz248 Qz2c8 Qz9b2 Qz321 Qz191 Qz400 Qz5f Qz72.

Import Qz9cd Qz9e5 Qz9cc Qz99a Qz436 Qz2ff Qz4da Qz40a.
Import Qz9e6 Qzc17 Qz5ea.
Theorem state_init_after_digits {F}(start s t:state 64 F) ret:
mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->reached Qz1d.entry_call start(function_body guestFn_state_init)s ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists bs ws,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals t)workspace_key=Some(ValWord ws) /\w2n ws+640<=w2n bs.
Proof.
intros M Base Zero Site Run;set(root:=function_body guestFn_state_init)in *.
destruct(checked_prefix_path _ _ _ _ block_factory_position root s s t ret (reached_root _ _) Run)as(u & last & Path & At & _ & Whole).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(block_record_digit_workspace start u block_creation M Base Zero eq_refl Visit)as(ws & W & bs & H & Low & Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80) block_state_fields u last ret eq_refl Whole)as(mid & Alloc & Init).
destruct(allocate_global_layout u mid _ 80 bs (proj1 Mu) H Hi eq_refl Alloc)as(_ & _ & _ & G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs,ws;split;[rewrite Gl,(run_keeps_key _ _ (proj1 block_pointer_after_init) (block_state_fields,mid) (proj1(mapped_preserved _ _ _ _ Alloc Mu)) initialized_block_key_frame _ _ Init);exact Bs|split;[|exact Low]].
rewrite Gl,(run_keeps_key _ _ workspace_table_checked (block_state_fields,mid)(proj1(mapped_preserved _ _ _ _ Alloc Mu)) eq_refl _ _ Init);cbn [snd];rewrite G,FLOOKUP_UPDATE;exact W.
Qed.
End Qzca7.

Module Qzca8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz436 Qz9e5.
Import Qz9ed Qzca7 Qz5eb Qz5ea Qz9e6 Qz99b Qz46b Qz9e2 Qz46c Qz2a0.
Definition block_after_digits {F}(s:state 64 F):=exists bs ws,
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)workspace_key=Some(ValWord ws) /\w2n ws+640<=w2n bs.
Theorem initialized_block_after_digits input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start initialized_attempt_tail st ->block_after_digits st.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(recover_sole_parent _ _ _ _ _ initialized_tail_parent (proj1 M) Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:initialized_attempt_tail<>Call(Some(None,None))(strlit "state_init")state_setup_args)by(vm_compute;discriminate);congruence. }
destruct(ordinary_call_exit _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=guest_table)by exact(path_code _ _ (proj1 M) _ _ P).
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(returned_discard_has_clock _ _ _ _ Returned). }
assert(E:reached Qz1d.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
exact(state_init_after_digits start _ _ _ M (declaration_base _ _ _ D) (declared_workspace_zero _ _ D) E Run).
Qed.
Example validation_after_init_checked:
forallb(cut_entry tail_marker (before_call "validate_header") safe_before_init)(functions guestAst)=true /\
before_cut tail_marker (before_call "validate_header") safe_before_init Qz1d.entry_call=true /\
before_cut tail_marker (before_call "validate_header") safe_before_init validation_site=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem initialized_validator_after_digits input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start validation_site s ->block_after_digits s.
Proof.
intros D start Site;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct validation_after_init_checked as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Site)as(q & st & K & Reach & From).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_after_digits input ctxt s0 k st D Reach)as(bs & ws & B & W & Room).
pose proof(path_code _ _ C _ _ Reach)as Cs.
exists bs,ws;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ st _ s Cs (proj2 block_pointer_after_init) From));exact B|].
split;[rewrite(proj2(reached_keeps_key _ _ workspace_table_checked initialized_attempt_tail st _ s Cs eq_refl From));exact W|exact Room].
Qed.
End Qzca8.

Module Qzca9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz436 Qz9e5.
Import Qz9ed.
Lemma sponge_block_table_owner_frame {F}(s t:state 64 F)(bs hp next:word 64):
sponge_block_table s hp ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n hp<=w2n next ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->sponge_block_table t next.
Proof.
intros(owner & tab & B & (D & Slot) & Low & Gap & Fit & Empty) Ptr Grow G Dom Mem;rewrite Ptr in B;injection B as <-.
exists bs,tab;split;[rewrite G;exact Ptr|split;[split;[rewrite Dom;exact D|unfold gas_cell;rewrite Mem;[exact Slot|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[exact Low|split;[exact Gap|split;[lia|]]];apply(bounded_empty_read_frame s t hp next bs tab Empty Grow Dom).
intros off Small;unfold gas_cell;rewrite Mem;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
Qed.
End Qzca9.

Module Qzcaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Import Qz195 Qz2a5 Qz7 Qzc95 Qzc96 Qz400 Qzc94 Qza6 Qz2f9 Qz2ff Qz72.
Import extra.
Import Qza13 Qz50f Qz3fa.
Import Qz684 Qz50e Qz3e Qz7f Qz1ad.
Import Qzc9b Qz3ac Qz1a2 Qz63 Qz162 Qza10 Qz31c.
Import Qz65a Qz659 Qz50 Qz45 Qzc9e.
Import Qzc9f.
Import Qzc98.
Import Qz19d Qzc9d.
Import Qzca6 Qzca8 Qzca9 Qz9ed Qz436 Qzc97 Qz2f5 Qzca0 Qzca5.
Definition header_digit_words {F}(s:state 64 F)(ws:word 64):=forall f (vs:list(panSem.v 64)) pc ls sh,division_writer f=true ->
lookup_code guest_table f vs=Some(pc,(ls,sh)) ->forall u v rv,reached header_body s pc u ->evaluate(pc,u)=(Some(panSem.Return rv),v) ->
forall a,w2n ws+640<=w2n a ->memory v a=memory u a.


Theorem returning_validation_words {F}(s t:state 64 F)(hdr:word 64) ws hp fp sp ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->w2n hdr<=w2n hp ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
header_digit_words s ws ->evaluate(header_body,s)=(Some(panSem.Return ret),t) ->
allocated_through(w2n hdr)(globals t) /\forall a,w2n ws+640<=w2n a ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a.
Proof.
intros M Ptr Order Floor S Writes Run.
set(I:=fun u:state 64 F=>arena_pointers u hp fp sp /\keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier /\
forall a,w2n ws+640<=w2n a ->w2n a+8<=w2n hdr ->memory u a=memory s a).
assert(Writers:returning_frame_calls header_body s I division_writer).
{ intros f vs pc ls sh H L u v val R E (P & Sc & Old).
assert(Keys:forall key,List.In key buffer_globals ->FLOOKUP(globals v)key=FLOOKUP(globals u)key)
by(intros key K;exact(Qz2a5.preserves_key_sound key 9 f (digit_writer_keys f key H K) vs pc ls sh L u v _ (path_code _ _ (proj1 M) _ _ R) E)).
unfold I,arena_pointers,keccak_scratch_layout in *;change(globals(state_frame v)) with(globals v).
rewrite !Keys by(simpl;auto 6);split;[exact P|split;[exact Sc|]].
intros a Low High;change(memory v a=memory s a);rewrite(Writes _ _ _ _ _ H L _ _ _ R E a ltac:(lia));exact(Old _ Low High). }
destruct installed_header_fee_prefix as(Route & Check).
destruct(checked_prefix_path _ _ _ _ Route _ _ _ _ _ (reached_root header_body s) Run)as(u & last & Path & Reach & _ & End).
destruct(fee_prefix_frame header_body s I (proj1 M) Writers _ _ _ _ Path (reached_root _ _) Check ltac:(unfold I;auto 6))as(Pu & Su & Old).
destruct(marked_validation_frame u last hp fp sp _ _ _ ret (path_mapped _ _ _ _ M Reach) Pu Order Su End)as(Pl & Sc & Keep).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ End)as(z & Body & Data);rewrite Run in Body;injection Body as <-.
pose proof(f_equal snd Data)as G;change(globals t=globals last)in G.
pose proof(f_equal fst Data)as Mem;change(memory t=memory last)in Mem.
split;[exists hp;rewrite G;split;[exact(proj1 Pl)|split;[exact Floor|exact(proj1(proj2 Order))]]|].
intros a A Above U;rewrite Mem,Keep by lia;exact(Old a A U).
Qed.
Theorem returning_validation_table {F}(s t:state 64 F)hdr bs ws hp fp sp ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->w2n hdr<=w2n hp ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n ws+640<=w2n bs ->sponge_block_table s hdr ->
header_digit_words s ws ->evaluate(header_body,s)=(Some(panSem.Return ret),t) ->
allocated_through(w2n hdr)(globals t) /\sponge_block_table t hdr.
Proof.
intros M Ptr Order Floor S B Room Tab Writes Run.
destruct(returning_validation_words s t hdr ws hp fp sp ret M Ptr Order Floor S Writes Run)as(H & Keep).
split;[exact H|apply(sponge_block_table_owner_frame s t bs hdr hdr Tab B (N.le_refl _))].
- exact(run_keeps_key _ _ (proj1 block_pointer_after_init)(header_body,s)(proj1 M) eq_refl _ _ Run).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- destruct Tab as(bs' & tab & B' & Slot & Base & _);rewrite B in B';injection B' as <-.
intros a A U;apply Keep;lia.
Qed.
End Qzcaa.

Module Qzcab.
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
Import Qz5e2 Qz436 Qz435 Qz43a.
Import Qz74c Qz1a2 Qz40a Qz400 Qz5dc Qz5db.
Import Qz384.
Import Qz2a0 Qzc98 Qz62f Qz60f Qz611 Qz440 Qz323 Qz2f7.
Definition header_validation_mark:=before_call "validate_header".
Example early_validation_exclusion:forallb(excluded_entry header_validation_mark early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma before_header_validation {F} a b(s u:state 64 F):code s=guest_table ->header_validation_mark(Seq a b)=false ->excludes_site header_validation_mark early_calls a=true ->
reached(Seq a b)s validation_site u ->exists t,evaluate(a,s)=(None,t) /\reached b t validation_site u.
Proof.
intros C Off Clean Path;destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)];[rewrite Eq in Off;discriminate Off|].
inversion Edge;subst;[pose proof(excluded_reach _ _ early_validation_exclusion _ _ _ _ C Clean Rest)as Bad;discriminate Bad|eauto].
Qed.
Theorem header_validation_scratch_layout {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->
reached Qz1d.entry_call s validation_site u ->keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Path;destruct(reach_first _ _ _ _ Path) as [(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x validation_site u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_header_validation first_initializer _ entry u C eq_refl eq_refl Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(before_header_validation sha_start _ a u Ca eq_refl eq_refl T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(before_header_validation sponge_start _ b u Cb eq_refl eq_refl T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge _ u T3).
Qed.
End Qzcab.

Module Qzcac.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza01 Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qz5f Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0 Qzc6c.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Theorem initialized_block_environment input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
exists en out hdr ws,reached Qz1d.entry_call start header_body en /\FLOOKUP(globals en)workspace_key=Some(ValWord ws) /\
reached Qz1d.entry_call start environment_setup out /\reached environment_setup out (function_body guestFn_process_unchecked_system_transaction)sys /\
(header_digit_words en ws ->allocated_through(w2n hdr)(globals out) /\sponge_block_table out hdr).
Proof.
intros D start Sys Cut Prior Saved.
destruct(initialized_system_validation_table input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hdr & Visit & Next & (hp & fp & sp & P & O) & (floor & Ptr & Low & High) & T).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(initialized_validator_after_digits input ctxt s0 k s D Visit)as(bs & ws & B & W & Room).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(header_validation_scratch_layout start s M(declaration_base _ _ _ D) Visit)as Sc.
change(reached(Seq validation_call environment_setup)s (function_body guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(q & u & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) validation_call _ _ sys (proj1 Ms) eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(validation_call,s)=(None,_) |- _=>pose proof E as Normal;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->)end.
assert(Fn:FLOOKUP guest_table(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(header_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(At:reached Qz1d.entry_call start header_body en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Normal)]]. }
eexists en,_,hdr,ws;split;[exact At|split;[exact W|split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|]]]].
intro Words;exact(returning_validation_table en mid hdr bs ws hp fp sp rv Ms P O Low Sc B Room T Words Body).
Qed.
End Qzcac.

Module Qzcad.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz2f5 Qz400 Qz434 Qz432 Qz72 Qz5f Qz4b Qz17 Qz3 Qz191 Qz2a0 Qz1a2 Qz7 Qz8c.
Import Qz1 Qz435 Qz63 Qz3af Qz3ac Qz401 Qz39b Qza4 Qz3fa.
Local Opaque evaluate guest_table.

Import Qz1a0 Qz19f Qz7f Qz4c Qz321 Qz3ac Qz1c8 Qz3b2 Qz2fd Qz40 Qz3f Qz196 Qz3c.



















Definition scan_digit_address:=match digits_step with Seq(If(Cmp _ (panLang.Load _ a) _) _ _) _=>a|_=>Const(n2w 0) end.
End Qzcad.

Module Qzcae.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz3 Qz5 Qz1 Qz3e Qz51 Qz123 Qz79b Qz17.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition lower_frame {F} key limit p:=forall(s t:state 64 F) base r,
mapped s ->has_word s key base ->w2n base+limit<dimword 64 ->
evaluate(p,s)=(r,t) ->forall a,w2n a<w2n base ->memory t a=memory s a.

Fixpoint lower_check key (leaf:prog 64->bool) (pure:mlstring->bool) (p:prog 64) :=
if leaf p then true else match p with
| Seq h t=>framed key h && lower_check key leaf pure h && lower_check key leaf pure t
| If _ a b=>lower_check key leaf pure a && lower_check key leaf pure b
| Dec k _ _ t=>negb(bool_decide(key=k)) && lower_check key leaf pure t
| DecCall k _ f _ t=>negb(bool_decide(key=k)) && pure f && lower_check key leaf pure t
| _=>false end.

Lemma lower_check_sound {F} key limit leaf pure :
(forall p,leaf p=true ->@lower_frame F key limit p) ->
@read_env F pure -> forall p,lower_check key leaf pure p=true ->@lower_frame F key limit p.
Proof.
intros Leaf Pure p;induction p;intro Q;cbn [lower_check] in Q;
match type of Q with context [if leaf ?x then _ else _] =>
destruct(leaf x) eqn:B;[exact(Leaf _ B)|] end;try discriminate Q.
all:intros st t base r M K Room E a Low;apply andb_true_iff in Q as (First & Last);
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[|injection E as <- <-;reflexivity];match type of E with context [if ?b then _ else _]=>destruct b end;[|injection E as <- <-;reflexivity].
destruct(evaluate(p,_)) as [o u] eqn:Sub;injection E as <- <-.
apply Bool.negb_true_iff in First;assert(Ne:key<>m) by (intro Eq;assert(Bb:bool_decide(key=m)=true) by (apply bool_decide_spec;exact Eq);congruence).
match type of Sub with evaluate(_,?entry)=_=>eapply(IHp Last entry _ base _ M ltac:(unfold has_word;cbn [set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact K) Room Sub _ Low) end.
- apply andb_true_iff in First as (Slot & Head).
destruct(evaluate(p1,st)) as [o u] eqn:H.
pose proof(IHp1 Head _ _ _ _ M K Room H a Low) as Mem.
destruct o;[injection E as <- <-;exact Mem|].
rewrite(IHp2 Last u t base _ (mapped_preserved _ _ _ _ H M) ltac:(unfold has_word;rewrite(framed_sound _ _ Slot _ _ _ H Logic.I);exact K) Room E a Low);exact Mem.
- destruct(eval st e) as [[[w]| | ]|];try solve[injection E as <- <-;reflexivity].
destruct(negb _);[eapply IHp1|eapply IHp2];eassumption.
- apply andb_true_iff in First as (Diff & Ok).
destruct(extra.OPT_MMAP _ _) as [vs|];[|injection E as <- <-;reflexivity].
rewrite(proj1 M) in E;destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as [o u] eqn:H.
pose proof(Pure _ Ok _ _ _ _ L (set_locals ls(dec_clock st)) _ _ (proj1 M) H) as Data.
assert(Mem:memory u=memory st) by exact(f_equal fst Data).
destruct o as [res|];[destruct res|];try solve[injection E as <- <-;apply equal_f;exact Mem].
destruct(_ && _)%bool;[|injection E as <- <-;apply equal_f;exact Mem].
destruct(evaluate(p,_)) as [o vstate] eqn:T;injection E as <- <-.
match type of T with evaluate(_,?entry)=_=>set(child:=entry) in * end.
apply Bool.negb_true_iff in Diff;assert(Ne:key<>m) by (intro Eq;assert(Bb:bool_decide(key=m)=true) by (apply bool_decide_spec;exact Eq);congruence).
change(memory vstate a=memory st a);rewrite(IHp Last child vstate base _ (mapped_preserved _ _ _ _ H M) ltac:(unfold child,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact K) Room T a Low);apply equal_f;exact Mem.
Qed.
End Qzcae.

Module Qzcaf.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3e Qz51 Qz123 Qz79b Qz17 Qzcae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition pt:=strlit "pt".
Definition infinity_call:prog 64:=Call (Some(None,None)) (strlit "ec_set_infinity") [Var Local pt].
Lemma infinity_call_frame {F}:@lower_frame F pt 95 infinity_call.
Proof.
intros s t base r M K Room E a Low.
unfold infinity_call in E;rewrite evaluate_eqn in E;cbn [evaluate_body OPT_MMAP eval] in E.
unfold has_word in K;rewrite K in E;cbn [option.OPTION_BIND] in E.
rewrite(proj1 M) in E;destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
assert(D:FLOOKUP guest_table(strlit "ec_set_infinity")=Some([(pt,One)],(function_body guestFn_ec_set_infinity,One))) by (vm_compute;reflexivity).
unfold lookup_code in L.
rewrite D in L.
match type of L with (if ?test then _ else _)=_=>destruct test eqn:Shapes end.
2:discriminate L.
injection L as <- <- <-.
destruct(clock s=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(_, _)) as [o u] eqn:H.
match type of H with evaluate(_,?entry)=_=>set(child:=entry) in * end.
assert(P:has_word child pt base) by (unfold child,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(point_initialiser_frame _ child u base o (or_introl eq_refl) M P ltac:(lia) H a Low) as Keep.
destruct o as [res|];[destruct res|];try destruct(negb _);injection E as <- <-;exact Keep.
Qed.

Definition is_infinity_call (p:prog 64):=match p with
|Call(Some(None,None)) f [Var Local k]=>bool_decide(f=strlit "ec_set_infinity") && bool_decide(k=pt)
|_=>false end.
Lemma is_infinity_call_spec p:is_infinity_call p=true ->p=infinity_call.
Proof.
destruct p;cbn [is_infinity_call];try discriminate.
destruct o as [[[dest|][handler|]]|];try discriminate.
destruct l as [|x [|y ys]];try discriminate;destruct x;try discriminate;destruct v;try discriminate.
intro H;apply andb_true_iff in H as (A & B);apply bool_decide_spec in A,B;subst;reflexivity.
Qed.
Definition point_leaf (p:prog 64):bool :=
stores_at_offsets pt 95 p || (is_infinity_call p || arithmetic_body(arithmetic_function 5)p).
Lemma point_leaf_sound {F} p:point_leaf p=true ->@lower_frame F pt 95 p.
Proof.
unfold point_leaf;intros H;apply Bool.orb_true_iff in H as [Stores|Other].
- exact(stores_at_offsets_preserve_below pt 95 p Stores).
- apply Bool.orb_true_iff in Other as [I|Pure].
+ apply is_infinity_call_spec in I;subst p;apply infinity_call_frame.
+ intros s t base r M K Room E a Low.
exact(f_equal (fun x=>fst x a) (arithmetic_body_sound _ (@arithmetic_functions_sound F 5) _ Pure _ _ _ (proj1 M) E)).
Qed.
Theorem ec_double_frame {F}:@lower_frame F pt 95 (function_body guestFn_ec_double).
Proof.
apply(lower_check_sound pt 95 point_leaf (arithmetic_function 5) (@point_leaf_sound F) (@arithmetic_functions_sound F 5)).
vm_compute;reflexivity.
Qed.
End Qzcaf.

Module Qzcb0.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3e Qz51 Qz123 Qz79b Qz17 Qzcae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzcaf.
Definition point_call_contract {F} f :=
forall (base:word 64) vs body ls sh,lookup_code guest_table f (ValWord base::vs)=Some(body,(ls,sh)) ->
FLOOKUP ls pt=Some(ValWord base) /\ @lower_frame F pt 95 body.
Lemma forwarded_point {F} key f es : @point_call_contract F f ->
@lower_frame F key 95 (Call(Some(None,None))f (Var Local key::es)).
Proof.
intros Fn s t base r M K Room E a Low.
rewrite evaluate_eqn in E;cbn [evaluate_body OPT_MMAP eval] in E;unfold has_word in K;rewrite K in E.
cbn [option.OPTION_BIND] in E;destruct(OPT_MMAP(eval s) es) as [vs|];[|injection E as <- <-;reflexivity].
cbn [option.OPTION_BIND] in E;rewrite(proj1 M) in E.
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock s=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as [o u] eqn:H;destruct(Fn _ _ _ _ _ L) as (Ptr & Frame).
pose proof(Frame (set_locals ls(dec_clock s)) u base o M Ptr Room H a Low) as Keep.
destruct o as [res|];[destruct res|];try destruct(negb _);injection E as <- <-;exact Keep.
Qed.

Lemma point_dispatch f params (b:prog 64) rt:
FLOOKUP guest_table f=Some(params,(b,rt)) ->forall (vs:list(v 64)) body ls sh,
lookup_code guest_table f vs=Some(body,(ls,sh)) ->
body=b /\ ls=(FEMPTY |++ list.ZIP (List.map fst params,vs)).
Proof.
intros D vs body ls sh L;unfold lookup_code in L;rewrite D in L.
match type of L with (if ?test then _ else _)=_=>destruct test end;[injection L as <- <- <-;auto|discriminate].
Qed.
Definition second_stage_point f:=bool_decide(f=strlit "ec_double") || bool_decide(f=strlit "ec_set_affine").
Lemma second_stage_contract {F} f:second_stage_point f=true ->@point_call_contract F f.
Proof.
intros Ok base vs body ls sh L;apply Bool.orb_true_iff in Ok as [Double|Affine].
- apply bool_decide_spec in Double;subst f.
assert(D:FLOOKUP guest_table(strlit "ec_double")=Some([(pt,One)],(function_body guestFn_ec_double,One))) by (vm_compute;reflexivity).
destruct(point_dispatch _ _ _ _ D _ _ _ _ L) as (-> & ->).
split;[destruct vs;cbn [list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|apply ec_double_frame].
- apply bool_decide_spec in Affine;subst f.
set(wide:=Comb[One;One;One;One]).
assert(D:FLOOKUP guest_table(strlit "ec_set_affine")=Some([(pt,One);(strlit "x",wide);(strlit "y",wide)],(function_body guestFn_ec_set_affine,One))) by (vm_compute;reflexivity).
destruct(point_dispatch _ _ _ _ D _ _ _ _ L) as (-> & ->).
split.
+ destruct vs as [|v [|w rest]];cbn [list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
+ intros s t ptr r M K Room E a Low;eapply (point_initialiser_frame _ _ _ _ _ (or_intror eq_refl));eassumption || lia.
Qed.

Definition forwarded_call (p:prog 64):=match p with
|Call(Some(None,None)) f (Var Local k::es)=>bool_decide(k=pt) && second_stage_point f
|_=>false end.
Lemma forwarded_call_sound {F} p:forwarded_call p=true ->@lower_frame F pt 95 p.
Proof.
destruct p;cbn [forwarded_call];try discriminate.
destruct o as [[[dest|][handler|]]|];try discriminate.
destruct l as [|x rest];try discriminate;destruct x;try discriminate;destruct v;try discriminate.
intros H;apply andb_true_iff in H as (K & Ok);apply bool_decide_spec in K;subst;apply forwarded_point,second_stage_contract,Ok.
Qed.
Definition affine_leaf p:=point_leaf p || forwarded_call p.
Lemma affine_leaf_sound {F} p:affine_leaf p=true ->@lower_frame F pt 95 p.
Proof. intro H;apply Bool.orb_true_iff in H as [A|B];[apply point_leaf_sound,A|apply forwarded_call_sound,B]. Qed.
Theorem ec_add_affine_frame {F}:@lower_frame F pt 95 (function_body guestFn_ec_add_affine).
Proof.
apply(lower_check_sound pt 95 affine_leaf (arithmetic_function 5) (@affine_leaf_sound F) (@arithmetic_functions_sound F 5)).
vm_compute;reflexivity.
Qed.
Theorem ec_to_affine_frame {F}:@lower_frame F pt 95 (function_body guestFn_ec_to_affine).
Proof.
apply(lower_check_sound pt 95 affine_leaf (arithmetic_function 7) (@affine_leaf_sound F) (@arithmetic_functions_sound F 7)).
vm_compute;reflexivity.
Qed.
End Qzcb0.

Module Qzcb1.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz2f5 Qz400 Qz434 Qz432 Qz72 Qz5f Qz4b Qz17 Qz3 Qz191 Qz2a0 Qz1a2 Qz7 Qz8c.
Import Qz1 Qz435 Qz63 Qz3af Qz3ac Qz401 Qz39b Qza4 Qz3fa.
Local Opaque evaluate guest_table.

Import Qz1a0 Qz19f Qz7f Qz4c Qz321 Qz3ac Qz1c8 Qz3b2 Qz2fd Qz40 Qz3f Qz196 Qz3c.
Import Qz1a3 Qzcad Qz2fe Qz4e8 Qzcb0.
Definition order_header:=Seq pack_digits scan_pair.



Definition workspace_address (off:N):exp 64:=Op asm.Add[Var Global(strlit "u256_ws");Const(n2w off)].
Lemma workspace_address_eval {F} (s:state 64 F) ws off:
FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->
eval s(workspace_address off)=Some(ValWord(ws+n2w off)%w).
Proof.
intros W;cbn [workspace_address eval OPT_MMAP];rewrite W.
change(Some(ValWord(ws+(n2w off+n2w 0))%w)=Some(ValWord(ws+n2w off)%w));rewrite(proj1 lemmas.WORD_ADD_0);reflexivity.
Qed.
End Qzcb1.

Module Qzcb2.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz2f5 Qz400 Qz434 Qz432 Qz72 Qz5f Qz4b Qz17 Qz3 Qz191 Qz2a0 Qz1a2 Qz7 Qz8c.
Import Qz1 Qz435 Qz63 Qz3af Qz3ac Qz401 Qz39b Qza4 Qz3fa.
Local Opaque evaluate guest_table.

Import Qz1a0 Qz19f Qz7f Qz4c Qz321 Qz3ac Qz1c8 Qz3b2 Qz2fd Qz40 Qz3f Qz196 Qz3c.
Import Qzcad Qz51 Qz52 Qz3e Qz13.
Import lemmas.
Definition digit_slot(base:word 64)(i:N):=(base+n2w(8*i))%w.
Lemma scan_digit_at {F}(s:state 64 F) base i:
i<8 ->has_word s(strlit "p")base ->has_word s(strlit "n")(n2w(i+1)) ->
eval s scan_digit_address=Some(ValWord(digit_slot base i)).
Proof.
intros B P Num;assert(i=0 \/i=1 \/i=2 \/i=3 \/i=4 \/i=5 \/i=6 \/i=7) by lia.
destruct H as[->|[->|[->|[->|[->|[->|[->| ->]]]]]]];
cbn [scan_digit_address digits_step function_body guestFn_digits_len body eval OPT_MMAP];rewrite P,Num;reflexivity.
Qed.
Lemma positive_digit_step {F}(s:state 64 F) base i w:
i<8 ->has_word s(strlit "p")base ->has_word s(strlit "n")(n2w(i+1)) ->
memaddrs s(digit_slot base i) ->memory s(digit_slot base i)=panSem.Word w ->w<>n2w 0 ->
evaluate(digits_step,s)=(Some(panSem.Return(ValWord(n2w(i+1)))),empty_locals s).
Proof.
intros B P Num Dom Cell Nz;pose proof(scan_digit_at s base i B P Num) as A.
assert(Read:eval s(panLang.Load One scan_digit_address)=Some(ValWord w)).
{ cbn [eval];rewrite A;cbn [ValWord is_wf_shape];unfold mem_load;cbn [mem_load_f ValWord];destruct(classical_dec (pred_set.IN (digit_slot base i) (memaddrs s))) as[In|Out];[rewrite Cell;reflexivity|contradiction]. }
change digits_step with (Seq(If(Cmp asm.NotEqual (panLang.Load One scan_digit_address)(Const(n2w 0)))(panLang.Return(Var Local(strlit "n")))Skip)(subtract_one(strlit "n"))).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _));cbn [evaluate_body].
assert(Test:eval s(Cmp asm.NotEqual (panLang.Load One scan_digit_address)(Const(n2w 0)))=Some(ValWord(n2w 1))).
{ remember(panLang.Load One scan_digit_address) as expr in Read |- *;cbn [eval];rewrite Read;cbn [ValWord asm.word_cmp];rewrite bool_decide_eq_false_2 by exact Nz;reflexivity. }
rewrite Test,(evaluate_eqn(panLang.Return _));cbn [evaluate_body eval];rewrite Num;reflexivity.
Qed.
Definition digit_loop:=While(positive_guard(strlit "n"))digits_step.
Lemma scan_cannot_pass_digit {F}(s t:state 64 F) base i w n r:
code s=guest_table ->i<8 ->i<w2n n ->has_word s(strlit "p")base ->has_word s(strlit "n")n ->
memaddrs s(digit_slot base i) ->memory s(digit_slot base i)=panSem.Word w ->w<>n2w 0 ->
evaluate(digit_loop,s)=(r,t) -> (r=None \/exists v,r=Some(panSem.Return v)) ->
exists k,r=Some(panSem.Return(ValWord k)) /\i<w2n k.
Proof.
remember(clock s) as c;revert s n Heqc;induction c as[c IH] using(well_founded_induction N.lt_wf_0).
intros s n -> C B Above P Num Dom Cell Nz E OK.
assert(G:eval s(positive_guard(strlit "n"))=Some(ValWord(n2w 1))).
{ cbn [positive_guard eval];rewrite Num;cbn [ValWord asm.word_cmp];rewrite word_lo_w2n;change(w2n(n2w 0:word 64)) with 0.
destruct(N.ltb_spec 0 (w2n n));[reflexivity|lia]. }
unfold digit_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite G,fix_clock_evaluate in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E.
destruct(clock s=?0) eqn:Cl;[injection E as <- <-;destruct OK as[Bad|[v Bad]];discriminate|apply N.eqb_neq in Cl].
destruct(evaluate(digits_step,dec_clock s)) as[[x|] u] eqn:Step.
- destruct(digits_step_exit (dec_clock s) u n x Num Step) as[->| ->];injection E as <- <-;[exists n;auto|destruct OK as[Bad|[v Bad]];discriminate].
- assert(Next:i+1<w2n n).
{ destruct(N.eq_dec (i+1)(w2n n)) as[Eq|Diff];[|lia].
assert(Slot:has_word (dec_clock s)(strlit "n")(n2w(i+1))) by(rewrite Eq,n2w_w2n;exact Num).
rewrite(positive_digit_step (dec_clock s) base i w B P Slot Dom Cell Nz) in Step;discriminate. }
pose proof(digits_effect (dec_clock s) n Num) as Delta;rewrite Step in Delta.
pose proof(evaluate_clock _ _ _ _ Step) as Time;change(clock u<=clock s-1) in Time.
apply(IH (clock u) ltac:(lia) u (n-n2w 1)%w eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Step) C) B).
+ rewrite word_sub_w2n;[change(w2n(n2w 1:word 64)) with 1;lia|apply WORD_LS;change(1<=w2n n);lia].
+ unfold has_word;rewrite(framed_sound (strlit "p") digits_step eq_refl _ _ _ Step Logic.I);exact P.
+ exact Delta.
+ rewrite(proj1(evaluate_invariants _ _ _ _ Step));exact Dom.
+ pose proof(read_only_sound no_reads no_reads_sound digits_step eq_refl (dec_clock s) u _ C Step) as Pure.
rewrite(f_equal fst Pure:memory u=memory (dec_clock s));exact Cell.
+ exact Nz.
+ exact E.
+ exact OK.
Qed.
Theorem nonzero_packed_length {F}(s t:state 64 F) base i w ret:
code s=guest_table ->i<8 ->has_word s(strlit "p")base ->has_word s(strlit "n")(n2w 8) ->
memaddrs s(digit_slot base i) ->memory s(digit_slot base i)=panSem.Word w ->w<>n2w 0 ->
evaluate(function_body guestFn_digits_len,s)=(Some(panSem.Return ret),t) ->
exists k,ret=ValWord k /\ i<w2n k<=8.
Proof.
intros C B P Num Dom Cell Nz Run.
destruct(digits_length_result s t (n2w 8) ret Num Run) as(k & -> & Hi).
exists k;split;[reflexivity|split;[|exact Hi]].
change(function_body guestFn_digits_len) with (Seq digit_loop (panLang.Return(Const(n2w 0)))) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(digit_loop,s)) as[[r|] u] eqn:L.
- injection Run as -> ->.
destruct(scan_cannot_pass_digit s t base i w (n2w 8) _ C B B P Num Dom Cell Nz L (or_intror(ex_intro _ _ eq_refl))) as(v & [= ->] & V);exact V.
- destruct(scan_cannot_pass_digit s u base i w (n2w 8) _ C B B P Num Dom Cell Nz L (or_introl eq_refl)) as(v & Bad & _);discriminate.
Qed.
End Qzcb2.

Module Qzcb3.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz2f5 Qz400 Qz434 Qz432 Qz72 Qz5f Qz4b Qz17 Qz3 Qz191 Qz2a0 Qz1a2 Qz7 Qz8c.
Import Qz1 Qz435 Qz63 Qz3af Qz3ac Qz401 Qz39b Qza4 Qz3fa.
Local Opaque evaluate guest_table.

Import Qz1a0 Qz19f Qz7f Qz4c Qz321 Qz3ac Qz1c8 Qz3b2 Qz2fd Qz40 Qz3f Qz196 Qz3c.
Import Qzcad Qz51 Qz52 Qz3e Qz13.
Import lemmas.
Import Qzcb2 Qz46.
Definition packed_rhs i:exp 64:=let limb:=RField (i/2)(Var Local(strlit "a")) in
if N.odd i then panLang.Shift ast.Lsr limb (Const(n2w 32)) else Op asm.And [limb;Const(n2w 4294967295)].
Definition lane_mark i(p:prog 64):=match p with Seq(Store a _) _=>match fixed_offset(strlit "p")a with Some off=>off=?8*i|_=>false end|_=>false end.
Lemma pack_lane_schema i:i<8 ->exists a tail offsets,
prefix_target(lane_mark i)[strlit "p";strlit "a"](function_body guestFn_u256_to_digits)=Some(Seq(Store a(packed_rhs i))tail) /\
fixed_offset(strlit "p")a=Some(8*i) /\fixed_stores(strlit "p")tail=Some offsets /\
forallb(fun j=> (8*i<?j) && (j<=?56))offsets=true.
Proof.
intro B;assert(i=0 \/i=1 \/i=2 \/i=3 \/i=4 \/i=5 \/i=6 \/i=7) by lia.
destruct H as[->|[->|[->|[->|[->|[->|[->| ->]]]]]]];eexists; eexists;eexists;repeat split;reflexivity.
Qed.
Theorem packed_digit_written {F}(s t:state 64 F) base i w ret:
i<8 ->w2n base+64<=dimword 64 ->has_word s(strlit "p")base ->eval s(packed_rhs i)=Some(ValWord w) ->
evaluate(function_body guestFn_u256_to_digits,s)=(Some(panSem.Return ret),t) ->
memaddrs t(digit_slot base i) /\memory t(digit_slot base i)=panSem.Word w.
Proof.
intros B Room Base Value Run;destruct(pack_lane_schema i B) as(a & tail & offsets & Route & Addr & Stores & More).
destruct(checked_prefix_path _ _ _ _ Route _ _ _ _ _ (reached_root _ s) Run) as(u & last & Path & R & Slots & End).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ End) as(orig & Total & Same);rewrite Run in Total;injection Total as <-.
destruct(return_after_store _ _ _ _ _ _ End) as(z & Write & Tail).
assert(P:has_word u(strlit "p")base) by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact Base).
assert(A:eval u(packed_rhs i)=Some(ValWord w)).
{ unfold packed_rhs in *;destruct(N.odd i);cbn [eval OPT_MMAP] in Value |- *;rewrite(Slots _ (or_intror(or_introl eq_refl)));exact Value. }
destruct(stored_word _ _ _ _ _ _ (fixed_address _ _ _ _ _ Addr P) A Write) as(Dom & Written & _).
split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run)),<-(reached_domain _ _ _ _ R);exact Dom|].
rewrite(f_equal fst Same:memory t=memory last).
assert(Pz:has_word z(strlit "p")base) by(unfold has_word;rewrite(framed_sound (strlit "p")(Store a(packed_rhs i)) eq_refl _ _ _ Write Logic.I);exact P).
rewrite(fixed_stores_sound _ _ _ Stores z last base (digit_slot base i) (Some(panSem.Return ret)) Pz);[exact Written| |exact Tail].
intros j In Eq;apply forallb_forall with (x:=j) in More;[|exact In];apply andb_true_iff in More as(Lt & Le);apply N.ltb_lt in Lt;apply N.leb_le in Le.
apply(f_equal w2n) in Eq;unfold digit_slot in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
End Qzcb3.

Module Qzcb4.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz2f5 Qz400 Qz434 Qz432 Qz72 Qz5f Qz4b Qz17 Qz3 Qz191 Qz2a0 Qz1a2 Qz7 Qz8c.
Import Qz1 Qz435 Qz63 Qz3af Qz3ac Qz401 Qz39b Qza4 Qz3fa.
Local Opaque evaluate guest_table.

Import Qz1a0 Qz19f Qz7f Qz4c Qz321 Qz3ac Qz1c8 Qz3b2 Qz2fd Qz40 Qz3f Qz196 Qz3c.
Import Qzcad Qz51 Qz52 Qz3e Qz13.
Import lemmas.
Import Qzcb2 Qzcb3.
Definition limb_field j:=RField j (Var Local(strlit "a")):exp 64.
Lemma limb_halves {F}(s:state 64 F) j x:j<4 ->eval s(limb_field j)=Some(ValWord x) ->
eval s(packed_rhs(2*j))=Some(ValWord(n2w(w2n x mod 2^32))) /\
eval s(packed_rhs(2*j+1))=Some(ValWord(word_lsr x 32)).
Proof.
intros B V;assert(Shape:packed_rhs(2*j)=Op asm.And[limb_field j;Const(n2w 4294967295)] /\packed_rhs(2*j+1)=panLang.Shift ast.Lsr (limb_field j)(Const(n2w 32))).
{ assert(j=0 \/j=1 \/j=2 \/j=3) by lia;destruct H as[->|[->|[->| ->]]];split;reflexivity. }
destruct Shape as[-> ->];split;cbn [eval OPT_MMAP];rewrite V;[|reflexivity].
change(Some(ValWord(word_and x(n2w 4294967295)))=Some(ValWord(n2w(w2n x mod 2^32)))).
unfold word_and;change(w2n(n2w 4294967295:word 64)) with (N.ones 32);rewrite N.land_ones;reflexivity.
Qed.
Lemma nonzero_limb_has_digit {F}(s:state 64 F) j x:j<4 ->eval s(limb_field j)=Some(ValWord x) ->x<>n2w 0 ->
exists i w,i<8 /\eval s(packed_rhs i)=Some(ValWord w) /\w<>n2w 0.
Proof.
intros J E Nz;destruct(limb_halves s j x J E) as(Low & High).
destruct(decide(n2w(w2n x mod 2^32)=n2w 0:>word 64)) as[Z|N].
- exists (2*j+1),(word_lsr x 32);split;[lia|split;[exact High|]];intro Hz.
apply(f_equal w2n) in Z,Hz;rewrite w2n_lsr in Hz;change(w2n(n2w 0:word 64)) with 0 in Z,Hz.
rewrite w2n_n2w,N.mod_small in Z by (pose proof(N.mod_lt (w2n x)(2^32) ltac:(discriminate));change(dimword 64) with 18446744073709551616;change(2^32) with 4294967296 in *;lia).
pose proof(N.div_mod (w2n x)(2^32) ltac:(discriminate)) as Parts;apply Nz;rewrite <-(n2w_w2n x) at 1;f_equal;lia.
- exists(2*j),(n2w(w2n x mod 2^32));split;[lia|auto].
Qed.
Theorem nonzero_packed_divisor {F}(s t:state 64 F) base j x ret:
j<4 ->eval s(limb_field j)=Some(ValWord x) ->x<>n2w 0 ->
w2n base+64<=dimword 64 ->has_word s(strlit "p")base ->
evaluate(function_body guestFn_u256_to_digits,s)=(Some(panSem.Return ret),t) ->
exists i w,i<8 /\memaddrs t(digit_slot base i) /\memory t(digit_slot base i)=panSem.Word w /\w<>n2w 0.
Proof.
intros J E Nz Room P Run;destruct(nonzero_limb_has_digit s j x J E Nz) as(i & w & B & Value & Nonzero).
destruct(packed_digit_written s t base i w ret B Room P Value Run);exists i,w;auto.
Qed.
End Qzcb4.

Module Qzcb5.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz2f5 Qz400 Qz434 Qz432 Qz72 Qz5f Qz4b Qz17 Qz3 Qz191 Qz2a0 Qz1a2 Qz7 Qz8c.
Import Qz1 Qz435 Qz63 Qz3af Qz3ac Qz401 Qz39b Qza4 Qz3fa.
Local Opaque evaluate guest_table.

Import Qz1a0 Qz19f Qz7f Qz4c Qz321 Qz3ac Qz1c8 Qz3b2 Qz2fd Qz40 Qz3f Qz196 Qz3c.
Import Qz1a3 Qzcad Qz2fe Qz4e8 Qzcb0.
Import Qzcb1 Qzcb2 Qzcb4.
Definition divisor_nonzero {F}(s:state 64 F) key:=exists j x,j<4 /\eval s(RField j(Var Local key))=Some(ValWord x) /\x<>n2w 0.
End Qzcb5.

Module Qzcb6.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz2f5 Qz400 Qz434 Qz432 Qz72 Qz5f Qz4b Qz17 Qz3 Qz191 Qz2a0 Qz1a2 Qz7 Qz8c.
Import Qz1 Qz435 Qz63 Qz3af Qz3ac Qz401 Qz39b Qza4 Qz3fa.
Local Opaque evaluate guest_table.

Import Qz1a0 Qz19f Qz7f Qz4c Qz321 Qz3ac Qz1c8 Qz3b2 Qz2fd Qz40 Qz3f Qz196 Qz3c.
Import Qz1a3 Qzcad Qz2fe Qz4e8 Qzcb0.
Import Qzcb1 Qzcb2 Qzcb4.
Import Qzcb5 Qz194 Qz4be Qz4bf Qz46c.
Definition divisor_wrapper:=function_body guestFn_u256_divmod.
Definition divisor_zero_guard:=match divisor_wrapper with Seq g _=>g|_=>panLang.Skip end.
Definition input_limb i:exp 64:=RField i (Var Local(strlit "b")).
Lemma passed_divisor_guard {F}(s t:state 64 F):
evaluate(divisor_zero_guard,s)=(None,t) ->divisor_nonzero s(strlit "b").
Proof.
change divisor_zero_guard with (If(Cmp asm.Equal (Op asm.Or [input_limb 0;input_limb 1;input_limb 2;input_limb 3])(panLang.Const(n2w 0)))
(panLang.Return(panLang.RStruct [panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]))panLang.Skip).
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body eval OPT_MMAP] in E.
destruct(eval s(input_limb 0)) as[a|] eqn:A;[|discriminate E].
destruct(eval s(input_limb 1)) as[b|] eqn:B;[|discriminate E].
destruct(eval s(input_limb 2)) as[c|] eqn:C;[|discriminate E].
destruct(eval s(input_limb 3)) as[d|] eqn:D;[|discriminate E].
destruct a as[[x]| |],b as[[y]| |],c as[[z]| |],d as[[w]| |];try discriminate E.
destruct(decide(x=n2w 0)) as[->|X];[|exists 0,x;split;[lia|auto]].
destruct(decide(y=n2w 0)) as[->|Y];[|exists 1,y;split;[lia|auto]].
destruct(decide(z=n2w 0)) as[->|Z];[|exists 2,z;split;[lia|auto]].
destruct(decide(w=n2w 0)) as[->|W];[|exists 3,w;split;[lia|auto]].
change(evaluate(panLang.Return(panLang.RStruct [panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]),s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;lazymatch type of E with context[eval ?st ?ex]=>destruct(eval st ex) end;[lazymatch type of E with context[if ?b then _ else _]=>destruct b end|];discriminate E.
Qed.
End Qzcb6.

Module Qzcb7.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz2f5 Qz400 Qz434 Qz432 Qz72 Qz5f Qz4b Qz17 Qz3 Qz191 Qz2a0 Qz1a2 Qz7 Qz8c.
Import Qz1 Qz435 Qz63 Qz3af Qz3ac Qz401 Qz39b Qza4 Qz3fa.
Local Opaque evaluate guest_table.

Import Qz1a0 Qz19f Qz7f Qz4c Qz321 Qz3ac Qz1c8 Qz3b2 Qz2fd Qz40 Qz3f Qz196 Qz3c.
Import Qz1a3 Qzcad Qz2fe Qz4e8 Qzcb0.
Import Qzcb1 Qzcb2 Qzcb4.
Import Qzcb5 Qz194 Qz4be Qz4bf Qz46c.
Import Qzcb6 Qz1d Qz5.
Definition packed_call_site:=match find_binding(strlit "r")divisor_wrapper with Some q=>q|_=>panLang.Skip end.
Definition packed_call_marker(p:prog 64):=match p with DecCall k _ f [_;Const w;Var Local b] _=>
bool_decide(f=strlit "digits_divmod") &&bool_decide(k=strlit "r") &&bool_decide(b=strlit "b") &&bool_decide(w=n2w 8)|_=>false end.
Definition wrapper_route:=[seq_second;binding_tail;seq_second;seq_second;declaration_tail;seq_second].
Example reached_pack_route:unique_route wrapper_route packed_call_marker divisor_wrapper packed_call_site /\
slot_route(strlit "b")wrapper_route divisor_wrapper=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem reached_denominator_nonzero {F}(start s:state 64 F):code start=guest_table ->
reached Qz1d.entry_call start packed_call_site s ->divisor_nonzero s(strlit "b").
Proof.
intros C At;destruct reached_pack_route as(U & Slot).
destruct(recover_route _ _ _ _ _ _ U C At) as(v & V & Path).
pose proof(lexical_slot _ _ _ _ _ _ _ U Slot (path_code _ _ C _ _ V) Path) as Same.
destruct Path as(q & u & [= <-] & Edge & _).
assert(Selected:evaluate(divisor_zero_guard,v)=(None,u)) by(inversion Edge;subst;assumption).
destruct(passed_divisor_guard _ _ Selected) as(j & x & J & D & X).
exists j,x;split;[exact J|split;[cbn [eval] in D |- *;rewrite Same;exact D|exact X]].
Qed.
End Qzcb7.

Module Qzcb8.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz2f5 Qz400 Qz434 Qz432 Qz72 Qz5f Qz4b Qz17 Qz3 Qz191 Qz2a0 Qz1a2 Qz7 Qz8c.
Import Qz1 Qz435 Qz63 Qz3af Qz3ac Qz401 Qz39b Qza4 Qz3fa.
Local Opaque evaluate guest_table.

Import Qz1a0 Qz19f Qz7f Qz321 Qz3ac Qz1c8 Qz3b2 Qz2fd Qz3f Qz196 Qz3c.
Import Qz1a3 Qzcad Qz2fe Qz4e8 Qzcb0.
Import Qzcb1 Qzcb2 Qzcb4.
Import Qz60 Qz18 Qz123 Qz51 Qz3e Qz3d Qz4c Qz1b Qz40 Qz13 Qz39b.
Local Lemma normal_binding_shape {F} key sh f es tail (s t:state 64 F) vs pc ls rt val mid:
evaluate(DecCall key sh f es tail,s)=(None,t) ->OPT_MMAP(eval s)es=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->shape_of val=sh.
Proof.
intros R Args L D;rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite Args,L in R;destruct(clock s=?0);[discriminate R|].
rewrite fix_clock_evaluate,D in R;destruct(_ && _)%bool eqn:Sh;[apply Bool.andb_true_iff in Sh as(X & _);apply bool_decide_spec in X;exact X|discriminate R].
Qed.
Definition quotient_cell(q j:word 64):=indexed_word q j 8.
Theorem short_round_frame {F}(s t:state 64 F) q j:
code s=guest_table ->has_word s(strlit "q")q ->has_word s(strlit "j")j ->0<w2n j ->
evaluate(Seq(subtract_one(strlit "j"))short_division_rest,s)=(None,t) ->
has_word t(strlit "j")(j-n2w 1)%w /\has_word t(strlit "q")q /\
(exists k,has_word t(strlit "k")k) /\
forall addr,addr<>quotient_cell q (j-n2w 1)%w ->memory t addr=memory s addr.
Proof.
intros C Q J Pos Run;destruct(seq_done _ _ _ _ Run) as(u & Sub & Rest).
pose proof(countdown_running (strlit "j") short_division_rest s t j None eq_refl J Run (or_introl eq_refl)) as Jt.
destruct(assignment_state _ _ _ _ Sub) as(value & Read & ->).
pose proof(subtract_state (strlit "j") s j J) as Ju;rewrite Sub in Ju.
set(u:=set_var(strlit "j")value s) in *.
assert(Qu:has_word u(strlit "q")q) by(unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Q).
destruct(normal_bind _ _ _ _ _ _ _ Rest) as(vs & pc & ls & rt & val & z & end_ & Args & L & D & Tail & ->).
assert(Shape:shape_of val=Comb[One;One]) by(eapply normal_binding_shape;[exact Rest|exact Args|exact L|exact D]).
destruct(shaped_pair val Shape) as[a [b ->]].
assert(Pure:memory_globals z=memory_globals u).
{ exact(arithmetic_functions_sound 5 (strlit "div64by32") ltac:(vm_compute;reflexivity) vs pc ls rt ltac:(rewrite <-C;exact L) (set_locals ls(dec_clock u)) z _ C D). }
lazymatch type of Tail with evaluate(_,?en)=_=>set(en_:=en) in * end.
destruct(seq_done _ _ _ _ Tail) as(v & Store & Assign).
assert(Qe:has_word en_(strlit "q")q /\has_word en_(strlit "j")(j-n2w 1)%w) by(unfold en_,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Pair:FLOOKUP(locals en_)(strlit "qr")=Some(panSem.RStruct[ValWord a;ValWord b])) by(unfold en_;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(A:eval en_(RField 0(local_arg "qr"))=Some(ValWord a)) by(cbn [local_arg eval];rewrite Pair;reflexivity).
destruct(stored_word _ _ _ _ _ _ (indexed_eval en_ (strlit "q")(strlit "j") q (j-n2w 1)%w 8 (proj1 Qe)(proj2 Qe)) A Store) as(_ & _ & Frame).
destruct(assignment_state _ _ _ _ Assign) as(k & K & ->).
assert(Pv:FLOOKUP(locals v)(strlit "qr")=FLOOKUP(locals en_)(strlit "qr")) by(lazymatch type of Store with evaluate(?cmd,_)=_=>exact(framed_sound (strlit "qr") cmd eq_refl _ _ _ Store Logic.I) end).
cbn [local_arg eval] in K;rewrite Pv,Pair in K;injection K as <-.
split;[exact Jt|split].
- unfold has_word;rewrite(framed_sound (strlit "q") (Seq(subtract_one(strlit "j"))short_division_rest) eq_refl _ _ _ Run Logic.I);exact Q.
- split;[exists b;unfold has_word,leave_local;cbn [set_var set_locals locals];rewrite FLOOKUP_pan_res_var_thm,FLOOKUP_UPDATE;reflexivity|].
intros addr Sep;change(memory v addr=memory s addr);rewrite Frame by exact Sep;change(memory z addr=memory s addr);rewrite(f_equal fst Pure:memory z=memory u);reflexivity.
Qed.
End Qzcb8.

Module Qzcb9.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz2f5 Qz400 Qz434 Qz432 Qz72 Qz5f Qz4b Qz17 Qz3 Qz191 Qz2a0 Qz1a2 Qz7 Qz8c.
Import Qz1 Qz435 Qz63 Qz3af Qz3ac Qz401 Qz39b Qza4 Qz3fa.
Local Opaque evaluate guest_table.

Import Qz1a0 Qz19f Qz7f Qz321 Qz3ac Qz1c8 Qz3b2 Qz2fd Qz3f Qz196 Qz3c.
Import Qz1a3 Qzcad Qz2fe Qz4e8 Qzcb0.
Import Qzcb1 Qzcb2 Qzcb4.
Import Qz60 Qzc92 Qz123 Qz51 Qz3e Qz3d Qz4c Qz1b Qz40 Qz13 Qz39b.
Import Qz73c Qzcb8 Qz465 Qz6f.
Import lemmas.
Lemma quotient_address_below q j addr:w2n q+8*w2n j+8<=w2n addr -> quotient_cell q j<>addr.
Proof.
intros Hi Eq;pose proof(w2n_lt addr) as Fit;pose proof(array_slot_number q (w2n j) ltac:(lia)) as Pos.
rewrite n2w_w2n in Pos;unfold quotient_cell in Eq;rewrite Eq in Pos;lia.
Qed.
Theorem short_loop_above {F}(s t:state 64 F) q j k addr:
code s=guest_table ->has_word s(strlit "q")q ->has_word s(strlit "j")j ->has_word s(strlit "k")k ->
w2n q+8*w2n j<=w2n addr ->evaluate(short_division_loop,s)=(None,t) ->
(exists kw,has_word t(strlit "k")kw) /\memory t addr=memory s addr.
Proof.
remember(clock s) as fuel;revert s j k Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s j k -> C Q J K Room Run.
change short_division_loop with (While(positive_guard(strlit "j"))(Seq(subtract_one(strlit "j"))short_division_rest)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s _) as[[[v]| |]|] eqn:G;try discriminate Run.
destruct(negb _) eqn:Active;[|injection Run as <-;split;[eauto|reflexivity]].
apply Bool.negb_true_iff in Active;destruct(positive_guard_word _ _ _ G ltac:(intro Eq;subst v;discriminate Active)) as(w & Slot & Pos).
unfold has_word in Slot;rewrite J in Slot;injection Slot as <-.
destruct(clock s=?0) eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
destruct(evaluate(Seq _ _,dec_clock s)) as[[r|]u] eqn:Body.
- pose proof(byte_flow_sound (Seq(subtract_one(strlit "j"))short_division_rest) eq_refl (dec_clock s) u _ Body) as Flow;destruct r;try contradiction;discriminate Run.
- destruct(short_round_frame (dec_clock s) u q j C Q J Pos Body) as(Ju & Qu & (kw & Ku) & W).
assert(Decr:w2n(j-n2w 1)%w=w2n j-1) by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(1<=w2n j);lia]).
pose proof(evaluate_clock _ _ _ _ Body) as Time;change(clock u<=clock s-1) in Time.
destruct(IH (clock u) ltac:(lia) u (j-n2w 1)%w kw eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Body)C) Qu Ju Ku ltac:(lia) Run) as(Out & Mem).
split;[exact Out|rewrite Mem;apply W;intro Eq;apply(quotient_address_below q (j-n2w 1)%w addr ltac:(lia));symmetry;exact Eq].
Qed.
End Qzcb9.

Module Qzcba.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz2f5 Qz400 Qz434 Qz432 Qz72 Qz5f Qz4b Qz17 Qz3 Qz191 Qz2a0 Qz1a2 Qz7 Qz8c.
Import Qz1 Qz435 Qz63 Qz3af Qz3ac Qz401 Qz39b Qza4 Qz3fa.
Local Opaque evaluate guest_table.

Import Qz1a0 Qz19f Qz7f Qz321 Qz3ac Qz1c8 Qz3b2 Qz2fd Qz3f Qz196 Qz3c.
Import Qz1a3 Qzcad Qz2fe Qz4e8 Qzcb0.
Import Qzcb1 Qzcb2 Qzcb4.
Import Qz60 Qz18 Qz123 Qz51 Qz3e Qz3d Qz4c Qz1b Qz40 Qz13 Qz39b.
Import Qz2ff Qzcb9 Qz465 Qz49 Qz50f.
Lemma short_case_frame {F}(s t:state 64 F) q r m addr ret:
code s=guest_table ->has_word s(strlit "q")q ->has_word s(strlit "r")r ->has_word s(strlit "m")m ->
w2n q+8*w2n m<=w2n addr ->r<>addr ->evaluate(short_case,s)=(Some(panSem.Return ret),t) ->
memory t addr=memory s addr.
Proof.
intros C Q Rem M Above Sep E;destruct(returned_decl _ _ _ _ _ _ _ E) as(d & z & _ & D & ->).
destruct(returned_decl _ _ _ _ _ _ _ D) as(k & last & [= <-] & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(h:=st) in * end.
destruct(returning_sequence short_assign _ h last ret eq_refl Body) as(b & Init & Tail).
destruct(assignment_state _ _ _ _ Init) as(val & V & ->).
assert(val=ValWord m) by(unfold short_assign in *;cbn [eval local_arg] in V;unfold h in V;cbn [locals set_var set_locals] in V;rewrite !FLOOKUP_UPDATE,M in V;injection V as <-;reflexivity).
subst val;set(b:=set_var(strlit "j")(ValWord m)h) in *.
destruct(seq_return_after short_division_loop short_finish b last ret (fun a z v E=>byte_flow_sound short_division_loop eq_refl a z _ E) Tail) as(u & Loop & End).
assert(Slots:has_word b(strlit "q")q /\has_word b(strlit "r")r /\has_word b(strlit "j")m /\has_word b(strlit "k")(n2w 0)) by(unfold b,h,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Slots as(Qb & Rb & Jb & Kb).
destruct(short_loop_above b u q m (n2w 0) addr C Qb Jb Kb Above Loop) as((kw & Ku) & Mem).
assert(Ru:has_word u(strlit "r")r) by(unfold has_word;rewrite(framed_sound (strlit "r") short_division_loop eq_refl _ _ _ Loop Logic.I);exact Rb).
destruct(return_after_store _ _ _ _ _ _ End) as(v & Write & Exit).
destruct(stored_word u v (local_arg "r")(local_arg "k")r kw Ru Ku Write) as(_ & _ & Frame).
apply returned_empty_locals in Exit;subst last;change(memory v addr=memory s addr);rewrite Frame by congruence;exact Mem.
Qed.
Theorem single_digit_workspace_frame {F}(s t:state 64 F) q r m addr ret:
code s=guest_table ->has_word s(strlit "n")(n2w 1) ->has_word s(strlit "q")q ->has_word s(strlit "r")r ->has_word s(strlit "m")m ->
w2n q+8*w2n m<=w2n addr ->r<>addr ->evaluate(function_body guestFn_divmnu,s)=(Some(panSem.Return ret),t) ->
memory t addr=memory s addr.
Proof.
intros C Nn Q R M Above Sep E;rewrite div_dispatch_shape in E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(i & z & [= <-] & D & ->).
destruct(returned_decl _ _ _ _ _ _ _ D) as(j & last & [= <-] & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(h:=st) in * end.
assert(Slots:has_word h(strlit "n")(n2w 1) /\has_word h(strlit "q")q /\has_word h(strlit "r")r /\has_word h(strlit "m")m)
by(unfold h,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Slots as(Nh & Qh & Rh & Mh).
assert(G:eval h short_test=Some(ValWord(n2w 1))) by(cbn [short_test eval local_arg];rewrite Nh;reflexivity).
rewrite(evaluate_eqn div_dispatch) in Body;cbn [div_dispatch evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Body;cbn [evaluate_body] in Body;rewrite G in Body.
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in Body.
destruct(evaluate(short_case,h)) as[[exit|]u] eqn:Branch.
- injection Body as -> ->;exact(short_case_frame h last q r m addr ret C Qh Rh Mh Above Sep Branch).
- exfalso;exact(ends_with_return_sound short_case eq_refl h u Branch).
Qed.
End Qzcba.

Module Qzcbb.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz2f5 Qz400 Qz434 Qz432 Qz72 Qz5f Qz4b Qz17 Qz3 Qz191 Qz2a0 Qz1a2 Qz7 Qz8c.
Import Qz1 Qz435 Qz63 Qz3af Qz3ac Qz401 Qz39b Qza4 Qz3fa.
Local Opaque evaluate guest_table.

Import Qz1a0 Qz19f Qz7f Qz4c Qz321 Qz3ac Qz1c8 Qz3b2 Qz2fd Qz40 Qz3f Qz196 Qz3c.
Import Qz1a3 Qzcad Qz2fe Qzcb0.
Import Qzcb1 Qzcb2 Qzcb4.
Import Qzcb5 Qz194 Qz4be Qz4bf Qz46c.
Import Qzcb6 Qz1d Qz5.
Import Qzcb7.
Import Qzcba Qzcb9 Qz46 Qz123 Qz4e8.
Theorem divider_call_above {F}(s t:state 64 F) q r m n addr:
code s=guest_table ->has_word s(strlit "q")q ->has_word s(strlit "r")r ->has_word s(strlit "mm")m ->has_word s(strlit "n")n ->
0<w2n n<=w2n m ->w2n m<=8 ->w2n q+8*w2n m<=w2n addr ->r<>addr ->
(forall en out ret,reached divide_call s (function_body guestFn_divmnu) en ->
has_word en(strlit "q")q ->has_word en(strlit "r")r ->has_word en(strlit "m")m ->has_word en(strlit "n")n ->2<=w2n n ->
evaluate(function_body guestFn_divmnu,en)=(Some(panSem.Return ret),out) ->memory out addr=memory en addr) ->
evaluate(divide_call,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros C Q Rem M Nn Bound Cap Fit Sep Multi Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & rt & ret & mid & Args & L & Body & _ & ->).
assert(Clock:clock s<>0) by(intro Zero;pose proof Run as Bad;rewrite(evaluate_eqn divide_call) in Bad;cbn [divide_call evaluate_body] in Bad;rewrite Args,L,Zero in Bad;discriminate Bad).
cbn [division_args List.map local_arg OPT_MMAP eval] in Args;rewrite Q,Rem,M,Nn in Args.
destruct(FLOOKUP(locals s)(strlit "u")) as[inp|] eqn:U;[|discriminate Args];destruct(FLOOKUP(locals s)(strlit "v")) as[den|] eqn:V;[injection Args as <-|discriminate Args].
assert(D:FLOOKUP guest_table(strlit "divmnu")=Some(div_params,(function_body guestFn_divmnu,One))) by(vm_compute;reflexivity).
assert(E:Qz7e.entry_call s(strlit "divmnu")division_args pc ls rt) by(exists[ValWord q;ValWord r;inp;ValWord m;den;ValWord n];split;[cbn [division_args List.map OPT_MMAP local_arg eval];rewrite Q,Rem,M,Nn,U,V;reflexivity|auto]).
rewrite C in L;destruct(point_dispatch _ _ _ _ D _ _ _ _ L) as(-> & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(S:has_word en(strlit "q")q /\has_word en(strlit "r")r /\has_word en(strlit "m")m /\has_word en(strlit "n")n)
by(unfold en,has_word;cbn [div_params set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct S as(Qe & Re & Me & Ne).
destruct(N.eq_dec (w2n n) 1) as[One|Many].
- assert(Eq:n=n2w 1) by(rewrite <-One,n2w_w2n;reflexivity).
rewrite Eq in Ne;exact(single_digit_workspace_frame en mid q r m addr ret C Ne Qe Re Me Fit Sep Body).
- apply(Multi en mid ret);try assumption;[eapply reached_child;[apply reached_root|eapply called_run;exact E]|lia].
Qed.
End Qzcbb.

Module Qzcbc.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz2f5 Qz400 Qz434 Qz432 Qz72 Qz5f Qz4b Qz17 Qz3 Qz191 Qz2a0 Qz1a2 Qz7 Qz8c.
Import Qz1 Qz435 Qz63 Qz3af Qz3ac Qz401 Qz39b Qza4 Qz3fa.
Local Opaque evaluate guest_table.

Import Qz7f Qz4c Qz321 Qz3ac Qz1c8 Qz3b2 Qz2fd Qz40 Qz3f Qz196 Qz3c.
Import Qz1a3 Qzcad Qz2fe Qzcb0.
Import Qzcb1 Qzcb2 Qzcb4.
Import Qzcb5 Qz194 Qz4be Qz4bf Qz46c.
Import Qzcb6 Qz1d Qz5.
Import Qzcb7.
Import Qzcba Qzcb9 Qz46 Qz123 Qz4e8.
Import Qz3e Qzcbb Qz1a0 Qz19f Qz465.
Lemma returning_clear {F} key n tail (s t:state 64 F) base addr ret:
key<>strlit "i" ->n<dimword 64 ->has_word s key base ->w2n base+8*n<=w2n addr ->
evaluate(Seq(digit_clear key n)tail,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(digit_clear key n,s)=(None,u) /\evaluate(tail,u)=(Some(panSem.Return ret),t) /\memory u addr=memory s addr.
Proof.
intros Diff Small P Above Run.
destruct(seq_return_after _ _ _ _ _ (fun a z v E=>byte_flow_sound (digit_clear key n) eq_refl a z _ E) Run) as(u & Clear & Tail).
exists u;split;[exact Clear|split;[exact Tail|]];eapply(clear_digits_memory key n s u addr None Diff Small);[|exact Clear].
intros q i Q I;unfold has_word in Q;rewrite P in Q;injection Q as <-;intro Eq;apply(quotient_address_below base i addr ltac:(lia));symmetry;exact Eq.
Qed.
Definition division_tail_layout {F}(s:state 64 F) q r m n:=
has_word s(strlit "q")q /\has_word s(strlit "r")r /\has_word s(strlit "mm")m /\has_word s(strlit "n")n.
Lemma unaffected_division_slots {F} p(s t:state 64 F) q r m n:
(forall key,List.In key [strlit "q";strlit "r";strlit "mm";strlit "n"] ->framed key p=true) ->
evaluate(p,s)=(None,t) ->division_tail_layout s q r m n ->division_tail_layout t q r m n.
Proof. intros Safe E (Q & R & M & Nn);unfold division_tail_layout,has_word;
repeat split;lazymatch goal with |- FLOOKUP _ ?k = _=>rewrite(framed_sound k p (Safe k ltac:(simpl;auto)) s t None E Logic.I);assumption end. Qed.
Theorem workspace_division_tail {F}(s t:state 64 F) q r m n addr ret:
mapped s ->division_tail_layout s q r m n ->0<w2n n<=w2n m ->w2n m<=8 ->
w2n q+8*w2n m<=w2n addr ->w2n r+64<=w2n addr ->
(forall en out rv,reached division_tail s (function_body guestFn_divmnu) en ->
has_word en(strlit "q")q ->has_word en(strlit "r")r ->has_word en(strlit "m")m ->has_word en(strlit "n")n ->2<=w2n n ->
evaluate(function_body guestFn_divmnu,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr) ->
evaluate(division_tail,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Layout Bound Cap Qroom Rroom Multi Run.
destruct(returning_sequence reset_i _ s t ret eq_refl Run) as(a & Reset & Rest).
assert(L1:division_tail_layout a q r m n) by(eapply(unaffected_division_slots reset_i s a q r m n);[intros key [<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Reset|exact Layout]).
pose proof(arithmetic_body_sound _ (arithmetic_functions_sound 4) reset_i eq_refl s a _ (proj1 M) Reset) as Ga.
assert(Ma:mapped a) by exact(mapped_preserved _ _ _ _ Reset M).
destruct(returning_clear (strlit "r") 8 _ a t r addr ret ltac:(discriminate) ltac:(vm_compute;reflexivity) (proj1(proj2 L1)) Rroom Rest) as(b & Clear & Body & W).
assert(L2:division_tail_layout b q r m n) by(eapply(unaffected_division_slots clear_r a b q r m n);[intros key [<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Clear|exact L1]).
destruct(L2) as(Qb & Rb & Mb & Nb);pose proof(mapped_preserved _ _ _ _ Clear Ma) as MapB.
destruct(returning_sequence divide_call finish_digits b t ret eq_refl Body) as(v & Divide & Finish).
assert(Reach:reached division_tail s divide_call b).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Reset)]|exact(seq_right_run _ _ _ _ Clear)]|apply seq_left_run]. }
pose proof(divider_call_above b v q r m n addr (proj1 MapB) Qb Rb Mb Nb Bound Cap Qroom ltac:(intro Eq;rewrite Eq in Rroom;lia)
(fun en out rv R=>Multi en out rv (reached_trans _ _ _ _ _ _ Reach R)) Divide) as D.
pose proof(arithmetic_body_sound _ (arithmetic_functions_sound 4) finish_digits ltac:(vm_compute;reflexivity) v t _ (eq_trans(evaluate_code_invariant _ _ _ _ Divide)(proj1 MapB)) Finish) as Gt.
rewrite(f_equal fst Gt:memory t=memory v),D,W,(f_equal fst Ga:memory a=memory s);reflexivity.
Qed.
End Qzcbc.

Module Qzcbd.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz2f5 Qz400 Qz434 Qz432 Qz72 Qz5f Qz4b Qz17 Qz3 Qz191 Qz2a0 Qz1a2 Qz7 Qz8c.
Import Qz1 Qz435 Qz63 Qz3af Qz3ac Qz401 Qz39b Qza4 Qz3fa.
Local Opaque evaluate guest_table.

Import Qz7f Qz4c Qz321 Qz3ac Qz1c8 Qz3b2 Qz2fd Qz40 Qz3f Qz196 Qz3c.
Import Qz1a3 Qzcad Qz2fe Qzcb0.
Import Qzcb1 Qzcb2 Qzcb4.
Import Qzcb5 Qz194 Qz4be Qz4bf Qz46c.
Import Qzcb6 Qz1d Qz5.
Import Qzcb7.
Import Qzcba Qzcb9 Qz46 Qz123 Qz4e8.
Import Qz3e Qzcbb Qz1a0 Qz19f Qz465.
Import Qzcbc Qz49.
Theorem scanned_division_frame {F}(s t:state 64 F) q r m n addr ret:
mapped s ->division_tail_layout s q r m n ->0<w2n n ->w2n m<=8 ->
w2n q+128<=w2n addr ->w2n r+64<=w2n addr ->
(forall en out rv,reached scan_suffix s (function_body guestFn_divmnu) en ->
has_word en(strlit "q")q ->has_word en(strlit "r")r ->has_word en(strlit "m")m ->has_word en(strlit "n")n ->
2<=w2n n<=w2n m ->evaluate(function_body guestFn_divmnu,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr) ->
evaluate(scan_suffix,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Layout Pos Cap Qroom Rroom Multi Run;rewrite scan_blocks in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(i & last & [= <-] & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(h:=st) in * end.
assert(Lh:division_tail_layout h q r m n) by(unfold h,division_tail_layout,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Layout).
destruct(returning_clear (strlit "q") 16 _ h last q addr ret ltac:(discriminate) ltac:(vm_compute;reflexivity) (proj1 Lh) Qroom Body) as(g & Clear & GE & ClearMem).
assert(Lg:division_tail_layout g q r m n) by(eapply(unaffected_division_slots clear_q h g q r m n);[intros key [<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Clear|exact Lh]).
pose proof(mapped_preserved _ h g _ Clear M) as Mg.
change(evaluate(Seq shorter division_tail,g)=(Some(panSem.Return ret),last)) in GE.
rewrite(evaluate_eqn(Seq _ _)) in GE;cbn [evaluate_body] in GE;rewrite fix_clock_evaluate in GE.
destruct(evaluate(shorter,g)) as[[exit|]u] eqn:Guard.
- injection GE as -> ->;pose proof(arithmetic_body_sound _ (arithmetic_functions_sound 4) shorter ltac:(vm_compute;reflexivity) g last _ (proj1 Mg) Guard) as Obs.
change(memory last addr=memory s addr);rewrite(f_equal fst Obs:memory last=memory g),ClearMem;reflexivity.
- destruct(shorter_falls g u m n (conj Mg(conj(proj1(proj2(proj2 Lg)))(proj2(proj2(proj2 Lg))))) Guard) as(-> & Le).
assert(Reach:reached scan_suffix s division_tail g).
{ rewrite scan_blocks;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;reflexivity]|exact(seq_right_run _ _ _ _ Clear)]|exact(seq_right_run _ _ _ _ Guard)]. }
change(memory last addr=memory s addr);rewrite(workspace_division_tail g last q r m n addr ret Mg Lg (conj Pos Le) Cap ltac:(lia) Rroom);[exact ClearMem| |exact GE].
intros en out rv R Q Rem Mm Nn Big;apply(Multi en out rv (reached_trans _ _ _ _ _ _ Reach R) Q Rem Mm Nn);lia || assumption.
Qed.
End Qzcbd.

Module Qzcbe.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz2f5 Qz400 Qz434 Qz432 Qz72 Qz5f Qz4b Qz17 Qz3 Qz191 Qz2a0 Qz1a2 Qz7 Qz8c.
Import Qz1 Qz435 Qz63 Qz3af Qz3ac Qz401 Qz39b Qza4 Qz3fa.
Local Opaque evaluate guest_table.

Import Qz7f Qz4c Qz321 Qz3ac Qz1c8 Qz3b2 Qz2fd Qz40 Qz3f Qz196 Qz3c.
Import Qz1a3 Qzcad Qz2fe Qzcb0.
Import Qzcb1.
Import Qz194 Qz4be Qz4bf Qz46c.
Import Qzcb6 Qz1d Qz5.
Import Qzcb7.
Import Qzcba Qzcb9 Qz46 Qz123 Qz4e8.
Import Qz3e Qzcbb Qz1a0 Qz19f Qz465.
Import Qzcbc Qz49.
Import Qz51 Qz52 Qz63 Qzcbd Qzcb5 Qzcb4 Qzcb2 Qzcb3.
Lemma packed_denominator_frame {F}(s t:state 64 F) ptr addr:
code s=guest_table ->has_word s(strlit "v")ptr ->divisor_nonzero s(strlit "d") ->w2n ptr+64<=w2n addr ->
evaluate(pack_digits,s)=(None,t) ->
memory t addr=memory s addr /\exists i w,i<8 /\memaddrs t(digit_slot ptr i) /\memory t(digit_slot ptr i)=panSem.Word w /\w<>n2w 0.
Proof.
intros C V (j & limb & J & Read & Nz) Room Pack.
destruct(ordinary_call_exit _ _ _ _ _ Pack Logic.I) as(vs & pc & ls & sh & ret & z & Args & L & Run & _ & ->).
cbn [OPT_MMAP eval local_arg] in Args;rewrite V in Args;destruct(FLOOKUP(locals s)(strlit "d")) as[den|] eqn:Ord;[injection Args as <-|discriminate Args].
assert(D:FLOOKUP guest_table(strlit "u256_to_digits")=Some([(strlit "p",One);(strlit "a",Comb[One;One;One;One])],(function_body guestFn_u256_to_digits,One))) by(vm_compute;reflexivity).
rewrite C in L;destruct(point_dispatch _ _ _ _ D _ _ _ _ L) as(-> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(child:=st) in * end.
assert(P:has_word child(strlit "p")ptr) by(unfold child,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
split.
- apply(fixed_stores_sound (strlit "p") _ _ digit_offsets child z ptr addr (Some(panSem.Return ret)) P);[|exact Run].
intros off In Eq;assert(off<=56) by(cbn in In;intuition lia);pose proof(w2n_lt addr);apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by lia;lia.
- apply(nonzero_packed_divisor child z ptr j limb ret J);[|exact Nz|pose proof(w2n_lt addr);lia|exact P|exact Run].
cbn [eval] in Read;rewrite Ord in Read;unfold child,limb_field;cbn [eval set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;exact Read.
Qed.
Lemma scanned_length_binding {F}(s t:state 64 F) key ptr len tail p n ret:
code s=guest_table ->has_word s(strlit ptr)p ->eval s len=Some(ValWord n) ->
evaluate(length_bind key ptr len tail,s)=(Some(panSem.Return ret),t) ->
exists w mid last, w2n w<=w2n n /\memory_globals mid=memory_globals s /\
(forall i digit,n=n2w 8 ->i<8 ->memaddrs s(digit_slot p i) ->memory s(digit_slot p i)=panSem.Word digit ->digit<>n2w 0 ->i<w2n w) /\
reached(length_bind key ptr len tail)s tail(set_var(strlit key)(ValWord w)(set_locals(locals s)mid)) /\
evaluate(tail,set_var(strlit key)(ValWord w)(set_locals(locals s)mid))=(Some(panSem.Return ret),last) /\memory t=memory last.
Proof.
intros C P Nn Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & body & ls & rt & val & mid & last & Args & L & Scan & Next & ->).
assert(Entry:Qz7e.entry_call s(strlit "digits_len")[local_arg ptr;len] body ls rt).
{ exists vs;split;[exact Args|split;[exact L|]];intro Zero;pose proof Run as Bad;rewrite(evaluate_eqn(length_bind key ptr len tail)) in Bad;
cbn [length_bind evaluate_body] in Bad;rewrite Args,L,Zero in Bad;discriminate Bad. }
cbn [OPT_MMAP] in Args;change(eval s(local_arg ptr)=Some(ValWord p)) in P;rewrite P,Nn in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "digits_len")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_digits_len,One))) by(vm_compute;reflexivity).
rewrite C in L;destruct(point_dispatch _ _ _ _ D _ _ _ _ L) as(-> & ->).
lazymatch type of Scan with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Slots:has_word en(strlit "p")p /\has_word en(strlit "n")n) by(unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct Slots as(Pe & Ne);destruct(digits_length_result en mid n val Ne Scan) as(w & -> & Bound).
exists w,mid,last;split;[exact Bound|split;[exact(read_only_sound no_reads no_reads_sound (function_body guestFn_digits_len) eq_refl en mid _ C Scan)|split]].
- intros i digit Eq I Dom Cell Nz;rewrite Eq in Ne;destruct(nonzero_packed_length en mid p i digit _ C I Pe Ne Dom Cell Nz Scan) as(x & [= <-] & X);lia.
- split;[eapply reached_child;[apply reached_root|eapply continuation_run;[exact Entry|exact Scan|reflexivity|change(One=rt);unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;congruence]]|auto].
Qed.
End Qzcbe.

Module Qzcbf.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz2f5 Qz400 Qz434 Qz432 Qz72 Qz5f Qz4b Qz17 Qz3 Qz191 Qz2a0 Qz1a2 Qz7 Qz8c.
Import Qz1 Qz435 Qz63 Qz3af Qz3ac Qz401 Qz39b Qza4 Qz3fa.
Local Opaque evaluate guest_table.

Import Qz7f Qz4c Qz321 Qz3ac Qz1c8 Qz3b2 Qz2fd Qz40 Qz3f Qz196 Qz3c.
Import Qz1a3 Qzcad Qz2fe Qzcb0.
Import Qzcb1.
Import Qz194 Qz4be Qz4bf Qz46c.
Import Qzcb6 Qz1d Qz5.
Import Qzcb7.
Import Qzcba Qzcb9 Qz46 Qz123 Qz4e8.
Import Qz3e Qzcbb Qz1a0 Qz19f Qz465.
Import Qzcbc Qz49.
Import Qzcbd Qzcb5 Qzcb4 Qzcb2 Qzcb3.
Import Qzcbe Qz2ff.
Definition long_divisor_frame {F} root(s:state 64 F) q r addr:=forall en out ret m n,
reached root s (function_body guestFn_divmnu) en ->has_word en(strlit "q")q ->has_word en(strlit "r")r ->
has_word en(strlit "m")m ->has_word en(strlit "n")n ->2<=w2n n<=w2n m ->w2n m<=8 ->
evaluate(function_body guestFn_divmnu,en)=(Some(panSem.Return ret),out) ->memory out addr=memory en addr.
Theorem division_header_frame {F}(s t:state 64 F) q r v u m addr ret:
mapped s ->has_word s(strlit "q")q ->has_word s(strlit "r")r ->has_word s(strlit "v")v ->has_word s(strlit "u")u ->
has_word s(strlit "m")m ->divisor_nonzero s(strlit "d") ->w2n m<=8 ->
w2n q+128<=w2n addr ->w2n r+64<=w2n addr ->w2n v+64<=w2n addr ->
long_divisor_frame order_header s q r addr ->evaluate(order_header,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Q Rem V U Mm Nz Cap Qroom Rroom Vroom Multi Run.
destruct(returning_sequence pack_digits scan_pair s t ret eq_refl Run) as(a & Pack & Pair).
destruct(packed_denominator_frame s a v addr (proj1 M) V Nz Vroom Pack) as(Mem & i & digit & I & Dom & Cell & Nonzero).
pose proof(discard_call_locals _ _ _ _ Pack) as La;pose proof(mapped_preserved _ _ _ _ Pack M) as Ma.
assert(Va:has_word a(strlit "v")v) by(unfold has_word;rewrite La;exact V).
destruct(scanned_length_binding a t "n" "v" (panLang.Const(n2w 8)) _ v (n2w 8) ret (proj1 Ma) Va eq_refl Pair) as(n & mid & z & Nbound & Mg & Positive & Nsite & Tail & End).
specialize(Positive i digit eq_refl I Dom Cell Nonzero).
lazymatch type of Tail with evaluate(_,?en)=_=>set(b:=en) in * end.
assert(Mb:mapped b) by(exact(path_mapped _ _ _ _ Ma Nsite)).
assert(Bm:has_word b(strlit "m")m /\has_word b(strlit "u")u) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,La;auto).
destruct Bm as(Bm & Bu).
destruct(scanned_length_binding b z "mm" "u" (local_arg "m") scan_suffix u m ret (proj1 Mb) Bu Bm Tail) as(mm & mid2 & last & Mbound & Mg2 & _ & Msite & End2 & Ez).
lazymatch type of End2 with evaluate(_,?en)=_=>set(c:=en) in * end.
assert(MapC:mapped c) by(exact(path_mapped _ _ _ _ Mb Msite)).
assert(Lc:division_tail_layout c q r mm n) by(unfold division_tail_layout,c,b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,La;auto).
assert(Reach:reached order_header s scan_suffix c) by(eapply reached_trans;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Pack)]|exact Nsite]|exact Msite]).
rewrite End,Ez,(scanned_division_frame c last q r mm n addr ret MapC Lc ltac:(lia) ltac:(lia) Qroom Rroom).
- change(memory mid2 addr=memory s addr);rewrite(f_equal fst Mg2:memory mid2=memory b);change(memory mid addr=memory s addr);rewrite(f_equal fst Mg:memory mid=memory a);exact Mem.
- intros en out rv R Qe Re Me Ne B;exact(Multi en out rv mm n (reached_trans _ _ _ _ _ _ Reach R) Qe Re Me Ne B ltac:(lia)).
- exact End2.
Qed.
End Qzcbf.

Module Qzcc0.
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
Import Qz32 Qz2 Qz1 Qz5 Qz40 Qz3f Qzc0 Qz7d Qzb Qz7b Qzc Qz3 Qz17 Qz1f Qz7c Qz10.
Open Scope N_scope.

Import asm.
Import Qz13 Qzc1 Qzc2 Qz3e Qz33 Qz60.
Import Qzc3 Qz33d Qz2ff Qzd2 Qzfe Qz5d Qzbc.
Import Qz4e6 Qz2fe Qz2ab.
Local Opaque evaluate.
Import Qzc0e Qzc0f Qz4e7 Qz3c Qz1b Qz431 Qz1a3.
Definition divider_counter_state {F}(key:mlstring)(m n:word 64)(lo hi:N)(s:state 64 F):=
code s=guest_table /\has_word s(strlit "m")m /\has_word s(strlit "n")n /\
forall w,has_word s key w ->lo<=w2n w<=hi.
Definition count_guard_window key(g:exp 64):(N*N):=match g with
|Cmp asm.Lower (panLang.Const z)(Var Local k)=>if decide(z=n2w 0 /\k=key)then(1,16)else(0,16)
|Cmp asm.Lower (Var Local k)(Var Local bound)=>if decide(k=key /\(bound=strlit "m" \/bound=strlit "n"))then(0,8)else(0,16)
|_ =>(0,16) end.
Lemma divider_guard_limits {F}(s:state 64 F)key m n lo hi g w:
w2n m<=8 ->w2n n<=8 ->hi<=16 ->divider_counter_state key m n lo hi s ->
eval s g=Some(ValWord w) ->w<>n2w 0 ->
let '(l,h):=count_guard_window key g in divider_counter_state key m n (N.max lo l)(N.min hi h)(dec_clock s).
Proof.
intros M N H (C & Mm & Nn & R) G Nz.
assert(Default:divider_counter_state key m n (N.max lo 0)(N.min hi 16)(dec_clock s)).
{ split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros v V;destruct(R _ V);lia. }
unfold count_guard_window;destruct g;try exact Default.
destruct c;try exact Default;destruct g1;try exact Default.
- destruct g2;try exact Default;destruct v;try exact Default;destruct(decide _)as[(-> & ->)|];[|exact Default].
split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros a A;change(has_word s key a) in A;destruct(R _ A)as(L & U).
cbn[eval]in G;rewrite A in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;change(w2n(n2w 0:word 64))with 0 in G.
destruct(N.ltb_spec 0(w2n a));[lia|injection G as <-;contradiction].
- destruct v;try exact Default;destruct g2;try exact Default;destruct v;try exact Default;destruct(decide _)as[(-> & [->| ->])|];try exact Default.
all:split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros a A;change(has_word s key a) in A;destruct(R _ A)as(L & U);
cbn[eval]in G;rewrite A in G;rewrite Mm in G || rewrite Nn in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;
lazymatch type of G with context[(w2n a <? ?v)%N]=>destruct(N.ltb_spec (w2n a) v)end;[lia|injection G as <-;contradiction].
Qed.
End Qzcc0.

Module Qzcc1.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem panProps.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import Qz32 Qz2 Qz1 Qz5 Qz40 Qz3f Qzc0 Qz7d Qzb Qz7b Qzc Qz3 Qz17 Qz1f Qz7c Qz10.
Open Scope N_scope.

Import asm.
Import Qz13 Qzc1 Qzc2 Qz3e Qz33 Qz60.
Import Qzc3 Qz33d Qz2ff Qzd2 Qzfe Qz5d Qzbc.
Import Qz4e6 Qz2fe Qz2ab.
Local Opaque evaluate.
Import Qzcc0 Qzc0e Qzc0f Qz3c Qz1b Qz431 Qz2f4.
Section Flow.
Context {F:Type}(key:mlstring)(m n:word 64).
Local Abbreviation St:=(divider_counter_state (F:=F) key m n).
Definition counter_post p l h:=if framed key p then St l h else St 0 16.
Definition counter_audit p l h:=store_audit p (St l h) (counter_post p l h) (St 0 16).
Lemma widen_counter l h s:h<=16 ->St l h s ->St 0 16 s.
Proof. intros Cap(C & M & Nn & V);split;[exact C|split;[exact M|split;[exact Nn|]]];intros w H;destruct(V _ H);lia. Qed.
Lemma counter_post_wide p l h s:h<=16 ->counter_post p l h s ->St 0 16 s.
Proof. unfold counter_post;destruct(framed key p);intros H S;[apply(widen_counter l h s H S)|exact S]. Qed.
Lemma finish_counter_audit p l h:store_audit p (St l h)(St 0 16)(St 0 16) ->counter_audit p l h.
Proof.
intros(Post & Obs);split;[|exact Obs];intros s t H E;pose proof(Post _ _ H E)as W.
unfold counter_post;destruct(framed key p)eqn:Frame;[|exact W].
destruct W as(C & M & Nn & _);destruct H as(_ & _ & _ & R);split;[exact C|split;[exact M|split;[exact Nn|]]].
intros a A;apply R;unfold has_word in *;rewrite <-(framed_sound _ _ Frame _ _ _ E Logic.I);exact A.
Qed.
Lemma counter_same_on_return p l h:
framed key p=true ->framed(strlit "m")p=true ->framed(strlit "n")p=true ->
forall s t,St l h s ->evaluate(p,s)=(None,t) ->St l h t.
Proof.
intros K M Nn s t(C & Mm & N & R)E;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E) C)|].
split;[unfold has_word;rewrite(framed_sound _ _ M _ _ _ E Logic.I);exact Mm|].
split;[unfold has_word;rewrite(framed_sound _ _ Nn _ _ _ E Logic.I);exact N|].
intros a A;apply R;unfold has_word in *;rewrite <-(framed_sound _ _ K _ _ _ E Logic.I);exact A.
Qed.
Lemma counter_unchanged p l h:excludes_site word_store_site divider_read_callee p=true ->
framed key p=true ->framed(strlit "m")p=true ->framed(strlit "n")p=true ->counter_audit p l h.
Proof.
intros Ex K M Nn;unfold counter_audit,counter_post;rewrite K;apply audit_no_store;[exact Ex|intros s H;exact(proj1 H)|exact(counter_same_on_return p l h K M Nn)].
Qed.
Lemma counter_store a e l h:h<=16 ->counter_audit(panLang.Store a e)l h.
Proof. intro Cap;apply audit_store;[intros s;apply(widen_counter l h s Cap)|apply counter_same_on_return;reflexivity]. Qed.
Lemma counter_sequence a b l h:h<=16 ->counter_audit a l h ->
counter_audit b (if framed key a then l else 0)(if framed key a then h else 16) ->counter_audit(Seq a b) l h.
Proof.
intros Cap A B;apply finish_counter_audit;eapply audit_seq;[exact A|].
destruct(framed key a)eqn:K;unfold counter_post at 1;rewrite K.
- refine(audit_strengthen b _ _ _ _ _ _ _ B);[intros;assumption|intros s Q;exact(counter_post_wide b l h s Cap Q)].
- refine(audit_strengthen b _ _ _ _ _ _ _ B);[intros;assumption|intros s Q;exact(counter_post_wide b 0 16 s (N.le_refl _) Q)].
Qed.
End Flow.
End Qzcc1.

Module Qzcc2.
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
Import Qz32 Qz2 Qz1 Qz5 Qz40 Qz3f Qzc0 Qz7d Qzb Qz7b Qzc Qz3 Qz17 Qz1f Qz7c Qz10.
Open Scope N_scope.

Import asm.
Import Qz13 Qzc1 Qzc2 Qz3e Qz33 Qz60.
Import Qzc3 Qz33d Qz2ff Qzd2 Qzfe Qz5d Qzbc.
Import Qz4e6 Qz2fe Qz2ab.
Local Opaque evaluate.
Import Qzcc0 Qz4e7 Qzc0e Qzc0f Qz3c Qz1b Qz431.
Definition counter_rhs_ok {F} (key:mlstring)(m n:word 64)l h(e:exp 64):=
forall (s:state 64 F) w,divider_counter_state key m n l h s ->eval s e=Some(ValWord w) ->w2n w<=16.
Lemma counter_constant_zero {F} key m n l h:@counter_rhs_ok F key m n l h (panLang.Const(n2w 0)).
Proof. intros s w _ [= <-];change(0<=16);lia. Qed.
Lemma counter_from_length {F} key m n l h k:
(k=strlit "m" \/k=strlit "n") ->w2n m<=8 ->w2n n<=8 ->@counter_rhs_ok F key m n l h (Var Local k).
Proof. intros[-> | ->] M N s w (_ & Mm & Nn & _) E;cbn[eval]in E;rewrite Mm in E || rewrite Nn in E;injection E as <-;lia. Qed.
Lemma counter_subtract_digit {F} key m n l h k:
((k=key /\0<l /\h<=16) \/(k=strlit "m" /\1<=w2n m<=8) \/(k=strlit "n" /\1<=w2n n<=8)) ->
@counter_rhs_ok F key m n l h (Op asm.Sub [Var Local k;panLang.Const(n2w 1)]).
Proof.
intros Bound s w (_ & M & Nn & K) E.
cbn[eval extra.OPT_MMAP]in E;destruct(FLOOKUP(locals s)k)as[[[a]| |]|]eqn:A;try discriminate E;injection E as <-.
assert(Fit:1<=w2n a<=16).
{ destruct Bound as[(-> & L & H)|[(-> & L)|(-> & L)]].
- destruct(K a A);lia.
- change(has_word s(strlit "m")a)in A;unfold has_word in M,A;rewrite M in A;injection A as <-;lia.
- change(has_word s(strlit "n")a)in A;unfold has_word in Nn,A;rewrite Nn in A;injection A as <-;lia. }
change(w2n(a-n2w 1)%w<=16);rewrite word_sub_w2n;[lia|apply WORD_LS;change(1<=w2n a);lia].
Qed.
Lemma counter_next_digit {F} key m n l h:
h<16 ->@counter_rhs_ok F key m n l h (increment key(n2w 1)).
Proof.
intros H s w (_ & _ & _ & Range) E;cbn[increment eval extra.OPT_MMAP]in E.
destruct(FLOOKUP(locals s)key)as[[[a]| |]|]eqn:A;try discriminate E;injection E as <-;destruct(Range a A)as(_ & Cap).
rewrite(proj1 WORD_ADD_0);unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;apply N.le_trans with(w2n a+1);[apply N.Div0.mod_le|lia].
Qed.
Lemma counter_division_passes {F} key m n l h:
w2n n<=w2n m<=8 ->@counter_rhs_ok F key m n l h Qz4e7.count_expr.
Proof.
intros MN s w (_ & M & Nn & _) E;change(eval s(Op asm.Add [Op asm.Sub [Var Local(strlit "m");Var Local(strlit "n")];panLang.Const(n2w 1)])=Some(ValWord w))in E;cbn[eval extra.OPT_MMAP]in E;rewrite M,Nn in E.
change(Some(ValWord((m-n)+(n2w 1+n2w 0))%w)=Some(ValWord w))in E;rewrite(proj1 WORD_ADD_0)in E;injection E as <-.
rewrite count_value;[lia|lia|change(w2n m+1<18446744073709551616);lia].
Qed.
End Qzcc2.

Module Qzcc3.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem panProps.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import Qz32 Qz2 Qz1 Qz5 Qz40 Qz3f Qzc0 Qz7d Qzb Qz7b Qzc Qz3 Qz17 Qz1f Qz7c Qz10.
Open Scope N_scope.

Import asm.
Import Qz13 Qzc1 Qzc2 Qz3e Qz33 Qz60.
Import Qzc3 Qz33d Qz2ff Qzd2 Qzfe Qz5d Qzbc.
Import Qz4e6 Qz2fe Qz2ab.
Local Opaque evaluate.
Import Qzcc0 Qzcc2 Qzcc1 Qzc0e Qzc0f Qz3c Qz1b Qz431 Qz2f4.
Section Scopes.
Context {F:Type}(key:mlstring)(m n:word 64).
Local Abbreviation St:=(divider_counter_state (F:=F) key m n).
Local Abbreviation Aud:=(counter_audit (F:=F) key m n).
Lemma counter_bind_other (s t:state 64 F)name v l h: name<>strlit "m" ->name<>strlit "n" ->name<>key ->
code t=code s ->St l h s ->St l h(set_var name v(set_locals(locals s)t)).
Proof.
intros Nm Nn Nk C (Cs & M & Nw & R).
split;[exact(eq_trans C Cs)|];unfold has_word in *;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat destruct(decide _);congruence || auto.
Qed.
Lemma counter_leave (s t:state 64 F)name l h:name<>strlit "m" ->name<>strlit "n" ->
h<=16 ->St l h s ->St 0 16 t ->St 0 16(leave_local s t name).
Proof.
intros Nm Nn Cap(Cs & M & Nw & R)(Ct & Mt & Nt & Rt);split;[exact Ct|].
split;[exact(leave_word s t name _ _ Nm Mt)|split;[exact(leave_word s t name _ _ Nn Nt)|]].
intros w W;unfold has_word,leave_local in W;cbn[set_locals locals]in W;unfold res_var in W.
destruct(FLOOKUP(locals s)name)eqn:Old;rewrite FLOOKUP_UPDATE in W || rewrite DOMSUB_FLOOKUP_THM in W;
destruct(decide _)as[Eq|Ne];try solve[apply Rt;exact W|discriminate W].
subst name;injection W as W;rewrite W in Old;destruct(R _ Old);lia.
Qed.
Lemma counter_decl_other name sh e b l h:
name<>strlit "m" ->name<>strlit "n" ->name<>key ->h<=16 ->
Aud b l h ->Aud(Dec name sh e b)l h.
Proof.
intros Nm Nn Nk Cap Body;apply finish_counter_audit.
eapply audit_declaration;[intros;eapply(counter_bind_other _ _ name);eauto|exact Body|].
intros s t H T;apply(counter_leave s t name l h Nm Nn Cap H);exact(counter_post_wide key m n b l h t Cap T).
Qed.
Lemma counter_bind_read name sh f args b l h:
name<>strlit "m" ->name<>strlit "n" ->name<>key ->h<=16 ->divider_read_callee f=true ->
Aud b l h ->Aud(DecCall name sh f args b)l h.
Proof.
intros Nm Nn Nk Cap Read Body;apply finish_counter_audit.
eapply audit_binding;[exact Read|intros s H;exact(proj1 H)| |exact Body|].
- intros s vs pc ls rt v z H _ E;apply(counter_bind_other s z name v l h Nm Nn Nk);[exact(evaluate_code_invariant _ _ _ _ E)|exact H].
- intros s t H T;apply(counter_leave s t name l h Nm Nn Cap H);exact(counter_post_wide key m n b l h t Cap T).
Qed.
Lemma counter_set_checked s keyval l h:key<>strlit "m" ->key<>strlit "n" ->St l h s ->
(forall w,keyval=ValWord w ->w2n w<=16) ->St 0 16(set_var key keyval s).
Proof.
intros Nm Nn (C & M & Nw & _) Range;split;[exact C|];unfold has_word in *;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat destruct(decide _);try congruence;split;[exact M|split;[exact Nw|]];intros w Eq;injection Eq as Ev;split;[lia|apply Range;exact Ev].
Qed.
Lemma counter_assign e l h:key<>strlit "m" ->key<>strlit "n" ->counter_rhs_ok (F:=F) key m n l h e ->
Aud(Assign Local key e)l h.
Proof.
intros Nm Nn R;apply finish_counter_audit;apply audit_no_store;[reflexivity|intros s H;exact(proj1 H)|].
intros s t H E;destruct(assignment_state _ _ _ _ E)as(v & A & ->).
apply(counter_set_checked s v l h Nm Nn H);intros w ->;exact(R s w H A).
Qed.
Lemma counter_decl_self sh e b l h:key<>strlit "m" ->key<>strlit "n" ->h<=16 ->counter_rhs_ok (F:=F) key m n l h e ->
Aud b 0 16 ->Aud(Dec key sh e b)l h.
Proof.
intros Nm Nn Cap R Body;apply finish_counter_audit;eapply audit_declaration;[|exact Body|].
- intros s v H A;apply(counter_set_checked s v l h Nm Nn H);intros w ->;exact(R s w H A).
- intros s t H T;apply(counter_leave s t key l h Nm Nn Cap H);exact(counter_post_wide key m n b 0 16 t (N.le_refl _) T).
Qed.
End Scopes.
End Qzcc3.

Module Qzcc4.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem panProps.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import Qz32 Qz2 Qz1 Qz5 Qz40 Qz3f Qzc0 Qz7d Qzb Qz7b Qzc Qz3 Qz17 Qz1f Qz7c Qz10.
Open Scope N_scope.

Import asm.
Import Qz13 Qzc1 Qzc2 Qz3e Qz33 Qz60.
Import Qzc3 Qz33d Qz2ff Qzd2 Qzfe Qz5d Qzbc.
Import Qz4e6 Qz2fe Qz2ab.
Local Opaque evaluate.
Import Qzcc0 Qzcc1 Qzc0e Qzc0f Qz465.
Section Control.
Context {F:Type}(key:mlstring)(m n:word 64).
Local Abbreviation St:=(divider_counter_state (F:=F) key m n).
Local Abbreviation Aud:=(counter_audit (F:=F) key m n).
Lemma counter_if g a b l h:h<=16 ->Aud a l h ->Aud b l h ->Aud(If g a b)l h.
Proof.
intros Cap A B;apply finish_counter_audit;apply audit_if.
- refine(audit_strengthen a _ _ _ _ _ _ _ A);[intros s H;exact(proj1 H)|intros s P;exact(counter_post_wide key m n a l h s Cap P)].
- refine(audit_strengthen b _ _ _ _ _ _ _ B);[intros s H;exact(proj1 H)|intros s P;exact(counter_post_wide key m n b l h s Cap P)].
Qed.
Lemma counter_while g b l h:w2n m<=8 ->w2n n<=8 ->h<=16 ->ordinary_with_bytes b=true ->
Aud b (fst(count_guard_window key g))(snd(count_guard_window key g)) ->Aud(While g b)l h.
Proof.
intros M N Cap O B;apply finish_counter_audit;refine(audit_strengthen (While g b) (St 0 16)(St 0 16)(St 0 16)(St l h)(St 0 16) _ _ _);[intros s P;exact(widen_counter key m n l h s Cap P)|intros;assumption|].
eapply audit_while with(T:=St(fst(count_guard_window key g))(snd(count_guard_window key g)));[|exact O|].
- intros s w H G Nz;pose proof(divider_guard_limits s key m n 0 16 g w M N (N.le_refl _) H G Nz)as On.
destruct(count_guard_window key g)as[lo hi];cbn[fst snd]in *;destruct On as(C & Mm & Nn & Bounds).
split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros a A;destruct(Bounds a A);lia.
- refine(audit_strengthen b _ _ _ _ _ _ _ B);[intros;assumption|].
intros s Q;apply(counter_post_wide key m n b (fst(count_guard_window key g))(snd(count_guard_window key g)) s);[|exact Q].
unfold count_guard_window;destruct g;try reflexivity;destruct c;try reflexivity;destruct g1;try reflexivity;
destruct g2;try reflexivity;repeat match goal with |-context[match ?x with _=>_ end]=>destruct x end;cbn;lia.
Qed.
End Control.
End Qzcc4.

Module Qzcc5.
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
Import Qz32 Qz2 Qz1 Qz5 Qz40 Qz3f Qzc0 Qz7d Qzb Qz7b Qzc Qz3 Qz17 Qz1f Qz7c Qz10.
Open Scope N_scope.

Import asm.
Import Qz13 Qzc1 Qzc2 Qz3e Qz33 Qz60.
Import Qzc3 Qz33d Qz2ff Qzd2 Qzfe Qz5d Qzbc.
Import Qz4e6 Qz2fe Qz2ab.
Local Opaque evaluate.
Import Qzcc0 Qzcc2 Qzcc1 Qzcc3 Qzcc4 Qzc0e.
Ltac closed_nat_range:=first[lia|solve[vm_compute;discriminate || reflexivity]].
Ltac divider_assignment:=
first[apply counter_constant_zero
|apply counter_from_length;[left;reflexivity|lia|lia]
|apply counter_from_length;[right;reflexivity|lia|lia]
|apply counter_subtract_digit;first[solve[left;split;[reflexivity|split;closed_nat_range]]|solve[right;left;split;[reflexivity|lia]]|solve[right;right;split;[reflexivity|lia]]]
|apply counter_next_digit;closed_nat_range
|apply counter_division_passes;lia].
Ltac divider_audit_step:=
first[solve[apply counter_unchanged;vm_compute;reflexivity]
|apply counter_store;closed_nat_range
|apply counter_assign;[discriminate|discriminate|divider_assignment]
|apply counter_sequence;[closed_nat_range| |]
|apply counter_if;[closed_nat_range| |]
|apply counter_while;[lia|lia|closed_nat_range|vm_compute;reflexivity|]
|apply counter_decl_self;[discriminate|discriminate|closed_nat_range|divider_assignment|]
|apply counter_decl_other;[discriminate|discriminate|discriminate|closed_nat_range|]
|apply counter_bind_read;[discriminate|discriminate|discriminate|closed_nat_range|reflexivity|]].
Theorem divider_index_audited {F} m n:2<=w2n n<=w2n m ->w2n m<=8 ->
counter_audit (F:=F)(strlit "i")m n (function_body guestFn_divmnu) 0 16 /\
counter_audit (F:=F)(strlit "j")m n (function_body guestFn_divmnu) 0 16.
Proof.
intros Low Cap;split;cbn[function_body guestFn_divmnu body];repeat divider_audit_step.
Qed.
End Qzcc5.

Module Qzcc6.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz2f5 Qz400 Qz434 Qz432 Qz72 Qz5f Qz4b Qz17 Qz3 Qz191 Qz2a0 Qz1a2 Qz7 Qz8c.
Import Qz1 Qz435 Qz63 Qz3af Qz3ac Qz401 Qz39b Qza4 Qz3fa.
Local Opaque evaluate guest_table.

Import Qz7f Qz4c Qz321 Qz3ac Qz1c8 Qz3b2 Qz2fd Qz40 Qz3f Qz196 Qz3c.
Import Qz1a3 Qzcad Qz2fe Qzcb0.
Import Qzcb1.
Import Qz194 Qz4be Qz4bf Qz46c.
Import Qzcb6 Qz1d Qz5.
Import Qzcb7.
Import Qzcba Qzcb9 Qz46 Qz123 Qz4e8.
Import Qz3e Qzcbb Qz1a0 Qz19f Qz465.
Import Qzcbc Qz49.
Import Qzcbd Qzcb5 Qzcb4 Qzcb2 Qzcb3.
Import Qzcbe.
Import Qzcbf.
Import lemmas.
Import Qzc0f Qz2f5 Qz5ea Qz2f4 Qz4bf.
Definition workspace_offset_read(e:exp 64):option N:=match e with
|Op asm.Add [Var Global g;panLang.Const w]=>if decide(g=workspace_key)then Some(w2n w)else None|_=>None end.
Lemma workspace_offset_bound {F}(s:state 64 F)ws e off w:
FLOOKUP(globals s)workspace_key=Some(ValWord ws) ->workspace_offset_read e=Some off ->
eval s e=Some(ValWord w) ->w2n w<=w2n ws+off.
Proof.
intros G K E;unfold workspace_offset_read in K;destruct e;try discriminate K;destruct b;try discriminate K;
destruct l as[|a [|c [|other rest]]];try discriminate K;destruct a;try discriminate K;destruct v;try discriminate K;
destruct c;try discriminate K;destruct(decide _)as[->|];[injection K as <-|discriminate K].
cbn[eval extra.OPT_MMAP]in E;rewrite G in E;injection E as <-;rewrite(proj1 WORD_ADD_0);unfold word_add;rewrite w2n_n2w;apply N.Div0.mod_le.
Qed.
Definition acceptable_pointer_binding (key:mlstring) cap (name:mlstring) e:=if decide(key=name)then
match workspace_offset_read e with Some off=>off<=?cap|None=>false end else true.
Lemma bound_pointer_decl {F}(s:state 64 F)ws key cap e w:
FLOOKUP(globals s)workspace_key=Some(ValWord ws) ->acceptable_pointer_binding key cap key e=true ->
eval s e=Some(ValWord w) ->w2n w<=w2n ws+cap.
Proof. intros G K E;unfold acceptable_pointer_binding in K;destruct(decide(key=key));[|contradiction].
destruct(workspace_offset_read e)as[off|]eqn:Off;[apply N.leb_le in K|discriminate K].
pose proof(workspace_offset_bound s ws e off w G Off E);lia. Qed.
Fixpoint pointer_stays_bounded key cap(p:prog 64):bool:=match p with
|Seq a b|If _ a b=>pointer_stays_bounded key cap a &&pointer_stays_bounded key cap b
|While _ b=>pointer_stays_bounded key cap b
|Dec name _ e b=>acceptable_pointer_binding key cap name e &&pointer_stays_bounded key cap b
|DecCall name _ f _ b=>negb(bool_decide(key=name)) &&divider_read_callee f &&pointer_stays_bounded key cap b
|panLang.Call (Some(None,None)) f _=>divider_read_callee f
|panLang.Call _ _ _=>false
|_=>framed key p end.
Lemma pointer_stays_framed key cap p:pointer_stays_bounded key cap p=true ->framed key p=true.
Proof.
induction p;cbn[pointer_stays_bounded framed];intros H;try assumption;
repeat match goal with H:(_&&_)%bool=true|-_=>apply andb_true_iff in H as[? ?]end;try solve[auto|apply andb_true_iff;auto].
destruct o as[[dst handler]|];try discriminate;destruct dst,handler;try discriminate;reflexivity.
Qed.
Definition slot_below {F}(s:state 64 F)key cap:=forall w,has_word s key w ->w2n w<=cap.
Lemma pointer_slot_run {F} p (s t:state 64 F)r key cap bound:
pointer_stays_bounded key cap p=true ->evaluate(p,s)=(r,t) ->resumes r ->slot_below s key bound ->slot_below t key bound.
Proof. intros P E Good B w H;apply B;unfold has_word in *;rewrite <-(framed_sound key p (pointer_stays_framed key cap p P) s t r E Good);exact H. Qed.
Lemma bounded_pointer_stores {F}(start:state 64 F)root ws key cap:
code start=guest_table ->FLOOKUP(globals start)workspace_key=Some(ValWord ws) ->keeps_key workspace_key post_workspace_function root=true ->
pointer_stays_bounded key cap root=true ->slot_below start key(w2n ws+cap) ->
forall a e u,reached root start (panLang.Store a e)u ->slot_below u key(w2n ws+cap).
Proof.
intros C W Stable OK Init.
assert(All:forall p s,reached root start p s ->(pointer_stays_bounded key cap p=true /\slot_below s key(w2n ws+cap)) \/excludes_site word_store_site divider_read_callee p=true).
{ intros p s R;induction R as[|p s q u At IH Edge];[left;auto|].
pose proof(path_code _ _ C _ _ At)as Cs.
destruct IH as[(P & B)|Ex];[|right;exact(exclusion_step _ _ divider_reads_closed _ _ _ _ Cs Edge Ex)].
assert(G:FLOOKUP(globals s)workspace_key=Some(ValWord ws))by(rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _ C Stable At));exact W).
destruct Edge;cbn[pointer_stays_bounded]in P;
repeat match goal with H:(_&&_)%bool=true|-_=>apply andb_true_iff in H as[? ?]end.
- left;split;[assumption|intros w L];unfold has_word in L;cbn[set_var set_locals locals]in L;rewrite FLOOKUP_UPDATE in L.
destruct(decide _)as[Eq|Ne];[subst x|apply B;exact L].
injection L as L;subst val;eapply(bound_pointer_decl s ws key cap e w);eassumption.
- left;auto.
- left;split;[assumption|eapply pointer_slot_run;[|eassumption|exact Logic.I|exact B];eassumption].
- left;destruct(negb _);auto.
- right;assert(Allow:divider_read_callee f=true)by(destruct kind as[[dst handler]|];[destruct dst,handler|];try discriminate P;exact P).
match goal with A:Qz7e.entry_call _ _ _ _ _ _|-_=>exact(excluded_body _ _ divider_reads_closed _ _ _ _ _ _ Cs A Allow)end.
- right;match goal with A:Qz7e.entry_call _ _ _ _ _ _|-_=>exact(excluded_body _ _ divider_reads_closed _ _ _ _ _ _ Cs A ltac:(assumption))end.
- left;auto.
- left;split;[exact P|eapply pointer_slot_run;[exact P|eassumption| |exact B]].
match goal with H:_=None \/_=Some panSem.Continue|-_=>destruct H as[->| ->];exact Logic.I end.
- destruct dst;discriminate P.
- left;split;[assumption|intros w L];unfold has_word in L;cbn[set_var set_locals locals]in L;rewrite FLOOKUP_UPDATE in L;destruct(decide _)as[Eq|Ne];[subst;exfalso;match goal with X:negb(bool_decide _)=true|-_=>rewrite bool_decide_eq_true_2 in X by reflexivity;discriminate X end|apply B;exact L]. }
intros a e u R;destruct(All _ _ R)as[(_ & B)|Ex];[exact B|discriminate Ex].
Qed.
End Qzcc6.

Module Qzcc7.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz2f5 Qz400 Qz434 Qz432 Qz72 Qz5f Qz4b Qz17 Qz3 Qz191 Qz2a0 Qz1a2 Qz7 Qz8c.
Import Qz1 Qz435 Qz63 Qz3af Qz3ac Qz401 Qz39b Qza4 Qz3fa.
Local Opaque evaluate guest_table.

Import Qz1a0 Qz19f Qz7f Qz4c Qz321 Qz3ac Qz1c8 Qz3b2 Qz2fd Qz40 Qz3f Qz196 Qz3c.
Import Qz1a3 Qzcad Qz2fe Qz4e8 Qzcb0.
Import Qzcb1 Qzcb2 Qzcb4.
Import Qzcb5 Qz194 Qz4be Qz4bf Qz46c.
Import Qzcb6 Qz1d Qz5.
Import Qzcb7.
Import Qz320 Qz2f4.
Definition divider_entry_mark(p:prog 64):=match p with
|Dec i One _ (Dec j One _ (Seq (If(Cmp asm.Equal(Var Local n)(panLang.Const w)) (Dec d One (panLang.Load One (Var Local v)) (Dec k One _ _)) _) (Dec un One _ (Dec vn One _ _))))=>
bool_decide(i=strlit "i" /\j=strlit "j" /\n=strlit "n" /\d=strlit "d" /\v=strlit "v" /\k=strlit "k" /\un=strlit "un" /\vn=strlit "vn" /\w=n2w 1)|_=>false end.
Definition divider_entry_name f:=bool_decide(f=strlit "divmnu").
Example divider_entry_shape:divider_entry_mark(function_body guestFn_divmnu)=true /\
forallb(declaration_origin divider_entry_mark divider_entry_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent divider_entry_mark(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. split;[reflexivity|split].
- vm_compute;reflexivity.
- vm_compute;reflexivity.
Qed.
Theorem divider_empty_temporaries {F}(s en:state 64 F):code s=guest_table ->
reached scan_body s (function_body guestFn_divmnu)en ->
forall key,List.In key(map strlit ["i";"j";"un";"vn"]) ->FLOOKUP(locals en)key=None.
Proof.
intros C R key Member;destruct divider_entry_shape as(Mark & Decls & Parents).
destruct(reached_incoming divider_entry_mark(fun _=>false)divider_entry_name Decls Parents scan_body s en (function_body guestFn_divmnu) C eq_refl eq_refl R Mark)
as(p & u & At & _ & [Bad|(f & args & ls & rt & Filt & _ & (vs & A & Look & _) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Filt;subst f.
assert(Fn:FLOOKUP guest_table(strlit "divmnu")=Some(div_params,(function_body guestFn_divmnu,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as LS SH;subst|discriminate Look].
destruct vs as[|a [|b [|c [|d [|e [|f rest]]]]]];
destruct Member as[<-|[<-|[<-|[<-|[]]]]];reflexivity.
Qed.
End Qzcc7.

Module Qzcc8.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz2f5 Qz400 Qz434 Qz432 Qz72 Qz5f Qz4b Qz17 Qz3 Qz191 Qz2a0 Qz1a2 Qz7 Qz8c.
Import Qz1 Qz435 Qz63 Qz3af Qz3ac Qz401 Qz39b Qza4 Qz3fa.
Local Opaque evaluate guest_table.

Import Qz7f Qz4c Qz321 Qz3ac Qz1c8 Qz3b2 Qz2fd Qz40 Qz3f Qz196 Qz3c.
Import Qz1a3 Qzcad Qz2fe Qzcb0.
Import Qzcb1.
Import Qz194 Qz4be Qz4bf Qz46c.
Import Qzcb6 Qz1d Qz5.
Import Qzcb7.
Import Qzcba Qzcb9 Qz46 Qz123 Qz4e8.
Import Qz3e Qzcbb Qz1a0 Qz19f Qz465.
Import Qzcbc Qz49.
Import Qzcbd Qzcb5 Qzcb4 Qzcb2 Qzcb3.
Import Qzcbe.
Import Qzcbf.
Import Qzcc0 Qzcc1 Qzcc5 Qzcc6 Qzcc7 Qz5ea Qz2f5 Qz4c3 Qz4c4.
Import lemmas.
Theorem long_divider_workspace {F}(s:state 64 F)ws addr:
mapped s ->FLOOKUP(globals s)workspace_key=Some(ValWord ws) ->w2n ws+640<=w2n addr ->
long_divisor_frame Qz2fe.scan_body s (ws+n2w 216)%w (ws+n2w 352)%w addr.
Proof.
intros M W Room en out ret m n At Q R Mm Nn Length Cap Run.
set(div:=function_body guestFn_divmnu)in *.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
assert(Stable:keeps_key workspace_key post_workspace_function div=true)by reflexivity.
assert(We:FLOOKUP(globals en)workspace_key=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ workspace_table_checked Qz2fe.scan_body s div en (proj1 M) eq_refl At));exact W. }
pose proof(divider_empty_temporaries s en (proj1 M) At)as Fresh.
assert(Free:forall key,List.In key(map strlit ["i";"j";"un";"vn"]) ->forall cap,slot_below en key cap).
{ intros key In bound w H;unfold has_word in H;rewrite(Fresh _ In)in H;discriminate. }
assert(Ptrs:forall key off,((key=strlit "q" /\off=216) \/(key=strlit "r" /\off=352) \/(key=strlit "un" /\off=0) \/(key=strlit "vn" /\off=144)) ->
forall a e u,reached div en (panLang.Store a e)u ->slot_below u key(w2n ws+off)).
{ intros key off Choices;apply(bounded_pointer_stores en div ws key off C We Stable).
- destruct Choices as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];vm_compute;reflexivity.
- destruct Choices as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
+ intros w H;unfold has_word in Q,H;rewrite Q in H;injection H as <-;rewrite frame_slot_offset by(pose proof(w2n_lt addr);lia);lia.
+ intros w H;unfold has_word in R,H;rewrite R in H;injection H as <-;rewrite frame_slot_offset by(pose proof(w2n_lt addr);lia);lia.
+ apply Free;simpl;auto.
+ apply Free;simpl;auto. }
destruct(divider_index_audited (F:=F) m n Length Cap)as(I & J).
assert(Idx:forall k,k=strlit "i" \/k=strlit "j" ->forall a e u,reached div en (panLang.Store a e)u ->divider_counter_state k m n 0 16 u).
{ intros k K;assert(S:divider_counter_state k m n 0 16 en).
{ split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros w H;split;[lia|apply(Free k ltac:(destruct K as[->| ->];simpl;auto) 16 w H)]. }
destruct K as[->| ->];[exact(fun a e u=>proj2 I en u a e S)|exact(fun a e u=>proj2 J en u a e S)]. }
apply(typed_division_frame en out (w2n ws) addr (Some(panSem.Return ret)) C Room);[|exact Run].
intros pat e u dst Member Site Dest key b w Bound H.
destruct(Idx _ (or_introl eq_refl) _ _ _ Site)as(_ & Mu & Nu & Ui).
unfold division_limits,division_variables in Bound.
destruct(decide(key=strlit "q"))as[->|Nq];[injection Bound as <-;exact(Ptrs _ _ (or_introl(conj eq_refl eq_refl)) _ _ _ Site w H)|].
destruct(decide(key=strlit "r"))as[->|Nr];[injection Bound as <-;exact(Ptrs _ _ (or_intror(or_introl(conj eq_refl eq_refl))) _ _ _ Site w H)|].
destruct(decide(key=strlit "vn"))as[->|Nv];[injection Bound as <-;exact(Ptrs _ _ (or_intror(or_intror(or_intror(conj eq_refl eq_refl)))) _ _ _ Site w H)|].
destruct(decide(key=strlit "un"))as[->|Nu0];[injection Bound as <-;exact(Ptrs _ _ (or_intror(or_intror(or_introl(conj eq_refl eq_refl)))) _ _ _ Site w H)|].
destruct(decide(key=strlit "n"))as[->|Nn0];[injection Bound as <-;unfold has_word in H,Nu;rewrite Nu in H;injection H as <-;cbn[relative_bound fst snd];lia|].
cbn[List.existsb]in Bound.
destruct(bool_decide(key=strlit "i"))eqn:Ki;[apply bool_decide_spec in Ki;subst key;injection Bound as <-;exact(proj2(Ui _ H))|].
destruct(bool_decide(key=strlit "j"))eqn:Kj;[apply bool_decide_spec in Kj;subst key;injection Bound as <-;exact(proj2(proj2(proj2(proj2(Idx _ (or_intror eq_refl) _ _ _ Site))) _ H))|].
destruct(bool_decide(key=strlit "m"))eqn:Km;[apply bool_decide_spec in Km;subst key;injection Bound as <-;unfold has_word in H,Mu;rewrite Mu in H;injection H as <-;cbn[relative_bound fst snd];lia|discriminate Bound].
Qed.
End Qzcc8.

Module Qzcc9.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz2f5 Qz400 Qz434 Qz432 Qz72 Qz5f Qz4b Qz17 Qz3 Qz191 Qz2a0 Qz1a2 Qz7 Qz8c.
Import Qz1 Qz435 Qz63 Qz3af Qz3ac Qz401 Qz39b Qza4 Qz3fa.
Local Opaque evaluate guest_table.

Import Qz7f Qz4c Qz321 Qz3ac Qz1c8 Qz3b2 Qz2fd Qz40 Qz3f Qz196 Qz3c.
Import Qz1a3 Qzcad Qz2fe Qzcb0.
Import Qzcb1.
Import Qz194 Qz4be Qz4bf Qz46c.
Import Qzcb6 Qz1d Qz5.
Import Qzcb7.
Import Qzcba Qzcb9 Qz46 Qz123 Qz4e8.
Import Qz3e Qzcbb Qz1a0 Qz19f Qz465.
Import Qzcbc Qz49.
Import Qzcbd Qzcb5 Qzcb4 Qzcb2 Qzcb3.
Import Qzcbe.
Import Qzcbf.
Theorem digit_wrapper_region {F}(s t:state 64 F) ws u m addr ret:
mapped s ->FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->has_word s(strlit "u")u ->
has_word s(strlit "m")m ->divisor_nonzero s(strlit "d") ->w2n m<=8 ->w2n ws+640<=w2n addr ->
long_divisor_frame scan_body s (ws+n2w 216)%w (ws+n2w 352)%w addr ->
evaluate(scan_body,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M W U Mm (j & limb & J & Read & Nz) Cap Room Multi E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(q & z & Q & T1 & ->).
change(eval s(workspace_address 216)=Some q) in Q;rewrite(workspace_address_eval s ws 216 W) in Q;injection Q as <-.
destruct(returned_decl _ _ _ _ _ _ _ T1) as(r & z2 & Rr & T2 & ->).
lazymatch type of Rr with eval ?st _=_=>change(eval st(workspace_address 352)=Some r) in Rr;rewrite(workspace_address_eval st ws 352 W) in Rr end;injection Rr as <-.
destruct(returned_decl _ _ _ _ _ _ _ T2) as(v & z3 & Pv & T3 & ->).
lazymatch type of Pv with eval ?st _=_=>change(eval st(workspace_address 560)=Some v) in Pv;rewrite(workspace_address_eval st ws 560 W) in Pv end;injection Pv as <-.
lazymatch type of T3 with evaluate(_,?st)=_=>set(h:=st) in * end.
assert(Reach:reached scan_body s order_header h).
{ unfold h;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;[exact(workspace_address_eval s ws 216 W)|reflexivity]]|apply dec_run;[exact(workspace_address_eval _ ws 352 W)|reflexivity]]|apply dec_run;[exact(workspace_address_eval _ ws 560 W)|reflexivity]]. }
assert(Slots:has_word h(strlit "q")(ws+n2w 216)%w /\has_word h(strlit "r")(ws+n2w 352)%w /\has_word h(strlit "v")(ws+n2w 560)%w /\has_word h(strlit "u")u /\has_word h(strlit "m")m /\FLOOKUP(locals h)(strlit "d")=FLOOKUP(locals s)(strlit "d")) by(unfold h,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 7).
destruct Slots as(Qh & Rh & Vh & Uh & Mh & D).
assert(Nh:divisor_nonzero h(strlit "d")) by(exists j,limb;split;[exact J|split;[cbn [eval] in Read |- *;rewrite D;exact Read|exact Nz]]).
pose proof(w2n_lt addr) as Fit.
eapply(division_header_frame h z3 _ _ _ _ _ addr ret M Qh Rh Vh Uh Mh Nh Cap);try solve[rewrite frame_slot_offset by lia;lia].
- intros en out rv mm n R;apply(Multi en out rv mm n (reached_trans _ _ _ _ _ _ Reach R)).
- exact T3.
Qed.
End Qzcc9.

Module Qzcca.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz2f5 Qz400 Qz434 Qz432 Qz72 Qz5f Qz4b Qz17 Qz3 Qz191 Qz2a0 Qz1a2 Qz7 Qz8c.
Import Qz1 Qz435 Qz63 Qz3af Qz3ac Qz401 Qz39b Qza4 Qz3fa.
Local Opaque evaluate guest_table.

Import Qz1a0 Qz19f Qz7f Qz4c Qz321 Qz3ac Qz1c8 Qz3b2 Qz2fd Qz40 Qz3f Qz196 Qz3c.
Import Qz1a3 Qzcad Qz2fe Qzcb0.
Import Qzcb1 Qzcb2 Qzcb4.
Import Qzcb5 Qz194 Qz4be Qz4bf Qz46c.
Import Qzcb6 Qz1d Qz5.

Import Qz5ea Qzcb7 Qz4e8.
Definition digit_dest (numerator:bool):=strlit(if numerator then "u" else "v").
Definition digit_input (numerator:bool):=strlit(if numerator then "a" else "d").
Definition digit_buffer_offset (numerator:bool):N:=if numerator then 424 else 560.
Definition pack_call(numerator:bool):prog 64:=panLang.Call(Some(None,None))(strlit "u256_to_digits")[Var Local(digit_dest numerator);Var Local(digit_input numerator)].
Definition pack_call_mark num(p:prog 64):=match p with
|panLang.Call (Some(None,None)) f [Var Local k;Var Local x]=>bool_decide(f=strlit "u256_to_digits" /\k=digit_dest num /\x=digit_input num)
|_=>false end.
Definition pack_cont (num:bool):=if num then packed_call_site else scan_pair.
Definition pack_parent num:=Dec(digit_dest num)One(workspace_address(digit_buffer_offset num))(Seq(pack_call num)(pack_cont num)).
Example pack_buffer_route num:unique_route [declaration_tail;seq_first](pack_call_mark num)(pack_parent num)(pack_call num).
Proof. destruct num;vm_compute;repeat split;reflexivity. Qed.
Theorem reached_pack_buffer {F}num(start s:state 64 F)ws:
code start=guest_table ->reached Qz1d.entry_call start(pack_call num)s ->FLOOKUP(globals s)workspace_key=Some(ValWord ws) ->
has_word s(digit_dest num)(ws+n2w(digit_buffer_offset num))%w.
Proof.
intros C Site W;destruct(recover_route _ _ _ _ _ _ (pack_buffer_route num) C Site)
as(p & At & b & t & [= <-] & Edge & q & u & [= <-] & Step & _ & ->).
inversion Edge;subst;inversion Step;subst.
match goal with A:eval ?st ?e=Some ?v|-_=>change(eval st(workspace_address(digit_buffer_offset num))=Some v)in A;assert(G:FLOOKUP(globals st)workspace_key=Some(ValWord ws))by exact W;rewrite(workspace_address_eval st ws _ G)in A;injection A as <- end.
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
all:destruct num;discriminate.
Qed.
End Qzcca.

Module Qzccb.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz2f5 Qz400 Qz434 Qz432 Qz72 Qz5f Qz4b Qz17 Qz3 Qz191 Qz2a0 Qz1a2 Qz7 Qz8c.
Import Qz1 Qz435 Qz63 Qz3af Qz3ac Qz401 Qz39b Qza4 Qz3fa.
Local Opaque evaluate guest_table.

Import Qz1a0 Qz19f Qz7f Qz4c Qz321 Qz3ac Qz1c8 Qz3b2 Qz2fd Qz40 Qz3f Qz196 Qz3c.
Import Qz1a3 Qzcad Qz2fe Qz4e8 Qzcb0.
Import Qzcb1 Qzcb2 Qzcb4.
Import Qzcb5 Qz194 Qz4be Qz4bf Qz46c.
Import Qzcb6 Qz1d Qz5.
Import Qzcb7.
Import Qz320 Qz2f4.
Import Qzcca Qz2a0 Qz46b Qz31f.
Definition validation_callees f:=existsb(fun x=>bool_decide(f=strlit x))
["alloc";"bit_length64";"calculate_base_fee_per_gas";"calculate_blob_gas_price";"calculate_excess_blob_gas";"check_gas_limit";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"encode_header";"header_hash";"heap_mark";"heap_release";"keccak256";"keccak_absorb_block";"keccak_f1600";"memcpy";"memeq";"memzero";"mul64x64";"nlz32";"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_put_u256";"rlp_write_header";"taylor_exponential";"trap_with";"u256_add";"u256_bit_length";"u256_byte_length";"u256_div";"u256_divmod";"u256_eq";"u256_from_word";"u256_gt";"u256_is_zero";"u256_limb";"u256_lt";"u256_mul";"u256_mul_full";"u256_sub";"u256_to_be_min";"u256_to_digits";"udiv";"udivmod";"validate_header"].
Definition digit_pack_mark p:=pack_call_mark true p ||pack_call_mark false p.
Definition forbidden_digit_parent(p:prog 64):bool:=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>
if decide(f=strlit "digits_divmod")then negb(packed_call_marker p)else
if decide(f=strlit "u256_to_digits")then negb(digit_pack_mark p)else false
|_=>false end.
Example validation_digit_sites:
forallb(excluded_entry forbidden_digit_parent validation_callees)(functions guestAst)=true /\
excludes_site forbidden_digit_parent validation_callees header_body=true /\
guest_sites digit_pack_mark Qz1d.entry_call=[pack_call false;pack_call true] /\
guest_sites packed_call_marker Qz1d.entry_call=[packed_call_site].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition pack_body_mark(p:prog 64):=match p with
|Seq(panLang.Store(Var Local k)(Op asm.And[RField 0 (Var Local a);panLang.Const w]))_=>
bool_decide(k=strlit "p" /\a=strlit "a" /\w=n2w 4294967295)|_=>false end.
Definition wrapper_body_mark(p:prog 64):=match p with
|Dec q One (Op asm.Add [Var Global g;panLang.Const w]) (Dec r One _ (Dec v One _ _))=>
bool_decide(q=strlit "q" /\g=strlit "u256_ws" /\w=n2w 216 /\r=strlit "r" /\v=strlit "v")|_=>false end.
Definition digits_callee(pack:bool):=strlit(if pack then "u256_to_digits" else "digits_divmod").
Definition digits_body(pack:bool):=if pack then function_body guestFn_u256_to_digits else Qz2fe.scan_body.
Definition digits_body_mark(pack:bool):=if pack then pack_body_mark else wrapper_body_mark.
Example digits_body_origin pack:let mark:=digits_body_mark pack in mark(digits_body pack)=true /\mark header_body=false /\
forallb(declaration_origin mark(fun f=>bool_decide(f=digits_callee pack)))(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent mark(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent mark(fun _=>false))(fun _=>true)header_body=true.
Proof. destruct pack;vm_compute;repeat split;reflexivity. Qed.
Theorem validator_digit_caller {F}pack(start en s:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start header_body en ->reached header_body en (digits_body pack)s ->
exists p u args ls rt,reached Qz1d.entry_call start p u /\reached header_body en p u /\
(if pack then p=pack_call false \/p=pack_call true else p=packed_call_site) /\
calls_here p (digits_callee pack)args /\Qz7e.entry_call u(digits_callee pack)args(digits_body pack)ls rt /\
s=set_locals ls(dec_clock u).
Proof.
intros C Root R;destruct(digits_body_origin pack)as(Mark & Off & Decls & Parents & No);pose proof(path_code _ _ C _ _ Root)as Ce.
destruct(reached_incoming (digits_body_mark pack)(fun _=>false)(fun f=>bool_decide(f=digits_callee pack)) Decls Parents _ en s _ Ce No Off R Mark)
as(p & u & At & _ & [Bad|(f & args & ls & rt & Name & Call & Entry & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
destruct validation_digit_sites as(Closed & Safe & Packs & Wrappers).
pose proof(excluded_reach _ _ Closed header_body en p u Ce Safe At)as Good.
exists p,u,args,ls,rt;split;[exact Full|split;[exact At|split;[|auto]]].
destruct pack.
- assert(Mp:digit_pack_mark p=true)by(destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];lazymatch type of Good with forbidden_digit_parent ?site=false=>change(negb(digit_pack_mark site)=false)in Good end;apply negb_false_iff in Good;exact Good).
pose proof(reached_selected digit_pack_mark _ _ _ _ C Full Mp)as In;rewrite Packs in In;destruct In as[<-|[<-|[]]];auto.
- assert(Mp:packed_call_marker p=true)by(destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];lazymatch type of Good with forbidden_digit_parent ?site=false=>change(negb(packed_call_marker site)=false)in Good end;apply negb_false_iff in Good;exact Good).
pose proof(reached_selected packed_call_marker _ _ _ _ C Full Mp)as In;rewrite Wrappers in In;destruct In as[<-|[]];reflexivity.
Qed.
End Qzccb.

Module Qzccc.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz2f5 Qz400 Qz434 Qz432 Qz72 Qz5f Qz4b Qz17 Qz3 Qz191 Qz2a0 Qz1a2 Qz7 Qz8c.
Import Qz1 Qz435 Qz63 Qz3af Qz3ac Qz401 Qz39b Qza4 Qz3fa.
Local Opaque evaluate guest_table.

Import Qz1a0 Qz7f Qz4c Qz321 Qz3ac Qz1c8 Qz3b2 Qz2fd Qz40 Qz3f Qz3c.
Import Qz1a3 Qzcad Qz2fe Qz4e8 Qzcb0.
Import Qzcb1 Qzcb2 Qzcb4.
Import Qzcb5 Qz194 Qz4be Qz4bf Qz46c.
Import Qzcb6 Qz1d Qz5.
Import Qzcb7.
Import Qz2ff Qz196 Qz46 Qzcc8 Qzcc9 Qz5ea Qzcca Qz19f Qz3e.
Lemma pack_frame_at_caller {F}num(start call mid:state 64 F)ls rt ws addr ret:
mapped start ->reached Qz1d.entry_call start(pack_call num)call ->
Qz7e.entry_call call(strlit "u256_to_digits")[Var Local(digit_dest num);Var Local(digit_input num)](function_body guestFn_u256_to_digits)ls rt ->
FLOOKUP(globals call)workspace_key=Some(ValWord ws) ->w2n ws+640<=w2n addr ->
evaluate(function_body guestFn_u256_to_digits,set_locals ls(dec_clock call))=(Some(panSem.Return ret),mid) ->
memory mid addr=memory call addr.
Proof.
intros M Site (vs & Args & L & _) W Fit Run;pose proof(reached_pack_buffer num start call ws (proj1 M) Site W)as Ptr.
cbn[OPT_MMAP eval]in Args;rewrite Ptr in Args;destruct(FLOOKUP(locals call)(digit_input num))as[v|]eqn:V;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "u256_to_digits")=Some([(strlit "p",One);(strlit "a",Comb[One;One;One;One])],(function_body guestFn_u256_to_digits,One)))by(vm_compute;reflexivity).
rewrite(path_code _ _ (proj1 M) _ _ Site)in L;destruct(point_dispatch _ _ _ _ Fn _ _ _ _ L)as(_ & ->).
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(P:has_word entry(strlit "p")(ws+n2w(digit_buffer_offset num))%w)by reflexivity.
apply(fixed_stores_sound _ _ _ digit_offsets entry mid _ addr (Some(panSem.Return ret)) P);[|exact Run].
intros off Member Eq;assert(S:off<=56)by(simpl in Member;intuition lia).
assert(O:digit_buffer_offset num<=560)by(destruct num;cbn[digit_buffer_offset];lia).
pose proof(w2n_lt addr)as Hi;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(rewrite ?frame_slot_offset by lia;lia);lia.
Qed.
Lemma packed_wrapper_at_caller {F}(start call mid:state 64 F)ls rt ws addr ret:
mapped start ->reached Qz1d.entry_call start packed_call_site call ->
Qz7e.entry_call call(strlit "digits_divmod")[local_arg "u";panLang.Const(n2w 8);local_arg "b"] Qz2fe.scan_body ls rt ->
FLOOKUP(globals call)workspace_key=Some(ValWord ws) ->w2n ws+640<=w2n addr ->
evaluate(Qz2fe.scan_body,set_locals ls(dec_clock call))=(Some(panSem.Return ret),mid) ->
memory mid addr=memory call addr.
Proof.
intros M Site (vs & Args & Lookup & _) Ws Room Run;pose proof(path_mapped _ _ _ _ M Site)as Mc.
pose proof(reached_denominator_nonzero start call (proj1 M) Site)as(j & limb & J & Read & Nz).
cbn[OPT_MMAP local_arg eval]in Args;destruct(FLOOKUP(locals call)(strlit "u"))as[inp|]eqn:Inp;[|discriminate Args].
destruct(FLOOKUP(locals call)(strlit "b"))as[b|]eqn:B;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "digits_divmod")=Some([(strlit "u",One);(strlit "m",One);(strlit "d",Comb[One;One;One;One])],(Qz2fe.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 Mc),Fn in Lookup;destruct(_ && _)%bool eqn:Sh;[injection Lookup as <- <-|discriminate Lookup].
apply andb_true_iff in Sh as(_ & Rel);apply bool_decide_spec in Rel;inversion Rel as[|a x aa xx Shape Rest];subst.
destruct(shaped_one inp (eq_sym Shape))as[u ->].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(D:divisor_nonzero en(strlit "d")).
{ exists j,limb;split;[exact J|split;[|exact Nz]];cbn[eval]in Read;rewrite B in Read.
unfold en;cbn[eval set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;exact Read. }
exact(digit_wrapper_region en mid ws u (n2w 8) addr ret Mc Ws eq_refl eq_refl D (N.le_refl _) Room (long_divider_workspace en ws addr Mc Ws Room)Run).
Qed.
End Qzccc.

Module Qzccd.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz2f5 Qz400 Qz434 Qz432 Qz72 Qz5f Qz4b Qz17 Qz3 Qz191 Qz2a0 Qz1a2 Qz7 Qz8c.
Import Qz1 Qz435 Qz63 Qz3af Qz3ac Qz401 Qz39b Qza4 Qz3fa.
Local Opaque evaluate guest_table.

Import Qz1a0 Qz7f Qz4c Qz321 Qz3ac Qz1c8 Qz3b2 Qz2fd Qz40 Qz3f Qz3c.
Import Qz1a3 Qzcad Qz2fe Qz4e8 Qzcb0.
Import Qzcb1 Qzcb2 Qzcb4.
Import Qzcb5 Qz194 Qz4be Qz4bf Qz46c.
Import Qzcb6 Qz1d Qz5.
Import Qzcb7.
Import Qz2ff Qz196 Qz46 Qzcc8 Qzcc9 Qz5ea Qzcca Qz19f Qz3e.
Import Qzccb Qzccc Qzc9f Qzcaa Qz31f.
Lemma validator_division_frame {F}(start en:state 64 F)ws:
mapped start ->reached Qz1d.entry_call start header_body en ->FLOOKUP(globals en)workspace_key=Some(ValWord ws) ->header_digit_words en ws.
Proof.
intros M Root Ws f vs pc ls sh Writer Lookup u v rv Reach Run a Above.
assert(Keep:forall p call,reached header_body en p call ->FLOOKUP(globals call)workspace_key=Some(ValWord ws)).
{ intros p call At;rewrite(proj2(reached_keeps_key _ _ workspace_table_checked header_body en p call (path_code _ _ (proj1 M) _ _ Root) eq_refl At));exact Ws. }
apply orb_true_iff in Writer as[W|W];apply bool_decide_spec in W;subst f.
- assert(Fn:FLOOKUP guest_table(strlit "u256_to_digits")=Some([(strlit "p",One);(strlit "a",Comb[One;One;One;One])],(function_body guestFn_u256_to_digits,One)))by(vm_compute;reflexivity).
pose proof(lookup_body _ _ _ _ _ _ _ _ Fn Lookup)as Eq;subst pc;destruct(validator_digit_caller true start en u (proj1 M) Root Reach)as(p & call & args & ps & rt & Full & At & Sites & Here & E & ->).
assert(S:exists num,p=pack_call num)by(destruct Sites as[->| ->];[exists false|exists true];reflexivity).
destruct S as[num ->];destruct Here as[_ <-];exact(pack_frame_at_caller num start call v ps rt ws a rv M Full E (Keep _ _ At) Above Run).
- assert(Fn:FLOOKUP guest_table(strlit "digits_divmod")=Some([(strlit "u",One);(strlit "m",One);(strlit "d",Comb[One;One;One;One])],(Qz2fe.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(lookup_body _ _ _ _ _ _ _ _ Fn Lookup)as Eq;subst pc.
destruct(validator_digit_caller false start en u (proj1 M) Root Reach)as(p & call & args & ps & rt & Full & At & Sites & Here & E & ->).
subst p;destruct Here as[_ <-];exact(packed_wrapper_at_caller start call v ps rt ws a rv M Full E (Keep _ _ At) Above Run).
Qed.
End Qzccd.

Module Qzcce.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza01 Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qz5f Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0 Qzc6c.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcac Qzccd.
Theorem initialized_validated_block_environment input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
exists out hdr,reached Qz1d.entry_call start environment_setup out /\reached environment_setup out (function_body guestFn_process_unchecked_system_transaction)sys /\
allocated_through(w2n hdr)(globals out) /\sponge_block_table out hdr.
Proof.
intros D start Sys Cut Prior Saved.
destruct(initialized_block_environment input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en & out & hdr & ws & Root & W & Visit & Next & Finish).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
exists out,hdr;split;[exact Visit|split;[exact Next|exact(Finish(validator_division_frame start en ws M Root W))]].
Qed.
End Qzcce.

Module Qzccf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2a0 Qza01 Qzc98 Qz4be Qzc95.
Import Qz5f Qzc9a Qzc86 Qzc83 Qz511 Qz248 Qz2c8 Qzc6c Qzc99 Qz62f Qz60f Qz611 Qz440 Qz323 Qz2f7.
Theorem environment_crosses_execute:system_route_through to_execute environment_setup execute_suffix.
Proof. unfold to_execute;repeat first[apply system_route_stop|apply system_route_seq;[reflexivity|vm_compute;reflexivity|]]. Qed.
Definition environment_marker(p:prog 64):=match p with Seq panLang.Skip(Seq(panLang.Call(Some(Some(Global,k),None))f [panLang.Const w])_)=>bool_decide(k=strlit "be" /\f=strlit "alloc" /\w=n2w 120)|_=>false end.
Theorem environment_arenas {F}(start s:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start environment_setup s ->lower<=clock s ->guest_arenas s.
Proof. intros M B Prior Saved At Cut;eapply(paired_source_arena environment_marker start s environment_setup lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity]. Qed.
End Qzccf.

Module Qzcd0.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza01 Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qz356 Qz94 Qz357.
Theorem initialized_execute_suffix_table input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
exists t hdr,reached Qz1d.entry_call start execute_suffix t /\reached execute_suffix t (function_body guestFn_process_unchecked_system_transaction)sys /\allocated_through(w2n hdr)(globals t) /\sponge_block_table t hdr.
Proof.
intros D start Sys Cut Prior Saved;destruct(initialized_validated_block_environment input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s & hdr & Site & Next & (floor & Ptr & Low & High) & Table).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(environment_arenas start s lower M (declaration_base _ _ _ D) Prior Saved Site ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(environment_crosses_execute _ s sys (proj1 Ms) Next)as(t & Path & Rest).
pose proof(route_reaches _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_ & U & Ch & _);destruct(before_mark_state _ _ _ _ _(lexical_prefix _ _ _ _ _ _ _ U Ch (proj1 Ms) Path))as(last & Run & Mg).
exists t,hdr;split;[eapply reached_trans;[exact Site|exact At]|split;[exact Rest|]].
split.
{ rewrite <-(f_equal snd Mg:globals last=globals t);refine(credit_check_sound _ (unrelated_heap_floor _) _ (helper_heap_floor _) (before_mark(before_call "execute_block")environment_setup) _ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj (proj1 P)(conj Low High))]. }
apply(sponge_block_table_frame s t hdr hdr Table(N.le_refl _)).
- rewrite <-(f_equal snd Mg:globals last=globals t);exact(run_keeps_key _ _ (proj1 Qzc6c.block_pointer_after_init) (before_mark(before_call "execute_block")environment_setup,s)(proj1 Ms) eq_refl _ _ Run).
- rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms).
- intros a _ Bound;rewrite <-(f_equal fst Mg:memory last=memory t);apply(before_execute_words s last hp fp sp Ms P O Run);lia.
Qed.
End Qzcd0.

Module Qzcd1.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39d Qz70 Qz18f Qzca.

Import Qz3a7 Qz63 Qz4b Qz15d Qz162 Qz5cf Qz159.
Import Qz6ac Qz63a Qz39b Qz635 Qz637 Qz40a Qz356 Qz94 Qz357 Qz5d1.
Inductive block_factory:=BlockAllocate|BlockList|BlockHashTable.
Definition block_factory_name k:=strlit(match k with BlockAllocate=>"alloc"|BlockList=>"lst_new"|BlockHashTable=>"htab_new" end).
Definition block_factory_floor:=add_arena_routine table_floor_env(strlit "lst_new").
Lemma block_factory_floor_sound {F} low:@credit_env(allocated_through low) F block_factory_floor.
Proof. exact(@extend_credit_env _ (unrelated_heap_floor low) F table_floor_env (strlit "lst_new") (table_floor_env_sound low)). Qed.
Lemma block_factory_frame {F}k(s t:state 64 F)args pc ls sh ret low frame:
mapped s ->Qz7e.entry_call s(block_factory_name k)args pc ls sh ->allocated_through low(globals s) ->
(forall a,cells frame a ->w2n a+8<=low) ->holds frame(memory s) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->allocated_through low(globals t) /\holds frame(memory t).
Proof.
intros M Call Floor Cells Held Run;pose proof Call as(vs & Args & L & Tick);rewrite(proj1 M)in L.
split.
- apply(block_factory_floor_sound low (block_factory_name k) ltac:(destruct k;vm_compute;reflexivity) vs pc ls sh L (dec_clock s) t ret M Floor Run).
- destruct Floor as(hp & Heap & Lo & Hi);assert(Below:owned_below frame hp)by(intros a A;specialize(Cells a A);lia).
destruct k.
+ rewrite(allocating_call_memory _ _ _ _ (dec_clock s) t ret L (proj1 M) Run);exact Held.
+ destruct(fresh_constructor_entry ListHeader s args pc ls sh (proj1 M) Call)as(-> & cap & Cap).
exact(fresh_list_frames_heap (set_locals ls(dec_clock s)) t hp cap ret frame (proj1 M) Heap Hi Cap Run Below Held).
+ destruct(fresh_constructor_entry HashTableHeader s args pc ls sh (proj1 M) Call)as(-> & key & cap & Key & Cap).
exact(fresh_table_frames_heap (set_locals ls(dec_clock s)) t hp key cap ret frame (proj1 M) Heap Hi Key Cap Run Below Held).
Qed.
End Qzcd1.

Module Qzcd2.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz194 Qz390 Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39d Qz70 Qz18f Qzca.

Import Qz3a7 Qz63 Qz4b Qz15d Qz162 Qz5cf Qz159.
Import Qzcd1 Qz9ed Qz39b Qz40a ProtectedGlobal Qz2a5.
Definition prior_words (low:N) (m:word_heap):heap_assertion.
Proof. refine {|cells:=fun a=>w2n a+8<=low; holds:=fun h=>forall a,w2n a+8<=low ->h a=m a|}.
intros x y Same H a Low;rewrite Same by exact Low;apply H,Low. Defined.
Definition block_output_layout {F}(s:state 64 F)(hdr bo:word 64):=FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\allocated_through(w2n bo+88)(globals s) /\sponge_block_table s hdr.
Lemma block_factory_globals {F}k(s t:state 64 F)args pc ls sh ret:
code s=guest_table ->Qz7e.entry_call s(block_factory_name k)args pc ls sh ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
forall key,key=strlit "bo" \/ key=strlit "bs" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof. intros C (vs & _ & L & _) Run key K;rewrite C in L.
refine(preserves_key_sound key 4 (block_factory_name k) _ vs pc ls sh L (set_locals ls(dec_clock s)) t _ C Run).
destruct K as[->| ->];destruct k;vm_compute;reflexivity. Qed.
Lemma factory_output_layout {F} k(s t:state 64 F)args pc ls sh ret hdr bo:
mapped s ->block_output_layout s hdr bo ->Qz7e.entry_call s(block_factory_name k)args pc ls sh ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->block_output_layout t hdr bo.
Proof.
intros M (Bo & Low & Floor & Tab) Call Run.
destruct(block_factory_frame k s t args pc ls sh ret (w2n bo+88) (prior_words (w2n bo+88)(memory s)) M Call Floor ltac:(auto) ltac:(intros a A;reflexivity) Run)as(Ft & Mem).
pose proof(block_factory_globals k s t args pc ls sh ret (proj1 M) Call Run)as Globals.
split;[rewrite Globals by auto;exact Bo|split;[exact Low|split;[exact Ft|]]].
apply(sponge_block_table_frame s t hdr hdr Tab (N.le_refl _));[apply Globals;auto|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros a _ Bound;apply Mem;lia].
Qed.
Lemma output_store_layout {F}(s t:state 64 F)hdr bo off value:
mapped s ->block_output_layout s hdr bo ->off<88 ->evaluate(Store(gas_addr(strlit "bo")off)value,s)=(None,t) ->block_output_layout t hdr bo.
Proof.
intros M (Bo & Low & Floor & Tab) Off Run;destruct Floor as(hp & H & End & Cap).
pose proof(proj2(store_keeps_bindings _ _ _ _ Run))as G.
split;[rewrite G;exact Bo|split;[exact Low|split;[unfold allocated_through;rewrite G;exists hp;exact(conj H(conj End Cap))|]]].
apply(sponge_block_table_frame s t hdr hdr Tab(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros a _ Bound;apply(store_above s t (gas_addr(strlit "bo")off) value (bo+n2w off)%w (w2n bo) M (gas_address_eval _ _ _ _ Bo));[rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|exact Run|lia].
Qed.
End Qzcd2.

Module Qzcd3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2a0 Qza01 Qzc98 Qz4be Qzc95.
Import Qzcd1 Qzcd2 Qz29d Qzc9a.
Definition bal_initialization_site:=checked_suffix "bal_init" output_tail.
Definition output_table_route(p:prog 64):=forall F(s sys:state 64 F)hdr bo,mapped s ->block_output_layout s hdr bo ->reached p s sysbody sys ->
exists t,reached p s bal_initialization_site t /\reached bal_initialization_site t sysbody sys /\block_output_layout t hdr bo.
Lemma output_route_stop:output_table_route bal_initialization_site.
Proof. intros F s sys hdr bo M L R;exists s;split;[constructor|auto]. Qed.
Lemma output_route_store off value q:off<88 ->output_table_route q ->output_table_route(Seq(Store(gas_addr(strlit "bo")off)value)q).
Proof.
intros Small Next F s sys hdr bo M Layout R.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(p & st & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) (Store(gas_addr(strlit "bo")off)value) _ _ _ (proj1 M) eq_refl Tail)as Bad;discriminate Bad.
- match goal with E:evaluate(Store _ _,_)=(None,_) |- _=>destruct(Next F _ sys hdr bo (mapped_preserved _ _ _ _ E M)(output_store_layout _ _ _ _ _ _ M Layout Small E) Tail)as(t & At & Rest)end.
exists t;split;[eapply reached_trans;[eapply reached_child;[constructor|exact Edge]|exact At]|exact Rest].
Qed.
Lemma output_route_factory k key sh args q:outside_system(block_factory_name k)=true ->output_table_route q ->
output_table_route(DecCall key sh (block_factory_name k)args q).
Proof.
intros Allowed Next F s sys hdr bo M Layout R;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(p & st & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ (proj1 header_excludes_system) _ _ _ _ _ _ (proj1 M) E Allowed)as No end.
pose proof(excluded_reach _ _ (proj1 header_excludes_system) _ _ _ _ (child_code _ _ _ _ (proj1 M) Edge) No Tail);discriminate.
- lazymatch goal with C:Qz7e.entry_call _ _ _ _ _ _,E:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>pose proof(factory_output_layout k _ _ _ _ _ _ _ hdr bo M Layout C E)as Kept;pose proof(mapped_preserved _ _ _ _ E M)as Map; lazymatch type of Tail with reached _ ?entry _ _=>destruct(Next F entry sys hdr bo Map Kept Tail)as(t & At & Rest) end end.
exists t;split;[eapply reached_trans;[eapply reached_child;[constructor|exact Edge]|exact At]|exact Rest].
Qed.
Theorem output_crosses_factories:output_table_route output_tail.
Proof. repeat first[apply output_route_stop|apply output_route_store;[vm_compute;reflexivity|]|apply(output_route_factory BlockAllocate);[reflexivity|]|apply(output_route_factory BlockList);[reflexivity|]]. Qed.
End Qzcd3.

Module Qzcd4.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Theorem initialized_execute_body_table input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
exists en hdr,reached Qz1d.entry_call start block_body en /\reached block_body en (function_body guestFn_process_unchecked_system_transaction)sys /\allocated_through(w2n hdr)(globals en) /\sponge_block_table en hdr.
Proof.
intros D start Sys Cut Prior Saved.
destruct(initialized_execute_suffix_table input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s & hdr & Visit & Next & T).
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D). pose proof(path_code _ _ Cs _ _ Visit)as C.
change(reached(Seq exec_call exec_tail)s (function_body guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(reach_first _ _ _ _ Next)as[(Eq & _)|(q & t & Edge & Tail)];[discriminate Eq|].
inversion Edge;subst.
- destruct(reach_first _ _ _ _ Tail)as[(Eq & _)|(p & en & Call & Rest)];[discriminate Eq|].
inversion Call;subst;match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
assert(Fn:FLOOKUP guest_table(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(block_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
eexists _,hdr;split;[eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]|exact(conj Rest T)].
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) exec_tail _ _ sys (child_code _ _ _ _ C Edge) eq_refl Tail)as Bad;discriminate Bad.
Qed.
End Qzcd4.

Module Qzcd5.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz436 Qz9e5.
Import Qz9ed.
Import Qz29d Qzc81 Qz29a Qzaf8 Qz5f Qz400.
Theorem initialize_output_table {F}(s a t:state 64 F)hdr hp fp sp:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->w2n hdr<=w2n hp ->sponge_block_table s hdr ->
evaluate(allocate_output,s)=(None,a) ->evaluate(clear_output,a)=(None,t) ->
let next:=heap_next hp(n2w 88) in
FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp) /\w2n hp+88<=w2n next /\arena_pointers t next fp sp /\ordered_arenas next fp sp /\sponge_block_table t hdr.
Proof.
intros M P O Low T Alloc Clear next;destruct(allocated_block_frontier s a hp fp sp M P O Alloc)as(B & Pa & Oa & Room).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Ma.
destruct(allocate_global_layout s a (strlit "bo") 88 hp (proj1 M)(proj1 P)(proj1(proj2 O)) ltac:(vm_compute;reflexivity) Alloc)as(_ & _ & _ & G).
pose proof(allocation_memory s a(strlit "bo")88 (proj1 M) Alloc)as Mem.
destruct(ordinary_call_exit _ _ _ _ _ Clear Logic.I)as(vs & pc & ls & rt & rv & mid & Args & L & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite B in Args;injection Args as <-.
destruct(clear_word_call a mid 88 hp pc ls rt rv ltac:(vm_compute;reflexivity) eq_refl (proj1 Ma) L (proj1(proj2(proj2(proj2(proj2(proj2 O)))))) ltac:(pose proof(w2n_lt(heap_next hp(n2w 88)));lia) Body)as(Globals & Words).
split;[change(FLOOKUP(globals mid)(strlit "bo")=Some(ValWord hp));rewrite Globals;exact B|split;[exact Room|split]].
- unfold arena_pointers;change(globals(set_locals(locals a)mid))with(globals mid);rewrite Globals;exact Pa.
- split;[exact Oa|];apply(sponge_block_table_frame s (set_locals(locals a)mid) hdr hdr T (N.le_refl _)).
+ change(globals(set_locals(locals a)mid))with(globals mid);rewrite Globals,G,!FLOOKUP_UPDATE;reflexivity.
+ rewrite(proj2(mapped_preserved _ _ _ _ Clear Ma));symmetry;exact(proj2 M).
+ intros addr _ Bound;change(memory mid addr=memory s addr);rewrite Words,Mem;[reflexivity|left;lia].
Qed.
End Qzcd5.

Module Qzcd6.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd4 Qzcd5 Qz29d Qzc81 Qzccf Qzc82 Qz62f Qz60f Qz611 Qz440 Qz323 Qz2f7.
Theorem initialized_cleared_block_output input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
exists t hdr bo hp fp sp,reached Qz1d.entry_call start output_tail t /\reached output_tail t (function_body guestFn_process_unchecked_system_transaction)sys /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\w2n bo+88<=w2n hp /\arena_pointers t hp fp sp /\ordered_arenas hp fp sp /\sponge_block_table t hdr.
Proof.
intros D start Sys Cut Prior Saved;destruct(initialized_execute_body_table input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en & hdr & Visit & Next & Floor & T).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & u & E1 & R1)];[discriminate Bad|];inversion E1;subst.
destruct(reach_first _ _ _ _ R1)as[(Bad & _)|(p & u & E2 & R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in * end.
change(reached output_init s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
assert(At:reached Qz1d.entry_call start output_init s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:guest_arenas s).
{ eapply(paired_source_arena alloc_output_mark start s output_init lower);try eassumption;try reflexivity;
try solve[exact(declaration_base _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(path_clock_bound _ _ _ _ R2);lia]. }
destruct A as(bo & fp & sp & P & O);destruct Floor as(old & Ptr & Low & High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as <-.
change(reached(Seq allocate_output(Seq clear_output output_tail))s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(reach_first _ _ _ _ R2)as[(Bad & _)|(p & a & E3 & R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) allocate_output _ _ sys (proj1 Ms) eq_refl R3)as Bad;discriminate Bad. }
destruct(reach_first _ _ _ _ R3)as[(Bad & _)|(p & t & E4 & R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) clear_output _ _ sys (child_code _ _ _ _ (proj1 Ms) E3) eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(allocate_output,_)=(None,_),B:evaluate(clear_output,_)=(None,_) |- _=>destruct(initialize_output_table _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo & Room & Pa & Oa & Tab) end.
eexists _,hdr,bo,_,fp,sp;split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|];exact(conj R4(conj Bo(conj Low(conj Room(conj Pa(conj Oa Tab)))))).
Qed.
End Qzcd6.

Module Qzcd7.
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
Import Qz665 Qz67d Qz67a.
Import Qz67e Qz15c Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696.
Import Qz69d Qz684 Qz5d1 Qz685 Qz69e Qz682.
Import Qz6af Qzdb Qz183.

Import Qz2a0 Qz7f Qz2f5 Qz6ad Qz6ae.
Import Qz6b2.
Import Qz6b3.
Import Qz6b0 Qz6b1.
Import Qz681 Qz67b.
Record field_allocation:= { field_spec:record_table; field_start:word 64; field_limit:word 64 }.
Fixpoint allocated_fields {F}(s:state 64 F) base (lo hi:word 64) plan:Prop:=
match plan with
|[]=>w2n lo<=w2n hi
|f::more=>w2n lo<=w2n(field_start f) /\stored_record_table s base(field_start f)(field_limit f)(field_spec f) /\
w2n(field_limit f)<=w2n hi /\allocated_fields s base(field_limit f)hi more end.
End Qzcd7.

Module Qzcd8.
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
Import Qz2a0 Qz6b5 Qz3 Qz63 Qz5 Qz162 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition builder_buffer_tail:prog 64:=Seq(allocated_global "bal_key_buf"(panLang.Const(n2w 64)))
(Seq(Assign Global(strlit "bal_index")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))).
Lemma builder_buffer_result {F}(s t:state 64 F) hp ret:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(builder_buffer_tail,s)=(Some(panSem.Return ret),t) ->
let stop:=heap_next hp(n2w 64) in heap_ptr_at t stop /\w2n hp+64<=w2n stop<=w2n heap_limit /\
aligned 3 stop /\memory t=memory s /\FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord hp).
Proof.
intros C H Lim Run;unfold builder_buffer_tail in Run;destruct(returning_sequence(allocated_global "bal_key_buf" _) _ s t ret eq_refl Run) as(u & A & Tail).
destruct(returning_sequence(Assign Global(strlit "bal_index")(panLang.Const(n2w 0))) _ u t ret eq_refl Tail) as(z & Assign & End).
rewrite evaluate_eqn in Assign;cbn [evaluate_body eval] in Assign;destruct(is_valid_value _ _ _ _) in Assign;[injection Assign as <-|discriminate Assign].
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;injection End as _ <-.
unfold allocated_global in A;rewrite evaluate_eqn in A;cbn [evaluate_body eval extra.OPT_MMAP option.OPTION_BIND] in A.
destruct(lookup_code(code s)(strlit "alloc")[ValWord(n2w 64)]) as[[p [ls rt]]|] eqn:L;[|discriminate A].
destruct(clock s=?0) eqn:Zero;[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(p,set_locals ls(dec_clock s))) as[[r|]fin] eqn:Body;[destruct r|];try discriminate A.
destruct(negb _) in A;[discriminate A|];destruct(is_valid_value _ _ _ _) in A;[injection A as <-|discriminate A].
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in Body end.
destruct(heap_alloc_return en fin (n2w 64) v C eq_refl Body) as(h & Hp & Room & Bound & -> & Mem & Gl).
change(heap_ptr_at s h) in Hp;unfold heap_ptr_at in Hp,H;rewrite H in Hp;injection Hp as <-.
assert(HP:heap_ptr_at fin(heap_next hp(n2w 64))) by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
split;[change(FLOOKUP ((globals fin |+ (strlit "bal_key_buf",ValWord hp)) |+ (strlit "bal_index",ValWord(n2w 0))) (strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 64))));rewrite !FLOOKUP_UPDATE;exact HP|].
split;[exact(conj(Room Lim) Bound)|split;[unfold heap_next;apply aligned_align|split;[exact Mem|]]].
change(FLOOKUP ((globals fin |+ (strlit "bal_key_buf",ValWord hp)) |+ (strlit "bal_index",ValWord(n2w 0))) (strlit "bal_key_buf")=Some(ValWord hp));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qzcd8.

Module Qzcd9.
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
Import Qz67e Qz15c Qz183 Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535 Qzdb.
Import Qz680 Qz98f Qz69b.
Import Qz679 Qz67c.
Import Qz990.

Import Qz52c Qz681.


Import Qzcd7 Qz6b0 Qz6b1 Qz889 Qz6af Qz3a8 Qz5f.
Import Qz69e Qz5d1.
Local Abbreviation builder_new_body:=(function_body guestFn_htab_new).
Definition global_table_constructor name size half:prog 64:=
Call(Some(Some(Global,name),None))(strlit "htab_new")(constructor_operands size half).
Lemma global_table_created {F}(s t:state 64 F) name hp size stride half:
mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp ->w2n hp<=w2n heap_limit ->aligned 3 hp ->
name<>strlit "heap_ptr" ->table_constructor_ok size stride half=true ->
evaluate(global_table_constructor name size half,s)=(None,t) ->
FLOOKUP(globals t)name=Some(ValWord hp) /\(exists stop,created_table t hp stop size stride) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M H Low Lim Al Diff Ok Run.
unfold global_table_constructor in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body constructor_operands extra.OPT_MMAP eval] in Run.
assert(Decl:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(builder_new_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in Run;rewrite(proj1 M),Decl in Run.
cbn [length map combine option.OPTION_BIND] in Run;destruct(_ && _)%bool in Run;[|discriminate Run].
destruct(clock s=?0) eqn:Zero;[discriminate Run|];rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(_,?st)]=>set(en:=st) in Run end.
destruct(evaluate(builder_new_body,en)) as[[r|]fin] eqn:Body;[destruct r|];try discriminate Run.
destruct(negb _) in Run;[discriminate Run|];destruct(is_valid_value _ _ _ _) in Run;[|discriminate Run].
injection Run as <-.
destruct(returned_record_constructor en fin hp size stride half v M H Low Lim Al Ok eq_refl eq_refl Body) as(-> & stop & Ptr & A & Bounds & Tab).
split;[cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|split].
- exists stop;split.
+ unfold heap_ptr_at;cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Ptr].
+ split;[exact A|split;[exact Bounds|]].
eapply empty_owned_frame;[exact Tab|apply N.le_refl|reflexivity|intros;reflexivity].
- intros a B;exact(fresh_table_keeps_cell en fin hp _ a M H Lim B Body).
Qed.
End Qzcd9.

Module Qzcda.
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
Import Qz67e Qz15c Qz183 Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535 Qzdb.
Import Qz680 Qz98f Qz69b.
Import Qz679 Qz67c.
Import Qz990.

Import Qz52c Qz681.


Import Qzcd7 Qz6b0 Qz6b1 Qz889 Qz6af Qz3a8 Qz5f.
Import Qz69e Qz5d1.
Local Abbreviation builder_new_body:=(function_body guestFn_htab_new).
Import Qz6b5 Qz2a0 Qz49 Qza6.
Import Qzcd8 Qzcd9 Qz2f5 Qz6ae.
Record builder_table:= {builder_name:mlstring;builder_size:N;builder_stride:N}.
Fixpoint builder_steps(rows:list builder_table):prog 64:=match rows with []=>builder_buffer_tail|r::rs=>
Seq(global_table_constructor(builder_name r)(builder_size r)32)(builder_steps rs) end.
Definition builder_rows:=[Build_builder_table(strlit "bal_accounts")20 24;Build_builder_table(strlit "bal_idx_accts")28 32;Build_builder_table(strlit "bal_idx_stor")60 64].


Fixpoint check_builder_rows(rows:list builder_table):bool:=match rows with []=>true|r::rs=>
negb(bool_decide(builder_name r=strlit "heap_ptr")) &&table_constructor_ok(builder_size r)(builder_stride r)32 &&
forallb(entry_ok(builder_name r)field_constructors)(functions guestAst) &&
keeps_key(builder_name r)field_constructors(builder_steps rs) &&check_builder_rows rs end.
Example builder_rows_checked:check_builder_rows builder_rows=true.
Proof. vm_compute;reflexivity. Qed.
Fixpoint initialized_builder_tables {F}(s:state 64 F)(lo buf:word 64)(rows:list builder_table):Prop:=
match rows with []=>w2n lo<=w2n buf|r::rs=>exists stop,FLOOKUP(globals s)(builder_name r)=Some(ValWord lo) /\
w2n lo+88<=w2n stop /\empty_owned_table s stop lo(builder_size r)(builder_stride r)no_segments /\
initialized_builder_tables s stop buf rs end.
Theorem builder_sequence_result {F} rows(s t:state 64 F) hp ret:
check_builder_rows rows=true ->mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp ->w2n hp<=w2n heap_limit ->aligned 3 hp ->
evaluate(builder_steps rows,s)=(Some(panSem.Return ret),t) ->
exists buf stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n stop<=w2n heap_limit /\
FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord buf) /\ initialized_builder_tables t hp buf rows /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
revert s hp;induction rows as[|row rs IH];intros s hp Checked M H Low Lim Al Run.
- destruct(builder_buffer_result s t hp ret (proj1 M) H Lim Run) as(P & End & A & Mem & Buf).
exists hp,(heap_next hp(n2w 64));split;[exact P|split;[exact A|split;[lia|split;[exact Al|split;[exact End|split;[exact Buf|split;[change(w2n hp<=w2n hp);lia|intros;now rewrite Mem]]]]]]].
- cbn [check_builder_rows] in Checked;repeat rewrite Bool.andb_true_iff in Checked.
destruct Checked as([[[No Ok] Closed] Keeps] & More);apply Bool.negb_true_iff in No;assert(Ne:builder_name row<>strlit "heap_ptr") by(intro Bad;apply (proj2(bool_decide_spec _)) in Bad;congruence).
destruct(returning_sequence(global_table_constructor(builder_name row)(builder_size row)32)(builder_steps rs)s t ret eq_refl Run) as(u & E & Tail).
destruct(global_table_created s u _ hp _ (builder_stride row)32 M H Low Lim Al Ne Ok E) as(G & (hi & Ptr & A & Room & Created) & Old).
destruct(IH u hi More (mapped_preserved _ _ _ _ E M) Ptr ltac:(lia) ltac:(lia) A Tail) as(buf & stop & Stop & Align & Heap & BufAl & End & Buf & Layout & Frame).
exists buf,stop;split;[exact Stop|split;[exact Align|split;[lia|split;[exact BufAl|split;[exact End|split;[exact Buf|split]]]]]].
+ exists hi;split;[rewrite(run_keeps_key _ _ Closed (builder_steps rs,u) (proj1(mapped_preserved _ _ _ _ E M)) Keeps _ _ Tail);exact G|split;[lia|split;[|exact Layout]]].
exact(empty_owned_frame u t hi hi hp _ _ _ Created (N.le_refl _) (proj1(evaluate_invariants _ _ _ _ Tail)) Frame).
+ intros a Below;rewrite Frame by lia;exact(Old a Below).
Qed.
Theorem builder_initialization {F}(s t:state 64 F)hp ret:
mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp ->w2n hp<=w2n heap_limit ->aligned 3 hp ->
evaluate(function_body guestFn_bal_init,s)=(Some(panSem.Return ret),t) ->
exists buf stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n stop<=w2n heap_limit /\
FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord buf) /\initialized_builder_tables t hp buf builder_rows /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof. apply(builder_sequence_result builder_rows s t hp ret builder_rows_checked). Qed.
End Qzcda.

Module Qzcdb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2a0 Qza01 Qz4be Qzc95.
Import Qz6ae Qz6b5 Qzcd2 Qzcd3 Qzcda Qzccf Qz1c7 Qzc83 Qz5f Qzc99 Qzc98 Qz62f Qz60f Qz611 Qz440 Qz323 Qz2f7.
Definition beacon_call_site:=checked_suffix "process_unchecked_system_transaction" bal_initialization_site.
Definition bal_call:prog 64:=panLang.Call(Some(None,None))(strlit "bal_init")[].
Example bal_site_shape:bal_initialization_site=Seq bal_call(Seq panLang.Skip beacon_call_site).
Proof. reflexivity. Qed.
Lemma bal_site_arenas {F}(start s:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start bal_initialization_site s ->lower<=clock s ->guest_arenas s.
Proof. intros M B Prior Saved At Cut;eapply(paired_source_arena (before_call "bal_init") start s bal_initialization_site lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity]. Qed.
Lemma returning_bal_table {F}(s t:state 64 F)hdr bo:
mapped s ->guest_arenas s ->block_output_layout s hdr bo ->evaluate(bal_call,s)=(None,t) ->block_output_layout t hdr bo.
Proof.
intros M (hp & fp & sp & P & O) (Bo & Low & (floor & Ptr & End & Hi) & Tab) Run;rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "bal_init")=Some([],(function_body guestFn_bal_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as Eq;subst pc.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(builder_initialization en mid hp rv M (proj1 P)(proj1 O) Hi (proj1(proj2(proj2(proj2(proj2(proj2 O)))))) Body)as(buf & stop & Stop & Al & Lo & _ & Space & _ & _ & Mem).
rewrite(proj1 M)in Look.
assert(Keys:forall key,key=strlit "bo" \/key=strlit "bs" ->FLOOKUP(globals mid)key=FLOOKUP(globals s)key).
{ intros key K;destruct K as[->| ->];refine(run_keeps_key _ field_constructors _ (function_body guestFn_bal_init,en) (proj1 M) _ _ _ Body);vm_compute;reflexivity. }
split;[change(FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo));rewrite Keys by auto;exact Bo|split;[exact Low|split;[exists stop;split;[exact Stop|lia]|]]].
apply(sponge_block_table_frame s (set_locals(locals s)mid) hdr hdr Tab(N.le_refl _));[apply Keys;auto|exact(proj1(evaluate_invariants _ _ _ _ Body))|intros a _ B;apply Mem;lia].
Qed.
End Qzcdb.

Module Qzcdc.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd4 Qzcd5 Qz29d Qzccf Qzc82 Qz62f Qz60f Qz611 Qz440 Qz323 Qz2f7.
Import Qz29a Qza8 Qz29c Qz328 Qz46 Qz4b Qzc81 Qz183.
Import alignment.
Lemma output_request_count_zero {F} (s t:state 64 F) bo:
code s=guest_table ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->aligned 3 bo ->w2n bo+88<=dimword 64 ->
evaluate(clear_output,s)=(None,t) ->
gas_cell t bo 64=panSem.Word(n2w 0).
Proof.
intros C Ptr A Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & p & ls & sh & ret & mid & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Ptr in Args;injection Args as <-.
destruct(clear_word_call s mid 88 bo p ls sh ret ltac:(vm_compute;reflexivity) eq_refl C Look A Room Body) as (G & _).
unfold lookup_code in Look;rewrite C,memzero_lookup_region in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(zeroed_word_range 88 st mid bo ret ltac:(vm_compute;reflexivity) eq_refl eq_refl eq_refl A Room Body) as Words end.
exact(Words 8 ltac:(vm_compute;reflexivity)).
Qed.


Theorem initialized_request_count_zero input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
exists t hdr bo hp fp sp,reached Qz1d.entry_call start output_tail t /\reached output_tail t (function_body guestFn_process_unchecked_system_transaction)sys /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\w2n bo+88<=w2n hp /\arena_pointers t hp fp sp /\ordered_arenas hp fp sp /\sponge_block_table t hdr /\leaf_table_slot t bo 64(n2w 0).
Proof.
intros D start Sys Cut Prior Saved;destruct(initialized_execute_body_table input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en & hdr & Visit & Next & Floor & T).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & u & E1 & R1)];[discriminate Bad|];inversion E1;subst.
destruct(reach_first _ _ _ _ R1)as[(Bad & _)|(p & u & E2 & R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in * end.
change(reached output_init s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
assert(At:reached Qz1d.entry_call start output_init s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:guest_arenas s).
{ eapply(paired_source_arena alloc_output_mark start s output_init lower);try eassumption;try reflexivity;
try solve[exact(declaration_base _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(path_clock_bound _ _ _ _ R2);lia]. }
destruct A as(bo & fp & sp & P & O);destruct Floor as(old & Ptr & Low & High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as <-.
change(reached(Seq allocate_output(Seq clear_output output_tail))s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(reach_first _ _ _ _ R2)as[(Bad & _)|(p & a & E3 & R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) allocate_output _ _ sys (proj1 Ms) eq_refl R3)as Bad;discriminate Bad. }
destruct(reach_first _ _ _ _ R3)as[(Bad & _)|(p & t & E4 & R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) clear_output _ _ sys (child_code _ _ _ _ (proj1 Ms) E3) eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(allocate_output,_)=(None,_),B:evaluate(clear_output,_)=(None,_) |- _=>destruct(initialize_output_table _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo & Room & Pa & Oa & Tab) end.
assert(Al:aligned 3 bo)by(exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))).
assert(Range:w2n bo+88<=dimword 64)by(pose proof(w2n_lt(heap_next bo(n2w 88)));lia).
assert(Z:gas_cell t bo 64=panSem.Word(n2w 0)).
{ match goal with A:evaluate(allocate_output,s)=(None,?allocated),Clear:evaluate(clear_output,?allocated)=(None,t) |- _=>
destruct(allocated_block_frontier s allocated bo fp sp Ms P O A)as(G & _);
exact(output_request_count_zero allocated t bo (proj1(mapped_preserved _ _ _ _ A Ms)) G Al Range Clear)end. }
assert(Word:leaf_table_slot t bo 64(n2w 0)).
{ split;[|exact Z].
pose proof(path_mapped _ _ _ _ Ms (reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ s) E3) E4))as Mt;rewrite(proj2 Mt).
assert(Off:w2n(bo+n2w 64)%w=w2n bo+64)by(apply frame_slot_offset;lia).
apply heap_word_access;[rewrite Off;pose proof(proj1 O);lia|rewrite Off;pose proof(proj1(proj2 Oa));lia|apply aligned_iff;rewrite Off;apply aligned_iff in Al;change(w2n bo mod 8=0)in Al;change((w2n bo+64)mod 8=0);lia]. }
eexists _,hdr,bo,_,fp,sp;split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|];exact(conj R4(conj Bo(conj Low(conj Room(conj Pa(conj Oa(conj Tab Word))))))).
Qed.
End Qzcdc.

Module Qzcdd.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz1 Qz50 Qz191 Qz7e Qz63 Qz5 Qz19d Qz993 Qz2a0 Qz995 Qz9b6 Qz1a3 Qz17.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import asm.
Import Qzaeb Qz9c3 Qza12 Qz4b Qz510 Qz40a Qz162 Qz31f Qz19d.
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation codebody:=(function_body guestFn_get_code).
Local Abbreviation opttail:=(after_account_mark opt).
Example account_heap_checked:tx_heap_env(strlit "get_account")=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst guest_table tx_heap_env.
End Qzcdd.

Module Qzcde.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz680 Qz69e Qz3a8 Qz996 Qz9b5 Qz19d Qz5f.
Import Qz9ee Qz9ed.
Lemma block_read_owner_frame {F}(s t:state 64 F)base bs tab:
block_read_layout s base bs tab ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory s a) ->block_read_layout t base bs tab.
Proof.
intros(Bs & Slot & B & Gap & TEnd & Shape) Global Dom Byte Same.
split;[rewrite Global;exact Bs|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold gas_cell;rewrite Same;[exact(proj2 Slot)|rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia]].
- split;[exact B|split;[exact Gap|split;[exact TEnd|]]].
destruct Shape as[Empty|(ks & ns & ord & half & pos & next & Ready & Count & Twice & Min & Ak & An & Ao & End)].
+ left;apply(empty_header_transport s t base base tab _ _ _ Empty (N.le_refl _) Dom).
intros off O;unfold gas_cell;rewrite Same;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia].
+ right;exists ks,ns,ord,half,pos,next;split;[|auto 8].
apply(frame_routed_table s t tab ks ns ord 20 24 3 (2*half) pos next Ready (proj2 Count) Ak eq_refl ltac:(unfold table_key_width;lia) Dom Byte).
intros seg len a Member (Low & High).
pose proof Ready as ((Lay & _) & _).
pose proof(table_segments_fit s tab ks ns ord pos 20 24 (2*half) base Lay End seg len Member)as Fits.
apply Same;[|lia].
pose proof Lay as((Nlow & Nend & _) & Klow & Kend & _).
destruct Member as[(-> & _)|[(-> & _)|[(-> & _)|(-> & _)]]];lia.
Qed.
End Qzcde.

Module Qzcdf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ee.
Import Qz69e.
Lemma block_read_layout_larger {F}(s:state 64 F)hp next bs tab:block_read_layout s hp bs tab ->w2n hp<=w2n next ->block_read_layout s next bs tab.
Proof.
intros(B & Slot & Low & Gap & Fit & [Empty|Live]) H;split;try exact B;split;try exact Slot;split;try exact Low;split;try exact Gap;split;try lia.
- left;apply(empty_owned_frame s s hp next tab 20 24 no_segments Empty H eq_refl);auto.
- right;destruct Live as(ks & ns & ord & half & pos & n & Ready & Lim & Count & Min & Ak & An & Ao & Bound).
exists ks,ns,ord,half,pos,n;split;[exact Ready|split;[exact Lim|split;[exact Count|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|lia]]]]]]].
Qed.
End Qzcdf.

Module Qzce0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz63 Qz4b Qz162 Qz17 Qz1 Qz159 Qz79b Qz5d2 Qz3ac Qz1a2.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qz954 Qz510 Qz195 Qz60 Qz2a0 Qz40a.
Import Qz2f5 Qzae9 Qz9ee Qzcde Qzcdf Qzc6c Qz356.
Theorem optional_return_block_slice {F}(s t:state 64 F) ret:
mapped s ->evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args /\lookup_code guest_table(strlit "get_account_optional")args=Some(function_body guestFn_get_account_optional,(ls,One)) /\
evaluate(function_body guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\
forall hp limit bs tab,heap_ptr_at z hp ->w2n hp<=w2n heap_limit ->w2n limit<=w2n hp ->block_read_layout z limit bs tab ->
exists stop,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\block_read_layout t limit bs tab.
Proof.
intros Map Run;rewrite get_account_shape in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & pc & ls & rt & val & z & last & A & L & Get & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- _ <-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]]. intros hp limit bs tab Hp Hi Bound Layout.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(returning_sequence(If empty_sender_test empty_sender_call panLang.Skip)_ _ _ _ eq_refl Tail)as(u & Test & End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
destruct(if_or_skip _ _ _ _ Test)as[(flag & _ & _ & Call)| ->].
- assert(M:mapped b)by exact(mapped_preserved _ _ _ _ Get Map).
destruct(credit_check_sound _ (unrelated_heap_floor(w2n hp)) _ (tx_heap_env_sound(w2n hp)) empty_sender_call eq_refl b u None M (ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Call Logic.I)as(stop & H & Bounds).
exists stop;split;[exact H|split;[exact Bounds|]].
change(block_read_layout u limit bs tab).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
apply(block_read_owner_frame b u limit bs tab Layout);[|exact Dom|exact Byte|intros a _ Below;apply(empty_sender_call_frame b u hp M Hp Hi Call);lia].
exact(run_keeps_key _ _ (proj1 Qzc6c.block_pointer_after_init) (empty_sender_call,b)(proj1 M) eq_refl _ _ Call).
- exists hp;split;[exact Hp|split;[lia|exact Layout]].
Qed.
End Qzce0.

Module Qzce1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz63 Qz4b Qz162 Qz17 Qz1 Qz159 Qz79b Qz5d2 Qz3ac Qz1a2.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qz954 Qz510 Qz195 Qz60 Qz2a0 Qz40a.
Import Qz2f5 Qzae9 Qz9ee Qzcde Qzcdf Qzc6c Qz356.
Import Qzb06.
Theorem optional_return_memory_frame {F}(s t:state 64 F) ret:
mapped s ->evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args /\lookup_code guest_table(strlit "get_account_optional")args=Some(function_body guestFn_get_account_optional,(ls,One)) /\
evaluate(function_body guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\
forall hp,heap_ptr_at z hp ->w2n hp<=w2n heap_limit ->
exists stop,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals z)(strlit "ts") /\memaddrs t=memaddrs z /\be t=be z /\(forall a,w2n a+8<=w2n hp ->memory t a=memory z a).
Proof.
intros Map Run;rewrite get_account_shape in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & pc & ls & rt & val & z & last & A & L & Get & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- _ <-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]]. intros hp Hp Hi.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(returning_sequence(If empty_sender_test empty_sender_call panLang.Skip)_ _ _ _ eq_refl Tail)as(u & Test & End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
destruct(if_or_skip _ _ _ _ Test)as[(flag & _ & _ & Call)| ->].
- assert(M:mapped b)by exact(mapped_preserved _ _ _ _ Get Map).
destruct(credit_check_sound _ (unrelated_heap_floor(w2n hp)) _ (tx_heap_env_sound(w2n hp)) empty_sender_call eq_refl b u None M (ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Call Logic.I)as(stop & H & Bounds).
exists stop;split;[exact H|split;[exact Bounds|]].
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
split;[exact(run_keeps_key _ _ (proj1 message_transaction_pointer) (empty_sender_call,b)(proj1 M) eq_refl _ _ Call)|split;[exact Dom|split;[exact Byte|]]].
intros a Below;apply(empty_sender_call_frame b u hp M Hp Hi Call);lia.
- exists hp;split;[exact Hp|split;[lia|repeat split;reflexivity]].
Qed.
End Qzce1.

Module Qzce2.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz1 Qz50 Qz191 Qz7e Qz63 Qz5 Qz19d Qz993 Qz2a0 Qz995 Qz9b6 Qz1a3 Qz17.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import asm.
Import Qzaeb Qz9c3 Qza12 Qz4b Qz510 Qz40a Qz162 Qz31f Qz19d.
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation codebody:=(function_body guestFn_get_code).
Local Abbreviation opttail:=(after_account_mark opt).
Import Qzcdd Qzce0 Qz9ee.
Local Opaque guestAst guest_table tx_heap_env.
Import Qzce1.
Lemma ext_return_code_memory {F} root (start ex ef:state 64 F) target ev:
reached root start ext ex ->code ex=guest_table ->has_word ex(strlit "addr")target ->
evaluate(ext,ex)=(Some(panSem.Return ev),ef) ->
exists mark after result val lookup codefin cv,has_word mark(strlit "addr")target /\state_frame mark=state_frame ex /\
evaluate(mark_read_call 8 "addr",mark)=(None,after) /\reached root start opttail after /\
evaluate(opttail,after)=(Some(panSem.Return val),result) /\
reached root start codebody lookup /\evaluate(codebody,lookup)=(Some(panSem.Return cv),codefin) /\
has_word lookup(strlit "addr")target /\state_frame ef=state_frame codefin /\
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
End Qzce2.

Module Qzce3.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz1 Qz50 Qz191 Qz7e Qz63 Qz5 Qz19d Qz993 Qz2a0 Qz995 Qz9b6 Qz1a3 Qz17.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz40a Qzcdd Qz9c3 Qz4b Qz162 Qz9d3 Qz743 Qz1d Qz4d1 Qz4be Qz196 Qz4da Qz46c Qz684 Qz3c.
Local Abbreviation system_body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz9ee.

Import Qzce2.
Theorem reached_system_code_memory {F}(start wrapper:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start system_route wrapper ->
exists sys mid ex ef target ev mark after,
reached Qz1d.entry_call start system_body sys /\follows_route(seq_second::binding_tail::path_after_ext)system_body sys system_route wrapper /\evaluate(Qz995.fresh_tx_call,sys)=(None,mid) /\
state_frame ex=state_frame mid /\evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) /\
has_word sys(strlit "target")target /\has_word mark(strlit "addr")target /\state_frame mark=state_frame mid /\evaluate(mark_read_call 8 "addr",mark)=(None,after) /\
reached system_body sys (after_account_mark(function_body guestFn_get_account_optional)) after /\
exists result value,evaluate(after_account_mark(function_body guestFn_get_account_optional),after)=(Some(panSem.Return value),result) /\clock wrapper<=clock result /\
exists lookup codefin cv,reached system_body sys (function_body guestFn_get_code)lookup /\evaluate(function_body guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\has_word lookup(strlit "addr")target /\
(exists ready,reached system_body sys system_ext_tail ready /\follows_route path_after_ext system_ext_tail ready system_route wrapper /\state_frame ready=state_frame codefin) /\
(forall low,mapped ex ->allocated_through low (globals ex) ->allocated_through low (globals lookup)) /\
(forall hp limit bs tab,mapped ex ->heap_ptr_at result hp ->w2n hp<=w2n heap_limit ->w2n limit<=w2n hp ->block_read_layout result limit bs tab ->
exists next,heap_ptr_at lookup next /\w2n hp<=w2n next<=w2n heap_limit /\block_read_layout lookup limit bs tab) /\
(forall hp,mapped ex ->heap_ptr_at result hp ->w2n hp<=w2n heap_limit ->exists next,heap_ptr_at lookup next /\w2n hp<=w2n next<=w2n heap_limit /\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result /\be lookup=be result /\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a)) /\
forall hp owner tab stop,mapped ex ->heap_ptr_at ex hp ->w2n hp<=w2n heap_limit ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->code_row_at result owner tab stop ->code_row_at lookup owner tab stop.
Proof.
intros C Site;destruct(recover_route _ _ _ _ _ _ system_prefix_to_out C Site)as(sys & At & Steps).
pose proof Steps as Origin.
change(follows_route(seq_second::binding_tail::path_after_ext)
(Seq Qz995.fresh_tx_call system_after_new)sys system_route wrapper)in Steps.
destruct Steps as(b & mid & [= <-] & First & q & z & [= <-] & Binding & Rest).
pose proof(reached_child _ _ _ _ _ _ (reached_root system_body sys) First)as MidPath.
inversion First;subst.
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]system_ext_tail)
mid system_ext_tail z)in Binding.
assert(Cm:code mid=guest_table)by(lazymatch goal with E:evaluate(_,sys)=(None,mid) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ E)(path_code _ _ C _ _ At))end).
assert(Decl:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
inversion Binding;subst;match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof E as EntryCall;destruct E as(vs & Args & L & Tick)end.
all:cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals mid)(strlit "target"))as[target_arg|]eqn:Arg in Args;[injection Args as <-|discriminate Args].
all:unfold lookup_code in L;rewrite Cm,Decl in L;destruct(_ && _)%bool eqn:Shapes in L;[|discriminate L].
- injection L as Eq _ _;discriminate Eq.
- injection L as Eq Loc _;subst.
apply andb_true_iff in Shapes as(_ & Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Value Nil];subst.
destruct(shaped_one target_arg (eq_sym Value))as[target ->].
lazymatch goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?fin) |- _=>
assert(ExtPath:reached system_body sys (function_body guestFn_ext_code_of) entry)by(eapply reached_child;[exact MidPath|eapply bound_run;exact EntryCall]);
destruct(ext_return_code_memory _ entry entry fin target v (reached_root _ _) Cm eq_refl E)as(mark & after & result & suffixVal & lookup & codefin & cv & K & Same & Mark & LocalSuffix & Tail & LookupVisit & CodeRun & CodeKey & ExitFrame & Credit & Slice & Memory & Carry);
pose proof(reached_trans _ _ _ _ _ _ ExtPath LocalSuffix)as Suffix;
change(evaluate(function_body guestFn_ext_code_of,entry)=(Some(panSem.Return v),fin)) in E;
pose proof(inner_exit_after_outer _ _ _ _ LocalSuffix)as Time;rewrite E,Tail in Time;cbn[snd]in Time;
pose proof(lexical_clock _ _ _ _ _ Rest)as AtWrapper;change(clock wrapper<=clock fin)in AtWrapper;
exists sys,mid,entry,fin,target,v,mark,after end.
assert(Tgt:has_word sys(strlit "target")target).
{ lazymatch goal with Fresh:evaluate(_,sys)=(None,mid) |- _=>
destruct(returning_local_call sys mid None _ _ Fresh)as(sub & lk & rk & vk & fk & En & Body & Fr & Names)end.
change(FLOOKUP(locals mid)(strlit "target")=Some(ValWord target))in Arg;unfold has_word;rewrite Names in Arg;exact Arg. }
repeat split;try reflexivity;try assumption;exists result,suffixVal;split;[exact Tail|split;[lia|]].
exists lookup,codefin,cv;split;[exact(reached_trans _ _ _ _ _ _ ExtPath LookupVisit)|split;[exact CodeRun|split;[exact CodeKey|split;[|exact(conj Credit(conj Slice(conj Memory Carry)))]]]].
lazymatch type of Rest with follows_route _ _ ?ready _ _=>exists ready end.
split;[eapply reached_child;[exact MidPath|exact Binding]|split;[exact Rest|exact ExitFrame]].
Qed.
End Qzce3.

Module Qzce4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2a0 Qzc98 Qz4be Qzc95.
Import Qzcd2 Qzcdb Qza01.
Definition beacon_call:=match beacon_call_site with Seq p _=>p|_=>panLang.Skip end.
Definition after_beacon:=match beacon_call_site with Seq _ p=>p|_=>panLang.Skip end.
Definition beacon_args:=match beacon_call with panLang.Call _ _ args=>args|_=>[] end.
Example beacon_call_shape:beacon_call_site=Seq beacon_call after_beacon /\beacon_call=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")beacon_args.
Proof. split;reflexivity. Qed.
Lemma system_body_same_entry {F}(s t:state 64 F):code s=guest_table ->reached sysbody s sysbody t ->s=t.
Proof.
intros C R;destruct(reach_first _ _ _ _ R)as[(_ & H)|(p & u & E & Rest)];[exact H|].
inversion E;subst;match type of Rest with reached ?q ?st _ _=>pose proof(excluded_reach _ _ (proj1 header_excludes_system) q st _ _ (child_code _ _ _ _ C E) eq_refl Rest)as Bad;discriminate Bad end.
Qed.
Definition after_beacon_return {F}(entry sys:state 64 F):=exists v mid t,evaluate(sysbody,entry)=(Some(panSem.Return v),mid) /\
memory t=memory mid /\globals t=globals mid /\reached after_beacon t sysbody sys.
Theorem beacon_system_entry {F}(b sys:state 64 F):mapped b ->reached beacon_call_site b sysbody sys ->
exists en,reached beacon_call_site b sysbody en /\globals en=globals b /\memory en=memory b /\memaddrs en=memaddrs b /\(en=sys \/after_beacon_return en sys).
Proof.
intros M R;destruct beacon_call_shape as(S & A);rewrite S in R.
assert(Fn:FLOOKUP guest_table(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & t & E & Rest)];[discriminate Bad|];inversion E;subst.
- destruct(reach_first _ _ _ _ Rest)as[(Bad & _)|(p & en & CE & Body)];[discriminate Bad|];rewrite A in CE;inversion CE;subst.
match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst p.
eexists;split;[eapply reached_child;[eapply reached_child;[constructor|exact E]|exact CE]|].
split;[reflexivity|split;[reflexivity|split;[reflexivity|left;exact(system_body_same_entry (set_locals ls(dec_clock t)) sys (proj1 M) Body)]]].
- match goal with H:evaluate(beacon_call,_)=(None,_) |- _=>pose proof H as Run;rewrite A in Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->)end.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as Eq;subst pc.
exists(set_locals ls(dec_clock b));split.
+ assert(CallAt:reached beacon_call_site b beacon_call b)by(rewrite S;eapply reached_child;[apply reached_root|apply seq_left_run]). eapply reached_child;[exact CallAt|];rewrite A;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Run)]].
+ split;[reflexivity|split;[reflexivity|split;[reflexivity|right;exists rv,mid,(set_locals(locals b)mid);auto]]].
Qed.
End Qzce4.

Module Qzce5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2a0 Qza01 Qzc98 Qz4be Qzc95.
Import Qzce4 Qzcdb Qz51 Qz52 Qz2c8.
Definition history_call_site:=checked_suffix "process_unchecked_system_transaction" after_beacon.
Definition choose_history_hash:=match after_beacon with Dec _ _ _ (Seq g _)=>g|_=>panLang.Skip end.
Definition history_hash_init:=Var Global(strlit "zero32"):exp 64.
Example history_prefix_shape:
after_beacon=Dec(strlit "lasth")One history_hash_init(Seq choose_history_hash history_call_site) /\
excludes_site system_body_marker outside_system choose_history_hash=true /\read_only no_reads choose_history_hash=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma history_table_path {F}(s sys:state 64 F):mapped s ->reached after_beacon s sysbody sys ->
exists at_history,reached after_beacon s history_call_site at_history /\reached history_call_site at_history sysbody sys /\
memory at_history=memory s /\globals at_history=globals s /\memaddrs at_history=memaddrs s /\be at_history=be s.
Proof.
intros M R;destruct history_prefix_shape as(S & No & Read);rewrite S in R.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(p & u & E & Rest)];[discriminate Bad|];inversion E;subst.
destruct(reach_first _ _ _ _ Rest)as[(Bad & _)|(q & t & E2 & Tail)];[discriminate Bad|];inversion E2;subst.
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) choose_history_hash (set_var(strlit "lasth")val s) _ _ (proj1 M) No Tail)as Bad;discriminate Bad.
- match goal with H:evaluate(choose_history_hash,_)=(None,_) |- _=>pose proof(read_only_sound _ (@no_reads_sound F) _ Read (set_var(strlit "lasth")val s) _ _ (proj1 M) H)as MG;destruct(evaluate_invariants _ _ _ _ H)as(Dom & _ & Byte & _)end.
exists t;split;[rewrite S;eapply reached_child;[eapply reached_child;[constructor|exact E]|exact E2]|].
exact(conj Tail(conj(f_equal fst MG)(conj(f_equal snd MG)(conj Dom Byte)))).
Qed.
End Qzce5.

Module Qzce6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2a0 Qzc98 Qz4be Qzc95.
Import Qzcd2 Qzcdb Qza01.
Import Qzce4 Qzce5 Qz50.
Definition after_system_return {F}args(b:state 64 F)tail(en sys:state 64 F):=exists rv mid t,evaluate(sysbody,en)=(Some(panSem.Return rv),mid) /\state_frame t=state_frame mid /\clock t=clock mid /\reached (Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)tail)b tail t /\reached tail t sysbody sys.
Theorem direct_system_entry {F}args tail(b sys:state 64 F):let site:=Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)tail in
mapped b ->reached site b sysbody sys ->exists en,reached site b sysbody en /\state_frame en=state_frame b /\(en=sys \/after_system_return args b tail en sys).
Proof.
cbn zeta;intros M R;set(call:=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args:prog 64);change(reached(Seq call tail)b sysbody sys)in R.
assert(Fn:FLOOKUP guest_table(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & t & E & Rest)];[discriminate Bad|];inversion E;subst.
- destruct(reach_first _ _ _ _ Rest)as[(Bad & _)|(p & en & CE & Body)];[discriminate Bad|];unfold call in CE;inversion CE;subst.
match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst p.
eexists;split;[eapply reached_child;[eapply reached_child;[constructor|exact E]|exact CE]|].
split;[reflexivity|left;exact(system_body_same_entry (set_locals ls(dec_clock t)) sys (proj1 M) Body)].
- match goal with H:evaluate(call,_)=(None,_) |- _=>pose proof H as Run;unfold call in Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->)end.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as Eq;subst pc.
exists(set_locals ls(dec_clock b));split.
+ assert(CallAt:reached (Seq call q) b call b)by(eapply reached_child;[apply reached_root|apply seq_left_run]). eapply reached_child;[exact CallAt|];unfold call;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Run)]].
+ split;[reflexivity|right;exists rv,mid,(set_locals(locals b)mid);split;[exact Body|split;[reflexivity|split;[reflexivity|split;[eapply reached_child;[apply reached_root|exact E]|exact Rest]]]]].
Qed.
Definition history_call:=match history_call_site with Seq p _=>p|_=>panLang.Skip end.
Definition after_history:=match history_call_site with Seq _ q=>q|_=>panLang.Skip end.
Definition history_args:=match history_call with panLang.Call _ _ args=>args|_=>[] end.
End Qzce6.

Module Qzce7.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Theorem initialized_beacon_call_table input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
exists b hdr bo,reached Qz1d.entry_call start beacon_call_site b /\reached beacon_call_site b (function_body guestFn_process_unchecked_system_transaction)sys /\block_output_layout b hdr bo.
Proof.
intros D start Sys Cut Prior Saved;destruct(initialized_cleared_block_output input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s & hdr & bo & hp & fp & sp & At & From & Bo & Low & Room & P & O & Tab).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;assert(L:block_output_layout s hdr bo).
{ split;[exact Bo|split;[exact Low|split;[exists hp;exact(conj(proj1 P)(conj Room(proj1(proj2 O))))|exact Tab]]]. }
destruct(output_crosses_factories _ s sys hdr bo Ms L From)as(b & B & Next & Kept).
pose proof(reached_trans _ _ _ _ _ _ At B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(bal_site_arenas start b lower M (declaration_base _ _ _ D) Prior Saved Full ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & u & E & R)];[discriminate Bad|];inversion E;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) bal_call _ _ _ (proj1 Mb) eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(bal_call,_)=(None,_) |- _=>pose proof(returning_bal_table _ _ hdr bo Mb A Kept H)as Layout end.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & t & Sk & End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) panLang.Skip _ _ _ (child_code _ _ _ _ (proj1 Mb) E) eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
eexists _,hdr,bo;split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|exact(conj End Layout)].
Qed.
End Qzce7.

Module Qzce8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz431 Qz4 Qz7e Qz19d Qz3 Qz5 Qz1a3 Qz5d7 Qz5d6 Qz5d8 Qz2f4 Qz1d Qz437 Qz17 Qz1a2 Qz684 Qz50 Qz2a3 Qz1ce.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz9bf Qz9cc Qz9bc.
Local Abbreviation site:=block_creation.
Example block_before_fork_check:forallb(excluded_entry block_allocation_mark fork_startup)(functions guestAst)=true /\
init_spine block_allocation_mark fork_startup 13 main_body=true /\
snd(split_sequence 13 main_body)=Seq fork_call post_fork /\block_allocation_mark site=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem block_creation_after_fork {F}(start s:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start site s ->
exists u v ret last,reached Qz1d.entry_call start fork_code u /\evaluate(fork_code,u)=(Some(panSem.Return ret),v) /\
globals last=globals v /\reached post_fork last site s /\code last=guest_table.
Proof.
intros C Path;destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(p & main & Root & More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>
destruct E as(vs & A & L & Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
destruct block_before_fork_check as(Closed & Spine & Shape & Mark).
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in * end.
destruct(skipped_init_spine _ _ 13 main_body main site s Closed C Spine Mark More)as(x & Prefix & To).
pose proof(split_sequence_tail 13 main_body main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached Qz1d.entry_call start (Seq fork_call post_fork)x)by(eapply reached_trans;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
assert(Cx:code x=guest_table)by exact(path_code _ _ C _ _ From).
destruct(reach_first _ _ _ _ To)as[(Bad & _)|(p & last & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ Closed fork_call _ _ _ Cx eq_refl Rest);congruence.
- match goal with E:evaluate(fork_call,x)=(None,_) |- _=>destruct(returning_local_call x last None _ _ E)as(pc & l & sh & ret & v & Enter & Body & Frame & _)end.
assert(Fn:FLOOKUP guest_table(strlit "fork_init")=Some([],(fork_code,One)))by(vm_compute;reflexivity).
pose proof Enter as(values & Args & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as ->.
exists(set_locals l(dec_clock x)),v,ret,last;split.
+ eapply reached_child;[eapply reached_child;[exact From|apply seq_left_run]|eapply called_run;exact Enter].
+ split;[exact Body|split;[exact(f_equal (@globals 64 F) Frame)|split;[exact Rest|exact(path_code _ _ C _ _ (reached_child _ _ _ _ _ _ From Edge))]]].
Qed.
Import Qz2f5 Qz31a Qz9bf Qz9bc Qz5d6 Qz3 Qz5 Qz1d Qz17 Qz7e Qz2f4 Qz5dd Qz5dc Qz317 Qz5db Qz5da Qz5d9 Qz316 Qz31f Qz31c Qz318 ProtectedGlobal Qz4b Qz40a.
Example block_target_heap_checks:
forallb(excluded_entry block_allocation_mark Qz5da.writer_family)(functions guestAst)=true /\
excludes_site mem_init_mark after_fork_routine post_fork=true /\check_marks [] post_fork=true /\writes_other_heap post_fork=true /\
forallb(fun k=>keeps_key k after_fork_routine post_fork)system_target_globals=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem block_creation_target {F}(start s:state 64 F)key:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start site s ->
List.In key system_target_globals ->allocated_target key s.
Proof.
intros M B At Member;destruct(block_creation_after_fork start s (proj1 M) At)as(en & mid & ret & last & Reach & Run & Globals & Post & C).
destruct(returned_fork_target start en mid key ret Member M B Reach Run)as(ptr & Ptr & Low & Floor).
destruct block_target_heap_checks as(Table & NoInit & Marks & Pure & All).
destruct output_floor_checks as(_ & Closed & _).
pose proof((proj1(forallb_forall _ _)) verify_system_target_allocations key Member)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check;destruct Check as((((((_ & _) & Stable) & _) & _) & _) & _).
exists ptr;split.
- rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ C ((proj1(forallb_forall _ _))All key Member) Post)),Globals;exact Ptr.
- split;[exact Low|].
refine(runtime_heap_floor post_fork last (w2n ptr+24) C _ block_allocation_mark Table Marks Pure _ _ _ Post (proj2(proj2(proj2 block_before_fork_check)))).
+ intros p u args Visit Here;pose proof(excluded_reach _ _ Closed _ _ _ _ C NoInit Visit)as Bad.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Bad.
+ change(allocated_through(w2n ptr+24)(globals last));rewrite Globals;exact Floor.
Qed.
End Qzce8.

Module Qzce9.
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
Import Qz69d Qz684 Qz5d1 Qz685 Qz69e.
Import Qz6af Qz183.
Import Qz6b0.
Import Qz2a0 Qz7f Qz6b1 Qz2f5 Qz6ad Qz6ae.
Import Qz6b2 Qz6b3 Qz6b4 Qz657.
Import Qz6b5 Qz682 Qzdb.
Import Qz9c9 Qz9ca.
Import Qz9cb Qz248 Qz2c8 Qz9b2 Qz321 Qz191 Qz400 Qz5f Qz72.

Import Qz9cd Qz9e5 Qz9cc Qz99a Qz436 Qz2ff Qz4da Qz40a.
Import Qz9e6 Qzc17 Qz5ea.
Import Qzce8 Qz9bc Qz5d6 Qz9c0.
Definition target_functions key:=forallb(Qz2f5.entry_ok key after_fork_routine)(functions guestAst).
Example target_functions_all:forallb target_functions system_target_globals=true.
Proof. vm_compute;reflexivity. Qed.
Definition target_fields key:=keeps_key key after_fork_routine block_state_fields.
Example target_fields_all:forallb target_fields system_target_globals=true.
Proof. vm_compute;reflexivity. Qed.
Definition target_attempt key:=keeps_key key after_fork_routine initialized_attempt_tail.
Example target_attempt_all:forallb target_attempt system_target_globals=true.
Proof. vm_compute;reflexivity. Qed.
Definition target_not_bs key:=negb(bool_decide(key=strlit "bs")).
Example target_not_bs_all:forallb target_not_bs system_target_globals=true.
Proof. vm_compute;reflexivity. Qed.
Definition target_not_heap key:=negb(bool_decide(key=strlit "heap_ptr")).
Example target_not_heap_all:forallb target_not_heap system_target_globals=true.
Proof. vm_compute;reflexivity. Qed.
Lemma negb_target_neq a b:negb(bool_decide(a=b:>mlstring))=true ->a<>b.
Proof. intros H E;apply Bool.negb_true_iff in H;assert(B:bool_decide(a=b)=true)by(apply bool_decide_spec;exact E);congruence. Qed.
Local Opaque forallb Qz2f5.entry_ok functions keeps_key after_fork_routine block_state_fields initialized_attempt_tail system_target_globals.
Lemma system_target_frames key:List.In key system_target_globals ->
forallb(Qz2f5.entry_ok key after_fork_routine)(functions guestAst)=true /\
keeps_key key after_fork_routine block_state_fields=true /\keeps_key key after_fork_routine initialized_attempt_tail=true /\
key<>strlit "bs" /\key<>strlit "heap_ptr".
Proof.
intro Member;split;[exact((proj1(forallb_forall target_functions system_target_globals)) target_functions_all key Member)|split;[exact((proj1(forallb_forall target_fields system_target_globals)) target_fields_all key Member)|split;[exact((proj1(forallb_forall target_attempt system_target_globals)) target_attempt_all key Member)|split;[exact(negb_target_neq key(strlit "bs") ((proj1(forallb_forall target_not_bs system_target_globals)) target_not_bs_all key Member))|exact(negb_target_neq key(strlit "heap_ptr") ((proj1(forallb_forall target_not_heap system_target_globals)) target_not_heap_all key Member))]]]].
Qed.
Lemma other_global_alloc_key (gs:fmap varname(v 64))key (hp bs:word 64):
key<>strlit "bs" ->key<>strlit "heap_ptr" ->FLOOKUP((gs|+(strlit "heap_ptr",ValWord hp))|+(strlit "bs",ValWord bs))key=FLOOKUP gs key.
Proof. intros B H;rewrite !FLOOKUP_UPDATE;destruct(decide(strlit "bs"=key));[congruence|];destruct(decide(strlit "heap_ptr"=key));congruence. Qed.
End Qzce9.

Module Qzcea.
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
Import Qz69d Qz684 Qz5d1 Qz685 Qz69e.
Import Qz6af Qz183.
Import Qz6b0.
Import Qz2a0 Qz7f Qz6b1 Qz2f5 Qz6ad Qz6ae.
Import Qz6b2 Qz6b3 Qz6b4 Qz657.
Import Qz6b5 Qz682 Qzdb.
Import Qz9c9 Qz9ca.
Import Qz9cb Qz248 Qz2c8 Qz9b2 Qz321 Qz191 Qz400 Qz5f Qz72.

Import Qz9cd Qz9e5 Qz9cc Qz99a Qz436 Qz2ff Qz4da Qz40a.
Import Qz9e6 Qzc17 Qz5ea.
Import Qzce8 Qz9bc Qz5d6 Qz9c0.
Import Qzce9.
Definition older_system_target {F}(s:state 64 F)key:=exists bs ptr,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)key=Some(ValWord ptr) /\w2n ptr+24<=w2n bs.
Local Opaque functions keeps_key Qz2f5.entry_ok after_fork_routine forallb.
Theorem state_init_after_system_target {F}(start s t:state 64 F) ret key:
mapped start ->base_addr start=n2w sourceBase ->List.In key system_target_globals ->reached Qz1d.entry_call start(function_body guestFn_state_init)s ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->older_system_target t key.
Proof.
intros M Base Member Site Run;set(root:=function_body guestFn_state_init)in *.
destruct(checked_prefix_path _ _ _ _ block_factory_position root s s t ret (reached_root _ _) Run)as(u & last & Path & At & _ & Whole).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(block_creation_target start u key M Base Visit Member)as(ptr & W & Low & bs & H & Before & Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80) block_state_fields u last ret eq_refl Whole)as(mid & Alloc & Init).
destruct(allocate_global_layout u mid _ 80 bs (proj1 Mu) H Hi eq_refl Alloc)as(_ & _ & _ & G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
destruct(system_target_frames key Member)as(Stable & Kept & _ & NB & NH).
exists bs,ptr;split;[rewrite Gl,(run_keeps_key _ _ (proj1 block_pointer_after_init) (block_state_fields,mid) (proj1(mapped_preserved _ _ _ _ Alloc Mu)) initialized_block_key_frame _ _ Init);exact Bs|split;[|exact Before]].
rewrite Gl,(run_keeps_key _ _ Stable (block_state_fields,mid)(proj1(mapped_preserved _ _ _ _ Alloc Mu)) Kept _ _ Init);cbn[snd];rewrite G,(other_global_alloc_key _ _ _ _ NB NH);exact W.
Qed.
End Qzcea.

Module Qzceb.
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
Import Qz891 Qz9e3 Qz630 Qz3a5 Qz634 Qz5d9 Qz5db Qz19d.
Import Qz78e Qz436 Qz1 Qzaea Qz9e2 Qz4da Qz4d1 Qz4d9.
Import Qz996.
Import Qz9cc Qz9cd.
Lemma before_block_nibble {F} a b(s u:state 64 F):List.forallb(excluded_entry block_allocation_mark before_database_calls)(functions guestAst)=true ->code s=guest_table ->
block_allocation_mark(Seq a b)=false ->excludes_site block_allocation_mark before_database_calls a=true ->
reached(Seq a b)s block_creation u ->exists t,evaluate(a,s)=(None,t) /\reached b t block_creation u.
Proof.
intros Early C Off Clean Path;assert(Mark:block_allocation_mark block_creation=true)by reflexivity.
destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ Early _ _ _ _ C Clean Rest);congruence|eauto].
Qed.
Theorem block_creation_nibble {F}(start u:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start block_creation u ->
exists buf,FLOOKUP(globals u)nibble_key=Some(ValWord buf) /\allocated_through(w2n buf+64)(globals u).
Proof.
intros M Base Path.
assert(Early:List.forallb(excluded_entry block_allocation_mark before_database_calls)(functions guestAst)=true)by(vm_compute;reflexivity).
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry block_creation u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_block_nibble first_initializer _ entry u Early (proj1 M0) eq_refl eq_refl Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_block_nibble sha_start _ a u Early (proj1 Ma) eq_refl eq_refl T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_block_nibble sponge_start _ b u Early (proj1 Mb) eq_refl eq_refl T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_block_nibble mpt_ssz_start _ c u Early (proj1 Mc) eq_refl eq_refl T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_block_nibble mpt_start _ d u Early (proj1 Md) eq_refl eq_refl T4) as(e & Mpt & T5).
assert(Arenas:forall ph (x y:state 64 F),arena_check checkpoint_env ph=true ->mapped x ->guest_arenas x ->evaluate(ph,x)=(None,y) ->guest_arenas y).
{ intros ph x y Q Map A Run;exact(arena_check_sound _ checkpoint_env_sound ph Q x y None Map A Run Logic.I). }
pose proof(Arenas sha_start a b ltac:(vm_compute;reflexivity) Ma Aa Sha) as Ab.
pose proof(Arenas sponge_start b c ltac:(vm_compute;reflexivity) Mb Ab Sponge) as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity) Mc Ac SSZ) as(hp & fp & sp & (Ptr & _) & _ & Hi & _).

pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md))as Ce.
assert(Init:exists buf,FLOOKUP(globals e)nibble_key=Some(ValWord buf) /\allocated_through(w2n buf+64)(globals e)).
{ destruct(ordinary_call_exit _ _ _ _ _ Mpt Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Eval & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "mpt_init")=Some([],(function_body guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Md) Fn Look)as ->.
exact(initializer_nibble_range (set_locals ls(dec_clock d)) z hp val (proj1 Md) Ptr Hi Eval). }
destruct Init as(buf & Word & Floor).
destruct nibble_key_checked as(Closed & After & Within & _ & Table).
destruct mpt_scratch_checks as(_ & _ & Ex & Pure & Marks & Writes).
assert(End:pointer_property(above_floor(w2n buf+64))u).
{ refine(runtime_heap_floor after_mpt_startup e (w2n buf+64) Ce _ block_allocation_mark (proj2 block_record_floor_checks) Marks Writes Floor block_creation u T5 eq_refl).
intros q y args Visit Here;pose proof(excluded_reach _ _ Ex _ _ _ _ Ce Pure Visit)as No.
destruct q;cbn [calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No. }
exists buf;split;[rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Ce After T5));exact Word|exact End].
Qed.
End Qzceb.

Module Qzcec.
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
Import Qz69d Qz684 Qz5d1 Qz685 Qz69e.
Import Qz6af Qz183.
Import Qz6b0.
Import Qz2a0 Qz7f Qz6b1 Qz2f5 Qz6ad Qz6ae.
Import Qz6b2 Qz6b3 Qz6b4 Qz657.
Import Qz6b5 Qz682 Qzdb.
Import Qz9c9 Qz9ca.
Import Qz9cb Qz248 Qz2c8 Qz9b2 Qz321 Qz191 Qz400 Qz5f Qz72.

Import Qz9cd Qz9e5 Qz9cc Qz99a Qz436 Qz2ff Qz4da Qz40a.
Import Qz9e6 Qzc17 Qz5ea.
Import Qzce8 Qz9bc Qz5d6 Qz9c0.
Import Qzce9.
Import Qzcea Qz890 Qz9e3 Qzceb Qzaea.
Definition allocated_before_block {F}(s:state 64 F)key n:=exists bs ptr,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)key=Some(ValWord ptr) /\w2n ptr+n<=w2n bs.
Theorem permanent_word_before_block {F}(start s t:state 64 F)ret key bytes allow:
mapped start ->reached Qz1d.entry_call start(function_body guestFn_state_init)s ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
(forall u,reached Qz1d.entry_call start block_creation u ->exists ptr,FLOOKUP(globals u)key=Some(ValWord ptr) /\allocated_through(w2n ptr+bytes)(globals u)) ->
forallb(Qz2f5.entry_ok key allow)(functions guestAst)=true ->keeps_key key allow block_state_fields=true ->
key<>strlit "bs" ->key<>strlit "heap_ptr" ->allocated_before_block t key bytes.
Proof.
intros M Site Run Source Closed Kept NB NH;set(root:=function_body guestFn_state_init)in *.
destruct(checked_prefix_path _ _ _ _ block_factory_position root s s t ret (reached_root _ _) Run)as(u & last & Path & At & _ & Whole).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(Source u Visit)as(ptr & W & bs & H & Before & Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80) block_state_fields u last ret eq_refl Whole)as(mid & Alloc & Init).
destruct(allocate_global_layout u mid _ 80 bs (proj1 Mu) H Hi eq_refl Alloc)as(_ & _ & _ & G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs,ptr;split;[rewrite Gl,(run_keeps_key _ _ (proj1 block_pointer_after_init) (block_state_fields,mid) (proj1(mapped_preserved _ _ _ _ Alloc Mu)) initialized_block_key_frame _ _ Init);exact Bs|split;[|exact Before]].
rewrite Gl,(run_keeps_key _ _ Closed (block_state_fields,mid)(proj1(mapped_preserved _ _ _ _ Alloc Mu)) Kept _ _ Init);cbn[snd];rewrite G,(other_global_alloc_key _ _ _ _ NB NH);exact W.
Qed.
Theorem state_init_after_nibble {F}(start s t:state 64 F)ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn_state_init)s ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->allocated_before_block t nibble_key 64.
Proof.
intros M B At Run;apply(permanent_word_before_block start s t ret nibble_key 64 after_mpt_calls M At Run (fun u R=>block_creation_nibble start u M B R)(proj1 nibble_key_checked));[vm_compute;reflexivity|discriminate|discriminate].
Qed.
End Qzcec.

Module Qzced.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz436 Qz9e5.
Import Qz9ed Qzca7 Qz5eb Qz5ea Qz9e6 Qz46b Qz9e2 Qz46c Qz2a0.
Import Qzcea Qzce9 Qz9be Qz9bc Qz5d6 Qz9bf Qz99b Qzc97.
Local Opaque functions keeps_key Qz2f5.entry_ok after_fork_routine forallb.
Import Qzcec Qz9e3 Qz890 Qzaea.
Import Qz9ec.
Definition installed_key_address {F}(s:state 64 F):=
exists bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)).
Theorem initialized_block_key_address input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start initialized_attempt_tail st ->installed_key_address st.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(recover_sole_parent _ _ _ _ _ initialized_tail_parent (proj1 M) Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:initialized_attempt_tail<>Call(Some(None,None))(strlit "state_init")state_setup_args)by(vm_compute;discriminate);congruence. }
destruct(ordinary_call_exit _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=guest_table)by exact(path_code _ _ (proj1 M) _ _ P).
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(returned_discard_has_clock _ _ _ _ Returned). }
assert(E:reached Qz1d.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
exact(state_init_key_address _ _ _ (path_mapped _ _ _ _ M E) (installed_initializer_arenas input ctxt s0 k D _ E) Run).
Qed.
Theorem initialized_system_key_address input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys p u ->installed_key_address u.
Proof.
intros D start Root Later;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(bs & B & P).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(path_code _ _ C _ _ Visit)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
exists bs;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Full));exact B|rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ Cs Stable Full));exact P].
Qed.
End Qzced.

Module Qzcee.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz1d Qz5 Qz3 Qz7e Qz17 Qz2ff Qz4b Qz162 Qz6b3 Qz6af Qz6b1 Qz6b0 Qz889 Qz88a Qz996 Qz998 Qz999 Qz8c Qz183 Qz684 Qz995 Qz993 Qz50 Qz1 Qz63 Qz655 Qz9b4 Qz2a0.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz9b5 Qz67a Qz5c4.
Import Qz19d Qz1a3 Qz161 Qz681 Qzae4 Qz9b6 Qz4d1.
Import Qzae5.
Import Qzae6 Qzae7 Qz9b7.
Import Qz4d2 Qz4be Qz9b8 Qz974.
Import Qz9c3 Qz9d3.
Import Qzae8.

Import Qzaec Qz9c7 Qz9c6 Qz4bf Qz4da Qz1a2.

Import Qzafe Qzafd Qzaff Qz752 Qz73d.

Import Qz63c Qz510 Qz40a Qz79c Qz19f Qz4d Qz2f5 Qzaeb Qz4c Qzb01 Qzb02 Qz3e Qz46c.
Local Abbreviation row s owner tab stop:=(code_row_at s owner tab stop \/observed_code_row s owner tab stop).
Import Qz4c1 Qz5d1.
Definition warm_alloc_calls:=Eval vm_compute in grow_preparation 10 [strlit "htab_new"].
Definition warm_alloc_member f:=existsb(fun g=>bool_decide(f=g))warm_alloc_calls.
Example warm_constructor_checks:forallb(Qz2f5.entry_ok(strlit "ts")warm_alloc_member)(functions guestAst)=true /\
keeps_key(strlit "ts")warm_alloc_member(function_body guestFn_htab_new)=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qzb05 Qz4d.
Section Warm.
Context {F:Type}(msg owner tab stop:word 64).
Hypothesis Fits:w2n msg+176<=dimword 64.
Hypothesis Own:w2n owner+48<=w2n msg.
Hypothesis Tab:w2n tab+88<=w2n msg.
Hypothesis Top:w2n stop<=w2n msg.
Definition warm_inputs(s:state 64 F):=mapped s /\has_word s(strlit "m")msg /\allocated_through(w2n msg)(globals s) /\row s owner tab stop.
Definition warm_route_frame ds p:=forall(s last:state 64 F),warm_inputs s ->follows_route ds p s system_route last ->row last owner tab stop.
Lemma warm_frame_store ds p addr e off:fixed_offset(strlit "m")addr=Some off ->off<176 ->p<>Store addr e ->
warm_route_frame ds p ->warm_route_frame(seq_second::ds)(Seq(Store addr e)p).
Proof.
intros A O Ne More s last (M & Msg & Hp & R)(q & u & [= <-] & Edge & Tail);inversion Edge;subst;[congruence|].
lazymatch goal with E:evaluate(Store _ _,s)=(None,u) |- _=>
pose proof(store_keeps_bindings _ _ _ _ E)as(L & G);destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Byte & _);
apply(More u last);[|exact Tail];split;[exact(mapped_preserved _ _ _ _ E M)|split;[unfold has_word;rewrite L;exact Msg|split;[rewrite G;exact Hp|]]];
apply(code_row_older_memory s u msg owner tab stop);try assumption;[now rewrite G|intros a Low;exact(proj1(record_store _ _ _ _ _ A O F s u None msg a M Msg Fits ltac:(lia) E))] end.
Qed.
Lemma warm_frame_binding ds bind sh args tail:bind<>strlit "m" ->
unique_route(binding_tail::ds)system_route_mark(DecCall bind sh(strlit "htab_new")args tail)system_route ->
warm_route_frame ds tail ->warm_route_frame(binding_tail::ds)(DecCall bind sh(strlit "htab_new")args tail).
Proof.
intros Ne Unique More s last (M & Msg & Hp & R)(q & u & [= <-] & Edge & Tail).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ s u Unique (proj1 M) Edge)as(pc & ls & rt & ret & z & (vs & Args & Look & _) & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
apply(More (set_var bind ret(set_locals(locals s)z)) last);[|exact Tail];split;[exact(mapped_preserved _ _ _ _ Run M)|split].
- unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Msg].
- rewrite(proj1 M)in Look;split.
+ eapply(table_run_floor (set_locals ls(dec_clock s)) z (function_body guestFn_htab_new) (Some(panSem.Return ret)) _ ltac:(vm_compute;reflexivity) M Hp Run);eauto.
+ destruct Hp as(hp & P & Floor & Hi);destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(code_row_older_memory (set_locals ls(dec_clock s)) z msg owner tab stop);try assumption.
* exact(run_keeps_key _ _ (proj1 warm_constructor_checks) (function_body guestFn_htab_new,set_locals ls(dec_clock s)) (proj1 M) (proj2 warm_constructor_checks) _ _ Run).
* intros a Low;eapply(fresh_table_keeps_cell (set_locals ls(dec_clock s)) z hp _ a M P Hi ltac:(lia) Run).
Qed.
Lemma warm_to_wrapper:warm_route_frame after_message_fields system_address_table_binding.
Proof.
change(warm_route_frame [binding_tail;seq_second;binding_tail;seq_second;seq_second]
(DecCall(strlit "aa")One(strlit "htab_new")(constructor_operands 20 4)
(Seq(Store(increment(strlit "m")(n2w 152))(Var Local(strlit "aa")))
(DecCall(strlit "ak")One(strlit "htab_new")(constructor_operands 52 4)
(Seq(Store(increment(strlit "m")(n2w 160))(Var Local(strlit "ak")))(Seq Skip system_route)))))).
repeat first[apply warm_frame_binding;[discriminate|vm_compute;repeat split;reflexivity|]|eapply warm_frame_store;[reflexivity|vm_compute;reflexivity|discriminate|]].
intros s last (_ & _ & _ & Row) (q & u & [= <-] & Edge & _ & <-);inversion Edge;subst;try discriminate.
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <-;exact Row end.
Qed.
End Warm.
End Qzcee.

Module Qzcef.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9e2 Qz46b Qz996 Qz9e3 Qz9b5.
Example block_pointer_after_init:
forallb(Qz2f5.entry_ok(strlit "bs")after_init_name)(functions guestAst)=true /\keeps_key(strlit "bs")after_init_name initialized_attempt_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem system_fresh_storage_workspace {F}(start sys:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
exists buf base,heap_ptr_at sys base /\w2n buf+64<=w2n base /\
forall p en,reached (function_body guestFn_process_unchecked_system_transaction)sys p en ->
FLOOKUP(globals en)sk_key=Some(ValWord buf).
Proof.
intros M B Root;pose proof(proj1 M)as C;destruct system_entry_after_state_init as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Root)as(q & st & K & Reach & From).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(path_code _ _ C _ _ Reach)as Cs.
destruct(initialized_tail_storage_key start st M B Reach)as(buf & Buf & Floor).
assert(At:reached initialized_attempt_tail st Qz996.fresh_tx_call sys)by(eapply reached_child;[exact From|apply seq_left_run]).
destruct(observed_output_floor fresh_tx_site initialized_attempt_tail st sys Qz996.fresh_tx_call (w2n buf+64) fresh_tx_writers_exclusion Cs (proj1(proj2 initialized_tail_checked)) Floor At eq_refl)as(base & Ptr & Older & Limit).
exists buf,base;split;[exact Ptr|split;[exact Older|]];intros p en Sub.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Table & _).
rewrite(proj2(reached_keeps_key _ _ Table _ _ _ _ Cs Stable (reached_trans _ _ _ _ _ _ From Sub)));exact Buf.
Qed.
End Qzcef.

Module Qzcf0.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz1d Qz5 Qz3 Qz7e Qz17 Qz2ff Qz4b Qz162 Qz6b3 Qz6af Qz6b1 Qz6b0 Qz889 Qz88a Qz996 Qz998 Qz999 Qz8c Qz183 Qz684 Qz995 Qz993 Qz50 Qz1 Qz63 Qz655 Qz9b4 Qz2a0.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz9b5 Qz67a Qz5c4.
Import Qz19d Qz1a3 Qz161 Qz681 Qzae4 Qz9b6 Qz4d1.
Import Qzae5.
Import Qzae6 Qzae7 Qz9b7.
Import Qz4d2 Qz4be Qz9b8 Qz2f5 Qz974.
Import Qz9c3 Qz9d3.
Import Qzae8.

Import Qz9c7 Qz9c6 Qz4bf Qz4da Qz1a2.

Import Qzafe Qzafd Qzaff Qz752.
Import Qz40a Qz5d1.
Import Qzb04 Qz4bb Qz49.
Import Qzb05 Qzcef Qz99a Qzaec Qz73d Qz9ee Qzcde.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Definition ctor (env:bool):=if env then function_body guestFn_te_new else function_body guestFn_msg_new.
End Qzcf0.

Module Qzcf1.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz1d Qz5 Qz3 Qz7e Qz17 Qz2ff Qz4b Qz162 Qz6b3 Qz6af Qz6b1 Qz6b0 Qz889 Qz88a Qz996 Qz998 Qz999 Qz8c Qz183 Qz684 Qz995 Qz993 Qz50 Qz1 Qz63 Qz655 Qz9b4 Qz2a0.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz9b5 Qz67a Qz5c4.
Import Qz19d Qz1a3 Qz161 Qz681 Qzae4 Qz9b6 Qz4d1.
Import Qzae5.
Import Qzae6 Qzae7 Qz9b7.
Import Qz4d2 Qz4be Qz9b8 Qz974.
Import Qz9c3 Qz9d3.
Import Qzae8.

Import Qzaec Qz9c7 Qz9c6 Qz4bf Qz4da Qz1a2.

Import Qzafe Qzafd Qzaff Qz752 Qz73d.

Import Qz63c Qz510 Qz40a Qz79c Qz19f Qz2f5 Qzaeb Qz4c Qzb01 Qzb02 Qz3e Qz46c.
Import Qz4c1 Qz5d1.
Import Qzb05 Qz4d.
Import Qzcf0 Qzcef Qz9ee Qzcde.
Section BlockWarm.
Context {F:Type}(msg limit bs tab:word 64).
Hypothesis Fits:w2n msg+176<=dimword 64.
Hypothesis Cut:w2n limit<=w2n msg.
Definition warm_inputs(s:state 64 F):=mapped s /\has_word s(strlit "m")msg /\allocated_through(w2n msg)(globals s) /\block_read_layout s limit bs tab.
Definition warm_route_frame ds p:=forall(s last:state 64 F),warm_inputs s ->follows_route ds p s system_route last ->warm_inputs last.
Lemma warm_frame_store ds p addr e off:fixed_offset(strlit "m")addr=Some off ->off<176 ->p<>Store addr e ->
warm_route_frame ds p ->warm_route_frame(seq_second::ds)(Seq(Store addr e)p).
Proof.
intros A O Ne More s last (M & Msg & Hp & R)(q & u & [= <-] & Edge & Tail);inversion Edge;subst;[congruence|].
lazymatch goal with E:evaluate(Store _ _,s)=(None,u) |- _=>
pose proof(store_keeps_bindings _ _ _ _ E)as(L & G);destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Byte & _);
apply(More u last);[|exact Tail];split;[exact(mapped_preserved _ _ _ _ E M)|split;[unfold has_word;rewrite L;exact Msg|split;[rewrite G;exact Hp|]]];
apply(block_read_owner_frame s u limit bs tab R);[now rewrite G|exact D|exact Byte|intros a Above Low;exact(proj1(record_store _ _ _ _ _ A O F s u None msg a M Msg Fits ltac:(lia) E))] end.
Qed.
Lemma warm_frame_binding ds bind sh args tail:bind<>strlit "m" ->
unique_route(binding_tail::ds)system_route_mark(DecCall bind sh(strlit "htab_new")args tail)system_route ->
warm_route_frame ds tail ->warm_route_frame(binding_tail::ds)(DecCall bind sh(strlit "htab_new")args tail).
Proof.
intros Ne Unique More s last (M & Msg & Hp & R)(q & u & [= <-] & Edge & Tail).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ s u Unique (proj1 M) Edge)as(pc & ls & rt & ret & z & (vs & Args & Look & _) & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
apply(More (set_var bind ret(set_locals(locals s)z)) last);[|exact Tail];split;[exact(mapped_preserved _ _ _ _ Run M)|split].
- unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Msg].
- rewrite(proj1 M)in Look;split.
+ eapply(table_run_floor (set_locals ls(dec_clock s)) z (function_body guestFn_htab_new) (Some(panSem.Return ret)) _ ltac:(vm_compute;reflexivity) M Hp Run);eauto.
+ destruct Hp as(hp & P & Floor & Hi);destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(block_read_owner_frame (set_locals ls(dec_clock s)) z limit bs tab R);[|exact D|exact Byte|].
* exact(run_keeps_key _ _ (proj1 Qzcef.block_pointer_after_init) (function_body guestFn_htab_new,set_locals ls(dec_clock s)) (proj1 M) eq_refl _ _ Run).
* intros a Above Low;eapply(fresh_table_keeps_cell (set_locals ls(dec_clock s)) z hp _ a M P Hi ltac:(lia) Run).
Qed.
Lemma warm_to_wrapper:warm_route_frame after_message_fields system_address_table_binding.
Proof.
change(warm_route_frame [binding_tail;seq_second;binding_tail;seq_second;seq_second]
(DecCall(strlit "aa")One(strlit "htab_new")(constructor_operands 20 4)
(Seq(Store(increment(strlit "m")(n2w 152))(Var Local(strlit "aa")))
(DecCall(strlit "ak")One(strlit "htab_new")(constructor_operands 52 4)
(Seq(Store(increment(strlit "m")(n2w 160))(Var Local(strlit "ak")))(Seq Skip system_route)))))).
repeat first[apply warm_frame_binding;[discriminate|vm_compute;repeat split;reflexivity|]|eapply warm_frame_store;[reflexivity|vm_compute;reflexivity|discriminate|]].
intros s last Row (q & u & [= <-] & Edge & _ & <-);inversion Edge;subst;try discriminate.
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <-;exact Row end.
Qed.
End BlockWarm.
End Qzcf1.

Module Qzcf2.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzce7 Qzce4 Qzcdb Qzcd2.
Import Qz4d1 Qz9b7 Qz9ee Qzcdf.
Import Qz9ec Qzced Qzae8 Qz9c3 Qzcee.
Import Qz9b6 Qz9d3.
Theorem initialized_beacon_key_table_or_return input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
exists first buf,reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)first /\FLOOKUP(globals first)sk_key=Some(ValWord buf) /\sponge_block_table first buf /\
(first=sys \/after_beacon_return first sys).
Proof.
intros D start Sys Cut Prev Saved;destruct(initialized_beacon_call_table input ctxt s0 k sys lower D Sys Cut Prev Saved)as(b & hdr & bo & Visit & Next & Bo & Low & (hp & Ptr & End & Hi) & Tab).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(beacon_system_entry b sys(path_mapped _ _ _ _ M Visit)Next)as(first & At & G & Mem & Dom & Which).
assert(T:sponge_block_table first hp)by(apply(sponge_block_table_frame b first hdr hp Tab ltac:(lia));[rewrite G;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]).
assert(R:reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)first)by exact(reached_trans _ _ _ _ _ _ Visit At).
destruct(initialized_system_key_address input ctxt s0 k first _ first D R (reached_root _ _))as(owner & B & K).
destruct T as(bs & tab & Bs & Slot & Lo & Gap & Fit & _ & Tight & Empty);rewrite Bs in B;injection B as <-.
exists first,(block_key_address bs);split;[exact R|split;[exact K|split;[|exact Which]]].
exists bs,tab;split;[exact Bs|split;[exact Slot|split;[exact Lo|split;[exact Gap|split;[exact Tight|exact(conj Empty(conj Tight Empty))]]]]].
Qed.


Import Qzcf1.
End Qzcf2.

Module Qzcf3.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzce7 Qzce4 Qzcdb Qzcd2.
Import Qz4d1 Qz9b7 Qz9ee Qzcdf.
Import Qz9ec Qzced Qzae8 Qz9c3 Qzcee.
Import Qz9b6 Qz9d3.
Import Qzcf2 Qz9f2.
Definition system_key_region(buf b:word 64)(len:N):=b=buf /\len=64.
Definition system_input_table {F}(s:state 64 F)(owner buf:word 64):=
88<=w2n buf /\exists bs tab,owned_block_read_layout s owner bs tab (system_key_region buf).
End Qzcf3.

Module Qzcf4.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzce7 Qzce4 Qzcdb Qzcd2.
Import Qzce5 Qzce6 Qz50.
Import Qzcf3 Qz9f2 Qz9f6 Qzcef Qzced Qz9ec.
Definition system_table_state {F}(s:state 64 F):=exists hp buf,heap_ptr_at s hp /\FLOOKUP(globals s)sk_key=Some(ValWord buf) /\system_input_table s hp buf.
End Qzcf4.

Module Qzcf5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz436 Qz9ee Qz98d.
Theorem block_mark_dispatch_words {F}(s t:state 64 F)buf bs block hp ret:
mapped s ->block_read_layout s buf bs block ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n buf+24<=w2n hp ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
(forall a,w2n buf<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) /\
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros M (Bs & Slot & Low & Gap & Fit & [Empty|Live]) H Hi Len Run.
- destruct(empty_block_read_frame s t bs block buf 20 24 ret M Bs Slot Empty Run)as(_ & _ & Keep);split;intros;apply Keep;lia.
- destruct(returning_block_mark s t bs block ret (proj1 M) Bs Slot Run)as(en & fin & rv & key & Entry & Exit & Addr & T & K & V & Call).
change(live_heap_table(state_frame s)buf block 20 24)in Live;rewrite <-Entry in Live.
destruct Live as(ks & ns & ord & half & pos & next & Ready & Range & Count & Min & _ & _ & _ & End).
pose proof Ready as((Lay & _) & _);pose proof Lay as((NF & NE & _) & KF & KE & _).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(He:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
assert(Lo:112<=w2n sponge_frontier)by(vm_compute;discriminate).
split;intros;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
+ refine(setter_segment_frame en fin block ks ns ord pos 20 24 (2*half) next hp key (n2w 1) rv buf (w2n hp-w2n buf) Me He ltac:(lia) Hi ltac:(lia) T K V _ ltac:(lia) ltac:(lia) ltac:(lia) _ Call a _).
* right;split;[unfold table_key_width;lia|split;[exact Ready|repeat split;intros;lia]].
* unfold table_outside_segment,segment_apart;repeat split;lia.
* unfold contained_word;lia.
+ eapply(public_set_high_cell en fin block hp ks ns ord pos 20 24 (2*half) next _ key rv Ready (proj1 Range)(proj2 Range) ltac:(lia) ltac:(lia) He ltac:(lia) Hi Me T V K (or_introl(or_introl eq_refl)) Call);assumption.
Qed.
End Qzcf5.

Module Qzcf6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz436 Qz9ee Qz98d.
Import Qz9f3 Qz9f2 Qz9f1 Qzcf5.
Lemma enlarge_block_cap {F}(s:state 64 F)cap hp bs tab owns:
owned_block_read_layout s cap bs tab owns ->w2n cap<=w2n hp ->owned_block_read_layout s hp bs tab owns.
Proof.
intros(B & Slot & Low & Gap & Fit & Apart & Rows) More;split;[exact B|split;[exact Slot|split;[exact Low|split;[exact Gap|split;[lia|split;[exact Apart|]]]]]].
destruct Rows as[(k & n & o & h & L & H & E & Min & Ak & An & Ao & End & Sep)|(k & n & o & h & pos & next & Sep & R & Range & Count & Min & Ak & An & Ao & End)].
- left;exists k,n,o,h;repeat first[split;[assumption|]|split;[lia|]];exact Sep.
- right;exists k,n,o,h,pos,next;repeat(split;[assumption|]);lia.
Qed.
Theorem owned_block_mark_words {F}(s t:state 64 F)cap bs tab hp ret owns:
mapped s ->owned_block_read_layout s cap bs tab owns ->w2n cap<=w2n hp ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
forall b n,owns b n ->88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->forall a,contained_word b n a ->memory t a=memory s a.
Proof.
intros M Shape Earlier Ptr Hi Run.
destruct Shape as(Bs & Slot & Low & Gap & Fit & Apart & Rows).
destruct(returning_block_mark s t bs tab ret (proj1 M) Bs Slot Run)as(en & fin & rv & actual & Entry & Exit & _ & T & K & V & Call).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(He:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
change((empty_owned_table(state_frame s)cap tab 20 24 owns \/owned_heap_table(state_frame s)cap tab 20 24 (separated_segments owns tab 24)))in Rows;rewrite <-Entry in Rows.
intros b n Seg Lo Min End a Cell;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
destruct Rows as[(ks & ns & ord & half & L & Hd & E & Half & _ & _ & _ & _ & Sep)|(ks & ns & ord & half & pos & next & Sep & R & Range & Count & Half & _)].
- refine(setter_segment_frame en fin tab ks ns ord (n2w 0) 20 24 (2*half)(n2w 1) hp actual(n2w 1)rv b n Me He ltac:(lia) Hi ltac:(lia) T K V _ Lo Min End (Sep b n Seg) Call a Cell).
left;split;[exact E|split;[exact Hd|split;[change(1<=2*half);lia|split;[change(0<2*half);lia|exact L]]]].
- refine(setter_segment_frame en fin tab ks ns ord pos 20 24 (2*half)next hp actual(n2w 1)rv b n Me He ltac:(lia) Hi ltac:(lia) T K V _ Lo Min End (Sep b n Seg) Call a Cell).
right;split;[unfold table_key_width;lia|split;[exact R|repeat split;intros;lia]].
Qed.
End Qzcf6.

Module Qzcf7.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz1d Qz5 Qz3 Qz7e Qz17 Qz2ff Qz4b Qz162 Qz6b3 Qz6af Qz6b1 Qz6b0 Qz889 Qz88a Qz996 Qz998 Qz999 Qz8c Qz183 Qz684 Qz995 Qz993 Qz50 Qz1 Qz63 Qz655 Qz9b4 Qz2a0.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz436 Qz9e3.
Import Qz9c4 Qz3a8 Qz5f Qz2f9 Qz99a Qz2f5 Qz31c Qz60f Qz62f Qz2f4 Qz441 Qz43c Qz5f2.
Example fresh_call_visible:
forallb(excluded_entry fresh_tx_site arena_family)(functions guestAst)=true /\
keeps_key(strlit "bs") after_init_name Qz996.fresh_tx_call=true /\
forallb(Qz2f5.entry_ok(strlit "bs")after_init_name)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qzcf7.

Module Qzcf8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz9c4 Qz67a Qz5c4.
Theorem empty_account_mark_older_words {F}(s t:state 64 F) owner hp src frontier key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->heap_ptr_at s hp ->
112<=w2n owner ->w2n owner+72<=w2n src ->w2n frontier<=w2n hp ->w2n hp<=w2n heap_limit ->
stored_record_table s owner src frontier (Build_record_table 8 20 24 32) ->
has_word s(strlit "addr")key ->evaluate(mark_read_call 8 "addr",s)=(None,t) ->older_words s t owner.
Proof.
intros M G H Floor Before Bound Limit (Slot & Sh & First) Key Mark.
destruct(returning_mark_read s t _ _ owner src key (proj1 M) G Slot Key Mark)
as(en & fin & rv & T & K & V & Entry & Call & Exit).
change(empty_owned_table(state_frame s)frontier src (record_key_size (Build_record_table 8 20 24 32))(record_stride (Build_record_table 8 20 24 32)) no_segments)in First;rewrite <-Entry in First.
destruct First as(ks & ns & ord & half & Lay & Head & Empty & Min & _ & _ & _ & End & _).
set(cap:=2*half)in *.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Hp:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
destruct(empty_table_set_ready en fin src (n2w 1) (record_key_size (Build_record_table 8 20 24 32))(record_stride (Build_record_table 8 20 24 32)) ks ns ord
(n2w 0) cap (Word(n2w 1)) rv Me T V Empty Head ltac:(change(1<=cap);unfold cap;lia)
ltac:(change(0<cap);unfold cap;lia) Lay Call)as(Gl & _).
assert(Frame:forall base bytes,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->
(w2n base+bytes<=w2n src \/ w2n frontier<=w2n base) ->
forall a,contained_word base bytes a ->memory t a=memory s a).
{ intros base bytes L S Hi Where a Own.
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
pose proof Lay as((Nlow & Nend & _) & Klow & Kend & _).
refine(setter_segment_frame en fin src ks ns ord (n2w 0) (record_key_size (Build_record_table 8 20 24 32))(record_stride (Build_record_table 8 20 24 32)) cap (n2w 1) hp key
(n2w 1) rv base bytes Me Hp ltac:(lia) Limit ltac:(unfold cap;lia) T K V _ L S Hi _ Call a Own).
- left;split;[exact Empty|split;[exact Head|split;[change(1<=cap);unfold cap;lia|split;[change(0<cap);unfold cap;lia|exact Lay]]]].
- unfold table_outside_segment,segment_apart;destruct Where;repeat split;lia. }
intros a Lo Hi.
apply(Frame (n2w 88) (w2n owner-88));unfold contained_word;change(w2n(n2w 88:word 64))with 88;first[lia|left;lia|split;lia].
Qed.
Theorem live_account_mark_older_words {F}(s t:state 64 F) owner hp src frontier key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->heap_ptr_at s hp ->
112<=w2n owner ->w2n owner+72<=w2n src ->w2n frontier<=w2n hp ->w2n hp<=w2n heap_limit ->
leaf_table_slot s owner 8 src ->live_heap_table s frontier src 20 24 ->w2n src+88<=w2n frontier ->
has_word s(strlit "addr")key ->evaluate(mark_read_call 8 "addr",s)=(None,t) ->older_words s t owner.
Proof.
intros M G H Floor Before Bound Limit Slot Live Sh Key Mark.
destruct(returning_mark_read s t _ _ owner src key (proj1 M) G Slot Key Mark)
as(en & fin & rv & T & K & V & Entry & Call & Exit).
change(live_heap_table(state_frame s)frontier src 20 24)in Live;rewrite <-Entry in Live.
destruct Live as(ks & ns & ord & half & pos & next & Ready & Range & Count & Min & _ & _ & _ & End).
pose proof Ready as ((Lay & _) & _).
set(cap:=2*half)in *.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Hp:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
assert(Frame:forall base bytes,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->
(w2n base+bytes<=w2n src \/ w2n frontier<=w2n base) ->
forall a,contained_word base bytes a ->memory t a=memory s a).
{ intros base bytes L S Hi Where a Own.
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
pose proof Lay as((Nlow & Nend & _) & Klow & Kend & _).
refine(setter_segment_frame en fin src ks ns ord pos 20 24 cap next hp key
(n2w 1) rv base bytes Me Hp ltac:(lia) Limit ltac:(unfold cap;lia) T K V _ L S Hi _ Call a Own).
- right;split;[unfold table_key_width;lia|split;[exact Ready|repeat split;intros;lia]].
- unfold table_outside_segment,segment_apart;destruct Where;repeat split;lia. }
intros a Lo Hi.
apply(Frame (n2w 88) (w2n owner-88));unfold contained_word;change(w2n(n2w 88:word 64))with 88;first[lia|left;lia|split;lia].
Qed.
End Qzcf8.

Module Qzcf9.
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

Import Qza12 Qz183 Qz992 Qz161 Qz7e Qz191 Qz68b Qz68d Qz993 Qz2a0 Qz995 Qz889 Qz50.
Local Abbreviation optional_tail:=(after_account_mark(function_body guestFn_get_account_optional)).
Local Abbreviation pre:=(function_body guestFn_get_pre_state_account_optional).
Lemma second_mark_reached_lookup {F} root (start s t:state 64 F) owner tab target ret:
reached root start optional_tail s ->code s=guest_table ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->leaf_table_slot s owner 16 tab ->
root_known_empty s tab ->has_word s(strlit "addr")target ->
evaluate(optional_tail,s)=(Some(panSem.Return ret),t) ->
exists m z f v,has_word m(strlit "addr")target /\state_frame m=state_frame s /\evaluate(mark_read_call 8 "addr",m)=(None,z) /\reached root start (after_account_mark pre) z /\evaluate(after_account_mark pre,z)=(Some(panSem.Return v),f) /\state_frame t=state_frame f.
Proof.
intros At C G Field Empty K Run.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ At Run)as(vs & p & ls & rt & val & mid & last & A & L & _ & Get & Post & Tail & Final).
change(extra.OPT_MMAP(eval s)[record_table_load(strlit "ts")16;Var Local(strlit "addr")]=Some vs) in A.
cbn [extra.OPT_MMAP]in A;rewrite(record_table_loaded s _ owner 16 tab G Field)in A.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in A;rewrite K in A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(get_return_frame st mid val C Get)as Frame;
pose proof(empty_get_returns st mid tab target val C eq_refl eq_refl Empty Get)as -> end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(W:FLOOKUP(locals after)(strlit "w")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold after;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Addr:has_word after(strlit "addr")target)by(unfold after,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
set(cont:=DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))):prog 64).
change(evaluate(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "w"))))Skip)cont,after)=(Some(panSem.Return ret),last))in Tail.
rewrite evaluate_eqn in Tail;cbn [evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn [evaluate_body eval]in Tail;rewrite W in Tail.
change(evaluate(cont,after)=(Some(panSem.Return ret),last))in Tail.
assert(Db:FLOOKUP guest_table(strlit "get_pre_state_account_optional")=Some([(strlit "addr",One)],(pre,One)))by(vm_compute;reflexivity).
assert(Ca:code after=guest_table)by(change(code mid=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
assert(Cont:reached root start cont after).
{ eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite W;reflexivity]. }
destruct(unary_forward_return root start after last _ _ _ _ _ target _ ret Cont ltac:(rewrite Ca;exact Db) Addr Tail)as(m & f & v & Pre & Key & E & Body & Forward).
rewrite(proj2 installed_account_marks)in Body,Pre.
destruct(returning_sequence (mark_read_call 8 "addr") _ _ _ _ eq_refl Body)as(z & Mark & Rest).
exists m,z,f,v;split;[exact Key|split;[rewrite E;exact Frame|split;[exact Mark|split;[eapply reached_child;[exact Pre|apply seq_right_run;exact Mark]|split;[exact Rest|now rewrite Final,Forward]]]]].
Qed.
End Qzcf9.

Module Qzcfa.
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
Import Qz67e Qz15c Qz183 Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535 Qzdb.
Import Qz680 Qz98f Qz69b.
Import Qz679 Qz67c.
Import Qz990.

Import Qz69e Qz52c Qz681.


Import Qz992 Qz684.
Import Qz993 Qz2a0.
Import Qz995 Qz68b Qz68d.
Local Abbreviation optional_tail:=(after_account_mark(function_body guestFn_get_account_optional)).
Local Abbreviation pre:=(function_body guestFn_get_pre_state_account_optional).
Import Qz994 Qz1a2.
Import Qz9b7 Qz191.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Theorem block_lookup_frame_reached_read {F} root (start s t:state 64 F) addr val:
reached root start block_lookup_tail s ->code s=guest_table ->has_word s(strlit "addr")addr ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return val),t) ->
state_frame t=state_frame s \/exists en fin before last rv,
reached root start (function_body guestFn_record_pre_state_read) en /\state_frame en=state_frame s /\has_word en(strlit "addr")addr /\
evaluate(function_body guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
state_frame before=state_frame fin /\has_word before(strlit "addr")addr /\
reached root start after_block_read before /\evaluate(after_block_read,before)=(Some(panSem.Return val),last) /\state_frame t=state_frame last.
Proof.
intros At C Key Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & p & ls & rt & v & mid & last & A & L & Get & Tail & ->).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ At Run)as(vs1 & b1 & ls1 & rt1 & v1 & mid1 & last1 & A1 & L1 & ReachEntry & Get1 & Post & Tail1).
rewrite A in A1;injection A1 as <-;rewrite L in L1;injection L1 as <- <- <-;rewrite Get in Get1;injection Get1 as <- <-.
assert(D:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(get_return_frame st mid v C Get)as Frame end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(K:has_word after(strlit "addr")addr)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
change(evaluate(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "w"))))Skip)(Seq record_call after_block_read),after)=(Some(panSem.Return val),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval after (Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Zero in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval after _)as[x|]in Tail;try discriminate Tail;destruct(_ <=? 32)in Tail;try discriminate Tail;injection Tail as _ <-;left;exact Frame.
- change(evaluate(Seq record_call after_block_read,after)=(Some(panSem.Return val),last))in Tail.
destruct(returning_sequence record_call _ _ _ _ eq_refl Tail)as(before & Mark & End).
assert(SeqVisit:reached root start (Seq record_call after_block_read) after).
{ eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Zero;reflexivity]. }
assert(Visit:reached root start after_block_read before)by(eapply reached_child;[exact SeqVisit|apply seq_right_run;exact Mark]).
destruct(returning_local_call after before None _ _ Mark)as(pc & l & sh & rv & fin & (vs' & Args & Lookup & Tick) & Body & Exit & Loc).
assert(Enter:Qz7e.entry_call after (strlit "record_pre_state_read") [Var Local(strlit "addr")] pc l sh)by(exists vs';auto).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(function_body guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
assert(Ca:code after=guest_table)by(change(code mid=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
unfold lookup_code in Lookup;rewrite Ca,Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?en)=_=>right;exists en,fin,before,last,rv end.
split;[eapply reached_child;[eapply reached_child;[exact SeqVisit|apply seq_left_run]|eapply called_run;exact Enter]|].
split;[exact Frame|split;[reflexivity|split;[exact Body|split;[exact Exit|split;[unfold has_word;rewrite Loc;exact K|auto]]]]].
Qed.
End Qzcfa.

Module Qzcfb.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz993 Qz3 Qz72 Qz356 Qz40a Qz357 Qz657.
Definition mark_heap_helpers:=insertion_heap_helpers++[strlit "htab_set"].
Definition mark_heap_table:=fold_left add_arena_routine mark_heap_helpers allocator_only.
Example mark_heap_checks:
arena_check mark_heap_table (mark_read_call 8 "addr")=true /\
arena_check mark_heap_table (function_body guestFn_record_pre_state_read)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma mark_heap_credit {F} low p: arena_check mark_heap_table p=true ->
@credit_effect(allocated_through low) F p.
Proof.
intros Check;refine(credit_check_sound _ (unrelated_heap_floor low) _ _ _ Check).
exact(fold_property add_arena_routine (@credit_env(allocated_through low) F)
(@extend_credit_env (allocated_through low)(unrelated_heap_floor low) F) mark_heap_helpers
allocator_only (allocator_heap_floor low)).
Qed.
End Qzcfb.

Module Qzcfc.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz1d Qz5 Qz3 Qz7e Qz17 Qz2ff Qz4b Qz162 Qz6b3 Qz6af Qz6b1 Qz6b0 Qz889 Qz88a Qz996 Qz998 Qz999 Qz8c Qz183 Qz684 Qz995 Qz993 Qz50 Qz1 Qz63 Qz655 Qz9b4 Qz2a0.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz9b5 Qz67a Qz5c4.
Import Qz19d Qz1a3 Qz161 Qz681 Qzae4 Qz9b6 Qz4d1.
Import Qzae5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz186 Qz64b Qz649 Qz5c4.
Import Qzae6.
Lemma first_account_mark_globals {F}(start sys mid mark after:state 64 F)target:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
evaluate(Qz996.fresh_tx_call,sys)=(None,mid) ->state_frame mark=state_frame mid ->
has_word mark(strlit "addr")target ->evaluate(mark_read_call 8 "addr",mark)=(None,after) ->
globals after=globals mid.
Proof.
intros M B Root New E Key Mark.
assert(At:reached Qz1d.entry_call start Qz996.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(fresh_record_geometry start sys mid M B At New)as(owner & hp & Low & Step & Ts & Hp & Al & Limit & Rows).
pose proof(mapped_preserved _ _ _ _ New (path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(state_frame mid)owner (heap_next owner(n2w 72)) hp tx_rows)in Rows;rewrite <-E in Rows.
destruct Rows as(src & frontier & Start & Src & Up & More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(state_frame mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Ts).
assert(H:heap_ptr_at mark hp)by(change(heap_ptr_at(state_frame mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(state_frame mark));rewrite E;exact Mm).
destruct(ProofBatch0048.Qzae6.confined_first_mark mark after owner hp src frontier (Build_record_table 8 20 24 32) "addr" target
Map G H Low ltac:(lia) ltac:(lia) ltac:(cbv [record_offset];lia) Src Key Mark)as(Gl & SourceSlot & Live).
rewrite Gl;exact(f_equal (@globals 64 F) E).
Qed.
End Qzcfc.

Module Qzcfd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz51 Qz464 Qz7e Qza12 Qz19d Qz17 Qz63 Qz1a3 Qz3c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only.
Section ReadPrefix.
Variable allow:mlstring->bool.
Fixpoint find_read_prefix (mark:prog 64->bool)(p:prog 64):option(prog 64):=
if mark p then Some p else match p with
|Seq a b=>if arithmetic_read_only allow a then find_read_prefix mark b else None
|DecCall _ _ f _ b=>if allow f then find_read_prefix mark b else None
|_=>None end.
Theorem reached_read_prefix {F} (Env:@read_env F allow) mark p target:
find_read_prefix mark p=Some target ->forall (s t:state 64 F) val,code s=guest_table ->
evaluate(p,s)=(Some(panSem.Return val),t) ->
memory_globals t=memory_globals s \/exists en last,reached p s target en /\evaluate(target,en)=(Some(panSem.Return val),last) /\
memory_globals en=memory_globals s /\memory_globals t=memory_globals last.
Proof.
induction p;intro Found;cbn[find_read_prefix]in Found;destruct(mark _)eqn:On in Found;
try (lazymatch type of Found with Some _=Some _=>injection Found as <-;intros entryState exitState valueOut CodeEntry EvalEntry;right;exists entryState,exitState;split;[apply reached_root|split;[exact EvalEntry|split;reflexivity]] end);
try (lazymatch type of Found with None=Some _=>discriminate Found end).
- destruct(arithmetic_read_only allow p1)eqn:Check in Found;[|discriminate Found].
intros s t val C Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,s))as[[r|]u]eqn:One.
+ injection Run as -> <-;left;exact(arithmetic_read_only_sound _ Env p1 Check _ _ _ C One).
+ pose proof(arithmetic_read_only_sound _ Env p1 Check _ _ _ C One)as Data.
destruct(IHp2 Found u t val (eq_trans(evaluate_code_invariant _ _ _ _ One) C) Run)as[Same|(en & last & At & Tail & Before & After)].
* left;exact(eq_trans Same Data).
* right;exists en,last;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact One]|exact At]|split;[exact Tail|split;[exact(eq_trans Before Data)|exact After]]].
- rename s into shapeK;destruct(allow _)eqn:Check in Found;[|discriminate Found].
intros s t val C Run.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ (reached_root _ _) Run)as(vs & body & ls & rt & rv & z & u & Args & Lookup & _ & Call & Post & Tail & Exit).
rewrite C in Lookup.
lazymatch type of Call with evaluate(_,?entry)=_=>pose proof(Env _ Check vs body ls rt Lookup entry z _ C Call)as Data end.
lazymatch type of Tail with evaluate(_,?q)=_=>set(bound:=q)in * end.
assert(B:memory_globals bound=memory_globals s)by exact Data.
assert(E:memory_globals t=memory_globals u)by exact(f_equal (@memory_globals F) Exit).
assert(Cb:code bound=guest_table)by(change(code z=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Call);exact C).
destruct(IHp Found bound u val Cb Tail)as[Same|(en & last & At & Ev & Before & After)].
+ left;now rewrite E,Same,B.
+ right;exists en,last;split;[exact(reached_trans _ _ _ _ _ _ Post At)|split;[exact Ev|split;[exact(eq_trans Before B)|exact(eq_trans E After)]]].
Qed.
End ReadPrefix.
Definition code_key_binding(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "sk_make")|_=>false end.
Definition code_key_prefix:=match find_read_prefix (arithmetic_reader 8) code_key_binding (function_body guestFn_get_code) with Some p=>p|_=>Skip end.
Example get_code_read_prefix:find_read_prefix (arithmetic_reader 8) code_key_binding(function_body guestFn_get_code)=Some code_key_prefix /\code_key_binding code_key_prefix=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qzcfd.

Module Qzcfe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Definition after_code_insert:=match code_key_prefix with DecCall _ _ _ _ (Seq _ q)=>q|_=>Skip end.
Example code_insert_suffix:
code_key_prefix=DecCall(strlit "k")One(strlit "sk_make")[Var Local(strlit "addr");Var Local(strlit "code_hash")](Seq(mark_read_call 40 "k")after_code_insert) /\
arithmetic_read_only(arithmetic_reader 8)after_code_insert=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem initial_code_table_after_lookup {F}(s t:state 64 F)hp owner tab stop buf ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->code_row_at s owner tab stop ->88<=w2n owner ->
w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->
heap_ptr_at t hp /\(code_row_at t owner tab stop \/observed_code_row t owner tab stop).
Proof.
intros M Hp Hi R Low Gap Stop Buf Floor Run;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Run)).
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- split;[unfold heap_ptr_at;rewrite(f_equal snd Data:globals t=globals s);exact Hp|left;exact(code_row_same_data _ _ _ _ _ R Data Dom)].
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
pose proof(code_row_same_data _ _ _ _ _ R Before De)as Re.
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(code_row_through_storage_key entry z owner tab stop buf (ValWord key) Me Re Sk Floor Gap Make)as Rz;
destruct(storage_key_range entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt owner);lia) Make)as(Gz & _)end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & End).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Hu:heap_ptr_at u hp)by(change(heap_ptr_at z hp);unfold heap_ptr_at;rewrite Gz;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp));rewrite Ge;exact Hp).
assert(Key:has_word u(strlit "k")key)by(unfold u;apply bind_same).
change(code_row_at u owner tab stop)in Rz;destruct Rz as(Ts & Row).
destruct(ProofBatch0048.Qzae6.confined_first_mark u mid owner hp tab stop code_row "k" key Mu Ts Hu Low Gap (conj Stop Hi) ltac:(change(48<=72);lia) Row Key Write)as(Gm & Slot & Live).
assert(Om:observed_code_row mid owner tab stop)by(split;[rewrite Gm;exact Ts|exact(conj Slot Live)]).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) End)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
split;[unfold heap_ptr_at;rewrite(f_equal snd All:globals t=globals mid),Gm;exact Hu|right].
apply(observed_code_same_data _ _ _ _ _ Om All);[now rewrite(proj2 Mt),(proj2 Mm)|].
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Bt & _).
destruct(evaluate_invariants _ _ _ _ Write)as(_ & _ & Bm & _).
destruct(evaluate_invariants _ _ _ _ Make)as(_ & _ & Bz & _).
rewrite Bt,Bm;change(be s=be z);rewrite Bz;change(be s=be en).
clear -At;induction At;[reflexivity|];rewrite IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(eq_sym(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))))end.
Qed.
End Qzcfe.

Module Qzcff.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz1d Qz5 Qz3 Qz7e Qz17 Qz2ff Qz4b Qz162 Qz6b3 Qz6af Qz6b1 Qz6b0 Qz889 Qz88a Qz996 Qz998 Qz999 Qz8c Qz183 Qz684 Qz995 Qz993 Qz50 Qz1 Qz63 Qz655 Qz9b4 Qz2a0.
Import Qz436 Qz9e3.
Import Qz9c4 Qz3a8 Qz5f Qz2f9 Qz99a Qz2f5 Qz31c Qz60f Qz62f Qz2f4 Qz441 Qz43c Qz5f2.
Import Qz9ee.
Import Qz9b5 Qz67a Qz5c4.
Import Qz19d Qz1a3 Qz161 Qz681 Qzae4 Qz9b6 Qz4d1.
Import Qzae5.
Import words.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz186 Qz64b Qz649 Qz5c4.
Import Qzae6.
Import Qz9c4 Qzcf8 Qzcfc Qz9b8 Qz974 Qz2f5.
Import Qzcf7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz9ed Qz436.
Definition block_prefix_frame {F}(s t:state 64 F)(hp:word 64):=
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\memaddrs t=memaddrs s /\be t=be s /\older_words s t hp.
Lemma sponge_prefix_frame {F}(s t:state 64 F)limit hp:
block_prefix_frame s t hp ->w2n limit<=w2n hp ->sponge_block_table s limit ->sponge_block_table t limit.
Proof.
intros(G & Dom & End & Mem) Fit L;apply(sponge_block_table_frame s t limit limit L (N.le_refl _) G Dom).
intros a Low High;apply Mem;[assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia|lia].
Qed.
Theorem fresh_call_block_frame {F}(start s t:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start Qz996.fresh_tx_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock s ->
evaluate(Qz996.fresh_tx_call,s)=(None,t) ->
exists base,heap_ptr_at s base /\FLOOKUP(globals t)(strlit "ts")=Some(ValWord base) /\block_prefix_frame s t base.
Proof.
intros M B Site U P Time Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Arenas:guest_arenas s).
{ refine(paired_source_arena fresh_tx_site start s Qz996.fresh_tx_call lower (proj1 fresh_call_visible) fresh_tx_init_exclusion eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(base & fp & sp & Ptr & Ord);pose proof(proj1 Ptr)as Hp.
destruct(fresh_tx_site_heap start s Qz996.fresh_tx_call M B eq_refl Site)as(other & H & Low & Fit & Al).
change(heap_ptr_at s base)in Hp;unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
pose proof Run as Whole.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & v & z & Args & Look & Exec & _ & ->).
change(Some []=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "state_fresh_tx")=Some([],(function_body guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>destruct(heap_transaction_record_tables en z base v Ms Hp (conj Low Fit) Exec)as(Ts & _)end.
exists base;split;[exact Hp|split;[exact Ts|]].
destruct(evaluate_invariants _ _ _ _ Whole)as(Dom & _ & Endian & _).
split;[|split;[exact Dom|split;[exact Endian|]]].
- exact(run_keeps_key _ _ (proj2(proj2 fresh_call_visible)) (Qz996.fresh_tx_call,s) (proj1 Ms) (proj1(proj2 fresh_call_visible)) _ _ Whole).
- intros a Lo End;lazymatch type of Exec with evaluate(_,?en)=_=>destruct(fresh_transaction_preserves en z v a Ms Exec base fp sp Ptr Ord End)as(h & _ & _ & _ & Keep);exact Keep end.
Qed.
Lemma first_account_mark_block_frame {F}(start sys mid mark after:state 64 F)target owner:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
evaluate(Qz996.fresh_tx_call,sys)=(None,mid) ->state_frame mark=state_frame mid ->
has_word mark(strlit "addr")target ->evaluate(mark_read_call 8 "addr",mark)=(None,after) ->
FLOOKUP(globals mid)(strlit "ts")=Some(ValWord owner) ->112<=w2n owner ->
block_prefix_frame mark after owner.
Proof.
intros M B Root New E Key Mark Tx Floor.

assert(At:reached Qz1d.entry_call start Qz996.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(fresh_record_geometry start sys mid M B At New)as(base & hp & Low & Step & Ts & Hp & Al & Limit & Rows).
rewrite Tx in Ts;injection Ts as <-.
pose proof(mapped_preserved _ _ _ _ New (path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(state_frame mid)owner (heap_next owner(n2w 72)) hp tx_rows)in Rows;rewrite <-E in Rows.
destruct Rows as(src & frontier & Start & Src & Up & More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(state_frame mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Tx).
assert(H:heap_ptr_at mark hp)by(change(heap_ptr_at(state_frame mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(state_frame mark));rewrite E;exact Mm).

destruct(evaluate_invariants _ _ _ _ Mark)as(Dom & _ & Endian & _).
split;[|split;[exact Dom|split;[exact Endian|]]].
- rewrite(run_keeps_key (strlit "bs") setter_member (proj1(block_read_keys _ (or_intror eq_refl))) (mark_read_call 8 "addr",mark) (proj1 Map) eq_refl _ _ Mark);reflexivity.
- apply(empty_account_mark_older_words mark after owner hp src frontier target Map G H Floor);try assumption;lia.
Qed.
End Qzcff.
