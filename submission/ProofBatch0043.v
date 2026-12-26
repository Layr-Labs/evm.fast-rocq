From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0012 ProofBatch0023 ProofBatch0024 ProofBatch0025 ProofBatch0021 ProofBatch0026 ProofBatch0013 ProofBatch0002 ProofBatch0035 ProofBatch0022 ProofBatch0036 ProofBatch0001 ProofBatch0006 ProofBatch0005 ProofBatch0029 ProofBatch0028 ProofBatch0014 ProofBatch0037 ProofBatch0032 ProofBatch0004 ProofBatch0018 ProofBatch0031 ProofBatch0010 ProofBatch0011 ProofBatch0038 ProofBatch0041 ProofBatch0007 ProofBatch0033 ProofBatch0040 ProofBatch0020 ProofBatch0009 ProofBatch0042 ProofBatch0017 ProofBatch0027 ProofBatch0008 ProofBatch0039 ProofBatch0019 ProofBatch0030 ProofBatch0034.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.semantics Require ast.
From Galette.HOL.src.list.src.list Require extra.
From InitE.Baseline Require Submission.
From Galette.cakeml.compiler.backend.semantics Require targetSem.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib Require FunctionalExtensionality.

Module Qz800.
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
Definition tx_binding_site(p:prog 64):=match p with Dec k _ _ (Dec k2 _ _ _)=>bool_decide(k=strlit "txs") && bool_decide(k2=strlit "ntx")|_=>false end.
Example tx_binding_writers:forallb(excluded_entry tx_binding_site Qz5da.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem payload_reaches_withdrawals {F}(start s t:state 64 F) ch pl out txs n scratch ret:
mapped start ->allocated_through(w2n ch)(globals start) ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
reached payload_hash_body start payload_tx_stage s ->has_word s(strlit "ch")ch ->has_word s(strlit "out")out ->has_word s(strlit "pl")pl ->
memory s(pl+n2w 32)%w=panSem.Word txs ->memory s(pl+n2w 40)%w=panSem.Word(n2w n) ->
w2n scratch+32<=dimword 64 ->(0<n ->w2n scratch+32<=w2n txs) ->w2n txs+16*n<=w2n ch ->tx_lengths(memory s)txs n ->n<=2^32 ->w2n ch+608<=dimword 64 ->
evaluate(payload_tx_stage,s)=(Some(panSem.Return ret),t) ->
exists u fin hp,reached payload_hash_body start withdraw_stage u /\evaluate(withdraw_stage,u)=(Some(panSem.Return ret),fin) /\memory t=memory fin /\
heap_ptr_at u hp /\w2n ch<=w2n hp<=w2n heap_limit /\has_word u(strlit "ch")ch /\has_word u(strlit "out")out /\has_word u(strlit "pl")pl /\
has_word u(strlit "m2")hp /\prior_payload_cells s u ch scratch.
Proof.
intros M Floor Sc At Ch O P Tx Count Safe Low Fit Sizes Cap ChFit E.
assert(Heap:allocated_through(w2n ch)(globals s)).
{ refine(runtime_heap_floor payload_hash_body start _ (proj1 M) _ tx_binding_site tx_binding_writers eq_refl eq_refl Floor _ _ At eq_refl).
intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) payload_hash_body start q y (proj1 M) eq_refl Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q. }
destruct Heap as(hp & H & Gap & Hi).
destruct(tx_arrays_bound payload_hash_body start s t pl txs n ret At P Tx Count E) as(b & z & Inside & Run & End & Data & Btx & Bn & Kb).
assert(Hb:heap_ptr_at b hp) by(unfold heap_ptr_at;rewrite(f_equal snd Data:globals b=globals s);exact H).
destruct(payload_tx_iteration_frame start b z hp scratch txs n ret M Inside Hb Hi Sc Safe Low ltac:(lia) Btx Bn
ltac:(rewrite(f_equal fst Data:memory b=memory s);exact Sizes) Cap Run) as(v & fin & Here & Body & End2 & _ & Nv & Mark & _ & Kv & W).
rewrite installed_tx_finish in Here,Body.
assert(Kept:forall k w,k<>strlit "m2" ->k<>strlit "roots" ->k<>strlit "i" ->k<>strlit "txs" ->k<>strlit "ntx" ->has_word s k w ->has_word v k w)
by(intros;apply Kv;auto;apply Kb;auto).
assert(Cv:has_word v(strlit "ch")ch) by(apply Kept;congruence || discriminate).
destruct(payload_list_finish Transactions start v fin ch scratch n hp ret withdraw_stage M Floor Sc Here Cv Mark Nv Cap ChFit Safe Body)
as(u & Next & Tail & Hp & L & W2).
exists u,fin,hp;split;[exact Next|];split;[exact Tail|];split;[exact(eq_trans End End2)|];split;[exact Hp|];split;[lia|].
split;[unfold has_word;rewrite L;exact Cv|];split;[unfold has_word;rewrite L;apply Kept;congruence || discriminate|];
split;[unfold has_word;rewrite L;apply Kept;congruence || discriminate|];split;[unfold has_word;rewrite L;exact Mark|].
intros a Old Sep;rewrite(W2 a Old Sep),(W a ltac:(lia) Sep),(f_equal fst Data:memory b=memory s);reflexivity.
Qed.
End Qz800.

Module Qz801.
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
Definition wd_reserve:prog 64:=panLang.Call(Some(Some(Local,strlit "roots"),None))(strlit "alloc")[roots_size "nwd"].
Definition reset_payload_index:prog 64:=Assign Local(strlit "i")(panLang.Const(n2w 0)).
Definition wd_after_loop:=match withdraw_stage with Dec _ _ _ (Dec _ _ _ (Seq _ (Seq _ (Seq _ q))))=>q|_=>panLang.Skip end.
Definition wd_tail_stage:=skip_fields 2 wd_after_loop.
Definition wd_allocate_stage:=Seq wd_reserve(Seq reset_payload_index(Seq(payload_items_loop Withdrawals)wd_after_loop)).
Example installed_wd_stages:withdraw_stage=Dec(strlit "wd")One(payload_member 48)(Dec(strlit "nwd")One(payload_member 56)wd_allocate_stage) /\
wd_after_loop=Seq(hash_item_roots Withdrawals)(Seq release_item_roots wd_tail_stage).
Proof. split;reflexivity. Qed.
Lemma wd_reserve_view {F}(s t:state 64 F):evaluate(wd_reserve,s)=(None,t) ->
exists vs pc ls sh v z,extra.OPT_MMAP(eval s)[roots_size "nwd"]=Some vs /\lookup_code(code s)(strlit "alloc")vs=Some(pc,(ls,sh)) /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\t=set_var(strlit "roots")v(set_locals(locals s)z).
Proof. intro E;rewrite evaluate_eqn in E;cbn [wd_reserve evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate E];destruct(lookup_code _ _ _) as[[pc[ls sh]]|] eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as[[r|]z] eqn:Run;try destruct r;try discriminate E.
destruct(negb _) in E;[discriminate E|];destruct(is_valid_value _ _ _ _) in E;[injection E as <-|discriminate E].
eexists _,_,_,_,_,_;repeat split;eassumption.
Qed.
Lemma wd_reserve_result {F}(s t:state 64 F) hp n:code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "nwd")(n2w n) ->n<=2^32 ->evaluate(wd_reserve,s)=(None,t) ->
locals t=locals s |+(strlit "roots",ValWord hp) /\memory t=memory s /\allocated_through(w2n hp)(globals t) /\w2n hp+32*n+32<=dimword 64.
Proof.
intros C H Fit Count Cap E;destruct(wd_reserve_view _ _ E) as(vs & pc & ls & sh & v & z & Args & L & Run & ->).
cbn [extra.OPT_MMAP] in Args;rewrite(roots_size_value s "nwd" n Count) in Args;injection Args as <-.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?b)=_=>destruct(heap_alloc_return b z (n2w(n*32+32)) v C eq_refl Run) as(ptr & Ptr & Room & Hi & -> & Mem & G) end.
change(heap_ptr_at s ptr) in Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-;specialize(Room Fit).
rewrite w2n_n2w,N.mod_small in Room by(change(dimword 64) with 18446744073709551616;change(2^32) with 4294967296 in Cap;lia).
split;[reflexivity|split;[exact Mem|]];split.
- exists(heap_next hp(n2w(n*32+32)));split;[change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w(n*32+32)))));rewrite G,FLOOKUP_UPDATE;reflexivity|lia].
- pose proof(w2n_lt(heap_next hp(n2w(n*32+32))));lia.
Qed.
End Qz801.

Module Qz802.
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
Theorem payload_withdrawal_frame {F}(start s t:state 64 F) hp ch pl out scratch n ret:
mapped start ->allocated_through(w2n ch)(globals start) ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
reached payload_hash_body start withdraw_stage s ->heap_ptr_at s hp ->w2n ch<=w2n hp<=w2n heap_limit ->
has_word s(strlit "ch")ch ->has_word s(strlit "pl")pl ->has_word s(strlit "out")out ->has_word s(strlit "m2")hp ->
memory s(pl+n2w 56)%w=panSem.Word(n2w n) ->n<=2^32 ->w2n scratch+32<=dimword 64 ->w2n ch+608<=dimword 64 ->
evaluate(withdraw_stage,s)=(Some(panSem.Return ret),t) ->
exists u fin,reached payload_hash_body start wd_tail_stage u /\evaluate(wd_tail_stage,u)=(Some(panSem.Return ret),fin) /\memory t=memory fin /\
has_word u(strlit "ch")ch /\has_word u(strlit "pl")pl /\has_word u(strlit "out")out /\prior_payload_cells s u ch scratch.
Proof.
intros M Floor Sc Site H Range Ch P O Mark Len Cap Safe Fit E;destruct installed_wd_stages as(Shape & Last);rewrite Shape in Site,E.
destruct(declared_return_view _ _ _ _ payload_hash_body start s t ret Site E) as(v & z & _ & At & Tail & End).
set(b:=set_var(strlit "wd")v s) in *;assert(Pb:has_word b(strlit "pl")pl) by(apply bind_other;[discriminate|exact P]).
destruct(declared_return_view _ _ _ _ payload_hash_body start b z ret At Tail) as(x & fin & Read & Here & Body & End2).
rewrite(payload_member_read b pl 56 (n2w n) x Pb Len Read) in *.
set(c:=set_var(strlit "nwd")(ValWord(n2w n))b) in *.
destruct(returning_sequence wd_reserve _ _ _ _ eq_refl Body) as(d & Alloc & Part).
destruct(returning_sequence reset_payload_index _ _ _ _ eq_refl Part) as(e & Zero & Part2).
destruct(Qz8c.seq_return_after (payload_items_loop Withdrawals) _ _ _ _ (fun x y v X=>byte_flow_sound (payload_items_loop Withdrawals) eq_refl x y _ X) Part2) as(f & Loop & After).
destruct(wd_reserve_result c d hp n (path_code _ _ (proj1 M) _ _ Here) H (proj2 Range) (bind_same _ _ _) Cap Alloc) as(L & Mem & ArenaFloor & Size).
destruct(assignment_state _ _ _ _ Zero) as(i0 & Ev & ->);injection Ev as <-;set(en:=set_var(strlit "i")(ValWord(n2w 0))d) in *.
assert(Al:reached payload_hash_body start(Seq(payload_items_loop Withdrawals)wd_after_loop)en)
by(eapply reached_child;[eapply reached_child;[exact Here|apply seq_right_run;exact Alloc]|apply seq_right_run;exact Zero]).
assert(Alp:reached payload_hash_body start(payload_items_loop Withdrawals)en) by(eapply reached_child;[exact Al|apply seq_left_run]).
assert(Back:reached payload_hash_body start wd_after_loop f) by(eapply reached_child;[exact Al|apply seq_right_run;exact Loop]).
destruct length_path_checks as(_ & Keys & _);pose proof(proj2(reached_keeps_key _ _ Keys payload_hash_body start _ _ (proj1 M) eq_refl Alp)) as Key.
assert(Nen:has_word en(strlit "nwd")(n2w n)) by(unfold en,c,b,has_word;cbn [set_var set_locals locals];rewrite L;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Ren:has_word en(strlit "roots")hp) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite L,!FLOOKUP_UPDATE;reflexivity).
pose proof(payload_loop_preserves Withdrawals en f hp scratch n (path_mapped _ _ _ _ M Alp) ArenaFloor (eq_trans Key Sc) Safe Cap ltac:(lia) Ren Nen (bind_same _ _ _) ltac:(discriminate) Loop) as W.
assert(Save:forall k w,k<>strlit "i" ->has_word en k w ->has_word f k w).
{ intros k w Diff V;assert(B:nested_stride k(payload_items_loop Withdrawals)=Some 0) by(cbn [payload_items_loop payload_item payload_item_call request_increment nested_stride break_free counter_effect];destruct(decide _);congruence || reflexivity).
pose proof(nested_stride_sound k _ 0 B en w V) as Fw;rewrite Loop,(proj1 WORD_ADD_0) in Fw;exact Fw. }
assert(K:forall k w,k<>strlit "i" ->k<>strlit "roots" ->k<>strlit "nwd" ->k<>strlit "wd" ->has_word s k w ->has_word f k w).
{ intros k w Ki Kr Kn Kw X;apply Save;[exact Ki|];unfold en,has_word;cbn [set_var set_locals locals];rewrite L;unfold c,b;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence || exact X. }
rewrite Last in Back,After;destruct(payload_list_finish Withdrawals start f fin ch scratch n hp ret wd_tail_stage M Floor Sc Back
ltac:(apply K;congruence || discriminate) ltac:(apply K;congruence || discriminate) (Save (strlit "nwd") (n2w n) ltac:(discriminate) Nen) Cap Fit Safe After)
as(u & Next & Body2 & _ & Lu & W2).
exists u,fin;split;[exact Next|];split;[exact Body2|];split;[exact(eq_trans End End2)|].
split;[unfold has_word;rewrite Lu;apply K;congruence || discriminate|];split;[unfold has_word;rewrite Lu;apply K;congruence || discriminate|];
split;[unfold has_word;rewrite Lu;apply K;congruence || discriminate|].
intros a Old Sep;rewrite(W2 a Old Sep),(W a ltac:(lia) Sep);change(memory d a=memory s a);rewrite Mem;reflexivity.
Qed.
End Qz802.

Module Qz803.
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
Definition payload_balance_call:=discard "htr_pbytes"[payload_member 64;payload_member 72;hash_chunk 544].
Definition finish_payload_fields:=discard "htr_pcontainer"[loc "ch";panLang.Const(n2w 19);loc "out"].
Definition pre_balance_fields:=quote_fields wd_tail_stage.
Definition post_balance_fields:=quote_fields(skip_fields 3 wd_tail_stage).
Definition payload_last_fields:=emit_field_prefix post_balance_fields(Seq finish_payload_fields release_return).
Example payload_last_shape:wd_tail_stage=emit_field_prefix pre_balance_fields(Seq payload_balance_call payload_last_fields) /\
forallb(field_fits 608)pre_balance_fields=true /\forallb(field_fits 608)post_balance_fields=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma payload_checked_fields {F}(start s t:state 64 F) ch ops tail ret:
mapped start ->allocated_through(w2n ch)(globals start) ->w2n ch+608<=dimword 64 ->forallb(field_fits 608)ops=true ->
has_word s(strlit "ch")ch ->reached payload_hash_body start(emit_field_prefix ops tail)s ->evaluate(emit_field_prefix ops tail,s)=(Some(panSem.Return ret),t) ->
exists u,reached payload_hash_body start tail u /\evaluate(tail,u)=(Some(panSem.Return ret),t) /\locals u=locals s /\
forall a,w2n a+8<=w2n ch ->memory u a=memory s a.
Proof.
intros M F0 Fit Test;refine(field_prefix_frame _ _ _ _ M Fit _ ops Test tail s t ret);
intros p st Path Mark;apply(payload_heap_at start _ M F0 _ _ Path);unfold payload_dynamic_site;rewrite Mark;reflexivity.
Qed.
Lemma payload_container_call {F}(s t:state 64 F) hp out:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "out")out ->w2n out+32<=dimword 64 ->evaluate(finish_payload_fields,s)=(None,t) ->new_merkle_frame s t hp out.
Proof.
intros M H Hi O Fit E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & rv & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;change(eval s(loc "out")=Some(ValWord out)) in O;rewrite O in Args;destruct(eval s(loc "ch"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htr_pcontainer")=Some([(strlit "ch",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_htr_pcontainer,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(progressive_container_frame en z hp out 19 rv M H Hi _ _ ltac:(lia) Fit Run) end.
all:unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem payload_final_fields_frame {F}(start s t:state 64 F) ch pl out scratch n ret:
mapped start ->allocated_through(w2n ch)(globals start) ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
reached payload_hash_body start wd_tail_stage s ->has_word s(strlit "ch")ch ->has_word s(strlit "pl")pl ->has_word s(strlit "out")out ->
w2n pl+136<=w2n ch ->w2n ch+608<=dimword 64 ->w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->
memory s(pl+n2w 72)%w=panSem.Word(n2w n) ->n<=2^32 ->
evaluate(wd_tail_stage,s)=(Some(panSem.Return ret),t) ->prior_hash_cell s t ch scratch out.
Proof.
intros M Floor Sc At Ch P O Gap Fit Safe Room Len Cap E;destruct payload_last_shape as(Shape & Before & After);rewrite Shape in At,E.
destruct(payload_checked_fields start s t ch pre_balance_fields _ ret M Floor Fit Before Ch At E) as(b & Sb & B & Lb & W1).
destruct(returning_sequence payload_balance_call _ _ _ _ eq_refl B) as(z & Bal & Tail).
assert(Here:reached payload_hash_body start payload_balance_call b) by(eapply reached_child;[exact Sb|apply seq_left_run]).
assert(Next:reached payload_hash_body start payload_last_fields z) by(eapply reached_child;[exact Sb|apply seq_right_run;exact Bal]).
destruct(payload_heap_at start _ M Floor _ _ Here eq_refl) as(hp & H & Lo & Hi).
destruct length_path_checks as(_ & Keys & _);pose proof(proj2(reached_keeps_key _ _ Keys payload_hash_body start _ _ (proj1 M) eq_refl Here)) as Key.
pose proof(proj1(discard_done _ _ _ _ Bal)) as Lz;assert(Cb:has_word b(strlit "ch")ch) by(unfold has_word;rewrite Lb;exact Ch).
assert(Pb:has_word b(strlit "pl")pl) by(unfold has_word;rewrite Lb;exact P).
destruct(ordinary_call_exit _ _ _ _ _ Bal Logic.I) as(vs & pc & ls & rt & rv & zz & Args & _).
cbn [extra.OPT_MMAP] in Args;destruct(eval b(payload_member 64)),(eval b(payload_member 72)) as[val|] eqn:Read;try discriminate Args.
rewrite(payload_member_read b pl 72 (n2w n) val Pb ltac:(rewrite(W1 (pl+n2w 72)%w ltac:(rewrite frame_slot_offset;lia));exact Len) Read) in Read.
assert(D:w2n(ch+n2w 544)%w=w2n ch+544) by(apply frame_slot_offset;lia).
pose proof(pbytes_call_frame b z _ _ _ hp (ch+n2w 544)%w n scratch(path_mapped _ _ _ _ M Here) H Hi (increment_eval _ _ _ (n2w 544) Cb)
Read Cap (eq_trans Key Sc) Safe ltac:(lia) Bal) as W2.
destruct(payload_checked_fields start z t ch post_balance_fields _ ret M Floor Fit After ltac:(unfold has_word;rewrite Lz;exact Cb) Next Tail) as(f & Sf & Finish & Lf & W3).
destruct(returning_sequence finish_payload_fields _ _ _ _ eq_refl Finish) as(y & Hash & Close).
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl Close) as(last & Release & Done).
assert(EndSite:reached payload_hash_body start finish_payload_fields f) by(eapply reached_child;[exact Sf|apply seq_left_run]).
destruct(payload_heap_at start _ M Floor _ _ EndSite eq_refl) as(hpf & Hf & Low & High).
pose proof(payload_container_call f y hpf out(path_mapped _ _ _ _ M EndSite) Hf High ltac:(unfold has_word;rewrite Lf,Lz,Lb;exact O) Room Hash) as W4.
intros a Old Sep Outside;rewrite(return_zero_state _ _ _ Done);change(memory last a=memory s a);
rewrite(release_mark_memory y last(eq_trans(evaluate_code_invariant _ _ _ _ Hash)(path_code _ _ (proj1 M) _ _ EndSite)) Release).
rewrite(W4 a ltac:(lia) Outside),(W3 a Old),(W2 a ltac:(lia) Sep ltac:(left;lia));exact(W1 a Old).
Qed.
End Qz803.

Module Qz804.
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
Definition payload_hash_allocation:=reserve_hash_record(strlit "ch")(Panop Mul[panLang.Const(n2w 19);panLang.Const(n2w 32)])payload_chunks_body.


Theorem payload_reaches_transactions {F}(s t:state 64 F) hp pl out scratch n ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "pl")pl ->has_word s(strlit "out")out ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->w2n pl+136<=w2n hp ->
memory s(pl+n2w 24)%w=panSem.Word(n2w n) ->n<=2^32 ->evaluate(payload_hash_body,s)=(Some(panSem.Return ret),t) ->
exists u fin,reached payload_hash_body s payload_tx_stage u /\evaluate(payload_tx_stage,u)=(Some(panSem.Return ret),fin) /\memory t=memory fin /\
has_word u(strlit "pl")pl /\has_word u(strlit "ch")hp /\has_word u(strlit "out")out /\w2n hp+608<=dimword 64 /\
forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->memory u a=memory s a.
Proof.
intros M H Hi P O Sc Safe Gap Len Bound Run.
destruct(declared_return_view (strlit "raw") One (payload_member 0) payload_hash_allocation payload_hash_body s s t ret (reached_root _ _) Run)
as(v & z & _ & Site & Alloc & End).
set(b:=set_var(strlit "raw")v s) in *.
destruct(allocated_record_locals b z (strlit "ch")(Panop Mul[panLang.Const(n2w 19);panLang.Const(n2w 32)])payload_chunks_body hp 608 ret
M H Hi ltac:(vm_compute;reflexivity) ltac:(intro;reflexivity) Alloc) as(c & fin & Here & Ch & Vars & Fit & Mem & Body & End2).
assert(At:reached payload_hash_body s payload_chunks_body c) by(exact(Qz1a3.reached_trans _ _ _ _ _ _ Site Here)).
assert(Floor:allocated_through(w2n hp)(globals s)) by(exists hp;split;[exact H|lia]).
destruct(payload_static_prefix s c fin hp ret M Floor Fit Ch At Body) as(x & AtX & Bx & Lx & Prefix).
assert(Pc:has_word c(strlit "pl")pl) by(apply(Vars(strlit "pl")pl ltac:(discriminate) ltac:(discriminate));apply bind_other;[discriminate|exact P]).
assert(Oc:has_word c(strlit "out")out) by(apply(Vars(strlit "out")out ltac:(discriminate) ltac:(discriminate));apply bind_other;[discriminate|exact O]).
assert(LenX:memory x(pl+n2w 24)%w=panSem.Word(n2w n)).
{ rewrite(Prefix (pl+n2w 24)%w ltac:(rewrite frame_slot_offset;pose proof(w2n_lt hp);lia)),Mem;exact Len. }
destruct(payload_extra_prefix s x fin hp pl scratch n ret M Floor Sc Safe Fit ltac:(unfold has_word;rewrite Lx;exact Ch)
ltac:(unfold has_word;rewrite Lx;exact Pc) LenX Bound AtX Bx) as(u & Next & Tail & Lu & W).
exists u,fin;split;[exact Next|];split;[exact Tail|];split;[exact(eq_trans End End2)|].
split;[unfold has_word;rewrite Lu,Lx;exact Pc|];split;[unfold has_word;rewrite Lu,Lx;exact Ch|];split;[unfold has_word;rewrite Lu,Lx;exact Oc|].
split;[exact Fit|];intros a Old Sep;rewrite(W _ Old Sep),(Prefix _ Old),Mem;reflexivity.
Qed.
End Qz804.

Module Qz805.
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
Definition payload_count_at(mem:word 64->word_lab 64) pl off:=exists n,n<=2^32 /\mem(pl+n2w off)%w=panSem.Word(n2w n).
Definition payload_hash_inputs(mem:word 64->word_lab 64)(pl hp scratch:word 64):=
w2n scratch+32<=w2n pl /\w2n pl+136<=w2n hp /\payload_count_at mem pl 24 /\payload_count_at mem pl 56 /\payload_count_at mem pl 72 /\
exists txs ntx,mem(pl+n2w 32)%w=panSem.Word txs /\mem(pl+n2w 40)%w=panSem.Word(n2w ntx) /\ntx<=2^32 /\
(0<ntx ->w2n scratch+32<=w2n txs) /\w2n txs+16*ntx<=w2n hp /\tx_lengths mem txs ntx.
Lemma earlier_payload_word {F}(s t:state 64 F) hp scratch pl off:w2n scratch+32<=w2n pl ->w2n pl+136<=w2n hp ->off+8<=136 ->
prior_payload_cells s t hp scratch ->memory t(pl+n2w off)%w=memory s(pl+n2w off)%w.
Proof. intros Low Gap Off Frame;assert(A:w2n(pl+n2w off)%w=w2n pl+off) by(apply frame_slot_offset;pose proof(w2n_lt hp);lia);apply Frame;[lia|right;lia]. Qed.
Theorem installed_payload_hash_frame {F}(s t:state 64 F) hp pl out scratch ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "pl")pl ->has_word s(strlit "out")out ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->
payload_hash_inputs(memory s)pl hp scratch ->evaluate(payload_hash_body,s)=(Some(panSem.Return ret),t) ->prior_hash_cell s t hp scratch out.
Proof.
intros M H Hi P O Sc Room (Low & Gap & (extra & ExtraBound & Extra) & (nwd & WCap & WCount) & (bal & BCap & BCount) &
txs & ntx & Tx & TxCount & TCap & TLow & TFit & Sizes) E.
assert(Safe:w2n scratch+32<=dimword 64) by(pose proof(w2n_lt pl);lia).
assert(Floor:allocated_through(w2n hp)(globals s)) by(exists hp;split;[exact H|lia]).
destruct(payload_reaches_transactions s t hp pl out scratch extra ret M H Hi P O Sc Safe Gap Extra ExtraBound E)
as(b & t1 & At & Body & End & Pb & Ch & Ob & ChFit & W1).
pose proof(earlier_payload_word s b hp scratch pl) as Cell1.
destruct(payload_reaches_withdrawals s b t1 hp pl out txs ntx scratch ret M Floor Sc At Ch Ob Pb
ltac:(rewrite(Cell1 32 Low Gap ltac:(lia) W1);exact Tx) ltac:(rewrite(Cell1 40 Low Gap ltac:(lia) W1);exact TxCount)
Safe TLow TFit ltac:(destruct(N.eq_dec ntx 0) as[->|Pos];[intros j J;lia|exact(tx_lengths_preserved s b hp scratch ntx txs (TLow ltac:(lia)) TFit Sizes W1)]) TCap ChFit Body)
as(c & t2 & roots & Next & Withdraw & End2 & Hr & Range & Cc & Oc & Pc & Mark & W2).
assert(Wc:prior_payload_cells s c hp scratch) by(intros a Old Sep;exact(eq_trans(W2 a Old Sep)(W1 a Old Sep))).
destruct(payload_withdrawal_frame s c t2 roots hp pl out scratch nwd ret M Floor Sc Next Hr Range Cc Pc Oc Mark
ltac:(rewrite(earlier_payload_word s c hp scratch pl 56 Low Gap ltac:(lia) Wc);exact WCount) WCap Safe ChFit Withdraw)
as(u & fin & Here & Tail & End3 & Cu & Pu & Ou & W3).
assert(Wu:prior_payload_cells s u hp scratch) by(intros a Old Sep;exact(eq_trans(W3 a Old Sep)(Wc a Old Sep))).
pose proof(payload_final_fields_frame s u fin hp pl out scratch bal ret M Floor Sc Here Cu Pu Ou Gap ChFit Safe Room
ltac:(rewrite(earlier_payload_word s u hp scratch pl 72 Low Gap ltac:(lia) Wu);exact BCount) BCap Tail) as Last.
intros a Old Sep D;rewrite End,End2,End3,(Last a Old Sep D);exact(Wu a Old Sep).
Qed.
End Qz805.

Module Qz806.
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
Definition payload_digest_site p:=invokes_name(strlit "htr_plist_chunks")p || invokes_name(strlit "htr_requests")p || merkle_site p.
Example payload_digest_writers:forallb(excluded_entry payload_digest_site Qz5da.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma payload_digest_observation {F}(start:state 64 F) ch scratch:
mapped start ->heap_ptr_at start ch ->w2n ch<=w2n heap_limit ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
forall p st,reached full_request_hash start p st ->payload_digest_site p=true ->
allocated_through(w2n ch)(globals st) /\FLOOKUP(globals st)(strlit "ssz_len_chunk")=Some(ValWord scratch).
Proof.
intros M H Hi Sc p st Path Mark;split.
- refine(runtime_heap_floor full_request_hash start _ (proj1 M) _ payload_digest_site payload_digest_writers eq_refl eq_refl _ p st Path Mark).
+ intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) full_request_hash start q y (proj1 M) eq_refl Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q.
+ exists ch;split;[exact H|lia].
- destruct length_path_checks as(_ & Keys & _);rewrite(proj2(reached_keeps_key _ _ Keys full_request_hash start p st (proj1 M) eq_refl Path));exact Sc.
Qed.
Theorem payload_request_suffix_frame {F}(start s t:state 64 F) ch si rq out scratch n ret:
mapped start ->heap_ptr_at start ch ->w2n ch<=w2n heap_limit ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
reached full_request_hash start after_payload_hash s ->has_word s(strlit "si")si ->has_word s(strlit "ch")ch ->has_word s(strlit "out")out ->
w2n scratch+32<=w2n si ->w2n scratch+32<=w2n rq ->w2n si+40<=w2n ch ->w2n rq+80<=w2n ch ->
w2n ch+128<=dimword 64 ->w2n out+32<=dimword 64 ->memory s(si+n2w 16)%w=panSem.Word(n2w n) ->n<=2^32 ->
memory s(si+n2w 32)%w=panSem.Word rq ->bounded_request_table(memory s)rq ->
evaluate(after_payload_hash,s)=(Some(panSem.Return ret),t) ->prior_hash_cell s t ch scratch out.
Proof.
intros M Hp Hlim Sc Site Si Ch Out Ss Sr SiFit RqFit ChFit Safe Count Cap Ptr Table E.
destruct(returning_sequence versioned_hashes_call _ _ _ _ eq_refl E) as(u & V & Rest).
destruct(returning_sequence parent_root_copy _ _ _ _ eq_refl Rest) as(b & Copy & End).
destruct(returning_sequence decoded_requests_hash _ _ _ _ eq_refl End) as(y & Hash & Merge).
destruct(returning_sequence payload_root_merge _ _ _ _ eq_refl Merge) as(z & Root & Tail).
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl Tail) as(last & Release & Done).
assert(Av:reached full_request_hash start versioned_hashes_call s) by(eapply reached_child;[exact Site|apply seq_left_run]).
assert(Au:reached full_request_hash start(Seq parent_root_copy(Seq decoded_requests_hash finish_payload_root))u)
by(eapply reached_child;[exact Site|apply seq_right_run;exact V]).
assert(Ab:reached full_request_hash start(Seq decoded_requests_hash finish_payload_root)b)
by(eapply reached_child;[exact Au|apply seq_right_run;exact Copy]).
assert(Ah:reached full_request_hash start decoded_requests_hash b) by(eapply reached_child;[exact Ab|apply seq_left_run]).
assert(Ar:reached full_request_hash start payload_root_merge y)
by(eapply reached_child;[eapply reached_child;[exact Ab|apply seq_right_run;exact Hash]|apply seq_left_run]).
pose proof(payload_digest_observation start ch scratch M Hp Hlim Sc) as Obs.
destruct(Obs _ _ Av eq_refl) as((hv & Hv & Lv & HighV) & Sv);
destruct(Obs _ _ Ah eq_refl) as((hh & Hh & Lh & HighH) & Sh);
destruct(Obs _ _ Ar eq_refl) as((hr & Hr & Lr & HighR) & _).
pose proof(versioned_hashes_frame s u si ch hv scratch n (path_mapped _ _ _ _ M Av) Hv HighV Sv Si Ch Count Cap ltac:(lia) ChFit V) as Fv.
assert(Slots:forall off,off<=96 ->w2n(ch+n2w off)%w=w2n ch+off) by(intros;apply frame_slot_offset;lia).
assert(S32:w2n(si+n2w 32)%w=w2n si+32) by(apply frame_slot_offset;lia).
pose proof(proj1(discard_done _ _ _ _ V)) as Lu;pose proof(proj1(discard_done _ _ _ _ Copy)) as Lb;pose proof(proj1(discard_done _ _ _ _ Hash)) as Ly.
assert(Chu:has_word u(strlit "ch")ch) by(unfold has_word;rewrite Lu;exact Ch).
pose proof(Qz3fa.copy_call_range u b (hash_chunk 64)(input_field 24)(panLang.Const(n2w 32)) (ch+n2w 64)%w 32
(path_code _ _ (proj1 M) _ _ Au)(increment_eval _ _ _ _ Chu) eq_refl ltac:(vm_compute;reflexivity) ltac:(rewrite Slots by lia;lia) Copy) as Fc.
assert(Tu:bounded_request_table(memory u)rq) by(eapply(digest_keeps_request_table s u hv scratch (ch+n2w 32)%w rq Table Sr);[lia|left;rewrite Slots by lia;lia|exact Fv]).
assert(Tb:bounded_request_table(memory b)rq).
{ apply(bounded_table_transport _ _ _ Tu);intros off Sel;assert(K:off+8<=80) by(destruct Sel as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia).
apply Fc;left;rewrite Slots by lia;rewrite frame_slot_offset;lia. }
assert(Pb:memory b(si+n2w 32)%w=panSem.Word rq).
{ rewrite(Fc (si+n2w 32)%w ltac:(left;rewrite Slots by lia;lia)),(Fv (si+n2w 32)%w ltac:(lia) ltac:(right;lia) ltac:(left;rewrite Slots by lia;lia));exact Ptr. }
pose proof(request_field_hash_frame b y si ch hh rq scratch(path_mapped _ _ _ _ M Ah) Hh HighH Sh
ltac:(unfold has_word;rewrite Lb,Lu;exact Si) ltac:(unfold has_word;rewrite Lb;exact Chu) Pb Sr ltac:(lia) ChFit Tb Hash) as Fh.
assert(Oy:has_word y(strlit "out")out) by(unfold has_word;rewrite Ly,Lb,Lu;exact Out).
pose proof(merkle_call_frame y z (loc "ch")(panLang.Const(n2w 4))(panLang.Const(n2w 4))(loc "out") hr out 4
(path_code _ _ (proj1 M) _ _ Ar) Hr HighR Oy eq_refl ltac:(change(4<=288230376151711744);lia) Safe Root) as Fr.
intros a Old Sep Outside;rewrite(return_zero_state _ _ _ Done);change(memory last a=memory s a);
rewrite(release_mark_memory z last (eq_trans(evaluate_code_invariant _ _ _ _ Root)(path_code _ _ (proj1 M) _ _ Ar)) Release).
rewrite(Fr a ltac:(lia) Outside),(Fh a ltac:(lia) Sep ltac:(left;rewrite Slots by lia;lia)),(Fc a ltac:(left;rewrite Slots by lia;lia)).
exact(Fv a ltac:(lia) Sep ltac:(left;rewrite Slots by lia;lia)).
Qed.
End Qz806.

Module Qz807.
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
Import Qza5 Qz759 Qz758.
Definition split_order_check:exp 64:=Cmp NotEqual(panLang.Const(n2w 0))(Op Or[Cmp Lower(loc "o")(loc "first");Cmp Lower(loc "len")(loc "o");Cmp Lower(loc "o")(loc "prev")]).
Lemma split_order_normal {F}(s t:state 64 F) curr first len prev:
code s=guest_table ->has_word s(strlit "o")curr ->has_word s(strlit "first")first ->has_word s(strlit "len")len ->has_word s(strlit "prev")prev ->
evaluate(split_guard,s)=(None,t) ->w2n prev<=w2n curr<=w2n len /\t=s.
Proof.
intros C O A L P E;destruct(passed_ssz_guard_state s t split_order_check (n2w 23) C E) as(G & ->);split;[|reflexivity].
cbn [split_order_check loc eval extra.OPT_MMAP] in G;rewrite O,A,L,P in G;cbn [asm.word_cmp ValWord] in G;rewrite !word_lo_w2n in G.
destruct(N.ltb_spec(w2n curr)(w2n first)),(N.ltb_spec(w2n len)(w2n curr)),(N.ltb_spec(w2n curr)(w2n prev));try discriminate G;lia.
Qed.
Lemma preceding_cell_address arr j:((arr-n2w 8)+n2w((j+1)*16))%w=tx_length_cell arr j.
Proof. unfold tx_length_cell;rewrite <-!word_add_n2w,<-!word_mul_n2w;stack_removeProof.wring. Qed.
Lemma write_descriptor_length {F}(s t:state 64 F) key high low arr j hi lo:
has_word s(strlit "arr")arr ->has_word s key(n2w(j+1)) ->has_word s(strlit high)hi ->has_word s(strlit low)lo ->w2n lo<=w2n hi ->
evaluate(panLang.Store(prior_length_address key)(Op Sub[loc high;loc low]),s)=(None,t) ->
memory t(tx_length_cell arr j)=panSem.Word(n2w(w2n hi-w2n lo)) /\
forall x,x<>tx_length_cell arr j ->memory t x=memory s x.
Proof.
intros A I H L Mono E;pose proof(prior_length_eval s key arr (j+1) A I) as Addr;rewrite preceding_cell_address in Addr.
assert(V:eval s(Op Sub[loc high;loc low])=Some(ValWord(hi-lo)%w)) by(cbn [eval loc extra.OPT_MMAP];rewrite H,L;reflexivity).
destruct(stored_word _ _ _ _ _ _ Addr V E) as(_ & W & Frame);split;[rewrite <- (word_sub_w2n hi lo ltac:(apply WORD_LS;exact Mono)),n2w_w2n;exact W|exact Frame].
Qed.
Lemma signed_positive_index {F}(s:state 64 F) j:j<1073741824 ->has_word s(strlit "i")(n2w(j+1)) ->
eval s(Cmp Less(panLang.Const(n2w 0))(loc "i"))=Some(ValWord(n2w 1)).
Proof.
intros Small I;cbn [eval loc];rewrite I;cbn [asm.word_cmp ValWord];rewrite word_lt_Zs;change(Zs(n2w 0:word 64)) with 0%Z;unfold Zs;
rewrite w2n_n2w,N.mod_small by(change(dimword 64) with 18446744073709551616;lia);change(INT_MIN 64) with 9223372036854775808;
destruct(N.leb_spec 9223372036854775808 (j+1));[lia|];destruct(Z.ltb_spec 0 (Z.of_N(j+1)));[reflexivity|lia].
Qed.
Lemma split_completed_length {F}(s t:state 64 F) arr j prev curr (len:word 64):
has_word s(strlit "arr")arr ->has_word s(strlit "i")(n2w j) ->has_word s(strlit "o")curr ->has_word s(strlit "prev")prev ->
w2n prev<=w2n curr<=w2n len ->w2n len<=2^32 ->j<1073741824 ->w2n arr+16*j<=dimword 64 ->tx_lengths(memory s)arr(j-1) ->
evaluate(if_previous,s)=(None,t) ->tx_lengths(memory t)arr j.
Proof.
intros A I O P Bounds Cap Small Fit Old E;destruct(N.eq_dec j 0) as[->|Pos];[intros k Lt;lia|].
set(k:=j-1);assert(J:j=k+1) by(unfold k;lia).
rewrite J in I;unfold if_previous in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite(signed_positive_index s k ltac:(lia) I) in E.
change(evaluate(previous_length_store,s)=(None,t)) in E.
destruct(write_descriptor_length s t (strlit "i") "o" "prev" arr k curr prev A I O P (proj1 Bounds) E) as(W & Frame).
intros h H;destruct(N.eq_dec h k) as[->|Ne];[exists(w2n curr-w2n prev);split;[lia|exact W]|].
destruct(Old h ltac:(lia)) as(b & B & Read);exists b;split;[exact B|rewrite Frame;[exact Read|]].
intro Eq;apply(f_equal w2n) in Eq;unfold tx_length_cell in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
End Qz807.

Module Qz808.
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
Import Qza5 Qz759 Qz758.
Import Qz807.
Theorem split_row_lengths {F}(s t:state 64 F) arr p len first prev j:
code s=guest_table ->has_word s(strlit "arr")arr ->has_word s(strlit "p")p ->has_word s(strlit "len")len ->
has_word s(strlit "first")first ->has_word s(strlit "prev")prev ->has_word s(strlit "i")(n2w j) ->
w2n len<=2^32 ->j<1073741824 ->w2n arr+16*(j+1)<=dimword 64 ->tx_lengths(memory s)arr(j-1) ->
evaluate(split_row,s)=(None,t) ->tx_lengths(memory t)arr j /\exists curr,has_word t(strlit "prev")curr /\w2n curr<=w2n len.
Proof.
intros C A P L Fst Pr I Cap Limit Room Old E;rewrite split_row_shape in E.
destruct(normal_decl _ _ _ _ _ _ E) as(v & last & Read & Body & ->);destruct(op_returns_word _ _ _ _ Read) as(curr & ->).
set(b:=set_var(strlit "o")(ValWord curr)s) in *.
assert(O:has_word b(strlit "o")curr) by apply bind_same.
assert(K:forall key w,key<>strlit "o" ->has_word s key w ->has_word b key w) by(intros;apply bind_other;congruence).
destruct(seq_done _ _ _ _ Body) as(u & Check & Next).
destruct(split_order_normal b u curr first len prev C O (K (strlit "first") _ ltac:(discriminate) Fst) (K (strlit "len") _ ltac:(discriminate) L)
(K (strlit "prev") _ ltac:(discriminate) Pr) Check) as(Range & Same);subst u.
destruct(seq_done _ _ _ _ Next) as(z & Maybe & Rest).
pose proof(split_completed_length b z arr j prev curr len (K (strlit "arr") _ ltac:(discriminate) A) (K (strlit "i") _ ltac:(discriminate) I) O
(K (strlit "prev") _ ltac:(discriminate) Pr) Range Cap Limit ltac:(lia) Old Maybe) as Sizes.
assert(Kept:forall key w,Qz3e.framed key if_previous=true ->has_word b key w ->has_word z key w)
by(intros key w Test V;unfold has_word;rewrite(Qz3e.framed_sound _ _ Test _ _ _ Maybe Logic.I);exact V).
destruct(seq_done _ _ _ _ Rest) as(y & Ptr & Bumps).
assert(Oz:has_word z(strlit "o")curr) by(exact(Kept _ _ eq_refl O)).
assert(Pz:has_word z(strlit "p")p) by(exact(Kept _ _ eq_refl(K (strlit "p") _ ltac:(discriminate) P))).
pose proof(indexed_eval z (strlit "arr")(strlit "i") arr (n2w j) 16
(Kept _ _ eq_refl(K (strlit "arr") _ ltac:(discriminate) A)) (Kept _ _ eq_refl(K (strlit "i") _ ltac:(discriminate) I))) as Addr.
destruct(stored_word _ _ _ _ _ _ Addr (add_locals_eval z "p" "o" p curr Pz Oz) Ptr) as(_ & _ & Frame).
destruct(seq_done _ _ _ _ Bumps) as(f & Prev & Inc);destruct(assignment_state _ _ _ _ Prev) as(pv & V & ->).
change(eval y(loc "o")=Some pv) in V;assert(Oy:has_word y(strlit "o")curr) by(unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Ptr));exact Oz).
change(eval y(loc "o")=Some(ValWord curr)) in Oy;rewrite Oy in V;injection V as <-.
destruct(assignment_state _ _ _ _ Inc) as(iv & _ & ->);split.
- intros k B;destruct(Sizes k B) as(n & Nc & Cell);exists n;split;[exact Nc|];change(memory y(tx_length_cell arr k)=panSem.Word(n2w n)).
rewrite Frame;[exact Cell|];intro Eq;apply(f_equal w2n) in Eq;unfold tx_length_cell,indexed_word in Eq;rewrite word_mul_n2w,!frame_slot_offset in Eq by lia;lia.
- exists curr;split;[apply leave_word;[discriminate|apply bind_other;[discriminate|apply bind_same]]|lia].
Qed.
End Qz808.

Module Qz809.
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
Import Qza5 Qz759 Qz758.
Import Qz807.
Import Qz808.
Lemma split_count_guard {F}(s:state 64 F) j n:has_word s(strlit "i")(n2w j) ->has_word s(strlit "count")(n2w n) ->
j<=n ->n<1073741824 ->eval s split_loop_test=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros I N Le Small;cbn [split_loop_test loc eval];rewrite I,N;cbn [ValWord asm.word_cmp];rewrite word_lt_Zs;unfold Zs.
change(INT_MIN 64) with 9223372036854775808;rewrite !w2n_n2w;repeat rewrite N.mod_small by(change(dimword 64) with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 j);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec (Z.of_N j)(Z.of_N n)),(N.ltb_spec j n);try lia;reflexivity.
Qed.
Theorem split_loop_lengths {F} arr p len first n:forall (s t:state 64 F) j prev,
code s=guest_table ->has_word s(strlit "arr")arr ->has_word s(strlit "p")p ->has_word s(strlit "len")len ->has_word s(strlit "first")first ->
has_word s(strlit "count")(n2w n) ->has_word s(strlit "i")(n2w j) ->has_word s(strlit "prev")prev ->
j<=n ->n<1073741824 ->w2n len<=2^32 ->w2n arr+16*n<=dimword 64 ->(0<j ->w2n prev<=w2n len) ->tx_lengths(memory s)arr(j-1) ->
evaluate(While split_loop_test split_row,s)=(None,t) ->tx_lengths(memory t)arr(n-1) /\exists last,has_word t(strlit "prev")last /\(0<n ->w2n last<=w2n len).
Proof.
intros s;remember(clock s) as fuel;revert s Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> t j prev C A P L Fst Count I Pr Le Small Cap Fit Bound Old E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite(split_count_guard s j n I Count Le Small) in E.
destruct(N.ltb_spec j n) as[Next|Stop].
2:{ injection E as <-;replace n with j by lia;split;[exact Old|exists prev;auto]. }
cbn [ValWord negb] in E;change(bool_decide((n2w 1:word 64)=n2w 0)) with false in E;cbn [negb] in E.
destruct(clock s=?0) eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(split_row,dec_clock s)) as[[r|]u] eqn:Row.
- pose proof(byte_flow_sound split_row eq_refl _ _ _ Row) as Bad;destruct r;try discriminate E;contradiction.
- destruct(split_row_lengths (dec_clock s) u arr p len first prev j C A P L Fst Pr I Cap ltac:(lia) ltac:(lia) Old Row) as(Sizes & last & Prev & Last).
pose proof(evaluate_clock _ _ _ _ Row) as Time;change(clock u<=clock s-1) in Time.
assert(K:forall key w,Qz3e.framed key split_row=true ->has_word s key w ->has_word u key w)
by(intros key w Good V;unfold has_word;rewrite(Qz3e.framed_sound _ _ Good _ _ _ Row Logic.I);exact V).
pose proof(nested_stride_sound(strlit "i")split_row 1 eq_refl (dec_clock s)(n2w j) I) as Inc;rewrite Row,word_add_n2w in Inc.
exact(IH(clock u) ltac:(lia) u eq_refl t (j+1) last (eq_trans(evaluate_code_invariant _ _ _ _ Row) C)
(K (strlit "arr") _ eq_refl A)(K (strlit "p") _ eq_refl P)(K (strlit "len") _ eq_refl L)(K (strlit "first") _ eq_refl Fst)(K (strlit "count") _ eq_refl Count) Inc Prev ltac:(lia) Small Cap Fit
(fun _=>Last) ltac:(replace(j+1-1) with j by lia;exact Sizes) E).
Qed.
End Qz809.

Module Qz80a.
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
Import Qza5 Qz759 Qz758.
Import Qz807.
Import Qz808.
Import Qz809 Qz75b.
Definition split_answer arr n:=panSem.RStruct[ValWord arr;ValWord(n2w n:word 64)].
Theorem split_written_table {F}(s t:state 64 F) arr p len first n ret:
code s=guest_table ->has_word s(strlit "arr")arr ->has_word s(strlit "p")p ->has_word s(strlit "len")len ->
has_word s(strlit "first")first ->has_word s(strlit "count")(n2w n) ->n<1073741824 ->
w2n len<=2^32 ->w2n arr+16*n<=dimword 64 ->evaluate(split_after_reserve,s)=(Some(panSem.Return ret),t) ->
ret=split_answer arr n /\tx_lengths(memory t)arr n.
Proof.
intros C A P L Fst Count Small Cap Fit E;rewrite split_after_reserve_shape in E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(i & z & [= <-] & Init & ->).
destruct(returned_decl _ _ _ _ _ _ _ Init) as(v & fin & Read & Body & ->).
assert(V:eval(set_var(strlit "i")(ValWord(n2w 0))s)(loc "first")=Some(ValWord first)) by(apply bind_other;[discriminate|exact Fst]).
rewrite V in Read;injection Read as <-;lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st) in * end.
assert(K:forall key w,key<>strlit "i" ->key<>strlit "prev" ->has_word s key w ->has_word b key w)
by(intros;unfold b;apply bind_other;[congruence|apply bind_other;congruence]).
destruct(Qz8c.seq_return_after (While split_loop_test split_row) _ _ _ _ (fun st fin r X=>byte_flow_sound (While split_loop_test split_row) eq_refl st fin _ X) Body) as(u & Loop & Tail).
assert(Ib:has_word b(strlit "i")(n2w 0)) by(apply bind_other;[discriminate|apply bind_same]).
assert(Ab:has_word b(strlit "arr")arr) by(apply K;congruence || discriminate).
assert(Lb:has_word b(strlit "len")len) by(apply K;congruence || discriminate).
assert(Nb:has_word b(strlit "count")(n2w n)) by(apply K;congruence || discriminate).
destruct(split_loop_lengths arr p len first n b u 0 first C Ab (K (strlit "p") _ ltac:(discriminate) ltac:(discriminate) P)
Lb (K (strlit "first") _ ltac:(discriminate) ltac:(discriminate) Fst) Nb Ib ltac:(apply bind_same)
ltac:(lia) Small Cap Fit ltac:(lia) ltac:(intros j B;lia) Loop) as(Sizes & last & Prev & Bound).
assert(Ku:forall key w,Qz3e.framed key(While split_loop_test split_row)=true ->has_word b key w ->has_word u key w)
by(intros key w Good H;unfold has_word;rewrite(Qz3e.framed_sound _ _ Good _ _ _ Loop Logic.I);exact H).
pose proof(Ku (strlit "arr") _ eq_refl Ab) as Au;pose proof(Ku (strlit "count") _ eq_refl Nb) as Nu;pose proof(Ku (strlit "len") _ eq_refl Lb) as Lu.
destruct(return_after_store _ _ _ _ _ _ Tail) as(y & Put & End).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put)) as Ly.
assert(Ay:has_word y(strlit "arr")arr) by(unfold has_word;rewrite Ly;exact Au).
assert(Ny:has_word y(strlit "count")(n2w n)) by(unfold has_word;rewrite Ly;exact Nu).
rewrite evaluate_eqn in End;cbn [split_result evaluate_body eval loc extra.OPT_MMAP] in End;rewrite Ay,Ny in End;cbn [option.OPTION_BIND option_map] in End;destruct(_<=?_) in End;[injection End as <- <-|discriminate End].
split;[reflexivity|];change(tx_lengths(memory y)arr n);destruct(N.eq_dec n 0) as[->|Pos];[intros j B;lia|].
set(k:=n-1);assert(Eq:n=k+1) by(unfold k;lia);rewrite Eq in Nu.
destruct(write_descriptor_length u y (strlit "count") "len" "prev" arr k len last Au Nu Lu Prev (Bound ltac:(lia)) Put) as(W & Frame).
intros j J;destruct(N.eq_dec j k) as[->|Ne];[exists(w2n len-w2n last);split;[lia|exact W]|].
destruct(Sizes j ltac:(lia)) as(bytes & SmallB & Read);exists bytes;split;[exact SmallB|rewrite Frame;[exact Read|]].
intro D;apply(f_equal w2n) in D;unfold tx_length_cell in D;rewrite !frame_slot_offset in D by lia;lia.
Qed.
End Qz80a.

Module Qz80b.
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
Import Qza5 Qz759 Qz758.
Import Qz807.
Import Qz808.
Import Qz809 Qz75b.
Import Qz80a ProtectedGlobal.
Theorem allocated_split_lengths {F}(s t:state 64 F) hp p len first n ret:mapped s ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "p")p ->has_word s(strlit "len")len ->
has_word s(strlit "first")first ->has_word s(strlit "count")(n2w n) ->n<1073741824 ->w2n len<=2^32 ->
evaluate(split_array_site,s)=(Some(panSem.Return ret),t) ->
ret=split_answer hp n /\tx_lengths(memory t)hp n /\allocated_through(w2n hp+16*n)(globals t).
Proof.
intros M H Hi P L Fst Nw Small Cap E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & fin & Args & Look & Run & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Nw in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(heap_alloc_return en z _ val (proj1 M) eq_refl Run) as(arr & Ptr & Room & Limit & -> & _ & Gl) end.
change(heap_ptr_at s arr) in Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-;specialize(Room Hi).
change(w2n hp+w2n(n2w n*n2w 16:word 64)%w<=w2n(heap_next hp(n2w n*n2w 16)%w)) in Room;rewrite word_mul_n2w,w2n_n2w,N.mod_small in Room by(change(dimword 64) with 18446744073709551616;lia).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st) in * end;pose proof(mapped_preserved _ _ _ _ Run M) as Mb.
assert(C:code b=guest_table) by exact(proj1 Mb).
assert(K:forall k w,k<>strlit "arr" ->has_word s k w ->has_word b k w) by(intros k w Ne V;unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact V).
pose proof(w2n_lt(heap_next hp(n2w n*n2w 16)%w)) as Dim;rewrite word_mul_n2w in Dim,Limit.
destruct(split_written_table b fin hp p len first n ret C (bind_same _ _ _) (K (strlit "p") _ ltac:(discriminate) P)
(K (strlit "len") _ ltac:(discriminate) L)(K (strlit "first") _ ltac:(discriminate) Fst)(K (strlit "count") _ ltac:(discriminate) Nw) Small Cap ltac:(lia) Tail) as(Answer & Sizes).
split;[exact Answer|split;[exact Sizes|]].
exists(heap_next hp(n2w n*n2w 16)%w);split;[|rewrite word_mul_n2w;lia].
change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w n*n2w 16)%w))).
rewrite(ProtectedGlobal.globals_check_sound (strlit "heap_ptr") _ (@routine_keeps_global_sound F (strlit "heap_ptr") 4) split_after_reserve eq_refl b fin _ C Tail).
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w n*n2w 16)%w)));rewrite Gl,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz80b.

Module Qz80c.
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
Import Qza5 Qz759 Qz758.
Import Qz807.
Import Qz808.
Import Qz809 Qz75b.
Import Qz80a ProtectedGlobal.
Import Qz80b.
Import ast.
Definition ssz_check_at_head(p:prog 64):=match p with Seq q _=>q|_=>panLang.Skip end.
Definition split_shift_count:=panLang.Shift Lsr(loc "first")(panLang.Const(n2w 2)):exp 64.
Lemma split_nonempty_layout {F}(s t:state 64 F) hp p len ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "p")p ->has_word s(strlit "len")len ->w2n len<=2^32 ->
evaluate(split_nonempty,s)=(Some(panSem.Return ret),t) ->
exists n,n<1073741824 /\ret=split_answer hp n /\tx_lengths(memory t)hp n /\allocated_through(w2n hp+16*n)(globals t).
Proof.
intros M H Hi P L Cap E.
destruct(returning_sequence (ssz_check_at_head split_nonempty) split_first_decl _ _ _ eq_refl E) as(u & Low & Decl).
destruct(passed_ssz_guard_state s u _ (n2w 20)(proj1 M) Low) as(_ & ->).
destruct(returned_decl (strlit "first") One split_first_value split_first_tail _ _ _ Decl) as(v & z & R & Body & ->).
destruct(installed_split_first F s v R) as(first & -> & FirstFit);set(b:=set_var(strlit "first")(ValWord first)s) in *.
destruct(returning_sequence (ssz_check_at_head split_first_tail) (Dec(strlit "count")One split_shift_count split_count_tail) _ _ _ eq_refl Body) as(w & Checked & Counted).
destruct(passed_ssz_guard_state b w _ (n2w 21)(proj1 M) Checked) as(_ & ->).
destruct(returned_decl _ _ _ _ _ _ _ Counted) as(v & fin & Count & More & ->).
assert(Fb:has_word b(strlit "first")first) by apply bind_same.
cbn [split_shift_count loc eval] in Count;rewrite Fb in Count;injection Count as <-.
set(cnt:=word_lsr first 2);set(c:=set_var(strlit "count")(ValWord cnt)b) in *.
destruct(returning_sequence (ssz_check_at_head split_count_tail) split_array_site _ _ _ eq_refl More) as(y & Lim & Alloc).
destruct(passed_ssz_guard_state c y _ (n2w 22)(proj1 M) Lim) as(_ & ->).
assert(Small:w2n cnt<1073741824) by(unfold cnt;rewrite w2n_lsr;change(w2n first/4<1073741824);change(w2n first<4294967296) in FirstFit;lia).
assert(K:forall k w,k<>strlit "count" ->k<>strlit "first" ->has_word s k w ->has_word c k w) by(intros;unfold c,b;apply bind_other;[congruence|apply bind_other;congruence]).
exists(w2n cnt);split;[exact Small|];exact(allocated_split_lengths c fin hp p len first (w2n cnt) ret M H Hi
(K (strlit "p") _ ltac:(discriminate) ltac:(discriminate) P)(K (strlit "len") _ ltac:(discriminate) ltac:(discriminate) L)
ltac:(apply bind_other;[discriminate|exact Fb]) ltac:(rewrite n2w_w2n;apply bind_same) Small Cap Alloc).
Qed.
Theorem installed_split_lengths {F}(s t:state 64 F) hp p len ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "p")p ->has_word s(strlit "len")len ->w2n len<=2^32 ->
evaluate(split_ssz_body,s)=(Some(panSem.Return ret),t) ->
exists arr n,ret=split_answer arr n /\n<1073741824 /\tx_lengths(memory t)arr n /\(0<n ->arr=hp) /\allocated_through(w2n arr+16*n)(globals t).
Proof.
intros M H Hi P L Cap E;change(evaluate(Seq split_first_guard split_nonempty,s)=(Some(panSem.Return ret),t)) in E;
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(G:eval s(Cmp asm.Equal(loc "len")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(len=n2w 0) then n2w 1 else n2w 0))) by(cbn [loc eval];rewrite L;reflexivity).
rewrite(evaluate_eqn split_first_guard s) in E;change split_first_guard with (If(Cmp asm.Equal(loc "len")(panLang.Const(n2w 0)))
(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]))panLang.Skip) in E;cbn [evaluate_body] in E;rewrite G in E.
destruct(bool_decide(len=n2w 0)).
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]),s) with
|(None,u)=>evaluate(split_nonempty,u)|(Some _ as r,u)=>(r,u) end=(Some(panSem.Return ret),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body eval extra.OPT_MMAP option.OPTION_BIND option_map] in E;destruct(_<=?_) in E;[injection E as <- <-|discriminate].
exists(n2w 0),0;split;[reflexivity|];split;[lia|];split;[intros k B;lia|];split;[lia|exists hp;split;[exact H|change(0<=w2n hp<=w2n heap_limit);lia]].
- change(match evaluate(panLang.Skip,s) with |(None,u)=>evaluate(split_nonempty,u)|(Some _ as r,u)=>(r,u) end=(Some(panSem.Return ret),t)) in E.
rewrite(evaluate_eqn panLang.Skip s) in E;destruct(split_nonempty_layout s t hp p len ret M H Hi P L Cap E) as(n & Small & Answer & Sizes & Heap).
exists hp,n;auto.
Qed.
End Qz80c.

Module Qz80d.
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
Import Qza5 Qz759 Qz758.
Import Qz807.
Import Qz808.
Import Qz809 Qz75b.
Import Qz80a ProtectedGlobal.
Import Qz80b.
Import ast.
Import Qz80c Qz761.
Definition payload_split_tail:=match payload_split_binding with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition payload_tx_start:exp 64:=Op Add[loc "p";loc "o_txs"].
Definition payload_tx_bytes:exp 64:=Op Sub[loc "o_wd";loc "o_txs"].
Example payload_split_instruction:payload_split_binding=DecCall(strlit "txs")(Comb[One;One])(strlit "ssz_split_var_list")
[payload_tx_start;payload_tx_bytes;panLang.Const(n2w 9223372036854775807)]payload_split_tail.
Proof. reflexivity. Qed.
Lemma payload_split_lookup (a l lim:word 64) pc ls rt:lookup_code guest_table(strlit "ssz_split_var_list")[ValWord a;ValWord l;ValWord lim]=Some(pc,(ls,rt)) -> pc=split_ssz_body /\ ls=(FEMPTY |+ (strlit "p",ValWord a) |+ (strlit "len",ValWord l) |+ (strlit "lim",ValWord lim)).
Proof. assert(Fn:FLOOKUP guest_table(strlit "ssz_split_var_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One)],(split_ssz_body,Comb[One;One]))) by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros [= <- <- <-];auto|discriminate]. Qed.
Theorem payload_split_result {F}(s t:state 64 F) hp p lo hi out:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "p")p ->has_word s(strlit "o_txs")lo ->has_word s(strlit "o_wd")hi ->
w2n lo<=w2n hi ->w2n hi<=2^32 ->
evaluate(payload_split_binding,s)=(Some(panSem.Return out),t) ->
exists arr n (b last:state 64 F),n<1073741824 /\tx_lengths(memory b)arr n /\(0<n ->arr=hp) /\
allocated_through(w2n arr+16*n)(globals b) /\FLOOKUP(locals b)(strlit "txs")=Some(split_answer arr n) /\
(forall k,k<>strlit "txs" ->FLOOKUP(locals b)k=FLOOKUP(locals s)k) /\mapped b /\
(forall start,mapped start ->reached Qz1d.entry_call start payload_split_binding s ->8<=w2n hp ->
below_split_array s b hp) /\
evaluate(payload_split_tail,b)=(Some(panSem.Return out),last) /\memory last=memory t /\globals last=globals t.
Proof.
intros M H Fit P L U Ord Cap E;rewrite payload_split_instruction in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & last & Args & Look & Call & Run & ->).
assert(Entry:Qz7e.entry_call s (strlit "ssz_split_var_list") [payload_tx_start;payload_tx_bytes;panLang.Const(n2w 9223372036854775807)] pc ls rt) by(exists vs;split;[exact Args|];split;[exact Look|];intro Zero;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Args,Look,Zero in E;discriminate E).
cbn [extra.OPT_MMAP payload_tx_start payload_tx_bytes loc eval] in Args;rewrite P,L,U in Args;injection Args as <-.
rewrite(proj1 M) in Look;destruct(payload_split_lookup _ _ _ _ _ _ Look) as[-> ->].
assert(B:w2n(hi-lo)%w<=2^32) by(rewrite(word_sub_w2n hi lo ltac:(apply WORD_LS;exact Ord));lia).
lazymatch type of Call with evaluate(_,?en)=_=>destruct(installed_split_lengths en z hp (p+(lo+n2w 0))%w (hi-lo)%w val M H Fit ltac:(unfold has_word;cbn [set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity) ltac:(unfold has_word;cbn [set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity) B Call) as(arr & n & -> & Small & Sizes & Where & Heap) end.

lazymatch type of Run with evaluate(_,?b)=_=>exists arr,n,b,last end.
split;[exact Small|];split;[exact Sizes|];split;[exact Where|];split;[exact Heap|].
split;[cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|];split;[intros k Ne;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
split;[exact(mapped_preserved _ _ _ _ Call M)|].
split;[|auto].
intros start Ms At Low;rewrite payload_split_instruction in At.
lazymatch type of Call with evaluate(_,?st)=_=>assert(R:reached Qz1d.entry_call start split_ssz_body st) by(eapply reached_child;[exact At|eapply bound_run;exact Entry]);
exact(installed_split_prefix start st z _ hp Ms M R H ltac:(lia) Call) end.
Qed.
End Qz80d.

Module Qz80e.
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
Import Qza5 Qz759 Qz758.
Import Qz807.
Import Qz808.
Import Qz809 Qz75b.
Import Qz80a ProtectedGlobal.
Import Qz80b.
Import ast.
Import Qz80c Qz761.
Import Qz80d.
Definition payload_nwd_call:=match payload_split_tail with Seq _ (Seq _ q)=>q|_=>panLang.Skip end.
Theorem payload_transaction_fields {F}(s t:state 64 F) pl arr n out:has_word s(strlit "pl")pl ->
FLOOKUP(locals s)(strlit "txs")=Some(split_answer arr n) ->w2n pl+136<dimword 64 ->
(0<n ->w2n pl+136<=w2n arr) ->w2n arr+16*n<=dimword 64 ->tx_lengths(memory s)arr n ->
evaluate(payload_split_tail,s)=(Some(panSem.Return out),t) ->
exists u,memory u(pl+n2w 32)%w=panSem.Word arr /\memory u(pl+n2w 40)%w=panSem.Word(n2w n) /\tx_lengths(memory u)arr n /\
(forall a,a<>(pl+n2w 32)%w ->a<>(pl+n2w 40)%w ->memory u a=memory s a) /\locals u=locals s /\globals u=globals s /\
evaluate(payload_nwd_call,u)=(Some(panSem.Return out),t).
Proof.
intros P Tx Fit Apart Span Sizes E.
destruct(return_after_store _ _ _ _ _ _ E) as(b & Put & Rest).
destruct(return_after_store _ _ _ _ _ _ Rest) as(u & Save & End).
destruct(store_keeps_bindings _ _ _ _ Put) as(Lb & Gb);destruct(store_keeps_bindings _ _ _ _ Save) as(Lu & Gu).
assert(Pb:has_word b(strlit "pl")pl) by(unfold has_word;rewrite Lb;exact P).
assert(F0:eval s(panLang.RField 0(loc "txs"))=Some(ValWord arr)) by(cbn [eval loc];rewrite Tx;reflexivity).
assert(F1:eval b(panLang.RField 1(loc "txs"))=Some(ValWord(n2w n))) by(cbn [eval loc];rewrite Lb,Tx;reflexivity).
destruct(stored_word s b _ _ _ _ (increment_eval s (strlit "pl") pl (n2w 32) P) F0 Put) as(_ & W0 & R0).
destruct(stored_word b u _ _ _ _ (increment_eval b (strlit "pl") pl (n2w 40) Pb) F1 Save) as(_ & W1 & R1).
assert(Frame:forall a,a<>(pl+n2w 32)%w ->a<>(pl+n2w 40)%w ->memory u a=memory s a) by(intros;rewrite R1,R0;auto).
exists u;split;[rewrite R1;[exact W0|intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia]|];split;[exact W1|].
split;[|split;[exact Frame|split;[congruence|split;[congruence|exact End]]]].
intros j J;destruct(Sizes j J) as(bytes & Bound & V);exists bytes;split;[exact Bound|rewrite Frame;[exact V| |]];
intro Eq;apply(f_equal w2n) in Eq;unfold tx_length_cell in Eq;rewrite !frame_slot_offset in Eq by lia;specialize(Apart ltac:(lia));lia.
Qed.
End Qz80e.

Module Qz80f.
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
Theorem payload_validated_offsets {F}(s t:state 64 F) offs len extra tx wd bal ret:
code s=guest_table ->has_word s(strlit "offs")offs ->has_word s(strlit "fixed")(n2w 540) ->has_word s(strlit "len")len ->
has_word s(strlit "n")(n2w 4) ->
memory s(indexed_word offs(n2w 0)8)=panSem.Word extra ->memory s(indexed_word offs(n2w 1)8)=panSem.Word tx ->
memory s(indexed_word offs(n2w 2)8)=panSem.Word wd ->memory s(indexed_word offs(n2w 3)8)=panSem.Word bal ->
evaluate(offsets,s)=(Some(panSem.Return ret),t) ->
w2n extra<=w2n tx /\w2n tx<=w2n wd /\w2n wd<=w2n bal /\w2n bal<=w2n len.
Proof.
intros C O X L Count E0 E1 E2 E3 E.
assert(Next:forall k a b,k+1<4 ->memory s(indexed_word offs(n2w k)8)=panSem.Word a ->
memory s(indexed_word offs(n2w(k+1))8)=panSem.Word b ->w2n a<=w2n b).
{ intros k a b K A B;destruct(installed_ssz_offset_order s t offs (n2w 540) len 4 k ret C O X L Count K ltac:(lia) E)
as(x & y & Rx & Ry & Bound);rewrite A in Rx;rewrite B in Ry;congruence. }
destruct(installed_ssz_offset_range s t offs (n2w 540) len 4 3 ret C O X L Count ltac:(lia) ltac:(lia) E) as(last & Read & Range).
rewrite E3 in Read;injection Read as <-;split;[exact(Next 0 extra tx ltac:(lia) E0 E1)|];split;[exact(Next 1 tx wd ltac:(lia) E1 E2)|];split;[exact(Next 2 wd bal ltac:(lia) E2 E3)|lia].
Qed.
Definition payload_offsets_call:prog 64:=panLang.Call(Some(None,None))(strlit "ssz_check_offsets")
[Var Global(strlit "ssz_offs");panLang.Const(n2w 4);panLang.Const(n2w 540);loc "len"].
Lemma payload_offsets_lookup (scratch len:word 64) pc ls rt:
lookup_code guest_table(strlit "ssz_check_offsets")[ValWord scratch;ValWord(n2w 4);ValWord(n2w 540);ValWord len]=Some(pc,(ls,rt)) ->
pc=offsets /\ls=(FEMPTY |+ (strlit "offs",ValWord scratch) |+ (strlit "n",ValWord(n2w 4)) |+ (strlit "fixed",ValWord(n2w 540)) |+ (strlit "len",ValWord len)).
Proof.
assert(Fn:FLOOKUP guest_table(strlit "ssz_check_offsets")=Some([(strlit "offs",One);(strlit "n",One);(strlit "fixed",One);(strlit "len",One)],(offsets,One))) by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros [= <- <- <-];auto|discriminate].
Qed.
Theorem payload_check_validates {F}(s t:state 64 F) scratch len extra tx wd bal:
code s=guest_table ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->has_word s(strlit "len")len ->
memory s(indexed_word scratch(n2w 0)8)=panSem.Word extra ->memory s(indexed_word scratch(n2w 1)8)=panSem.Word tx ->
memory s(indexed_word scratch(n2w 2)8)=panSem.Word wd ->memory s(indexed_word scratch(n2w 3)8)=panSem.Word bal ->
evaluate(payload_offsets_call,s)=(None,t) ->
w2n extra<=w2n tx /\w2n tx<=w2n wd /\w2n wd<=w2n bal /\w2n bal<=w2n len.
Proof.
intros C G L E0 E1 E2 E3 Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & rt & rv & z & Args & Look & Body & _).
cbn [extra.OPT_MMAP eval loc] in Args;rewrite L,G in Args;injection Args as <-.
rewrite C in Look;destruct(payload_offsets_lookup _ _ _ _ _ Look) as[-> ->].
lazymatch type of Body with evaluate(_,?en)=_=>exact(payload_validated_offsets en z scratch len extra tx wd bal rv C eq_refl eq_refl eq_refl eq_refl E0 E1 E2 E3 Body) end.
Qed.
End Qz80f.

Module Qz810.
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
Fixpoint store_payload_offsets off(keys:list string)(tail:prog 64):prog 64:=
match keys with []=>tail|k::ks=>Seq(panLang.Store(scratch_field off)(loc k))(store_payload_offsets(off+8)ks tail) end.
Fixpoint scratch_values(mem:word 64->word_lab 64)(scratch:word 64)(off:N)(values:list(word 64)):Prop:=
match values with []=>True|x::xs=>mem(scratch+n2w off)%w=panSem.Word x /\scratch_values mem scratch(off+8)xs end.
Lemma store_payload_offsets_sound {F} keys:forall off tail (s t:state 64 F) scratch (v:string->word 64) ret,
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
(forall k,In k keys ->has_word s(strlit k)(v k)) ->
w2n scratch+off+8*N.of_nat(List.length keys)<dimword 64 ->
evaluate(store_payload_offsets off keys tail,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s /\globals u=globals s /\scratch_values(memory u)scratch off(map v keys) /\
(forall a,w2n a<w2n scratch+off ->memory u a=memory s a) /\
(forall root start,reached root start (store_payload_offsets off keys tail)s ->reached root start tail u) /\
evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
induction keys as[|k ks IH];intros off tail s t scratch v ret G L Fit E.
- exists s;repeat split;auto.
- destruct(return_after_store _ _ _ _ _ _ E) as(b & Put & Run).
destruct(stored_word s b _ (loc k) _ (v k) (scratch_field_address s scratch off G)(L k (or_introl eq_refl)) Put) as(_ & W & Other).
destruct(store_keeps_bindings _ _ _ _ Put) as(Loc & Gl).
cbn [List.length] in Fit;rewrite Nat2N.inj_succ in Fit.
destruct(IH(off+8)tail b t scratch v ret ltac:(rewrite Gl;exact G) ltac:(intros key K;unfold has_word;rewrite Loc;apply L;right;exact K) ltac:(lia) Run)
as(u & Lu & Gu & Fields & Prev & Site & Body).
assert(Addr:w2n(scratch+n2w off)%w=w2n scratch+off) by(apply frame_slot_offset;lia).
exists u;split;[congruence|];split;[congruence|];split;[split;[rewrite Prev by lia;exact W|exact Fields]|].
split;[intros a B;rewrite Prev by lia;apply Other;intro Eq;apply(f_equal w2n) in Eq;lia|].
split;[intros root start At;apply Site;eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Put)]|exact Body].
Qed.
Definition payload_offset_names:=["o_extra";"o_txs";"o_wd";"o_bal"].
Definition payload_offset_stage:=match after_raw_install with Seq _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ q))))=>q|_=>panLang.Skip end.
Definition payload_checked_tail:=match payload_offset_stage with Seq _ (Seq _ (Seq _ (Seq _ (Seq _ q))))=>q|_=>panLang.Skip end.
Example installed_offset_writes:payload_offset_stage=store_payload_offsets 0 payload_offset_names(Seq payload_offsets_call payload_checked_tail).
Proof. reflexivity. Qed.
End Qz810.

Module Qz811.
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
Import Qz769 Qzd Qz7e5 Qz766 Qz3d Qz8c Qz1a2 Qz763 Qz37f Qz75f.
Lemma request_offsets_lookup(scratch len:word 64)pc ls rt:
lookup_code guest_table(strlit "ssz_check_offsets")[ValWord scratch;ValWord(n2w 3);ValWord(n2w 44);ValWord len]=Some(pc,(ls,rt)) ->
pc=offsets /\ls=(FEMPTY |+ (strlit "offs",ValWord scratch) |+ (strlit "n",ValWord(n2w 3)) |+ (strlit "fixed",ValWord(n2w 44)) |+ (strlit "len",ValWord len)).
Proof. assert(Fn:FLOOKUP guest_table(strlit "ssz_check_offsets")=Some([(strlit "offs",One);(strlit "n",One);(strlit "fixed",One);(strlit "len",One)],(offsets,One))) by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros [= <- <- <-];auto|discriminate]. Qed.
Lemma request_interval_order {F}(s t:state 64 F) scratch lo vh rq len:
code s=guest_table ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->has_word s(strlit "nlen")len ->
memory s(scratch+n2w 0)%w=panSem.Word lo ->memory s(scratch+n2w 8)%w=panSem.Word vh ->memory s(scratch+n2w 16)%w=panSem.Word rq ->
evaluate(check_request_offsets,s)=(None,t) ->w2n lo<=w2n vh /\w2n vh<=w2n rq /\w2n rq<=w2n len.
Proof.
intros C G L E0 E1 E2 E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & val & z & Args & Look & Body & _).
cbn [extra.OPT_MMAP loc eval] in Args;rewrite L,G in Args;injection Args as <-.
rewrite C in Look;destruct(request_offsets_lookup _ _ _ _ _ Look) as[-> ->].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en) in * end.
pose proof(installed_ssz_offset_order entry z scratch (n2w 44) len 3 0 val C eq_refl eq_refl eq_refl eq_refl ltac:(lia) ltac:(lia) Body) as(a & b & A & B & H).
pose proof(installed_ssz_offset_order entry z scratch (n2w 44) len 3 1 val C eq_refl eq_refl eq_refl eq_refl ltac:(lia) ltac:(lia) Body) as(c & d & C1 & D & I).
destruct(installed_ssz_offset_range entry z scratch (n2w 44) len 3 2 val C eq_refl eq_refl eq_refl eq_refl ltac:(lia) ltac:(lia) Body) as(e & J & End).
change(memory s(scratch+n2w 0)%w=panSem.Word a) in A;change(memory s(scratch+n2w 8)%w=panSem.Word b) in B;
change(memory s(scratch+n2w 8)%w=panSem.Word c) in C1;change(memory s(scratch+n2w 16)%w=panSem.Word d) in D;change(memory s(scratch+n2w 16)%w=panSem.Word e) in J.
rewrite E0 in A;rewrite E1 in B,C1;rewrite E2 in D,J;injection A as <-;injection B as <-;injection C1 as <-;injection D as <-;injection J as <-;lia.
Qed.
End Qz811.

Module Qz812.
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
Import Qz810 Qz811 Qz769 Qz768 Qz2a0 Qz123 Qz464 Qz51 Qz2ff Qz8c.
Definition new_request_offsets:=["o_pl";"o_vh";"o_rq"].
Lemma request_offset_instructions:payload_offsets_site=store_payload_offsets 0 new_request_offsets (Seq check_request_offsets input_payload_binding).
Proof. reflexivity. Qed.
Theorem checked_request_binding {F}(start s t:state 64 F) scratch lo vh rq len ret:
mapped start ->reached Qz1d.entry_call start payload_offsets_site s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+24<dimword 64 ->
has_word s(strlit "o_pl")lo ->has_word s(strlit "o_vh")vh ->has_word s(strlit "o_rq")rq ->has_word s(strlit "nlen")len ->
evaluate(payload_offsets_site,s)=(Some(panSem.Return ret),t) ->
exists b,reached Qz1d.entry_call start input_payload_binding b /\evaluate(input_payload_binding,b)=(Some(panSem.Return ret),t) /\
locals b=locals s /\globals b=globals s /\w2n lo<=w2n vh /\w2n vh<=w2n rq /\w2n rq<=w2n len.
Proof.
intros M Site Sc Fit Lo Vh Rq Len E;rewrite request_offset_instructions in E,Site.
set(v:=fun k:string=>if bool_decide(k="o_pl") then lo else if bool_decide(k="o_vh") then vh else rq).
assert(V:forall k,In k new_request_offsets ->has_word s(strlit k)(v k)) by(intros k [<-|[<-|[<-|[]]]];[exact Lo|exact Vh|exact Rq]).
destruct(store_payload_offsets_sound new_request_offsets 0 _ s t scratch v ret Sc V ltac:(change(w2n scratch+0+8*3<dimword 64);lia) E)
as(c & Lc & Gc & (E0 & E1 & E2 & _) & _ & Path & Run).
destruct(returning_sequence check_request_offsets input_payload_binding _ _ _ eq_refl Run) as(b & Check & Body).
pose proof(Path _ _ Site) as Rc;pose proof(proj1(path_mapped _ _ _ _ M Rc)) as C.
assert(R:reached Qz1d.entry_call start input_payload_binding b) by(eapply reached_child;[exact Rc|exact(seq_right_run _ _ _ _ Check)]).
destruct(request_interval_order c b scratch lo vh rq len C ltac:(rewrite Gc;exact Sc) ltac:(unfold has_word;rewrite Lc;exact Len) E0 E1 E2 Check) as(A & B & D).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) check_request_offsets eq_refl c b _ C Check) as Clean.
assert(Lb:locals b=locals c) by(destruct(ordinary_call_exit _ _ _ _ _ Check Logic.I) as(? & ? & ? & ? & ? & ? & _ & _ & _ & _ & ->);reflexivity).
exists b;split;[exact R|];split;[exact Body|];split;[congruence|];split;[exact(eq_trans(f_equal snd Clean)Gc)|auto].
Qed.
End Qz812.

Module Qz813.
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
Import Qz60 Qz76f.
Import Qz794 Qz82 Qz81 Qz7f Qz48 Qz4c.
Import GasLimit.
Import alignment.

Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import Qz796 Qz22 Qza Qz230.
Import Qz797 Qz795 Qze8 Qz7af Qz7b0 Qz812 Qz4d Qz4b Qz2ff.
Definition request_decoder_view input (start final:state 64 HostMemory) base scratch:=
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in let pl:=heap_next si(n2w 96) in let np:=(base+n2w 18)%w in
exists b z n ret,reached Qz1d.entry_call start request_payload_declarations b /\
evaluate(request_payload_declarations,b)=(Some(panSem.Return ret),z) /\memory final=memory z /\
has_word b(strlit "np")np /\has_word b(strlit "nlen")n /\has_word b(strlit "si")si /\
FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch) /\heap_ptr_at b pl /\
w2n np+w2n n<=w2n si /\w2n scratch+32<=w2n np /\w2n si+96<=w2n pl /\w2n pl<=w2n heap_limit /\
input_window b np input 18 (w2n n).
Theorem decoded_request_view input (start final:state 64 HostMemory) base scratch:
mapped start ->stateless_input_bytes input start final base scratch ->payload_start input=62 /\request_decoder_view input start final base scratch.

Proof.
intros M (en & last & ret & Visit & Ev & Mem & P & Len & Sc & Hp & Bytes & Low & Room & Cap & Size).
set(si:=heap_next base(n2w(LENGTH input)+n2w 8)%w) in *.
set(n:=n2w(LENGTH input):word 64) in *;change(guest_input_length input) with (w2n n) in *.
change(w2n si<=2952790016) in Cap.
set(stop:=(base+n)%w).
assert(End:w2n stop=w2n base+w2n n) by(unfold stop;rewrite <- (n2w_w2n n) at 1;apply frame_slot_offset;change(w2n base+w2n n<18446744073709551616);lia).
assert(Small:w2n scratch+16<dimword 64) by(change(w2n scratch+16<18446744073709551616);lia).
destruct(checked_outer_input input start en last scratch base n stop ret M Visit Sc ltac:(lia) P Len ltac:(lia) Bytes Ev)
as(First & outer & R1 & E1 & G1 & P1 & N1 & Fit1 & Cells1).
destruct(outer_allocation_data start outer last scratch (base+n2w 2)%w (n-n2w 2)%w si stop ret M R1
ltac:(rewrite G1;exact Sc) ltac:(unfold heap_ptr_at in *;rewrite G1;exact Hp) P1 N1 ltac:(lia) Cap Fit1 E1)
as(alloc & done1 & wit & R2 & E2 & M1 & G2 & P2 & O & W & Fit2 & Cells2).
destruct(allocated_request_words start alloc done1 scratch (base+n2w 2)%w wit si ret M R2
ltac:(rewrite G2,G1;exact Sc) ltac:(unfold heap_ptr_at in *;rewrite G2,G1;exact Hp) P2 O W ltac:(lia) Cap E2)
as(b & done2 & R3 & E3 & M2 & G3 & SiRoom & Hi & Si & Np & Nlen & Min & Cells3).
rewrite <-WORD_ADD_ASSOC,word_add_n2w in Fit2,Np;change(2+16) with 18 in Fit2,Np.
assert(Start:w2n(base+n2w 18)%w=w2n base+18) by(apply frame_slot_offset;change(w2n base+18<18446744073709551616);lia).
assert(Window:input_window b (base+n2w 18)%w input (request_start input) (w2n(wit-n2w 16)%w)).
{ intros j J;rewrite First,<-WORD_ADD_ASSOC,word_add_n2w.
pose proof(Bytes (18+j) ltac:(lia)) as Original.
assert(A:w2n(base+n2w(18+j))%w=w2n base+(18+j)) by(apply frame_slot_offset;change(w2n base+(18+j)<18446744073709551616);lia).
assert(B:w2n(byte_align(base+n2w(18+j))%w)<=w2n base+18+j /\w2n base+18+j<w2n(byte_align(base+n2w(18+j))%w)+8).
{ unfold byte_align;rewrite w2n_align,A;change((w2n base+(18+j))/8*8<=w2n base+18+j /\w2n base+18+j<(w2n base+(18+j))/8*8+8);lia. }
assert(S8:w2n(scratch+n2w 8)%w=w2n scratch+8) by(apply frame_slot_offset;lia).
assert(Dom:memaddrs b=memaddrs en) by(exact(eq_trans(proj2(path_mapped _ _ _ _ M R3))(eq_sym(proj2(path_mapped _ _ _ _ M Visit))))).
assert(BE:be b=be en) by(exact(eq_trans(reached_byte_order _ _ _ _ R3)(eq_sym(reached_byte_order _ _ _ _ Visit)))).
unfold mem_load_byte;rewrite Cells3,Cells2,Cells1,Dom,BE by (try lia;intro Eq;apply(f_equal w2n) in Eq;lia);exact Original. }
pose proof(checked_payload_start input start b done2 scratch (base+n2w 18)%w (wit-n2w 16)%w stop ret M R3
ltac:(rewrite G3,FLOOKUP_UPDATE,G2,G1;exact Sc) Np Nlen Small Fit2 ltac:(intros j J;apply Window;lia) E3) as Payload.
split;[rewrite Payload,First;reflexivity|].
exists b,done2,(wit-n2w 16)%w,ret;cbn zeta;fold n si;split;[exact R3|];split;[exact E3|].
split;[exact(eq_trans Mem (eq_trans(f_equal fst M1)(f_equal fst M2)))|].
split;[exact Np|];split;[exact Nlen|];split;[exact Si|];split;[rewrite G3,FLOOKUP_UPDATE,G2,G1;exact Sc|].
split;[unfold heap_ptr_at;rewrite G3,FLOOKUP_UPDATE;reflexivity|];split;[lia|];split;[lia|];split;[exact SiRoom|];split;[exact Hi|rewrite First in Window;exact Window].
Qed.
Theorem decoded_payload_coordinate input (start final:state 64 HostMemory) base scratch:
mapped start ->stateless_input_bytes input start final base scratch ->payload_start input=62.
Proof. intros M View;exact(proj1(decoded_request_view input start final base scratch M View)). Qed.
Local Opaque guestAst evaluate_decls stateless_input_bytes.
Theorem installed_payload_start input ctxt s0 k s t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call(set_clock k s0)input_call s ->evaluate(input_call,s)=(None,t) ->
payload_start input=62.
Proof.
intros D At Run;destruct(installed_decoder_bytes input ctxt s0 k s t D At Run) as(base & scratch & _ & Bytes).
assert(M:mapped(set_clock k s0)) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
exact(decoded_payload_coordinate input (set_clock k s0) t base scratch M Bytes).
Qed.
End Qz813.

Module Qz814.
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
Import Qz76f Qz770 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78f Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz74c.
Import Qz792 Qz797 Qz796 Qz82 Qz7ad Qz236 Qz799 Qze8.
Definition attempt_mark(p:prog 64):=match p with
|Dec k _ _ (Seq panLang.Skip(DecCall _ _ f _ _))=>bool_decide(k=strlit "pl") && bool_decide(f=strlit "validate_headers")
|_=>false end.
Example attempt_mark_body:attempt_mark(function_body guestFn_run_attempt)=true.
Proof. reflexivity. Qed.
Example attempt_excluded_callers:forallb(excluded_entry attempt_mark outside_array_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition attempt_crosses_decoder (q:prog 64):=forall F root(start s u:state 64 F) p,
mapped start ->reached root start q s ->reached q s p u ->attempt_mark p=true ->
exists d c,reached root start input_call d /\evaluate(input_call,d)=(None,c) /\reached after_decode c p u.
Lemma attempt_crosses_sequence a b:excludes_site attempt_mark outside_array_callers a=true ->
attempt_crosses_decoder b ->attempt_crosses_decoder(Seq a b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ attempt_excluded_callers _ _ _ _ (proj1(path_mapped _ _ _ _ M At)) X Tail);congruence.
- exact(T F root start _ u p M (reached_child _ _ _ _ _ _ At Edge) Tail Mark).
Qed.
Lemma attempt_crosses_declaration k sh e b:attempt_mark(Dec k sh e b)=false ->attempt_crosses_decoder b ->attempt_crosses_decoder(Dec k sh e b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst;exact(T F root start _ u p M (reached_child _ _ _ _ _ _ At Edge) Tail Mark).
Qed.
Lemma attempt_crosses_allocation k sh args b:attempt_mark(DecCall k sh(strlit "alloc")args b)=false ->
attempt_crosses_decoder b ->attempt_crosses_decoder(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At)) as C.
match goal with En:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ attempt_excluded_callers _ _ _ _ _ _ C En eq_refl) as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(excluded_reach _ _ attempt_excluded_callers q en p u C No Tail);congruence end.
- exact(T F root start _ u p M (reached_child _ _ _ _ _ _ At Edge) Tail Mark).
Qed.
Lemma attempt_crosses_input:attempt_crosses_decoder(Seq input_call after_decode).
Proof.
intros F root start s u p M At Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ attempt_excluded_callers input_call _ p u (proj1(path_mapped _ _ _ _ M At)) eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;eassumption.
Qed.
Theorem main_attempt_crosses_decoder:attempt_crosses_decoder(function_body guestFn_main).
Proof. repeat first[exact attempt_crosses_input|apply attempt_crosses_sequence;[reflexivity|]|apply attempt_crosses_allocation;[reflexivity|]|apply attempt_crosses_declaration;[reflexivity|]]. Qed.
Import Qz813 Qz81.
Definition request_admitted input:= (request_start input =? 18) && (payload_start input =? 62) && (guest_input_length input <=? 134217712).
Theorem installed_attempt_admitted input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call(set_clock k s0)(function_body guestFn_run_attempt) u ->request_admitted input=true.
Proof.
intros D Path;set(start:=set_clock k s0) in *.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Site:reached Qz1d.entry_call start q en) by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
destruct(main_attempt_crosses_decoder HostMemory _ start _ u _ M Site Tail attempt_mark_body) as(d & c & At & Run & Suffix).
unfold request_admitted;apply andb_true_iff;split.
- apply andb_true_iff;split;apply N.eqb_eq;[exact(installed_request_start input ctxt s0 k d c D At Run)|exact(installed_payload_start input ctxt s0 k d c D At Run)].
- apply N.leb_le;exact(installed_copy_limit input ctxt s0 k d c D At Run).
Qed.
Import Qz1df.
End Qz814.

Module Qz815.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qz7 Qz1 Qz3 Qz7d Qzfe Qzd2 Qzc Qz17 Qz5 Qzb Qzce Qz107 Qz14b Qzd4 Qz7b Qz9 Qza Qz14d Qz2 Qz7c Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz1cb Qz1cc Qzcf Qz1ca Qzd3 Qz173 Qz14c Qz170 Qzbc.
Import Qz7e Qz1cd Qz1ce Qz1d6.
Import ffi.
Import GasLimit HostMemory.
Import Challenge NatE SubmissionModel Observations.
Import Submission.
Import targetSem.
Import Qz1d9 Qz1da Qz1db Qz22f Qz1df Qz1de Qz1d Qz22 Qzf9 Qze9.
Import Qz230 Qz236.
Import Qz237 Qz7ad.
Definition capped_phase_score si ph eb:=installed_attempt_score(capped_fixed_work+si+ph+eb).
End Qz815.

Module Qz816.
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
Import Qz5 Qz3 Qz1 Qz13 Qz3f Qz60 Qz58 Qz1b Qz4c Qza4 Qza3 Qz131 Qzd7 Qz46 Qz49 Qz8c Qz5b Qz4b.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz3a9 Qz2e Qz2f Qz7b Qzc Qz10 Qz7d Qzce Qzd5 Qzbc Qzd2 Qz7c Qzd0 Qzd4 Qz2 Qz31 Qz6 Qz8e Qz17 Qzcf Qz107.
Import Qz3aa Qzfe Qz106 Qz11.
Import Qz3ab.
Local Opaque guest_table.
Lemma word_payload_price {F} (s:state 64 F) n:mapped s ->has_word s(strlit "ll")(n2w n) ->n<=8 ->
work_at s word_payload (1+(5+(1+((6+161)+4)))).
Proof.
intros M Len Small;apply(seq_after_work s word_prefix (Seq word_write word_result) 5 _).
- intros r t k;exact(@normal_quote_sound F no_prices empty_prices_sound word_prefix 5 eq_refl s r t k M).
- intros u E;assert(Mu:mapped u) by exact(mapped_preserved _ _ _ _ E M).
apply(sequence_work_at word_write word_result _ 4 u Mu);[|exact(@normal_quote_sound F no_prices empty_prices_sound word_result 4 eq_refl)].
apply(word_writer_site u n Mu);[pose proof(counter_effect_sound (strlit "ll") word_prefix 0 eq_refl s (n2w n) Len) as X;rewrite E in X;cbn [effect_post] in X;rewrite(proj1 WORD_ADD_0) in X;exact X|exact Small].
Qed.
Definition word_long_price:=2+(113+(1+(5+(1+((6+161)+4))))).
Lemma word_long_budget {F}:@fine_budget F statement_steps word_long word_long_price.
Proof.
intros s r t k M;apply(scoped_cost s (strlit "ll") One (strlit "rlp_be_len") [Var Local(strlit "w")] word_payload 113 _ M).
intros vs pc ls sh Args Look entry;cbn [OPT_MMAP] in Args;destruct(eval s (Var Local(strlit "w"))) as [arg|] in Args;[injection Args as <-|discriminate Args].
assert(D:FLOOKUP guest_table(strlit "rlp_be_len")=Some([(strlit "v",One)],(function_body guestFn_rlp_be_len,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look.
destruct(_ && _)%bool eqn:Accept in Look;[injection Look as <- L <-|discriminate Look].
apply Bool.andb_true_iff in Accept as [_ Types];apply bool_decide_spec in Types;inversion Types as [|? ? ? ? Shape Tail];subst.
destruct arg as [[w]| |];try discriminate Shape.
split;[intros o u j;exact(@length_price F entry o u j M)|intros ret u Run].
assert(V:has_word entry(strlit "v")w) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(rlp_be_length_result entry u w ret V Run) as (len & -> & Small).
apply(word_payload_price _ len);[exact(mapped_preserved _ entry _ _ Run M)| |exact Small].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Definition word_encoder_price:=1+(10+(1+(10+word_long_price))).
Theorem word_encoder_budget {F}:@fine_budget F statement_steps word_encoder word_encoder_price.
Proof.
intros s r t k M;apply(sequence_work_at (fst word_guards) (Seq(snd word_guards)word_long) 10 _ s M).
- intros o u j;exact(@normal_quote_sound F no_prices empty_prices_sound (fst word_guards) 10 eq_refl s o u j M).
- intros u o z j Mu;apply(sequence_work_at (snd word_guards) word_long 10 _ u Mu);[|apply word_long_budget].
intros res fin cost;exact(@normal_quote_sound F no_prices empty_prices_sound (snd word_guards) 10 eq_refl u res fin cost Mu).
Qed.
End Qz816.

Module Qz817.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qz7 Qz1 Qz3 Qz7d Qzfe Qzd2 Qzc Qz17 Qz5 Qzb Qzce Qz107 Qz14b Qzd4 Qz7b Qz9 Qza Qz14d Qz2 Qz7c Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz1cb Qz1cc Qz1ca Qzd3 Qz173 Qz14c Qz170 Qzbc.
Import Qz1ce.
Import Qz1d8 Qz1f Qzcf Qz23 Qz1e.
Import list.

Import Qz1d9 Qz30 Qz58 Qz1ce Qz7e.
Import Qz236 Qz23b Qzbe.
Import Qz23c Qz816 Qz3ab.
Definition sized_trie_prices (update digest:N) f:=
if bool_decide(f=strlit "rlp_encode_word") then Some word_encoder_price else trie_prices_at update digest f.
Lemma sized_trie_prices_valid {F} root (s:state 64 F) update digest:
reached_budget root s (function_body guestFn_mpt_set) update ->
reached_budget root s (function_body guestFn_mpt_root) digest ->reached_env root s(sized_trie_prices update digest).
Proof.
intros U R f ps p sh n D;unfold sized_trie_prices;destruct(bool_decide(f=strlit "rlp_encode_word")) eqn:K.
- apply bool_decide_spec in K;subst f;intros [= <-].
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(word_encoder,One))) by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _ <- _;apply everywhere_reached,word_encoder_budget.
- exact(trie_reached_prices _ _ _ _ U R f ps p sh n D).
Qed.
Definition sized_trie_work update digest:=7776239615+1944059872*(340+update)+digest.
Definition sized_trie_quote update digest row:=normal_quote_using (trie_extra row) (sized_trie_prices update digest) (function_body guestFn_build_mpt_indexed).
Ltac reduce_sized_trie_calls update digest:=
change (sized_trie_prices update digest (strlit "heap_mark")) with (Some 2);
change (sized_trie_prices update digest (strlit "heap_release")) with (Some 5);
change (sized_trie_prices update digest (strlit "rlp_encode_word")) with (Some 315);
change (sized_trie_prices update digest (strlit "mpt_new")) with (Some 100);
change (sized_trie_prices update digest (strlit "mpt_set")) with (Some update);
change (sized_trie_prices update digest (strlit "mpt_root")) with (Some digest).
Lemma sized_trie_row_reflects update digest:normal_quote (sized_trie_prices update digest) trie_row=Some (340+update).
Proof.
unfold trie_row,trie_row_parts,function_body,normal_quote;cbn [guestFn_build_mpt_indexed body snd normal_quote_using].
reduce_sized_trie_calls update digest;cbn [prefix_grade sum_grades both_cost option_map].
f_equal;repeat match goal with |-context[statement_steps ?p]=>let n:=eval vm_compute in (statement_steps p) in change (statement_steps p) with n end;lia.
Qed.
Lemma sized_trie_quote_reflects update digest:sized_trie_quote update digest (340+update)=Some(sized_trie_work update digest).
Proof.
unfold sized_trie_quote,function_body;cbn [guestFn_build_mpt_indexed body normal_quote_using].
reduce_sized_trie_calls update digest;cbn [trie_extra prefix_grade sum_grades both_cost option_map].
f_equal;repeat match goal with |-context[statement_steps ?p]=>let n:=eval vm_compute in (statement_steps p) in change (statement_steps p) with n end;
rewrite trie_window_checked;unfold sized_trie_work;lia.
Qed.
End Qz817.

Module Qz818.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qz7 Qz1 Qz3 Qz7d Qzfe Qzd2 Qzc Qz17 Qz5 Qzb Qzce Qz107 Qz14b Qzd4 Qz7b Qz9 Qza Qz14d Qz2 Qz7c Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz1cb Qz1cc Qz1ca Qzd3 Qz173 Qz14c Qz170 Qzbc.
Import Qz1ce.
Import Qz1d8 Qz1f Qzcf Qz23 Qz1e.
Import list.

Import Qz1d9 Qz30 Qz58 Qz1ce Qz7e.
Import Qz236 Qz23b Qzbe.
Import Qz23c Qz816 Qz3ab.
Import Qz817.
Lemma indexed_loop_from_row {F} root (start:state 64 F) b:
reached_budget root start trie_row b ->
reached_loops root start (trie_extra b)(function_body guestFn_build_mpt_indexed).
Proof.
intro Row;unfold function_body;cbn [guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold trie_extra in H;injection H as <-;exact(trie_rows_budget root start b Row).
Qed.
Local Opaque trie_row sized_trie_prices trie_extra trie_trip_limit guestFn_build_mpt_indexed.
Theorem sized_indexed_trie_budget {F} root (start:state 64 F) update digest:
reached_budget root start (function_body guestFn_mpt_set) update ->
reached_budget root start (function_body guestFn_mpt_root) digest ->
reached_budget root start (function_body guestFn_build_mpt_indexed)(sized_trie_work update digest).
Proof.
intros U R;pose proof(sized_trie_prices_valid _ _ _ _ U R) as Env.
apply(reached_quote_with_loops root start (trie_extra(340+update))(sized_trie_prices update digest) Env);
[apply indexed_loop_from_row;exact(reached_quote_sound root start _ _ Env trie_row _ (default_loops _) (sized_trie_row_reflects update digest))|exact(sized_trie_quote_reflects update digest)].
Qed.
End Qz818.

Module Qz819.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qz7 Qz1 Qz3 Qz7d Qzfe Qzd2 Qzc Qz17 Qz5 Qzb Qzce Qz107 Qz14b Qzd4 Qz7b Qz9 Qza Qz14d Qz2 Qz7c Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz1cb Qz1cc Qz1ca Qzd3 Qz173 Qz14c Qz170 Qzbc.
Import Qz1ce.
Import Qz1d8 Qz1f Qzcf Qz23 Qz1e.
Import list.

Import Qz1d9 Qz30 Qz58 Qz1ce Qz7e.
Import Qz236 Qz23b Qzbe.
Import Qz23c Qz8d Qz34 Qz72.
Import Qz23e.
Lemma header_budget_from_indexed_trie {F} root (start:state 64 F) trie:
reached_budget root start (function_body guestFn_build_mpt_indexed) trie ->
reached_budget root start (function_body guestFn_payload_header) (header_fixed_work+2*trie).
Proof.
intro Indexed.
refine(reached_quote_sound root start withdrawal_loop (header_env trie) _ _ _ (withdrawal_checks _) (header_reflects trie)).
intros f ps p sh n D;unfold header_env;destruct(bool_decide(f=strlit "build_mpt_indexed")) eqn:C.
{ apply bool_decide_spec in C;subst;intros [= <-].
assert(L:FLOOKUP guest_table(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_build_mpt_indexed,One))) by(vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;exact Indexed. }
intros Q;apply everywhere_reached;exact(@payload_fixed_sound F f ps p sh n D Q).
Qed.
End Qz819.

Module Qz81a.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qze9 Qz1d Qz3 Qz17 Qz5f Qz7e Qzf9 Qz230 Qz237 Qz23a Qz23e Qz23c.
Open Scope N_scope.
Import Qz814 Qz82 Qz81.
Import Qz43a Qz815 Qz7ad Qze8 Qz6ed Qz22f Qz1df Qz1db.
Import Qz22 Qz817 Qz818 Qz819.
Definition capped_header_block_score update digest block :=
capped_phase_score init_segment_work (header_fixed_work+2*sized_trie_work update digest) block.






Local Opaque header_fixed_work trie_fine_work sized_trie_work init_segment_work capped_fixed_work.
End Qz81a.

Module Qz81b.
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
Import Qz358 Qz12 Qz4c Qz46 Qz3e.
Import SourceSemantics Parameters.
Import lemmas.

Import Qz19f Qz2a0 Qz79c Qz4d.
Definition scratch_header_written key(p:prog 64):=match p with
| Seq(Store _ _)(Seq(Store _ _)(Seq(Store a (panLang.Const _)) _))=>
match fixed_offset key a with Some off=>off=?16|None=>false end|_=>false end.
Lemma mapped_scratch_header {F} key prog (s t:state 64 F) q:scratch_header_written key prog=true ->
has_word s key q ->mapped s ->evaluate(prog,s)=(None,t) ->w2n q<33806089704.
Proof.
destruct prog;try discriminate;destruct prog1;try discriminate;destruct prog2;try discriminate;
destruct prog2_1;try discriminate;destruct prog2_2;try discriminate;destruct prog2_2_1;try discriminate;
match goal with |-scratch_header_written _ (Seq _ (Seq _ (Seq(Store ?a ?v) _)))=_ ->_=>destruct v;try discriminate;
cbn [scratch_header_written];destruct(fixed_offset key a) as[off|] eqn:Off;[|discriminate] end.
intros Eq Base M E;apply N.eqb_eq in Eq;subst off.
destruct(sequence_normal _ _ _ _ E) as(u & S0 & R0);destruct(sequence_normal _ _ _ _ R0) as(v & S1 & R1);
destruct(sequence_normal _ _ _ _ R1) as(z & S2 & R2).
assert(B:has_word v key q) by(unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ S1)),(proj1(store_keeps_bindings _ _ _ _ S0));exact Base).
lazymatch type of S2 with evaluate(Store ?a (panLang.Const ?c),v)=_=>pose proof(proj1(stored_word v z a (panLang.Const c) _ c (fixed_address _ _ _ _ _ Off B) eq_refl S2)) as Inside end.
assert(Mv:mapped v) by exact(mapped_preserved _ _ _ _ S1 (mapped_preserved _ _ _ _ S0 M)).
rewrite(proj2 Mv) in Inside;destruct(ordinary_cell _ Inside) as [Lo Hi].
change(2701131776<=w2n(q+n2w 16)%w) in Lo;change(w2n(q+n2w 16)%w+8<=33806089704) in Hi.
unfold word_add in Lo,Hi;rewrite !w2n_n2w in Lo,Hi;change (dimword 64) with 18446744073709551616 in *.
change (16 mod 18446744073709551616) with 16 in *;pose proof(w2n_lt q) as Bound;change(dimword 64) with 18446744073709551616 in Bound.
destruct(N.lt_ge_cases (w2n q+16) 18446744073709551616) as [Small|Big];[rewrite N.mod_small in Hi by lia;lia|].
replace(w2n q+16) with ((w2n q+16-18446744073709551616)+1*18446744073709551616) in Lo by lia.
rewrite N.Div0.mod_add in Lo;rewrite N.mod_small in Lo by lia;lia.
Qed.
End Qz81b.

Module Qz81c.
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
Import Qz358 Qz12 Qz4c Qz46 Qz3e.
Import SourceSemantics Parameters.
Import lemmas.

Import Qz19f Qz2a0 Qz79c Qz4d.
Import Qz81b Qz93.
Definition mapped_scratch_limit:=4225761215.
Lemma normal_scratch_frame_cap {F} allow key sh args q (s t:state 64 F):
@global_env F allow ->scratch_args args=true ->scratch_header_written key q=true ->
globals_check allow q=true ->mapped s ->evaluate(DecCall key sh(strlit "scratch_alloc")args q,s)=(None,t) ->
scratch_credit(globals t)<mapped_scratch_limit.
Proof.
intros Env Size Check Keep M E.
destruct(normal_bind _ _ _ _ _ _ _ E) as(vs & b & ls & rt & v & z & u & Args & L & Alloc & Run & ->).
destruct(scratch_args_sound _ _ _ Size Args) as(bytes & -> & W);rewrite(proj1 M) in L.
destruct(unary_entry_value _ _ _ _ _ _ _ _ scratch_lookup_sized L) as(w & [= <-] & Arg & ->).
destruct(scratch_sized_return bytes (set_locals ls(dec_clock s)) z v (proj1 M) Arg Alloc) as(p & low & P & Low & Above & _ & -> & _ & G).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Me:mapped entry) by exact(mapped_preserved _ _ _ _ Alloc M).
assert(B:has_word entry key(scratch_base bytes p)) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
pose proof(mapped_scratch_header key q entry u _ Check B Me Run) as Fits.
change(scratch_credit(globals u)<mapped_scratch_limit);rewrite(globals_check_sound _ Env _ Keep _ _ _ (proj1 Me) Run).
change(scratch_credit(globals z)<mapped_scratch_limit).
unfold scratch_credit,mapped_scratch_limit;rewrite G,!FLOOKUP_UPDATE.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low)) in Low.
change ((match FLOOKUP(globals s)(strlit "frame_mem_ptr") with |Some(Val(Word f))=>if w2n f<=?w2n(scratch_base bytes p) then 1+(w2n(scratch_base bytes p)-w2n f)/8 else 2+dimword 64/8 |_=>2+dimword 64/8 end)<4225761215). rewrite Low;cbn [ValWord].
destruct(N.leb_spec (w2n low)(w2n(scratch_base bytes p)));lia.
Qed.
End Qz81c.

Module Qz81d.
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
Import Qz358 Qz12 Qz4c Qz46 Qz3e.
Import SourceSemantics Parameters.
Import lemmas.

Import Qz19f Qz2a0 Qz79c Qz4d.
Import Qz81b Qz93.
Import Qz1b Qz81c Qzba Qz96 Qz17.
Fixpoint capped_after_reset allow key (p:prog 64) := match p with
| Seq a b=>Qz3e.framed key a && capped_after_reset allow key b
| If _ a b=>capped_after_reset allow key a && capped_after_reset allow key b
| Dec name _ _ b=>bool_decide(name<>key) && capped_after_reset allow key b
| DecCall name _ f args b=>if bool_decide(f=strlit "scratch_alloc") then
scratch_args args && scratch_header_written name b && globals_check allow b
else bool_decide(name<>key) && capped_after_reset allow key b
| _=>Qz3e.framed key p end.
Lemma capped_after_reset_sound {F} allow key:@global_env F allow ->forall p,capped_after_reset allow key p=true ->
forall (s t:state 64 F),mapped s ->inactive key s ->evaluate(p,s)=(None,t) ->
inactive key t \/scratch_credit(globals t)<mapped_scratch_limit.
Proof.
intros Env p;induction p;cbn [capped_after_reset];
try solve[intros C s t M I E;left;unfold inactive,has_word;rewrite(framed_sound key _ C s t None E Logic.I);exact I].
- intros C st t M I E;apply Bool.andb_true_iff in C as[D C];apply bool_decide_spec in D.
destruct(normal_decl _ _ _ _ _ _ E) as(v & u & _ & B & ->).
destruct(IHp C (set_var m v st) u M (local_binding_inactive _ _ _ st st D I) B) as[H|H];
[left;apply leave_inactive;assumption|right;exact H].
- intros C st t M I E;apply Bool.andb_true_iff in C as[Ca Cb];destruct(seq_done _ _ _ _ E) as(u & A & B).
refine(IHp2 Cb u t (mapped_preserved _ _ _ _ A M) _ B).
unfold inactive,has_word;rewrite(framed_sound key _ Ca _ _ _ A Logic.I);exact I.
- intros C st t M I E;apply Bool.andb_true_iff in C as[Ca Cb];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct(eval st e) as [[[w]| |]|];try discriminate E;destruct(negb _);[exact(IHp1 Ca st t M I E)|exact(IHp2 Cb st t M I E)].
- intros C st t M I E;destruct(bool_decide _) eqn:Alloc.
+ apply bool_decide_spec in Alloc;subst;apply Bool.andb_true_iff in C as[B G];apply Bool.andb_true_iff in B as[Size Check].
right;eapply normal_scratch_frame_cap;eassumption.
+ apply Bool.andb_true_iff in C as[D Tail];apply bool_decide_spec in D.
destruct(normal_bind _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & v & u & z & Args & L & Run & B & ->).
lazymatch type of B with evaluate(_,?entry)=_=>destruct(IHp Tail entry z (mapped_preserved _ _ _ _ Run M) (local_binding_inactive _ _ _ st u D I) B) as[H|H] end;
[left;apply leave_inactive;assumption|right;exact H].
Qed.
Example capped_erase_tail:capped_after_reset erase_global_env (strlit "go") erase_tail=true.
Proof. vm_compute;reflexivity. Qed.
Lemma mapped_erase_step {F}(s t:state 64 F):mapped s ->evaluate(erase_step,s)=(None,t) ->
inactive(strlit "go")t \/scratch_credit(globals t)<mapped_scratch_limit.
Proof.
intros M E;rewrite erase_reset_site in E;destruct(seq_done _ _ _ _ E) as(u & Reset & Tail).
rewrite evaluate_eqn in Reset;cbn [evaluate_body eval] in Reset;destruct(is_valid_value _ _ _ _);[injection Reset as <-|discriminate Reset].
lazymatch type of Tail with evaluate(_,?st)=_=>refine(capped_after_reset_sound _ _ (@erase_globals_sound F) _ capped_erase_tail st t M _ Tail) end.
unfold inactive,has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz81d.

Module Qz81e.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import Qz10 Qz11 Qzf Qzc.
Open Scope N_scope.

Import Qzba Qz7a Qz17 Qz7b.
Import Qz78 Qz1f Qz32.

Import Classical.
Import mlstring.
Import Qz81d Qz81c Qz95 Qz94 Qz1d9 Qz304.
Definition capped_erase_rank {F}(s:state 64 F):=N.min mapped_scratch_limit(erase_credit s).
Lemma capped_erase_step {F}(s t:state 64 F)v r:mapped s ->eval s descent_guard=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->
evaluate(erase_step,dec_clock s)=(r,t) ->r<>Some TimeOut ->
match r with None|Some panSem.Continue=>capped_erase_rank t<capped_erase_rank s|_=>0<capped_erase_rank s end.
Proof.
intros M G NZ P E Good;pose proof(erase_credit_step _ _ _ _ M G NZ P E Good) as Drop.
assert(L:0<mapped_scratch_limit) by reflexivity.
destruct r as[exit|];[destruct exit|];unfold capped_erase_rank;try lia.
- exfalso;exact(no_continue_checked erase_step eq_refl _ _ E).
- destruct(mapped_erase_step(dec_clock s)t M E) as[Stop|Bound];unfold erase_credit at 1;destruct(classical_dec _) as[Off|On];try contradiction;try lia.
unfold erase_credit at 1 in Drop;destruct(classical_dec _) as[Off|Ok];try contradiction;lia.
Qed.
Theorem mapped_erase_descent_work {F}:@fine_budget F statement_steps (While descent_guard erase_step)
(4+(4+segment_price erase_step erase_step_ticks)*mapped_scratch_limit).
Proof.
intros s r t k M E NT W.
eapply N.le_trans with(m:=4+(4+segment_price erase_step erase_step_ticks)*capped_erase_rank s).
- eapply(ranked_fine_work statement_steps descent_guard erase_step (fun u j=>mapped u /\j=capped_erase_rank u) _);
[|exact(conj M eq_refl)|exact E|exact NT|exact W].
intros u j v res z (Mu & ->) G NZ C Body Good;split;[intros i I;exact(erase_fine_row (dec_clock u) _ _ _ Mu Body Good I)|].
pose proof(capped_erase_step u z v res Mu G NZ C Body Good) as R.
destruct res as[exit|];[destruct exit|];try exact R.
all:exists(capped_erase_rank z);split;[exact R|split;[exact(mapped_preserved _ _ _ _ Body Mu)|reflexivity]].
- apply N.add_le_mono_l,N.mul_le_mono_l,N.le_min_l.
Qed.
End Qz81e.

Module Qz81f.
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
Import Qz10 Qz359 Qz629 Qz628 Qz62c Qz627.
Import Qzba Qz62d Qz81e Qz81c Qz106 Qz7a8 Qzd2 Qz11 Qz62a.
Definition counted_down:=4+(4+segment_price erase_step erase_step_ticks)*mapped_scratch_limit.
Definition counted_up:=4+(4+segment_price erase_unwind unwind_step_ticks)*frame_count_limit.
Definition counted_delete_price:=Eval vm_compute in (2+(2+(2+(1+(counted_down+(1+(counted_up+2))))))).


Local Opaque segment_price.
End Qz81f.

Module Qz820.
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
Import Qz38b Qzba Qzce Qz7d Qz313 Qz263 Qz72 Qzbe Qz277 Qz77.
Import Qz1d Qz6e6 Qz726 Qz312 Qz71d.
Import Qz739.
Import Qz3ba.
Import Qz81f Qz62d Qz62a Qz2ff.
Definition counted_set_table:=fold_left add_counted_call trie_wrappers (trie_ops_table
|+ (strlit "_mpt_insert_node",fallback_entry_price) |+ (strlit "_mpt_delete_node_body",counted_delete_price)).
Definition counted_set_price:=Eval vm_compute in match normal_lookup counted_set_table(strlit "mpt_set") with Some n=>n|None=>0 end.
End Qz820.

Module Qz821.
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
Import Qz3ba.








Lemma finish_callee_decl:FLOOKUP guest_table(strlit "_node_rlp_finish")=Some
([(strlit "fr",One);(strlit "node",One)],(function_body guestFn__node_rlp_finish,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table function_body.
End Qz821.

Module Qz822.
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
Import Qz821 Qz3ba.

Local Opaque evaluate.








Definition unit_fill_iterations:=1073392291.
End Qz822.

Module Qz823.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qze9 Qz1d Qz3 Qz17 Qz5f Qz7e Qzf9 Qz230 Qz237 Qz23a Qz23e Qz23c.
Open Scope N_scope.
Import Qz814 Qz82 Qz81.
Import Qz43a Qz815 Qz7ad Qze8 Qz6ed Qz22f Qz1df Qz1db.
Import Qz22 Qz817 Qz818 Qz819.
Import Qz5 Qz81a Qz37c.
Import Qz820 Qz62d Qz62a.
Import Qz304 Qz821 Qz3ba Qz6e6 Qz7b Qz7d Qz277 Qz72 Qz7a Qz30f Qz78 Qz38b Qzc Qz263 Qzbe Qz313 Qzce Qz77.
Import Qz303 Qz1d9.
Import Qz822.
Import finite_map.
Import string.
Import mlstring.
Definition unit_fill_quote:=outer_quote trie_ops_table (loop_extra rlp_walk fill_step_ticks unit_fill_iterations) guestFn__node_rlp_fill.
Definition unit_fill_price:=Eval vm_compute in match unit_fill_quote with Some n=>n|None=>0 end.


Definition unit_root_table:=fold_left add_counted_call trie_wrappers(trie_ops_table |+ (strlit "_node_rlp_fill",unit_fill_price)).
Definition unit_root_price:=Eval vm_compute in match normal_lookup unit_root_table(strlit "mpt_root") with Some n=>n|None=>0 end.
Lemma unit_root_checked:normal_lookup unit_root_table(strlit "mpt_root")=Some unit_root_price.
Proof. vm_compute;reflexivity. Qed.


Local Opaque trie_ops_table segment_price guest_table panSem.evaluate.




Local Transparent guest_table panSem.evaluate.
End Qz823.

Module Qz824.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3c Qz60 Qz13b Qz122 Qz139 Qz13a Qz13c Qz13d.
Open Scope N_scope.
Import Ast.
Import Qz1cd Qz7e Qz14a Qz1d4 Qz149 Qzce Qzbe.
Import Qz1d6 Qz1cf Qz7b Qz10 Qzc Qz17.
Import Qz191 Qz3c Qz2fa.
Import extra.
Import Qz2fb Qz3e Qzba Qzbd.
Import Qz2fc Qz1d3 Qz14a Qz1cf Qz1d4 Qz138 Qz12e Qz108 Qz105 Qz133.
Import Qz301 Qz123 Qz52 Qz3d Qz12a Qz12f Qze2 Qz12d Qze4 Qz102 Qz64 Qz132.
Import lemmas.
Import Qz32b Qz32c.
Import Qz32d.
Import alignment.
Import Qz32e Qz330 Qz32d.
Import Qz331.
Import alignment.
Import Qz332 Qz32f Qz248 Qz300 Qz7d Qz11.
Import Qz4a8 Qz49f Qz4a7 Qz335 Qz333 Qz336 Qz329 Qz328 Qz5f Qz334.
Lemma tick_full_workspace {F} (s:state 64 F) a b qb x y tmp:
full_workspace s a b qb x y tmp ->full_workspace (dec_clock s) a b qb x y tmp.
Proof. destruct 1;constructor;assumption. Qed.
Lemma full_installed_outer_work {F} (s t:state 64 F) r k:mapped s ->installed_full_workspace s ->
evaluate(euclid_outer,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps euclid_outer s=Some k ->k<=outer_cost.
Proof.
intros M Work E Good W.
set(inv:=fun (st:state 64 F)(n:N)=>mapped st /\installed_full_workspace st /\n=1+divisor_rank st).
assert(B:k<=statement_steps euclid_outer+(statement_steps euclid_outer+pass_cost)*(1+divisor_rank s)).
{ eapply(ranked_fine_work statement_steps euclid_guard euclid_pass inv pass_cost);[|exact(conj M(conj Work eq_refl))|exact E|exact Good|exact W].
intros st n w exit u [Map [(a & b & qb & x & y & tmp & Init) ->]] G NZ C Run NT.
pose proof(tick_full_workspace _ _ _ _ _ _ _ Init) as At.
assert(A:full_pass_arrays(dec_clock st)) by (apply full_workspace_arrays;exists a,b,qb,x,y,tmp;exact At).
split;[intros h H;exact(full_array_pass_work (dec_clock st) _ _ _ Map A Run NT H)|].
destruct exit as [[]|];try lia;try solve[exfalso;exact(pass_cont_free _ _ _ Run)].
exists(1+divisor_rank u);split.
- pose proof(full_array_pass_decreases (dec_clock st) _ _ Map A Run (or_introl eq_refl)) as Drop.
assert(Same:divisor_rank(dec_clock st)=divisor_rank st).
{ unfold divisor_rank;change(locals(dec_clock st)) with (locals st);destruct(FLOOKUP(locals st)(strlit "r1")) as [[[b0]|fs|nm fs]|];try reflexivity;apply rank_same_memory;reflexivity. }
rewrite Same in Drop;lia.
- split;[exact(mapped_preserved _ _ _ _ Run Map)|split;[exists b,a,qb,y,tmp,x;exact(full_workspace_after_pass (dec_clock st) u _ _ _ _ _ _ Map At Run)|reflexivity]]. }
unfold outer_cost;pose proof(divisor_rank_cap s);nia.
Qed.
Local Opaque euclid_outer inverse_finish source_work evaluate normal_lookup scalar_table.
Lemma full_installed_driver_work {F} (s t:state 64 F) r k:mapped s ->installed_full_workspace s ->
evaluate(inverse_driver,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps inverse_driver s=Some k ->
k<=1+outer_cost+finish_cost.
Proof.
intros M I E NT W;rewrite driver_shape in E,W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite source_work_unfold in W;cbn [work_layer] in W.
destruct(evaluate(euclid_outer,s)) as [[exit|] mid] eqn:Loop.
- injection E as R T;subst r t;destruct(source_work_total statement_steps euclid_outer s) as (j & J).
pose proof(full_installed_outer_work _ _ _ _ M I Loop NT J);rewrite <-!source_work_unfold,J in W;injection W as <-;change(1+j<=1+outer_cost+finish_cost);lia.
- destruct(source_work_total statement_steps euclid_outer s) as (j & J).
pose proof(full_installed_outer_work _ _ _ _ M I Loop ltac:(discriminate) J) as Outer.
destruct(source_work_total statement_steps inverse_finish mid) as (h & H).
pose proof(@counted_quote_sound F _ 2 scalar_table_sound _ _ (f_equal snd init_finish_prices) mid r t h
(mapped_preserved _ _ _ _ Loop M) E NT H).
rewrite <-!source_work_unfold,J,H in W;injection W as <-;change(1+(j+h)<=1+outer_cost+finish_cost);lia.
Qed.
Import Qz334.
Definition full_inverse_initialized {F} (s:state 64 F):=forall u,caller_path inverse_driver_mark inverse_driver u Qz300.inverse_body s ->installed_full_workspace u.
Theorem full_initialized_inverse_work {F} (s t:state 64 F) r k:
mapped s ->full_inverse_initialized s ->evaluate(Qz300.inverse_body,s)=(r,t) ->r<>Some TimeOut ->
source_work statement_steps Qz300.inverse_body s=Some k ->k<=inverse_cost.
Proof.
intros M Init E NT W;pose proof(observed_cut_price _ _ _ _ init_cost (1+outer_cost+finish_cost) s r t k driver_path
(@normal_quote_sound F _ scalar_table_sound _ _ (f_equal fst init_finish_prices)) ltac:(lia)
(fun u P Mu r' t' j=>full_installed_driver_work u t' r' j Mu (Init u P)) M E NT W) as Bound.
assert(Num:init_cost+(1+outer_cost+finish_cost)=inverse_cost+1) by (vm_compute;reflexivity);lia.
Qed.
Theorem allocated_full_workspace {F} (s:state 64 F) hp: mapped s ->inverse_space hp ->named_array_layout s hp ->
installed_full_workspace s.
Proof.
intros Map Space Layout;exists(array_base hp 0),(array_base hp 1),(array_base hp 4),(array_base hp 2),(array_base hp 3),(array_base hp 5).
constructor;try assumption.
all:try solve[exact(Layout _ 0%nat eq_refl)|exact(Layout _ 1%nat eq_refl)|exact(Layout _ 2%nat eq_refl)|exact(Layout _ 3%nat eq_refl)|exact(Layout _ 4%nat eq_refl)|exact(Layout _ 5%nat eq_refl)].
all:try solve[apply polynomial_region_access;[exact Map|apply inverse_region;[exact Space|lia]]].
all:try solve[exact(proj2(proj2(inverse_region hp 4 Space ltac:(lia))))].
all:unfold inverse_scratch;repeat first[split|solve[apply workspace_room;[exact Space|lia]]|solve[apply N.lt_le_incl,workspace_room;[exact Space|lia]]|solve[apply workspace_separated;[exact Space|lia|lia|lia]]].
Qed.
End Qz824.

Module Qz825.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3c Qz60 Qz13b Qz122 Qz139 Qz13a Qz13c Qz13d.
Open Scope N_scope.
Import Ast.
Import Qz1cd Qz7e Qz14a Qz1d4 Qz149 Qzce Qzbe.
Import Qz1d6 Qz1cf Qz7b Qz10 Qzc Qz17.
Import Qz191 Qz3c Qz2fa.
Import extra.
Import Qz2fb Qz3e Qzba Qzbd.
Import Qz2fc Qz1d3 Qz14a Qz1cf Qz1d4 Qz138 Qz12e Qz108 Qz105 Qz133.
Import Qz301 Qz123 Qz52 Qz3d Qz12a Qz12f Qze2 Qz12d Qze4 Qz102 Qz64 Qz132.
Import lemmas.
Import Qz32b Qz32c.
Import Qz32d.
Import alignment.
Import Qz32e Qz330 Qz32d.
Import Qz331.
Import alignment.
Import Qz332 Qz32f Qz248 Qz300 Qz7d Qz11.
Import Qz4a8 Qz49f Qz4a7 Qz335 Qz333 Qz328 Qz5f Qz334.
Import Qz63 Qz4b Qz336 Qz329 Qz2ff Qz1ad.
Definition raw_next(hp:word 64):=heap_next hp (n2w 416).
Definition raw_base(hp:word 64)(i:nat):=Nat.iter i raw_next hp.
Fixpoint raw_bind hp i names (ls:fmap decname (v 64)):=match names with
|[]=>ls|key::rest=>raw_bind hp (S i) rest (ls |+ (key,ValWord(raw_base hp i))) end.
Lemma raw_alloc_call {F} (s t:state 64 F) pc ls sh v:
mapped s ->lookup_code(code s)(strlit "alloc")[ValWord(n2w 416)]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\v=ValWord hp /\
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(raw_next hp)) /\w2n(raw_next hp)<=w2n heap_limit.
Proof.
intros M L E;unfold lookup_code in L;rewrite(proj1 M),alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st) in E end.
destruct(heap_alloc_return entry t (n2w 416) v (proj1 M) eq_refl E) as (p & P & _ & Room & -> & _ & Global).
exists p;split;[exact P|split;[reflexivity|split;[rewrite Global,FLOOKUP_UPDATE;reflexivity|exact Room]]].
Qed.
Local Opaque inverse_driver guest_table evaluate.
Lemma raw_allocation_path {F} hp names i (s u:state 64 F) tail:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord(raw_base hp i)) ->
caller_path inverse_driver_mark inverse_driver u (alloc_prefix names tail) s ->
exists st,mapped st /\locals st=raw_bind hp i names (locals s) /\
(names<>[] ->w2n(raw_base hp (i+List.length names)%nat)<=w2n heap_limit) /\
caller_path inverse_driver_mark inverse_driver u tail st.
Proof.
revert i s;induction names as [|key rest IH];intros i s M Ptr P.
- exists s;split;[exact M|split;[reflexivity|split;[congruence|exact P]]].
- cbn [alloc_prefix] in P;rewrite driver_shape in P;inversion P;subst.
match goal with H:entry_call _ _ _ _ _ _|-_=>destruct H as (vs & Args & Look & _) end;injection Args as <-.
match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>
destruct(raw_alloc_call s _ _ _ _ _ M Look H) as (p & Key & -> & Updated & Room);
pose proof(mapped_preserved _ _ _ _ H (M:mapped(set_locals _ (dec_clock s)))) as Map end.
rewrite Ptr in Key;injection Key as <-.
match goal with T:caller_path _ _ _ (alloc_prefix rest tail) ?st|-_=>
rewrite <-driver_shape in T;destruct(IH (S i) st Map Updated T) as (z & Mz & Loc & Limit & End) end.
exists z;split;[exact Mz|split;[exact Loc|split;[|exact End]]].
intros _;cbn [List.length];rewrite Nat.add_succ_r,<-Nat.add_succ_l.
destruct rest;[cbn [List.length];rewrite Nat.add_0_r;exact Room|apply Limit;discriminate].
Qed.
End Qz825.

Module Qz826.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3c Qz60 Qz13b Qz122 Qz139 Qz13a Qz13c Qz13d.
Open Scope N_scope.
Import Ast.
Import Qz1cd Qz7e Qz14a Qz1d4 Qz149 Qzce Qzbe.
Import Qz1d6 Qz1cf Qz7b Qz10 Qzc Qz17.
Import Qz191 Qz3c Qz2fa.
Import extra.
Import Qz2fb Qz3e Qzba Qzbd.
Import Qz2fc Qz1d3 Qz14a Qz1cf Qz1d4 Qz138 Qz12e Qz108 Qz105 Qz133.
Import Qz301 Qz123 Qz52 Qz3d Qz12a Qz12f Qze2 Qz12d Qze4 Qz102 Qz64 Qz132.
Import lemmas.
Import Qz32b Qz32c.
Import Qz32d.
Import alignment.
Import Qz32e Qz330 Qz32d.
Import Qz331.
Import alignment.
Import Qz332 Qz32f Qz248 Qz300 Qz7d Qz11.
Import Qz4a8 Qz49f Qz4a7 Qz335 Qz333 Qz328 Qz5f Qz334.
Import Qz63 Qz4b Qz336 Qz329 Qz2ff Qz1ad.
Import Qz825.
Lemma first_alloc_pointer {F} key keys body (s u:state 64 F):mapped s ->
caller_path inverse_driver_mark inverse_driver u (alloc_prefix(key::keys)body) s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp).
Proof.
intros M P;cbn [alloc_prefix] in P;rewrite driver_shape in P;inversion P;subst.
match goal with H:entry_call _ _ _ _ _ _|-_=>destruct H as (vs & Args & Look & _) end;injection Args as <-.
match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>destruct(raw_alloc_call s _ _ _ _ _ M Look H) as (p & Ptr & _);eauto end.
Qed.
Theorem raw_inverse_workspace {F} (s u:state 64 F):mapped s ->
caller_path inverse_driver_mark inverse_driver u Qz300.inverse_body s ->
exists hp st ls,mapped st /\locals st=raw_bind hp 0 array_names ls /\
w2n(raw_base hp 6)<=w2n heap_limit /\caller_path inverse_driver_mark inverse_driver u initialized_body st.
Proof.
intros M P;change Qz300.inverse_body with (function_body guestFn_fq12_inv) in P;rewrite checked_allocation_prefix,driver_shape in P;inversion P;subst.
match goal with T:caller_path _ _ _ _ ?st|-_=>set(entry:=st) in T;rewrite <-driver_shape in T;rename T into Tail end.
assert(Map:mapped entry).
{ unfold entry;match goal with H:evaluate(_,?ent)=(Some(panSem.Return _),_)|-_=>exact(mapped_preserved _ ent _ _ H (M:mapped ent)) end. }
destruct(first_alloc_pointer (strlit "r0") (List.tl array_names) initialized_body entry u Map Tail) as (hp & Ptr).
destruct(raw_allocation_path hp array_names 0 entry u initialized_body Map Ptr Tail) as (st & Ms & Loc & Bound & Init).
exists hp,st,(locals entry);split;[exact Ms|split;[exact Loc|split;[exact(Bound ltac:(discriminate))|exact Init]]].
Qed.
End Qz826.

Module Qz827.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3c Qz60 Qz13b Qz122 Qz139 Qz13a Qz13c Qz13d.
Open Scope N_scope.
Import Ast.
Import Qz1cd Qz7e Qz14a Qz1d4 Qz149 Qzce Qzbe.
Import Qz1d6 Qz1cf Qz7b Qz10 Qzc Qz17.
Import Qz191 Qz3c Qz2fa.
Import extra.
Import Qz2fb Qz3e Qzba Qzbd.
Import Qz2fc Qz1d3 Qz14a Qz1cf Qz1d4 Qz138 Qz12e Qz108 Qz105 Qz133.
Import Qz301 Qz123 Qz52 Qz3d Qz12a Qz12f Qze2 Qz12d Qze4 Qz102 Qz64 Qz132.
Import lemmas.
Import Qz32b Qz32c.
Import Qz32d.
Import alignment.
Import Qz32e Qz330 Qz32d.
Import Qz331.
Import alignment.
Import Qz332 Qz32f Qz248 Qz300 Qz7d Qz11.
Import Qz4a8 Qz49f Qz4a7 Qz335 Qz333 Qz336 Qz329 Qz328 Qz5f Qz334.
Import Parameters SourceSemantics.

Import alignment.
Import Qz12 Qz4a9 Qz32a Qz122 Qz4d.
Import Qz824 Qz4aa Qz826 Qz825 Qz4b Qz46.
Lemma raw_next_aligned p:aligned 3 (raw_next p)=true.
Proof. apply aligned_align. Qed.
Lemma raw_layout_value hp i:ordinaryDomain hp ->(i<=6)%nat ->
w2n(raw_base hp i)=w2n hp+416*N.of_nat i.
Proof.
intros Dom;induction i as [|i IH];intro Cap;[change(w2n hp=w2n hp+0);lia|].
rewrite Nat2N.inj_succ;change(raw_base hp (S i)) with(raw_next(raw_base hp i)).
pose proof(ordinary_cell hp Dom) as Bounds;change heapEnd with 33806089704 in Bounds.
assert(Prev:=IH ltac:(lia)).
assert(Al:aligned 3 (raw_base hp i)=true) by(destruct i;[exact(ordinary_aligned_cell hp Dom)|apply raw_next_aligned]).
apply aligned_iff in Al;change (w2n(raw_base hp i) mod 8=0) in Al.
unfold raw_next,heap_next;rewrite w2n_align;change(w2n(raw_base hp i+n2w 423)%w/8*8=w2n hp+416*N.succ(N.of_nat i)).
rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia.
Qed.
Lemma raw_layout_base hp i:ordinaryDomain hp ->(i<=6)%nat ->raw_base hp i=array_base hp (N.of_nat i).
Proof.
intros D Bound;pose proof(ordinary_cell hp D) as Room;change heapEnd with 33806089704 in Room.
rewrite <-(n2w_w2n(raw_base hp i)),<-(n2w_w2n(array_base hp (N.of_nat i))).
rewrite(raw_layout_value hp i D Bound),array_base_value by(change(dimword 64) with 18446744073709551616;lia);reflexivity.
Qed.
Lemma raw_workspace_layout {F} (s:state 64 F) hp ls:ordinaryDomain hp ->
locals s=raw_bind hp 0 array_names ls ->named_array_layout s hp.
Proof.
intros Dom L name idx Nth;unfold has_word;rewrite L.
do 6 (destruct idx as [|idx];[injection Nth as <-;cbn [array_names List.map raw_bind];rewrite !FLOOKUP_UPDATE;rewrite <-raw_layout_base by (exact Dom || lia);reflexivity|]).
destruct idx;discriminate Nth.
Qed.
Theorem mapped_inverse_work {F} (s t:state 64 F) r k:
mapped s -> evaluate(Qz300.inverse_body,s)=(r,t) ->r<>Some TimeOut ->
source_work statement_steps Qz300.inverse_body s=Some k ->k<=Qz300.inverse_cost.
Proof.
intros M E NT W;apply(full_initialized_inverse_work s t r k M);try assumption.
intros u Path;destruct(raw_inverse_workspace s u M Path) as (hp & st & ls & Map & Loc & Bound & Init).
assert(Ptr:has_word st(strlit "r0") hp) by(unfold has_word;rewrite Loc;cbn [raw_bind array_names List.map];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(initialized_base_access st u hp Map Ptr Init) as Dom.
assert(Space:inverse_space hp).
{ split;[exact(proj1(ordinary_cell _ Dom))|split;[rewrite(raw_layout_value hp 6 Dom ltac:(lia)) in Bound;exact Bound|exact(ordinary_aligned_cell hp Dom)]]. }
refine(allocated_full_workspace u hp _ Space (layout_after_initialization st u hp (raw_workspace_layout st hp ls Dom Loc) Init)).
exact(Qz2ff.path_mapped _ _ _ _ Map (path_visits _ _ _ _ _ Init _ _ (reached_root initialized_body st))).
Qed.
End Qz827.

Module Qz828.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qze9 Qz1d Qz3 Qz17 Qz5f Qz7e Qzf9 Qz230 Qz237 Qz23a Qz23e Qz23c.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz240 Qz23f Qz1c7 Qz241 Qz243 Qz233 Qz235 Qz5.
Import Qz244 Qz245 Qz278 Qz279.
Import Qz27a Qz27f.
Import Qz293 Qz292 Qz294 Qz28f Qz28a.
Import Qz295 Qz296.
Import Qz28c Qz28b Qzfd Qz27c Qz1a2.
Import Qzce Qz2a4 Qz1bb Qz264 Qz277.
Import Qzd6 Qzb Qz72 Qzbe Qz7d Qz263 Qz336 Qz300 Qz328 Qz5f Qz1 Qz7b.
Import alignment.
Import Qz6e4 Qz824.
Import Qz827.
Lemma mapped_frame_start_budget {F} root (start:state 64 F):reached_budget root start (function_body guestFn_frame_start) root_startup.
Proof.
refine(entry_quote_sound _ _ _ _ (bounded_inverse_dispatch_work root start _) startup_budget_checked).
intros s r t k Site M E NT W.
eapply N.le_trans;[exact(mapped_inverse_work s t r k M E NT W)|].
vm_compute;discriminate.
Qed.
Local Opaque depth_table root_startup driver_allowance guest_table function_body.
Theorem mapped_message_budget {F} root (start:state 64 F) driver price:
normal_lookup (message_table_at driver)(strlit "process_message_call")=Some price ->
reached_budget root start (function_body guestFn_run_frames) driver ->
reached_budget root start (function_body guestFn_process_message_call) price.
Proof.
intros Priced Driver.
assert(Base:reached_env root start (normal_lookup depth_table)).
{ intros f ps p sh n D Q;apply everywhere_reached;exact(depth_env _ _ _ _ _ D Q). }
assert(Decl:FLOOKUP guest_table(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(function_body guestFn_frame_open,One))) by(vm_compute;reflexivity).
assert(Op:reached_budget root start (function_body guestFn_frame_open) 5856480364847).
{ apply everywhere_reached;exact(constructor_env _ _ _ _ _ Decl (f_equal snd checked_constructor_prices)). }
assert(St:FLOOKUP guest_table(strlit "frame_start")=Some([],(function_body guestFn_frame_start,One))) by(vm_compute;reflexivity).
assert(Dr:FLOOKUP guest_table(strlit "run_frames")=Some([],(function_body guestFn_run_frames,One))) by(vm_compute;reflexivity).
pose proof(reached_put root start _ _ _ _ _ _ Base Decl Op) as B.
pose proof(reached_put root start _ _ _ _ _ _ B St (mapped_frame_start_budget root start)) as C.
pose proof(reached_put root start _ _ _ _ _ _ C Dr Driver) as Seed.
assert(Table:reached_env root start (normal_lookup (message_table_at driver))).
{ unfold message_table_at;exact(fold_property add_counted_call (fun m=>reached_env root start(normal_lookup m)) (add_counted_reached root start) message_helpers (message_seed_at driver) Seed). }
assert(Wrapper:FLOOKUP guest_table(strlit "process_message_call")=Some([(strlit "msg",One)],(function_body guestFn_process_message_call,One))) by(vm_compute;reflexivity).
exact(Table _ _ _ _ _ Wrapper Priced).
Qed.
Import words.
Import lemmas.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qze9 Qz1d Qz3 Qz17 Qz5f Qz7e Qzf9 Qz230 Qz237 Qz23a Qz23e Qz23c.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz240 Qz23f Qz1c7 Qz241 Qz243 Qz233 Qz235 Qz5.
Import Qz244 Qz245 Qz278 Qz279.
Import Qz27a Qz27f.
Import Qz293 Qz292 Qz294 Qz28f Qz28a.
Import Qz295 Qz296.
Import Qz28c Qz28b Qzfd Qz27c Qz1a2.
Import Qzce Qz2a4 Qz1bb Qz264 Qz277.
Import Qz6e4 Qz1c5 Qz1c6 Qz16a Qz16b Qz7b Qz72 Qz263 Qz7d Qzc Qzb.
Import Qz6e5 Qz1ab Qz2c1 Qz6e3 Qz239.
Import Qz6e8.
Local Opaque depth_table root_startup guest_table function_body witness_decode_work truncate_cost.
Theorem mapped_decoder_iteration_budget {F} root (start:state 64 F) decoder price:
decoder_frame_quote decoder=Some price ->
reached_budget root start (function_body guestFn_htab_truncate)(8+truncate_cost(2^64)) ->
reached_budget root start (function_body guestFn_decode_witness_to_mpt) decoder ->
reached_budget root start frame_iteration price.
Proof.
intros Checked Roll Decode.
assert(Base:reached_env root start (normal_lookup depth_table)).
{ intros f ps p sh n D Q;apply everywhere_reached;exact(depth_env _ _ _ _ _ D Q). }
assert(Decl:FLOOKUP guest_table(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(function_body guestFn_frame_open,One))) by(vm_compute;reflexivity).
assert(Op:reached_budget root start (function_body guestFn_frame_open) 5856480364847).
{ apply everywhere_reached;exact(constructor_env _ _ _ _ _ Decl (f_equal snd checked_constructor_prices)). }
assert(St:FLOOKUP guest_table(strlit "frame_start")=Some([],(function_body guestFn_frame_start,One))) by(vm_compute;reflexivity).
assert(Dec:FLOOKUP guest_table(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(function_body guestFn_decode_witness_to_mpt,One))) by(vm_compute;reflexivity).
assert(Tr:FLOOKUP guest_table(strlit "htab_truncate")=Some([(strlit "t",One);(strlit "n",One)],(function_body guestFn_htab_truncate,One))) by(vm_compute;reflexivity).
pose proof(reached_put root start _ _ _ _ _ _ Base Decl Op) as B.
pose proof(reached_put root start _ _ _ _ _ _ B St (mapped_frame_start_budget root start)) as C.
pose proof(reached_put root start _ _ _ _ _ _ C Dec Decode) as D.
pose proof(reached_put root start _ _ _ _ _ _ D Tr Roll) as Seed.
assert(Table:reached_env root start(normal_lookup(decoder_frame_table decoder))).
{ unfold decoder_frame_table;exact(fold_property add_counted_call (fun m=>reached_env root start(normal_lookup m)) (add_counted_reached root start) frame_helpers (decoder_frame_seed decoder) Seed). }
exact(reached_quote_sound root start _ _ Table _ _ (default_loops _) Checked).
Qed.

Lemma mapped_ordered_iteration_budget {F} root (start:state 64 F):
reached_budget root start (function_body guestFn_htab_truncate)(8+truncate_cost(2^64)) ->
(forall s,reached root start (function_body guestFn_decode_witness_to_mpt) s ->mapped s ->guest_arenas s) ->
reached_budget root start frame_iteration ordered_row.
Proof.
intros Roll Layout;apply(mapped_decoder_iteration_budget root start _ _ ordered_row_checked Roll).
intros s r t k Site M;exact(ordered_public_decoder s M (Layout s Site M) r t k).
Qed.
End Qz828.

Module Qz829.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qze9 Qz1d Qz3 Qz17 Qz5f Qz7e Qzf9 Qz230 Qz237 Qz23a Qz23e Qz23c.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz240 Qz23f Qz1c7 Qz241 Qz243 Qz233 Qz235 Qz5.
Import Qz244 Qz245 Qz278 Qz279.
Import Qz27a Qz27f.
Import Qz293 Qz292 Qz294 Qz28f Qz28a.
Import Qz295 Qz296.
Import Qz6df.
Import Qz6e0 Qz6e3.
Import Qz6e4 Qz27c Qz1a2.
Import Qz6e5 Qz2c1 Qzce.
Import Qz303 Qz313.
Import Qz236 Qz1ce Qz1df Qz22f.
Import HostMemory.
Import Qz1c5.
Import Qz6e6 Qz6e7 Qz6e8 Qz37c Qze8 Qz6ed.
Import Qz6ee Qz43a.
Import Qz6f4 Qz1 Qz6f5 Qz6f6 Qz289 Qz6e1.
Import Qz6fc Qz6fe Qz1ab Qz2d3 Qz2e1.
Import Qz2f3 Qz6ff Qz700.
Import Qz701 Qz71c.
Import Qz16a.
Import Qz312 Qz71d Qz73a Qz3ba.
Import Qz823 Qz820 Qz62d Qz62a Qz81a Qz815 Qz817 Qz818.




Definition unit_state_root_quote:=full_root_calc counted_set_price unit_root_price from_witness_work.
Definition unit_state_root:=Eval vm_compute in match unit_state_root_quote with Some n=>n|None=>0 end.












Local Opaque sorted_bal_price capped_word_price unit_state_root counted_access_price full_root_calc transaction_cost incorporation_work capped_message_price.
End Qz829.

Module Qz82a.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qze9 Qz1d Qz3 Qz17 Qz5f Qz7e Qzf9 Qz230 Qz237 Qz23a Qz23e Qz23c.
Open Scope N_scope.
Import Qz814 Qz82 Qz81.
Import Qz43a Qz815 Qz7ad Qze8 Qz6ed Qz22f Qz1df Qz1db.
Import Qz22 Qz817 Qz818 Qz819.
Import Qz5 Qz81a Qz37c.
Import Qz820 Qz62d Qz62a.
Import Qz304 Qz821 Qz3ba Qz6e6 Qz7b Qz7d Qz277 Qz72 Qz7a Qz30f Qz78 Qz38b Qzc Qz263 Qzbe Qz313 Qzce Qz77.
Import Qz303 Qz1d9.
Import Qz822.
Import finite_map.
Import string.
Import mlstring.
Import Qz829 Qz823.

Local Opaque trie_ops_table segment_price guest_table panSem.evaluate.




Local Transparent guest_table panSem.evaluate.
End Qz82a.

Module Qz82b.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qze9 Qz1d Qz3 Qz17 Qz5f Qz7e Qzf9 Qz230 Qz237 Qz23a Qz23e Qz23c.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz240 Qz23f Qz1c7 Qz241 Qz243 Qz233 Qz235 Qz5.
Import Qz244 Qz245 Qz278 Qz279.
Import Qz27a Qz27f.
Import Qz293 Qz292 Qz294 Qz28f Qz28a.
Import Qz295 Qz296.
Import Qz6df.
Import Qz6e0 Qz6e3.
Import Qz6e4 Qz27c Qz1a2.
Import Qz6e5 Qz2c1 Qzce.
Import Qz303 Qz313.
Import Qz236 Qz1ce Qz1df Qz22f.
Import HostMemory.
Import Qz1c5.
Import Qz6e6 Qz6e7 Qz6e8 Qz37c Qze8 Qz6ed.
Import Qz6ee Qz43a.
Import Qz6f4 Qz6f5 Qz6f6 Qz289 Qz6e1.
Import Qz6fc Qz6fe Qz1ab Qz2d3 Qz2e1.
Import Qz2f3 Qz6ff Qz700.
Import Qz701 Qz71c.
Import Qz16a.
Import Qz312 Qz71d Qz73a Qz3ba.
Import Qz820 Qz62d Qz62a Qz81a Qz815 Qz817 Qz818.
Import Qz828 Qz829 Qz823 Qz82a Qz22 Qz814 Qz82 Qz81.
Import Qzc Qz1 Qz1a3 Qzba Qz62e Qz23b Qz1c8 Qz7b Qz234 Qz437.
Definition window_rows processing:=(row_fixed+processing)*(1+transaction_capacity).
Lemma window_transaction_loop {F} root(start:state 64 F) processing:
reached_budget root start tx_body processing ->reached_budget root start tx_loop(4+window_rows processing).
Proof.
intros P s r t k At M E Good Work.
pose proof(Qz23f.priced_row root start processing P) as Price.
set(b:=26+mapped_decoder_price+processing) in *.
assert(B:k<=4+(4+b)*(1+transaction_rank s)).
{ eapply(ranked_fine_work statement_steps tx_guard tx_iteration
(fun st j=>mapped st /\reached root start tx_loop st /\j=1+transaction_rank st) b);
[|exact(conj M (conj At eq_refl))|exact E|exact Good|exact Work].
intros st j w res u (Map & Visit & ->) G Nz Tick Step NT.
assert(Row:reached root start tx_iteration(dec_clock st)) by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption || lia]).
split;[intros h;exact(Price _ _ _ h Row Map Step NT)|].
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(no_continue_checked tx_iteration eq_refl _ _ Step).
- exists(1+transaction_rank u);split;[pose proof(transaction_rank_step st u (proj2 Map) Step);lia|].
split;[exact(mapped_preserved _ _ _ _ Step Map)|split;[|reflexivity]].
eapply reached_child;[exact Visit|eapply while_next_run;[exact G|exact Nz|lia|exact Step|auto]]. }
unfold window_rows;change (row_fixed+processing) with (4+b) || replace(row_fixed+processing) with (4+b) by(unfold b,row_fixed;lia).
pose proof(transaction_rank_cap s);nia.
Qed.
Definition window_block_sites update digest processing (other:mlstring->N) f:=
if bool_decide(f=loop_name) then window_rows processing else if bool_decide(f=strlit "build_mpt_indexed")
then sized_trie_work update digest else other f.










Local Opaque sorted_bal_price capped_word_price unit_state_root counted_access_price full_root_calc transaction_cost incorporation_work capped_message_price.
End Qz82b.

Module Qz82c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Definition truncate_rank {F} (s:state 64 F):N:=1+match eval s(table_arg 24) with
|Some(Val(Word w))=>w2n w|_=>0 end.
Lemma truncate_rank_bound {F} (s:state 64 F):truncate_rank s<=2^64.
Proof.
unfold truncate_rank;destruct(eval s(table_arg 24)) as [[[w]| | ]|];try lia;pose proof(w2n_lt w);change (w2n w<2^64) in H;lia.
Qed.
Lemma truncate_guard_fields {F} (s:state 64 F) v:eval s truncate_guard=Some(ValWord v) ->v<>n2w 0 ->
exists tab saved current,has_word s(strlit "t")tab /\has_word s(strlit "n")saved /\
memaddrs s(tab+n2w 24)%w /\gas_cell s tab 24=Word current /\w2n saved<w2n current.
Proof.
intros G NZ;unfold truncate_guard in G;cbn [eval] in G.
destruct(FLOOKUP(locals s)(strlit "n")) as [[[saved]| | ]|] eqn:N;try discriminate G.
destruct(eval s(table_arg 24)) as [[[current]| | ]|] eqn:C;try discriminate G.
cbn [ValWord word_cmp] in G;rewrite word_lo_w2n in G;destruct(N.ltb_spec (w2n saved)(w2n current));[|injection G as <-;contradiction].
unfold table_arg in C;cbn [eval] in C.
destruct(FLOOKUP(locals s)(strlit "t")) as [[[tab]| | ]|] eqn:T.
all:try solve[unfold increment in C;cbn [eval extra.OPT_MMAP] in C;rewrite T in C;discriminate C].
rewrite(increment_eval s _ tab _ T) in C;cbn [mem_load mem_load_f ValWord is_wf_shape] in C.
destruct(classical_dec _) as [D|D];[|discriminate C].
destruct(memory s(tab+n2w 24)%w) eqn:Cell;injection C as <-.
exists tab,saved,w;repeat split;assumption.
Qed.
End Qz82c.

Module Qz82d.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz16b.
Import Qz82c.
Import Qz7e.
Definition rollback_loop_extra (_:exp 64)(_:prog 64):option N:=Some((7+5268402250320)*2^64).
End Qz82d.

Module Qz82e.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz82c.
Import Qz191.
Lemma binding_return_frame {F} k sh f args q root (start s t:state 64 F) ret :
reached root start (DecCall k sh f args q) s ->
evaluate(DecCall k sh f args q,s)=(Some(panSem.Return ret),t) ->
exists vs b ls rt val z last,
extra.OPT_MMAP (eval s) args=Some vs /\ lookup_code (code s) f vs=Some(b,(ls,rt)) /\
reached root start b (set_locals ls (dec_clock s)) /\
evaluate(b,set_locals ls (dec_clock s))=(Some(panSem.Return val),z) /\
reached root start q (set_var k val (set_locals(locals s)z)) /\
evaluate(q,set_var k val (set_locals(locals s)z))=(Some(panSem.Return ret),last) /\ t=leave_local s last k.
Proof.
intros R E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A;[|discriminate].
destruct (lookup_code _ _ _) as [[b [ls rt]]|] eqn:L;[|discriminate].
destruct (clock s=?0) eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [[r|] z] eqn:Call;[destruct r|];try discriminate E.
destruct (_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T.
destruct (evaluate(q,_)) as [r last] eqn:Tail;injection E as -> <-.
assert (Entry:entry_call s f args b ls rt) by (exists vs;auto).
eexists vs,b,ls,rt,_,z,last;split;[reflexivity|];split;[exact L|].
split;[eapply reached_child;[exact R|eapply bound_run;exact Entry]|].
split;[exact Call|];split;[eapply reached_child;[exact R|eapply continuation_run;eassumption]|split;[exact Tail|reflexivity]].
Qed.
Lemma declaration_return_frame {F} k sh e q root (start s t:state 64 F) ret :
reached root start (Dec k sh e q) s -> evaluate(Dec k sh e q,s)=(Some(panSem.Return ret),t) ->
exists v last,eval s e=Some v /\ shape_of v=sh /\ reached root start q (set_var k v s) /\
evaluate(q,set_var k v s)=(Some(panSem.Return ret),last) /\ t=leave_local s last k.
Proof.
intros R E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s e) as [v|] eqn:V;[|discriminate];destruct (bool_decide _) eqn:Sh;[apply bool_decide_spec in Sh|discriminate].
destruct (evaluate(q,_)) as [r last] eqn:Body;injection E as -> <-.
exists v,last;split;[reflexivity|];split;[symmetry;exact Sh|];split;[eapply reached_child;[exact R|apply dec_run;assumption]|split;[exact Body|reflexivity]].
Qed.
End Qz82e.

Module Qz82f.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz82e Qz7e Qz191.
Section Trace.
Context {F:Type} (root:prog 64)(start:state 64 F).
Definition reaches_count_site (p:prog 64):=forall (s t:state 64 F) tab,reached root start p s ->code s=guest_table ->
has_word s (strlit "t") tab -> evaluate(p,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists u z,reached root start count_stage u /\has_word u (strlit "t") tab /\ state_frame u=state_frame s /\
evaluate(count_stage,u)=(Some(panSem.Return(ValWord(n2w 1))),z) /\ state_frame z=state_frame t.
Lemma count_site_dec k sh e q:k<>strlit "t" -> reaches_count_site q -> reaches_count_site (Dec k sh e q).
Proof.
intros Diff P s t tab Site C T E;destruct (declaration_return_frame _ _ _ _ _ _ _ _ _ Site E) as (v & last & _ & _ & R & Run & ->).
apply (P (set_var k v s) last tab R C);[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence || exact T|exact Run].
Qed.
Lemma count_site_bind k sh f es q args pc rt:k<>strlit "t" -> FLOOKUP guest_table f=Some(args,(pc,rt)) ->
@preserves_frame F pc -> reaches_count_site q -> reaches_count_site (DecCall k sh f es q).
Proof.
intros Diff D Pure P s t tab Site C T E;destruct (binding_return_frame _ _ _ _ _ _ _ _ _ _ Site E) as (vs & b & ls & shape & v & u & z & _ & L & _ & B & R & Run & ->).
unfold lookup_code in L;rewrite C,D in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set (entry:=st) in Run end.
assert (Te:has_word entry (strlit "t") tab) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence || exact T).
destruct (P entry z tab R (eq_trans (evaluate_code_invariant _ _ _ _ B) C) Te Run) as (v0 & z0 & Next & T0 & Fr & R0 & End).
exists v0,z0;split;[exact Next|];split;[exact T0|split;[lazymatch type of B with evaluate(_,?st)=_=>exact (eq_trans Fr (Pure st u _ C B)) end|auto]].
Qed.
Lemma count_site_guard g q:reaches_count_site q -> reaches_count_site
(Seq (If g (panLang.Return (panLang.Const(n2w 0))) panLang.Skip) q).
Proof.
intros P s t tab Site C T E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]|xs|nm xs]|] eqn:G;try discriminate E;destruct (negb _) eqn:Take in E.
- rewrite (evaluate_eqn (panLang.Return _)) in E;cbn [evaluate_body eval] in E;destruct (_<=?_) in E;discriminate E.
- rewrite (evaluate_eqn panLang.Skip) in E;refine(P _ _ _ _ C T E);eapply reached_child;[exact Site|apply seq_right_run];rewrite evaluate_eqn;cbn [evaluate_body];rewrite G,Take;rewrite evaluate_eqn;reflexivity.
Qed.
Lemma deletion_reaches_count_site :reaches_count_site (function_body guestFn_htab_del).
Proof.
apply count_site_dec;[discriminate|apply count_site_dec;[discriminate|]].
eapply count_site_bind;[discriminate| |exact leaf_preserves_frame|];[vm_compute;reflexivity|].
apply count_site_guard,count_site_dec;[discriminate|].
eapply count_site_bind;[discriminate| |exact comparison_preserves_frame|];[vm_compute;reflexivity|].
apply count_site_guard,count_site_dec;[discriminate|apply count_site_dec;[discriminate|]].
intros s t tab Site C T E;exists s,t;auto.
Qed.
End Trace.
End Qz82f.

Module Qz830.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz82f Qz82e Qz7e.
Theorem reached_deletion_count_write {F} root (initial s t:state 64 F) tab current:
reached root initial (function_body guestFn_htab_del) s ->code s=guest_table -> has_word s (strlit "t") tab -> memaddrs s (tab+n2w 24)%w ->
gas_cell s tab 24=panSem.Word current -> 0<w2n current ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists (after last:state 64 F) next,reached root initial delete_links after /\gas_cell after tab 24=panSem.Word next /\ w2n next+1=w2n current /\
has_word after (strlit "t") tab /\ evaluate(delete_links,after)=(Some(panSem.Return(ValWord(n2w 1))),last) /\ memory last=memory t.
Proof.
intros Site C T Dom Old Pos E;destruct (deletion_reaches_count_site root initial _ _ _ Site C T E) as (u & z & Cu & Tu & Fu & Hit & Fz).
assert (Mu:memory u=memory s) by exact (frame_memory_eq _ _ Fu).
assert (Du:memaddrs u=memaddrs s) by exact (f_equal (@memaddrs 64 F) Fu).
assert (Read:eval u (table_arg 24)=Some(ValWord current)).
{ apply (table_count_read u tab current Tu);[rewrite Du;exact Dom|unfold gas_cell;rewrite Mu;exact Old]. }
rewrite count_site_shape in Hit,Cu;destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Cu Hit) as (next & z' & V & _ & Stage & Rest & ->).
cbn [count_rhs eval extra.OPT_MMAP] in V;rewrite Read in V;injection V as <-.
lazymatch type of Rest with evaluate(_,?st)=_=>set (start:=st) in Rest end.
assert (Keys:has_word start (strlit "count") (current-n2w 1)%w /\ has_word start (strlit "t") tab).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
rewrite evaluate_eqn in Rest;cbn [evaluate_body] in Rest;rewrite fix_clock_evaluate in Rest.
destruct (evaluate(count_shuffle,start)) as [[r|] x] eqn:Sh in Rest.
{ injection Rest as -> ->;exact (False_ind _ (falls_through_sound count_shuffle eq_refl _ _ _ Sh)). }
assert (Kx:has_word x (strlit "count") (current-n2w 1)%w /\ has_word x (strlit "t") tab).
{ split;unfold has_word;[rewrite (framed_sound (strlit "count") count_shuffle eq_refl _ _ _ Sh Logic.I);exact (proj1 Keys)|
rewrite (framed_sound (strlit "t") count_shuffle eq_refl _ _ _ Sh Logic.I);exact (proj2 Keys)]. }
destruct (return_after_store _ _ _ _ _ _ Rest) as (y & Put & Run).
destruct (stored_word x y _ (Var Local (strlit "count")) _ _ (increment_eval x _ _ (n2w 24) (proj2 Kx)) (proj1 Kx) Put) as (_ & Stored & _).
exists y,z',(current-n2w 1)%w;split.
{ eapply reached_child;[eapply reached_child;[exact Stage|apply seq_right_run;exact Sh]|apply seq_right_run;exact Put]. }
split;[exact Stored|split].
- rewrite word_sub_w2n by (apply WORD_LS;change (1<=w2n current);lia);change (w2n current-1+1=w2n current);lia.
- split;[unfold has_word;rewrite (proj1 (Qz4d.store_keeps_bindings _ _ _ _ Put));exact (proj2 Kx)|split;[exact Run|exact (frame_memory_eq _ _ Fz)]].
Qed.
End Qz830.

Module Qz831.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz82c.
Import Qz82d Qz359 Qz830 Qz735.


Definition count_at {F}(s:state 64 F) tab:=w2n(theWord(gas_cell s tab 24)).
End Qz831.

Module Qz832.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz82c.
Import Qz82d Qz359 Qz830 Qz735.


Import Qz29f Qz3bd Qz3ac Qz37f Qz537 Qz3fb Qz60 Qz3e Qz613 Qz3a5 Qz411 Qz3e2 Qz387.
Lemma empty_leaf_search {F}(s t:state 64 F) tab rv:has_word s(strlit "t")tab ->
memory s(tab+n2w 56)%w=Word(n2w 0) ->
evaluate(function_body guestFn_htab_find_leaf,s)=(Some(panSem.Return rv),t) ->rv=ValWord(n2w 0).
Proof.
intros Table Empty Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(kb & z1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as(nodes & z2 & _ & R2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R2) as(n & last & Read & Body & ->).
lazymatch type of Read with eval ?st _=_=>set(entry:=st) in * end.
assert(T:has_word entry(strlit "t")tab) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Table).
destruct(scalar_load_word _ _ _ Read) as(w & ->).
pose proof(finish_field_word entry(strlit "t")tab 56(n2w 0) w T Empty Read) as ->.
lazymatch type of Body with evaluate(Seq (While ?g ?p) ?ret,?st)=_=>set(cur:=st) in *;
assert(Guard:eval cur g=Some(ValWord(n2w 0))) by reflexivity;
assert(Loop:evaluate(While g p,cur)=(None,cur)) by(rewrite evaluate_eqn;cbn [evaluate_body];rewrite Guard;reflexivity);
rewrite(evaluate_eqn(Seq _ _)) in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,Loop in Body;
assert(Nn:has_word cur(strlit "n")(n2w 0)) by reflexivity end.
destruct(encoding_return cur last (Var Local(strlit "n")) (n2w 0) rv Nn Body) as [-> _];reflexivity.
Qed.

Import alist.
Lemma empty_delete_returns_zero {F}(s t:state 64 F) tab rv:code s=guest_table ->has_word s(strlit "t")tab ->
memory s(tab+n2w 56)%w=Word(n2w 0) ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return rv),t) ->rv=ValWord(n2w 0).
Proof.
intros C Table Empty Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(klen & z1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as(stride & z2 & _ & R2 & ->).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as(vs & pc & ls & rt & val & z & last & Args & L & Search & Tail & ->).
lazymatch type of Args with extra.OPT_MMAP(eval ?st)_=_=>set(entry:=st) in * end.
assert(T:has_word entry(strlit "t")tab) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Table).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;destruct(FLOOKUP(locals entry)(strlit "key")) as[key|];[|discriminate Args];injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;change(code entry) with(code s) in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Search with evaluate(_,?st)=_=>set(callee:=st) in Search end.
assert(Tc:has_word callee(strlit "t")tab) by(unfold callee,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(empty_leaf_search _ _ _ _ Tc Empty Search) as ->.
lazymatch type of Tail with evaluate(Seq(If ?g ?p _) ?q,?st)=_=>set(mid:=st) in *;
destruct(guarded_returns mid last g p q rv eq_refl Tail) as (w & G & End);
assert(One:eval mid g=Some(ValWord(n2w 1))) by reflexivity;rewrite One in G;injection G as <- end.
change(evaluate(panLang.Return(panLang.Const(n2w 0)),mid)=(Some(panSem.Return rv),last)) in End.
exact(proj1(encoding_return mid last (panLang.Const(n2w 0)) (n2w 0) rv eq_refl End)).
Qed.
End Qz832.

Module Qz833.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import byte.
Fixpoint misses_store_words (slot addr:word 64)(xs:list(word_lab 64)):bool:=
match xs with []=>true|_::tl=>bool_decide(slot<>addr) && misses_store_words slot (addr+bytes_in_word)%w tl end.


Definition store_misses {F} (s:state 64 F) slot a e:=forall addr v,
eval s a=Some(ValWord addr) ->eval s e=Some v ->misses_store_words slot addr (flatten v)=true.
End Qz833.

Module Qz834.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz833.
Fixpoint store_block (p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>store_block a && store_block b
|Dec _ _ _ b=>store_block b
|panLang.Store _ _|panLang.Skip|Assign Local _ _|panLang.Return _=>true
|_=>false end.
End Qz834.

Module Qz835.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz833.
Import Qz834 Qz831.
Import byte.
Fixpoint bounded_store_words (slot addr:word 64)(limit:N)(xs:list(word_lab 64)):bool:=
match xs with []=>true|v::tl=>(negb(bool_decide(slot=addr)) || (w2n(theWord v)<=?limit)) &&
bounded_store_words slot(addr+bytes_in_word)%w limit tl end.
End Qz835.

Module Qz836.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz82c.
Import Qz82d Qz359 Qz830 Qz735.


Import Qz831 Qz537 Qz835 Qz833.
Theorem root_repair_empty {F} (s t:state 64 F) tab leaf slot test value :
has_word s (strlit "t") tab -> has_word s (strlit "leaf") leaf ->
eval s freed_leaf=Some(ValWord slot) -> slot=(tab+n2w 24)%w ->
eval s root_test=Some(ValWord test) -> negb (bool_decide(test=n2w 0))=true ->
evaluate(delete_links,s)=(Some(panSem.Return value),t) ->
gas_cell t tab 56=Word(n2w 0).
Proof.
intros T L A D G Yes E.
change (evaluate(Seq (If root_test (panLang.Store (increment (strlit "t") (n2w 56)) (panLang.Const(n2w 0))) nonroot_repair) release_leaf,s)=(Some(panSem.Return value),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E;rewrite G in E.
cbn [ValWord] in E;rewrite Yes in E.
destruct (evaluate(panLang.Store (increment (strlit "t") (n2w 56)) (panLang.Const(n2w 0)),s)) as [[r|] u] eqn:Put in E.
{ injection E as -> ->;exact (False_ind _ (falls_through_sound (panLang.Store (increment (strlit "t") (n2w 56)) (panLang.Const(n2w 0))) eq_refl _ _ _ Put)). }
destruct (store_keeps_bindings _ _ _ _ Put) as [Lu Gu].
assert (Tu:has_word u (strlit "t") tab) by (unfold has_word;rewrite Lu;exact T).
assert (Le:has_word u (strlit "leaf") leaf) by (unfold has_word;rewrite Lu;exact L).
assert (Au:eval u freed_leaf=Some(ValWord slot)) by (unfold freed_leaf in *;change (eval u (Op Add [Var Local (strlit "nodes");Panop Mul [Var Local (strlit "leaf");panLang.Const(n2w 32)];panLang.Const(n2w 0)])=Some(ValWord slot)) ;cbn [eval extra.OPT_MMAP] in *;rewrite Lu;exact A).
unfold gas_cell;rewrite (release_leaf_memory _ _ _ _ _ _ Tu Le Au E) by(subst slot;frame_offsets).
destruct (stored_word _ _ _ _ _ _ (increment_eval s _ _ (n2w 56) T) (eq_refl:eval s (panLang.Const(n2w 0))=_) Put) as (_ & Cell & _);exact Cell.
Qed.

Theorem root_repair_exit {F}(s t:state 64 F) tab test ret:has_word s(strlit "t")tab ->eval s root_test=Some(ValWord test) ->
test<>n2w 0 ->evaluate(delete_links,s)=(Some(panSem.Return ret),t) ->
gas_cell t tab 24=gas_cell s tab 24 \/gas_cell t tab 56=Word(n2w 0).
Proof.
intros T G Nz Run;destruct(successful_repair_inputs s t ret Run) as(nodes & leaf & _ & Nodes & Leaf & _).
assert(D:negb(bool_decide(test=n2w 0))=true) by(destruct(bool_decide(test=n2w 0)) eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
pose proof(node_field_eval s _ nodes leaf (n2w 0) Nodes Leaf) as Slot.
change(eval s freed_leaf=Some(ValWord(node_field_word nodes leaf(n2w 0)))) in Slot.
destruct(classical_dec((tab+n2w 24)%w=node_field_word nodes leaf(n2w 0))) as[Hit|Miss].
- right;eapply root_repair_empty;[exact T|exact Leaf|exact Slot|symmetry;exact Hit|exact G|exact D|exact Run].
- left;eapply root_repair_count;eassumption.
Qed.
End Qz836.

Module Qz837.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz82c.
Import Qz82d Qz359 Qz830 Qz735.


Import Qz831 Qz832 Qz835 Qz836 Qz537.
Definition empty_table {F}(s:state 64 F):=exists tab,has_word s(strlit "t")tab /\gas_cell s tab 56=Word(n2w 0).
Definition rooted_rank {F}(s:state 64 F):N:=if classical_dec(empty_table s) then 1 else truncate_rank s.
Definition nonroot_repairs {F} root(start:state 64 F):=forall s after z tab next,
reached root start truncate_loop s ->mapped s ->enters_loop truncate_guard s=true ->
reached truncate_body(dec_clock s)delete_links after ->has_word after(strlit "t")tab ->
gas_cell after tab 24=Word next ->eval after root_test=Some(ValWord(n2w 0)) ->
evaluate(delete_links,after)=(Some(panSem.Return(ValWord(n2w 1))),z) ->
count_at z tab<=w2n next \/ gas_cell z tab 56=Word(n2w 0).
Theorem nonroot_decrease {F} root (start:state 64 F):nonroot_repairs root start ->forall s u r finish,
reached root start truncate_loop s ->mapped s ->enters_loop truncate_guard s=true ->evaluate(truncate_body,dec_clock s)=(None,u) ->evaluate(truncate_loop,s)=(r,finish) ->r<>Some TimeOut ->rooted_rank u<rooted_rank s.
Proof.
intros Protect s u r finish Site M On Body Loop Done.
pose proof On as Cond;unfold enters_loop in Cond;destruct(eval s truncate_guard) as [[[v]| | ]|] eqn:G;try discriminate Cond.
apply Bool.andb_true_iff in Cond as [NZ Tick];apply Bool.negb_true_iff in Tick;apply N.eqb_neq in Tick.
assert(Pos:v<>n2w 0) by(intro E;subst;discriminate NZ).
destruct(truncate_guard_fields s v G Pos) as (tab & saved & current & T & N & Dom & Cell & Above).

destruct(actual_reached_deletion truncate_body (dec_clock s) (dec_clock s) u (reached_root _ _) (proj1 M) Body) as (Loc & rv & Call & Fail).
assert(One:rv=ValWord(n2w 1)).
{ destruct(decide(rv=ValWord(n2w 1))) as [E|E];[exact E|exfalso];specialize(Fail E).
apply(terminating_while_changes_state truncate_guard truncate_body s u finish None r On Body eq_refl Loop Done).
rewrite Fail;destruct s;reflexivity. }
subst rv;destruct Call as (args & ls & sh & entry & last & RS & L & Fr & _ & Del & End & Arg).
pose proof(f_equal (@memory 64 F) Fr) as Me;change(memory entry=memory s) in Me.
pose proof(f_equal (@memaddrs 64 F) Fr) as De;change(memaddrs entry=memaddrs s) in De.
pose proof(f_equal (@code 64 F) Fr) as Ce;change(code entry=code s) in Ce.
assert(Nonempty:~empty_table s).
{ intros(tab' & T' & Zero);unfold has_word in T';rewrite T in T';injection T' as <-.
pose proof(empty_delete_returns_zero entry last tab _ (eq_trans Ce(proj1 M)) (Arg tab T)
ltac:(rewrite Me;exact Zero) Del) as Bad;discriminate Bad. }
unfold rooted_rank;destruct(classical_dec(empty_table s));[contradiction|].
destruct(classical_dec(empty_table u)) as[Empty|Live].
{ unfold truncate_rank;rewrite(table_count_read s tab current T Dom Cell);cbn [ValWord];lia. }
destruct(reached_deletion_count_write truncate_body (dec_clock s) entry last tab current RS (eq_trans Ce(proj1 M)) (Arg tab T)
ltac:(rewrite De;exact Dom) ltac:(unfold gas_cell;rewrite Me;exact Cell) ltac:(lia) Del)
as (after & z & next & Reach & Stored & Paid & Ta & Tail & Mem).
pose proof(f_equal (@memory 64 F) End) as EndMem;change(memory u=memory last) in EndMem.
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite Loc;exact T).
assert(NotZero:gas_cell z tab 56<>Word(n2w 0)).
{ intro H;apply Live;exists tab;split;[exact Tu|unfold gas_cell in *;rewrite EndMem,<-Mem;exact H]. }
destruct(successful_repair_inputs after z _ Tail) as(nodes & leaf & test & _ & _ & RootTest).
assert(Bound:count_at z tab<=w2n next).
{ destruct(classical_dec(test=n2w 0)) as[->|Different].
- destruct(Protect s after z tab next Site M On Reach Ta Stored RootTest Tail);tauto.
- destruct(root_repair_exit after z tab test _ Ta RootTest Different Tail) as[Same|Zero];[unfold count_at;rewrite Same,Stored;reflexivity|contradiction]. }
destruct(gas_cell z tab 24) as[actual] eqn:Final;unfold count_at in Bound;rewrite Final in Bound;cbn [theWord] in Bound.
assert(U:gas_cell u tab 24=Word actual) by(unfold gas_cell in *;rewrite EndMem,<-Mem;exact Final).
assert(Du:memaddrs u(tab+n2w 24)%w) by(rewrite(proj1(evaluate_invariants _ _ _ _ Body));exact Dom).
unfold truncate_rank;rewrite(table_count_read u tab actual Tu Du U),(table_count_read s tab current T Dom Cell);cbn [ValWord];lia.
Qed.
Theorem rooted_loop_budget {F} root (start:state 64 F):nonroot_repairs root start ->
reached_budget root start truncate_loop (truncate_cost (2^64)).
Proof.
intros Repairs s r t k Site M Run Done Work.
assert(B:k<=7+(7+5268402250320)*rooted_rank s).
{ eapply(ranked_fine_work statement_steps truncate_guard truncate_body
(fun st j=>reached root start truncate_loop st /\mapped st /\evaluate(truncate_loop,st)=(r,t) /\j=rooted_rank st) 5268402250320);
[|exact(conj Site(conj M(conj Run eq_refl)))|exact Run|exact Done|exact Work].
intros st j w res u (Reached & Map & Loop & ->) G NZ Tick Body OK;split.
- intros h H;exact(deletion_pass_bound (dec_clock st) res u h Map Body OK H).
- destruct res as [exit|];[destruct exit;try (unfold rooted_rank;destruct(classical_dec _);unfold truncate_rank;lia);exfalso;eapply truncate_never_continues;exact Body|].
assert(Zero:(clock st=?0)=false) by(apply N.eqb_neq;lia).
assert(Take:negb(bool_decide(w=n2w 0))=true) by(destruct(bool_decide(w=n2w 0)) eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
assert(On:enters_loop truncate_guard st=true) by(unfold enters_loop;rewrite G;cbn [ValWord];rewrite Take,Zero;reflexivity).
exists(rooted_rank u);split;[exact(nonroot_decrease root start Repairs st u r t Reached Map On Body Loop Done)|].
split;[eapply reached_child;[exact Reached|eapply while_next_run;[exact G|exact NZ|lia|exact Body|auto]]|].
split;[exact(mapped_preserved _ _ _ _ Body Map)|split;[|reflexivity]].
change(evaluate(While truncate_guard truncate_body,st)=(r,t)) in Loop;rewrite evaluate_eqn in Loop;cbn [evaluate_body] in Loop;rewrite G in Loop;cbn [ValWord] in Loop;rewrite Take,Zero,fix_clock_evaluate,Body in Loop;exact Loop. }
unfold truncate_cost;pose proof(truncate_rank_bound s);unfold rooted_rank in B;destruct(classical_dec _);lia.
Qed.
Theorem rooted_function_budget {F} root (start:state 64 F):
nonroot_repairs root start ->
reached_budget root start (function_body guestFn_htab_truncate)(8+truncate_cost(2^64)).
Proof.
intro D;apply(reached_quote_with_loops root start rollback_loop_extra (fun _=>None)).
- intros f ps p sh n L Q;discriminate Q.
- change ((forall extra,rollback_loop_extra truncate_guard truncate_body=Some extra ->reached_budget root start truncate_loop (7+extra)) /\True).
split;[intros extra [= <-];exact(rooted_loop_budget root start D)|exact I].
- vm_compute;reflexivity.
Qed.
End Qz837.

Module Qz838.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz535 Qz831 Qz29f Qz3bd.
Lemma return_scalar_rhs {F}(s t:state 64 F) a e r:evaluate(panLang.Store a e,s)=(None,t) ->
eval s a=Some(ValWord r) ->exists v,eval s e=Some v.
Proof.
intros E A;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A in E;
destruct(eval s e) as[v|];[exists v;reflexivity|discriminate E].
Qed.
End Qz838.

Module Qz839.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz831 Qz52d Qz835 Qz105.










Definition grandparent_choice:=match repair_writes with Seq _ (Seq p _)=>p|_=>panLang.Skip end.
End Qz839.

Module Qz83a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz535 Qz831 Qz29f Qz3bd.
Import Qz838 Qz839 Qz3fb Qz3ac.
Definition repair_memory:=word 64 ->word_lab 64.
Definition put_link (mem:repair_memory) addr (val:word 64):repair_memory:=combin.UPDATE addr (Word val) mem.
Lemma put_link_effect {F}(s t:state 64 F) a e addr val:
eval s a=Some(ValWord addr) ->eval s e=Some(ValWord val) ->evaluate(panLang.Store a e,s)=(None,t) ->
memory t=put_link(memory s)addr val.
Proof.
intros A V E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,V in E;
cbn [ValWord flatten mem_stores] in E;unfold mem_store in E;destruct(classical_dec _) in E;[injection E as <-;reflexivity|discriminate E].
Qed.
Definition relink_address (m:repair_memory)(tab nodes parent grand:word 64):=
if bool_decide(grand=n2w 0) then (tab+n2w 56)%w else
let left:=node_field_word nodes grand(n2w 8) in
if bool_decide(theWord(m left)=parent) then left else node_field_word nodes grand(n2w 16).
Lemma relink_effect {F}(s t:state 64 F) tab nodes parent grand sib:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "p")parent ->
has_word s(strlit "g")grand ->has_word s(strlit "s")sib ->
evaluate(grandparent_choice,s)=(None,t) ->memory t=put_link(memory s)(relink_address(memory s)tab nodes parent grand)sib.
Proof.
intros T N P G S Run;let c:=eval hnf in grandparent_choice in change(evaluate(c,s)=(None,t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;rewrite G in Run;cbn [ValWord asm.word_cmp] in Run.
unfold relink_address;destruct(bool_decide(grand=n2w 0)) eqn:E.
- exact(put_link_effect s t _ _ _ _ (increment_eval _ _ _ (n2w 56) T) (S:eval s(Var Local(strlit "s"))=_) Run).
- lazymatch type of Run with context[If ?guard ?yes ?no]=>change(evaluate(If guard yes no,s)=(None,t)) in Run;
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval s guard) as[[[w]| |]|] eqn:Read;try discriminate Run end.
lazymatch type of Read with eval _ (Cmp _ ?lhs _)=_=>change((match eval s lhs,FLOOKUP(locals s)(strlit "p") with Some(Val(Word x)),Some(Val(Word y))=>Some(ValWord(if bool_decide(x=y) then n2w 1 else n2w 0))|_,_=>None end)=Some(ValWord w)) in Read;destruct(eval s lhs) as[[[v]| |]|] eqn:Left;try discriminate Read end.
rewrite P in Read;cbn [ValWord asm.word_cmp] in Read.
pose proof(loaded_link s (strlit "g") nodes grand 8 (theWord(memory s(node_field_word nodes grand(n2w 8)))) _ N G
ltac:(unfold node_link;destruct(memory s _);reflexivity) Left) as Eq;injection Eq as ->.
destruct(bool_decide(theWord(memory s(node_field_word nodes grand(n2w 8)))=parent));injection Read as <-;
[exact(put_link_effect s t _ _ _ _ (node_field_eval s _ nodes grand (n2w 8) N G) (S:eval s(Var Local(strlit "s"))=_) Run)|
exact(put_link_effect s t _ _ _ _ (node_field_eval s _ nodes grand (n2w 16) N G) (S:eval s(Var Local(strlit "s"))=_) Run)].
Qed.
End Qz83a.

Module Qz83b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz535 Qz831 Qz29f Qz3bd.
Import Qz83a Qz838 Qz839.
Lemma copied_table_word {F}(s t:state 64 F) a addr tab off:
has_word s(strlit "t")tab ->eval s a=Some(ValWord addr) ->
evaluate(panLang.Store a(table_arg off),s)=(None,t) ->
memory t=put_link(memory s) addr(theWord(memory s(tab+n2w off)%w)).
Proof.
intros T A E;destruct(return_scalar_rhs _ _ _ _ _ E A) as(v & Read);destruct(scalar_load_word _ _ _ Read) as(w & ->).
assert(C:memory s(tab+n2w off)%w=Word(theWord(memory s(tab+n2w off)%w))) by(destruct(memory s _);reflexivity).
pose proof(finish_field_word s _ tab off _ w T C Read) as ->.
exact(put_link_effect s t _ _ _ _ A Read E).
Qed.
Definition relink_memory (m:repair_memory) tab nodes parent grand sibling:=
let m1:=put_link m(node_field_word nodes sibling(n2w 0))grand in
let m2:=put_link m1(relink_address m1 tab nodes parent grand)sibling in
let head:=(tab+n2w 72)%w in let m3:=put_link m2(node_field_word nodes parent(n2w 0))(theWord(m2 head)) in
put_link m3 head parent.
Theorem repair_writes_exact {F}(s t:state 64 F) tab nodes parent grand sibling:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "p")parent ->has_word s(strlit "g")grand ->
has_word s(strlit "s")sibling ->evaluate(repair_writes,s)=(None,t) ->memory t=relink_memory(memory s)tab nodes parent grand sibling.
Proof.
intros T N P G S Run;destruct(sequence_normal _ _ _ _ Run) as(u & First & Body).
destruct(sequence_normal _ _ _ _ Body) as(v & Second & Next).
destruct(sequence_normal _ _ _ _ Next) as(z & Third & Last).
pose proof(put_link_effect _ _ _ _ _ _ (node_field_eval s _ nodes sibling(n2w 0) N S)(G:eval s(Var Local(strlit "g"))=_)First) as M1.
pose proof(proj1(store_keeps_bindings _ _ _ _ First)) as Lu.
assert(Lv:forall key,FLOOKUP(locals v)key=FLOOKUP(locals s)key).
{ intros key;lazymatch type of Second with evaluate(?cmd,_)=_=>rewrite(framed_sound key cmd eq_refl _ _ _ Second I),Lu;reflexivity end. }
assert(U:forall key w,has_word s key w ->has_word u key w) by(unfold has_word;intros;rewrite Lu;assumption).
pose proof(relink_effect u v tab nodes parent grand sibling (U _ _ T)(U _ _ N)(U _ _ P)(U _ _ G)(U _ _ S) Second) as M2.
assert(V:forall key w,has_word s key w ->has_word v key w) by(unfold has_word;intros;rewrite Lv;assumption).
pose proof(copied_table_word _ _ _ _ tab 72 (V _ _ T) (node_field_eval v _ nodes parent(n2w 0)(V _ _ N)(V _ _ P)) Third) as M3.
pose proof(proj1(store_keeps_bindings _ _ _ _ Third)) as Lz.
assert(Z:forall key w,has_word s key w ->has_word z key w) by(unfold has_word;intros;rewrite Lz,Lv;assumption).
pose proof(put_link_effect _ _ _ _ _ _ (increment_eval z _ tab(n2w 72)(Z _ _ T))(Z _ _ P:eval z(Var Local(strlit "p"))=_) Last) as M4.
rewrite M4,M3,M2,M1;reflexivity.
Qed.
End Qz83b.

Module Qz83c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Definition free_leaf_memory(m:repair_memory)tab nodes leaf:=
let head:=(tab+n2w 72)%w in put_link(put_link m (node_field_word nodes leaf(n2w 0))(theWord(m head)))head leaf.
Lemma free_leaf_exact {F}(s t:state 64 F)tab nodes leaf ret:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "leaf")leaf ->
evaluate(release_leaf,s)=(Some(panSem.Return ret),t) ->memory t=free_leaf_memory(memory s)tab nodes leaf.
Proof.
intros T N L Run;destruct(return_after_store _ _ _ _ _ _ Run) as(u & First & Rest).
destruct(return_after_store _ _ _ _ _ _ Rest) as(z & Second & End).
pose proof(copied_table_word s u _ _ tab 72 T (node_field_eval s _ nodes leaf(n2w 0) N L) First) as M1.
pose proof(proj1(store_keeps_bindings _ _ _ _ First)) as Lu.
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite Lu;exact T).
assert(Le:eval u(Var Local(strlit "leaf"))=Some(ValWord leaf)) by(cbn [eval];rewrite Lu;exact L).
pose proof(put_link_effect u z _ _ _ _ (increment_eval u _ tab(n2w 72)Tu) Le Second) as M2.
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_) in End;[injection End as _ <-|discriminate End].
change(memory z=free_leaf_memory(memory s)tab nodes leaf);rewrite M2,M1;reflexivity.
Qed.
Theorem nonroot_relink_exact {F} (s t:state 64 F) tab nodes leaf p g left right :
has_word s (strlit "t") tab -> has_word s (strlit "nodes") nodes -> has_word s (strlit "leaf") leaf ->
node_link s nodes leaf 0 p -> node_link s nodes p 0 g -> node_link s nodes p 8 left -> node_link s nodes p 16 right ->
evaluate(nonroot_repair,s)=(None,t) -> memory t=relink_memory(memory s)tab nodes p g (if bool_decide(left=leaf) then right else left).
Proof.
intros T B L Mp Mg Ml Mr E.
destruct (repair_reads _ _ _ _ _ _ _ B L Mp Mg Ml E) as (z & R & Mz).
set (pre:=sibling_entry s p g left) in R.
rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite fix_clock_evaluate in R.
destruct (evaluate(choose_sibling,pre)) as [[r|] u] eqn:U in R;[discriminate R|].
assert (B0:has_word pre (strlit "nodes") nodes) by (unfold pre,sibling_entry;repeat (apply bind_other;[discriminate|]);exact B).
assert (T0:has_word pre (strlit "t") tab) by (unfold pre,sibling_entry;repeat (apply bind_other;[discriminate|]);exact T).
assert (L0:has_word pre (strlit "leaf") leaf) by (unfold pre,sibling_entry;repeat (apply bind_other;[discriminate|]);exact L).
assert (P0:has_word pre (strlit "p") p) by (unfold pre,sibling_entry;repeat (apply bind_other;[discriminate|]);apply bind_same).
assert (G0:has_word pre (strlit "g") g) by (unfold pre,sibling_entry;apply bind_other;[discriminate|apply bind_same]).
assert (S0:has_word pre (strlit "s") left) by apply bind_same.
pose proof (sibling_choice _ _ _ _ _ _ _ B0 P0 L0 S0 Mr U) as ->.
destruct (bool_decide(left=leaf)).
- set (new:=set_var (strlit "s") (ValWord right) pre) in R.
rewrite <-Mz;apply(repair_writes_exact new z tab nodes p g right);try (apply bind_other;[discriminate|assumption]);[apply bind_same|exact R].
- rewrite <-Mz;exact(repair_writes_exact pre z tab nodes p g left T0 B0 P0 G0 S0 R).
Qed.

Definition after_nonroot_repair(m:repair_memory)tab nodes leaf:=
let index:=fun i off=>theWord(m(node_field_word nodes i(n2w off))) in
let parent:=index leaf 0 in let grand:=index parent 0 in let left:=index parent 8 in
let sibling:=if bool_decide(left=leaf) then index parent 16 else left in
free_leaf_memory(relink_memory m tab nodes parent grand sibling)tab nodes leaf.
Theorem nonroot_memory_exact {F}(s t:state 64 F) tab nodes leaf val:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "leaf")leaf ->
eval s root_test=Some(ValWord(n2w 0)) ->evaluate(delete_links,s)=(Some(panSem.Return val),t) ->
memory t=after_nonroot_repair(memory s)tab nodes leaf.
Proof.
intros T B L Guard E;set(test:=n2w 0:word 64) in Guard;assert(No:negb(bool_decide(test=n2w 0))=false) by reflexivity.
change (evaluate(Seq (If root_test (panLang.Store (increment (strlit "t") (n2w 56)) (panLang.Const(n2w 0))) nonroot_repair) release_leaf,s)=(Some(panSem.Return val),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E;rewrite Guard in E;cbn [ValWord] in E;rewrite No in E.
destruct (evaluate(nonroot_repair,s)) as [[r|] u] eqn:Rep in E.
{ injection E as -> ->;exact (False_ind _ (falls_through_sound nonroot_repair eq_refl _ _ _ Rep)). }
pose proof(nonroot_relink_exact _ _ tab nodes leaf _ _ _ _ T B L (node_word_link s nodes leaf 0)(node_word_link s nodes _ 0)(node_word_link s nodes _ 8)(node_word_link s nodes _ 16) Rep) as Mid.
assert (Tu:has_word u (strlit "t") tab) by (unfold has_word;rewrite (framed_sound (strlit "t") nonroot_repair eq_refl _ _ _ Rep Logic.I);exact T).
assert (Lu:has_word u (strlit "leaf") leaf) by (unfold has_word;rewrite (framed_sound (strlit "leaf") nonroot_repair eq_refl _ _ _ Rep Logic.I);exact L).
assert (Bu:has_word u (strlit "nodes") nodes) by (unfold has_word;rewrite (framed_sound (strlit "nodes") nonroot_repair eq_refl _ _ _ Rep Logic.I);exact B).
rewrite(free_leaf_exact u t tab nodes leaf val Tu Bu Lu E),Mid;reflexivity.
Qed.
End Qz83c.

Module Qz83d.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Import Qz83c.
Lemma put_away(m:repair_memory) slot addr val:slot<>addr ->put_link m addr val slot=m slot.
Proof. intro D;unfold put_link;rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence. Qed.
Lemma put_at(m:repair_memory) addr val:put_link m addr val addr=Word val.
Proof. unfold put_link;rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence. Qed.
End Qz83d.

Module Qz83e.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Import Qz83c.
Import Qz83d.
Definition repair_parent(m:repair_memory) nodes leaf:=theWord(m(node_field_word nodes leaf(n2w 0))).
Definition repair_sibling(m:repair_memory)nodes leaf parent:=
let left:=theWord(m(node_field_word nodes parent(n2w 8))) in
if bool_decide(left=leaf) then theWord(m(node_field_word nodes parent(n2w 16))) else left.
End Qz83e.

Module Qz83f.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Import Qz83c.
Import Qz83d.
Import Qz83e.
Section RepairValues.
Variable P:word 64 ->Prop.












End RepairValues.
End Qz83f.

Module Qz840.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Import Qz83c.
Import Qz83d.
Import Qz83e Qz83f.








Section Parents.
Variable P:word 64 ->Prop.






End Parents.
End Qz840.

Module Qz841.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Import Qz83c.
Import Qz83d.
Import Qz83f Qz83e Qz836.
Theorem root_memory_exact {F}(s t:state 64 F) tab nodes leaf test ret:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "leaf")leaf ->
eval s root_test=Some(ValWord test) ->negb(bool_decide(test=n2w 0))=true ->
evaluate(delete_links,s)=(Some(panSem.Return ret),t) ->
memory t=free_leaf_memory(put_link(memory s)(tab+n2w 56)%w(n2w 0)) tab nodes leaf.
Proof.
intros T B L G Yes E.
change (evaluate(Seq (If root_test (panLang.Store (increment (strlit "t") (n2w 56)) (panLang.Const(n2w 0))) nonroot_repair) release_leaf,s)=(Some(panSem.Return ret),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E;rewrite G in E.
cbn [ValWord] in E;rewrite Yes in E.
destruct (evaluate(panLang.Store (increment (strlit "t") (n2w 56)) (panLang.Const(n2w 0)),s)) as [[r|] u] eqn:Put in E.
{ injection E as -> ->;exact (False_ind _ (falls_through_sound (panLang.Store (increment (strlit "t") (n2w 56)) (panLang.Const(n2w 0))) eq_refl _ _ _ Put)). }
destruct (store_keeps_bindings _ _ _ _ Put) as [Lu Gu].
assert (Tu:has_word u (strlit "t") tab) by (unfold has_word;rewrite Lu;exact T).
assert (Le:has_word u (strlit "leaf") leaf) by (unfold has_word;rewrite Lu;exact L).
assert(Bu:has_word u(strlit "nodes")nodes) by(unfold has_word;rewrite Lu;exact B).
rewrite(free_leaf_exact u t tab nodes leaf ret Tu Bu Le E).
rewrite(put_link_effect s u _ _ _ _ (increment_eval s _ tab (n2w 56) T) (eq_refl:eval s (panLang.Const(n2w 0))=Some(ValWord(n2w 0))) Put);reflexivity.
Qed.
End Qz841.

Module Qz842.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Import Qz83c.
Import Qz83d.
Import Qz83e Qz840 Qz534 Qz83f Qz183 Qz15c Qz15b Qz530 Qz3e.
Definition shuffled_memory (m:repair_memory) nodes order pos last moved:=
if bool_decide(pos=last) then m else put_link(put_link m(order_slot order pos)moved)(node_field_word nodes moved(n2w 16))pos.
Theorem shuffle_memory_exact {F} (s t:state 64 F) tab nodes order pos last moved:
has_word s(strlit "t")tab -> has_word s(strlit "nodes")nodes -> has_word s(strlit "pos")pos ->
has_word s(strlit "count")last ->leaf_table_slot s tab 48 order ->
memory s(order_slot order last)=panSem.Word moved ->
evaluate(count_shuffle,s)=(None,t) ->
memory t=shuffled_memory(memory s)nodes order pos last moved.
Proof.
intros T B P C [D Ord] Old Run.
destruct(decide(pos=last)) as [->|Ne].
{ rewrite(last_position_skips_shuffle s last P C) in Run;injection Run as <-;unfold shuffled_memory;destruct(bool_decide(last=last)) eqn:Q;[reflexivity|assert(S:bool_decide(last=last)=true) by(apply bool_decide_spec;reflexivity);congruence]. }
rewrite shuffle_shape,evaluate_eqn in Run;cbn [evaluate_body eval] in Run;rewrite P,C in Run;cbn [ValWord word_cmp] in Run.
destruct(bool_decide(pos=last)) eqn:E;[apply bool_decide_spec in E;contradiction|].
change(evaluate(shuffle_arm,s)=(None,t)) in Run.
destruct(normal_decl _ _ _ _ _ _ Run) as (ptr & fin & Read & Next & ->).
change(eval s(table_arg 48)=Some ptr) in Read;rewrite(header_read_at _ _ _ _ T D Ord) in Read;injection Read as <-.
set(one:=set_var(strlit "order")(ValWord order)s) in *.
destruct(normal_decl _ _ _ _ _ _ Next) as (v & out & Read & Stores & ->).
assert(Co:has_word one(strlit "count")last) by(apply bind_other;[discriminate|exact C]).
change(eval one (panLang.Load One(order_index_expr(strlit "count")))=Some v) in Read.
cbn [eval] in Read;rewrite(order_index_eval one order _ last (bind_same _ _ _) Co) in Read.
cbn [ValWord mem_load mem_load_f is_wf_shape] in Read;destruct(classical_dec _) in Read;try discriminate Read.
change(memory one) with (memory s) in Read;rewrite Old in Read;injection Read as <-.
set(two:=set_var(strlit "moved")(ValWord moved)one) in *.
assert(O:has_word two(strlit "order")order) by(apply bind_other;[discriminate|apply bind_same]).
assert(P2:has_word two(strlit "pos")pos) by(repeat (apply bind_other;[discriminate|]);exact P).
assert(B2:has_word two(strlit "nodes")nodes) by(repeat (apply bind_other;[discriminate|]);exact B).
rewrite evaluate_eqn in Stores;cbn [shuffle_updates count_shuffle count_stage site function_body guestFn_htab_del panLang.body evaluate_body] in Stores;rewrite fix_clock_evaluate in Stores.
change (set_var(strlit "moved")(Val(Word moved))one) with two in Stores.
lazymatch type of Stores with context[evaluate(?q,two)]=>destruct(evaluate(q,two)) as [[rr|] u] eqn:First in Stores end;try discriminate Stores.
destruct(stored_word two u _ (Var Local(strlit "moved")) _ _ (order_index_eval two order _ pos O P2) (bind_same _ _ _) First) as (_ & Written & Rest).
pose proof(proj1(store_keeps_bindings _ _ _ _ First)) as L.
assert(Bu:has_word u(strlit "nodes")nodes) by(unfold has_word;rewrite L;exact B2).
assert(Mu:has_word u(strlit "moved")moved) by(unfold has_word;rewrite L;exact(bind_same one _ _)).
assert(Pu:has_word u(strlit "pos")pos) by(unfold has_word;rewrite L;exact P2).
destruct(stored_word u out _ (Var Local(strlit "pos")) _ _ (node_field_eval u _ _ _ (n2w 16) Bu Mu) Pu Stores) as (_ & Second & Frame).
unfold shuffled_memory;destruct(bool_decide(pos=last)) eqn:Q;[apply bool_decide_spec in Q;contradiction|].
change(memory out=put_link(put_link(memory s)(order_slot order pos)moved)(node_field_word nodes moved(n2w 16))pos).
apply functional_extensionality;intro x;destruct(decide(x=node_field_word nodes moved(n2w 16))) as[->|A];[rewrite put_at;exact Second|rewrite put_away,Frame by exact A].
destruct(decide(x=order_slot order pos)) as[->|B'];[rewrite put_at;exact Written|rewrite put_away,Rest by exact B';reflexivity].
Qed.
End Qz842.

Module Qz843.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Import Qz83c.
Import Qz83d.
Import Qz83e Qz840 Qz534 Qz83f Qz183 Qz15c Qz15b Qz530 Qz3e.
Import Qz842.
Definition load_table(m:repair_memory)tab off:=theWord(m(tab+n2w off)%w).
Definition shuffled_from_input(m:repair_memory)tab nodes pos last:=
let order:=load_table m tab 48 in shuffled_memory m nodes order pos last(theWord(m(order_slot order last))).
Lemma known_header_domain {F}(s:state 64 F) tab off v:has_word s(strlit "t")tab ->
eval s(table_arg off)=Some v ->memaddrs s(tab+n2w off)%w.
Proof. intros T R;unfold table_arg in R;cbn [eval] in R;rewrite(increment_eval s _ tab (n2w off) T) in R.
cbn [ValWord mem_load mem_load_f is_wf_shape] in R;destruct(classical_dec _) in R;[assumption|discriminate].
Qed.
Lemma loaded_word (m:repair_memory) addr:m addr=Word(theWord(m addr)).
Proof. destruct(m addr);reflexivity. Qed.
Theorem shuffled_from_input_exact {F}(s t:state 64 F)tab nodes pos last:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "pos")pos ->
has_word s(strlit "count")last ->evaluate(count_shuffle,s)=(None,t) ->
memory t=shuffled_from_input(memory s)tab nodes pos last.
Proof.
intros T B P C Run;unfold shuffled_from_input.
destruct(bool_decide(pos=last)) eqn:Same.
- apply bool_decide_spec in Same;subst pos;rewrite(last_position_skips_shuffle s last P C) in Run;injection Run as <-.
unfold shuffled_memory;destruct(bool_decide(last=last)) eqn:Q;[reflexivity|assert(S:bool_decide(last=last)=true) by(apply bool_decide_spec;reflexivity);congruence].
- assert(D:memaddrs s(tab+n2w 48)%w).
{ pose proof Run as Arm;rewrite shuffle_shape,evaluate_eqn in Arm;cbn [evaluate_body eval] in Arm;rewrite P,C in Arm;cbn [ValWord word_cmp] in Arm;rewrite Same in Arm.
change(evaluate(shuffle_arm,s)=(None,t)) in Arm;destruct(normal_decl _ _ _ _ _ _ Arm) as(v & u & Read & _).
exact(known_header_domain s tab 48 v T Read). }
apply(shuffle_memory_exact s t tab);try assumption;[split;[exact D|apply loaded_word]|apply loaded_word].
Qed.
End Qz843.

Module Qz844.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Import Qz83c.
Import Qz83d.
Import Qz83e Qz840 Qz534 Qz83f Qz183 Qz15c Qz15b Qz530 Qz3e.
Import Qz841 Qz842.
Import Qz843.
Definition after_delete_links(m:repair_memory)tab nodes leaf:=
if bool_decide(leaf=load_table m tab 56)
then free_leaf_memory(put_link m(tab+n2w 56)%w(n2w 0))tab nodes leaf else after_nonroot_repair m tab nodes leaf.
Lemma successful_root_test {F}(s:state 64 F) tab leaf test:has_word s(strlit "t")tab ->has_word s(strlit "leaf")leaf ->
eval s root_test=Some(ValWord test) ->
test=if bool_decide(leaf=load_table(memory s)tab 56) then n2w 1 else n2w 0.
Proof.
intros T L G;change(eval s (Cmp Equal (Var Local(strlit "leaf"))(table_arg 56))=Some(ValWord test)) in G.
cbn [eval] in G;rewrite L in G;unfold table_arg in G;cbn [eval] in G;rewrite(increment_eval s _ tab (n2w 56) T) in G.
cbn [ValWord mem_load mem_load_f is_wf_shape] in G;destruct(classical_dec _) in G;try discriminate.
unfold load_table;destruct(memory s (tab+n2w 56)%w) as[w];cbn [theWord word_cmp] in *;destruct(bool_decide(leaf=w));injection G as <-;reflexivity.
Qed.
Theorem delete_links_memory {F}(s t:state 64 F) tab nodes leaf ret:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "leaf")leaf ->
evaluate(delete_links,s)=(Some(panSem.Return ret),t) ->memory t=after_delete_links(memory s)tab nodes leaf.
Proof.
intros T B L E;destruct(successful_repair_inputs _ _ _ E) as(_ & _ & test & _ & _ & G).
pose proof(successful_root_test s tab leaf test T L G) as R;unfold after_delete_links.
destruct(bool_decide(leaf=load_table(memory s)tab 56));subst test.
- exact(root_memory_exact s t _ _ _ _ _ T B L G eq_refl E).
- exact(nonroot_memory_exact s t _ _ _ _ T B L G E).
Qed.
End Qz844.

Module Qz845.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Import Qz83c.
Import Qz83d.
Import Qz83e Qz840 Qz534 Qz83f Qz183 Qz15c Qz15b Qz530 Qz3e.
Import Qz844 Qz843.
Definition after_count_stage (m:repair_memory) tab nodes pos leaf:=
let last:=(load_table m tab 24-n2w 1)%w in
let shuffled:=shuffled_from_input m tab nodes pos last in
after_delete_links(put_link shuffled (tab+n2w 24)%w last)tab nodes leaf.
Theorem count_stage_memory {F}(s t:state 64 F) tab nodes pos leaf ret:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "pos")pos ->has_word s(strlit "leaf")leaf ->
evaluate(count_stage,s)=(Some(panSem.Return ret),t) ->memory t=after_count_stage(memory s)tab nodes pos leaf.
Proof.
intros T B P L Run;rewrite count_site_shape in Run;destruct(returned_decl _ _ _ _ _ _ _ Run) as(next & finish & V & Rest & ->).
cbn [count_rhs eval extra.OPT_MMAP] in V.
destruct(eval s(table_arg 24)) as [value|] eqn:Read;[|discriminate V].
assert(D:memaddrs s(tab+n2w 24)%w) by exact(known_header_domain s tab 24 value T Read).
rewrite(header_read_at s tab 24 (load_table(memory s)tab 24) T D (loaded_word _ _)) in Read;injection Read as <-;injection V as <-.
set(last:=(load_table(memory s)tab 24-n2w 1)%w) in *;set(start:=set_var(strlit "count")(ValWord last)s) in *.
assert(C:has_word start(strlit "count")last) by apply bind_same.
assert(T0:has_word start(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(B0:has_word start(strlit "nodes")nodes) by(apply bind_other;[discriminate|exact B]).
assert(P0:has_word start(strlit "pos")pos) by(apply bind_other;[discriminate|exact P]).
rewrite evaluate_eqn in Rest;cbn [evaluate_body] in Rest;rewrite fix_clock_evaluate in Rest.
destruct(evaluate(count_shuffle,start)) as[[r|] x] eqn:Sh in Rest.
{ injection Rest as -> ->;exact(False_ind _ (falls_through_sound count_shuffle eq_refl _ _ _ Sh)). }
pose proof(shuffled_from_input_exact _ _ _ _ _ _ T0 B0 P0 C Sh) as Mid.
assert(Cx:has_word x(strlit "count")last) by(unfold has_word;rewrite(framed_sound(strlit "count") count_shuffle eq_refl _ _ _ Sh I);exact C).
assert(Tx:has_word x(strlit "t")tab) by(unfold has_word;rewrite(framed_sound(strlit "t") count_shuffle eq_refl _ _ _ Sh I);exact T0).
destruct(return_after_store _ _ _ _ _ _ Rest) as(y & Put & Tail).
pose proof(put_link_effect x y _ (Var Local(strlit "count")) _ _ (increment_eval x _ tab (n2w 24) Tx) Cx Put) as Store.
pose proof(proj1(store_keeps_bindings _ _ _ _ Put)) as Ly.
assert(Ty:has_word y(strlit "t")tab) by(unfold has_word;rewrite Ly;exact Tx).
assert(By:has_word y(strlit "nodes")nodes) by(unfold has_word;rewrite Ly,(framed_sound(strlit "nodes") count_shuffle eq_refl _ _ _ Sh I);exact B0).
assert(Ly':has_word y(strlit "leaf")leaf) by(unfold has_word;rewrite Ly,(framed_sound(strlit "leaf") count_shuffle eq_refl _ _ _ Sh I);apply bind_other;[discriminate|exact L]).
change(memory finish=after_count_stage(memory s)tab nodes pos leaf).
rewrite(delete_links_memory _ _ _ _ _ _ Ty By Ly' Tail),Store,Mid;reflexivity.
Qed.
End Qz845.

Module Qz846.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Import Qz83c.
Import Qz83d.
Import Qz83e Qz840 Qz534 Qz83f Qz183 Qz15c Qz15b Qz530 Qz3e.
Import Qz844 Qz843.
Import Qz845.
Definition selected_delete(m:repair_memory)tab leaf:=
let nodes:=load_table m tab 40 in let pos:=theWord(m(node_field_word nodes leaf(n2w 16))) in
after_count_stage m tab nodes pos leaf.
Definition located_delete:=Dec(strlit "nodes")One(table_arg 40)
(Dec(strlit "pos") One(panLang.Load One(node_field_address(strlit "leaf")(n2w 16)))count_stage).
Lemma read_leaf_position {F}(s:state 64 F) nodes v:
has_word s(strlit "nodes")nodes ->
eval s(panLang.Load One(node_field_address(strlit "leaf")(n2w 16)))=Some v ->
exists leaf,has_word s(strlit "leaf")leaf /\ v=ValWord(theWord(memory s(node_field_word nodes leaf(n2w 16)))).
Proof.
intros B Read;destruct(FLOOKUP(locals s)(strlit "leaf")) as[[[leaf]| | ]|] eqn:L;
try solve[cbn [node_field_address eval extra.OPT_MMAP] in Read;rewrite B,L in Read;discriminate].
exists leaf;split;[exact L|];cbn [eval] in Read;rewrite(node_field_eval s _ nodes leaf (n2w 16) B L) in Read.
cbn [ValWord mem_load mem_load_f is_wf_shape] in Read;destruct(classical_dec _) in Read;try discriminate.
destruct(memory s(node_field_word nodes leaf(n2w 16)));injection Read as <-;reflexivity.
Qed.


Lemma located_delete_with_leaf {F}(s t:state 64 F) tab:code s=guest_table ->has_word s(strlit "t")tab ->
evaluate(located_delete,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists leaf,has_word s(strlit "leaf")leaf /\ memory t=selected_delete(memory s)tab leaf.
Proof.
intros C T E;destruct(returned_decl _ _ _ _ _ _ _ E) as(ptr & a & Read & Body & ->).
assert(D:memaddrs s(tab+n2w 40)%w) by exact(known_header_domain s tab 40 ptr T Read).
set(nodes:=load_table(memory s)tab 40).
rewrite(header_read_at s tab 40 nodes T D (loaded_word _ _)) in Read;injection Read as <-.
set(u:=set_var(strlit "nodes")(ValWord nodes)s) in *.
destruct(returned_decl _ _ _ _ _ _ _ Body) as(pos & z & Slot & Tail & ->).
destruct(read_leaf_position u nodes pos (bind_same _ _ _) Slot) as(leaf & L & ->).
set(w:=theWord(memory u(node_field_word nodes leaf(n2w 16)))) in *;set(start:=set_var(strlit "pos")(ValWord w)u) in *.
exists leaf;split;[unfold u,has_word in L;cbn [set_var set_locals locals] in L;rewrite FLOOKUP_UPDATE in L;exact L|];change(memory z=selected_delete(memory s)tab leaf).
apply(count_stage_memory start z tab nodes w leaf (ValWord(n2w 1)));try exact Tail;first[apply bind_same|apply bind_other;[discriminate|first[apply bind_same|exact L|apply bind_other;[discriminate|exact T]]]].
Qed.
End Qz846.

Module Qz847.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz52d.
Import Qz105 Qz537 Qz831 Qz29f Qz3bd.
Import Qz83b Qz83a Qz838 Qz535.
Import Qz83c.
Import Qz83d.
Import Qz83e Qz840 Qz534 Qz83f Qz183 Qz15c Qz15b Qz530 Qz3e.
Import Qz844 Qz843.
Import Qz845.
Import Qz846.
Import Qz532 Qz161 Qz187.
Theorem selected_lookup_memory {F}(s t:state 64 F) tab:code s=guest_table ->has_word s(strlit "t")tab ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists (findst z:state 64 F) leaf,has_word findst(strlit "t")tab /\ state_frame findst=state_frame s /\leaf<>n2w 0 /\
evaluate(function_body guestFn_htab_find_leaf,findst)=(Some(panSem.Return(ValWord leaf)),z) /\memory t=selected_delete(memory s)tab leaf.
Proof.
intros Code T Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as (stride & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert(Tb:has_word before(strlit "t")tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate].
assert(Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite Code,Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as Bdy Env Shape;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(findst:=st) in * end.
assert(W:exists i,val=ValWord i).
{ destruct val as[[i]|fs|lab fs];[exists i;reflexivity| |];
rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Tail;cbn [evaluate_body eval set_var set_locals locals] in Tail;rewrite FLOOKUP_UPDATE in Tail;discriminate Tail. }
destruct W as[i ->].
pose proof(leaf_preserves_frame findst z _ Code Call) as F1.
assert(Nonzero:i<>n2w 0).
{ intro Zero;subst i.
lazymatch type of Tail with evaluate(_,?st)=_=>set(checked:=st) in Tail end.
assert(ReadZero:has_word checked(strlit "leaf")(n2w 0)) by apply bind_same.
rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Tail.
cbn [evaluate_body eval] in Tail;rewrite ReadZero in Tail;cbn [ValWord word_cmp] in Tail.
change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Tail.
rewrite (evaluate_eqn (panLang.Return _)) in Tail;cbn [evaluate_body eval] in Tail;destruct(_<=?_) in Tail;discriminate Tail. }
apply passed_delete_guard in Tail.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keys & last3 & _ & K & ->).
lazymatch type of K with evaluate(_,?st)=_=>set(keyed:=st) in * end.
assert(Tk:has_word keyed(strlit "t")tab) by (unfold keyed,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(Ik:has_word keyed(strlit "leaf")i) by (unfold keyed,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(returned_bind_state _ _ _ _ _ _ _ _ K) as (args & body & env & shape & result & cmp & out & _ & Look & Compare & Body & ->).
assert(Fn2:FLOOKUP guest_table(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(function_body guestFn_memeq,One))) by(vm_compute;reflexivity).
assert(Ck:code keyed=guest_table) by (change(code z=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Call);exact Code).
unfold lookup_code in Look;rewrite Ck,Fn2 in Look;destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as Bdy Env Shape;subst body env shape.
lazymatch type of Compare with evaluate(_,?st)=_=>set(cmpentry:=st) in * end.
pose proof(comparison_preserves_frame cmpentry cmp _ Ck Compare) as F2.
apply passed_delete_guard in Body.
lazymatch type of Body with evaluate(_,?st)=_=>set(compared:=st) in * end.
assert(Fr:state_frame compared=state_frame s) by (change(state_frame cmp=state_frame s);rewrite F2;exact F1).
assert(Mem:memory compared=memory s) by exact(f_equal (@memory 64 F) Fr).
assert(Dom:memaddrs compared=memaddrs s) by exact(f_equal (@memaddrs 64 F) Fr).
assert(Tc:has_word compared(strlit "t")tab) by (apply bind_other;[discriminate|exact Tk]).
assert(Ic:has_word compared(strlit "leaf")i) by (apply bind_other;[discriminate|exact Ik]).
destruct(located_delete_with_leaf compared out tab (eq_trans(evaluate_code_invariant _ _ _ _ Compare) Ck) Tc Body) as(leaf & Got & Final).
unfold has_word in Got;rewrite Ic in Got;injection Got as <-.
exists findst,z,i;split;[reflexivity|split;[reflexivity|split;[exact Nonzero|split;[exact Call|]]]].
change(memory out=selected_delete(memory s)tab i);rewrite Mem in Final;exact Final.
Qed.
End Qz847.

Module Qz848.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz24 Qz158 Qz159 Qz7b Qzce Qzc Qzf.
Import Qz15a Qz535 Qz53b.
Lemma node_load_model {F}(s:state 64 F) nodes i key off:
has_word s(strlit "nodes")nodes ->has_word s key i ->
eval s(panLang.Load One(node_field_address key(n2w off)))=
if classical_dec(memaddrs s(node_field_word nodes i(n2w off))) then Some(ValWord(node_word s nodes i off))else None.
Proof.
intros B I;cbn [eval];rewrite(node_field_eval s key nodes i(n2w off) B I);cbn [ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _) as[Dom|Missing];try reflexivity.
unfold node_word;destruct(memory s _);reflexivity.
Qed.
Lemma leaf_tag_defined {F}(s t:state 64 F)nodes i r:
has_word s(strlit "nodes")nodes ->has_word s(strlit "n")i ->evaluate(leaf_body,s)=(r,t) ->r<>Some Error ->
valid_field s nodes i 24 (node_word s nodes i 24).
Proof.
intros B I Run Good;split;[apply node_word_link|].
pose proof(node_load_model s nodes i (strlit "n") 24 B I) as Read;destruct(classical_dec _) as[D|Missing];[exact D|].
unfold leaf_body,function_body,guestFn_htab_find_leaf in Run;cbn [panLang.body] in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;unfold node_field_address in Read;rewrite Read in Run;injection Run as <- <-;contradiction.
Qed.
Lemma take_selected_child {F} (s t:state 64 F) nodes i off r:
has_word s(strlit "nodes")nodes ->has_word s(strlit "n")i ->
evaluate(Assign Local(strlit "n")(panLang.Load One(node_field_address(strlit "n")(n2w off))),s)=(r,t) ->
repeats_loop r=true -> t=set_var(strlit "n")(ValWord(node_word s nodes i off))s.
Proof. intros B I E Rep;pose proof(node_load_model s nodes i(strlit "n")off B I) as Read.
destruct(classical_dec _) in Read;[eapply take_child;eassumption|rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Read in E;injection E as <- <-;discriminate Rep].
Qed.
Lemma actual_child_step {F}(s t:state 64 F) nodes i bits r:
has_word s(strlit "nodes")nodes ->has_word s(strlit "n")i ->has_word s(strlit "keybits")bits ->
evaluate(leaf_body,s)=(r,t) ->repeats_loop r=true ->
node_word s nodes i 24<>bits /\
(t=set_var(strlit "n")(ValWord(node_word s nodes i 8))s \/t=set_var(strlit "n")(ValWord(node_word s nodes i 16))s).
Proof.
intros B I Bits E Repeats;set(b:=node_word s nodes i 24) in *.
assert(Good:r<>Some Error) by(intro R;subst;discriminate Repeats).
destruct(leaf_tag_defined _ _ _ _ _ B I E Good) as[Val Dom].
pose proof (node_read s nodes i 24 _ b B I Val Dom) as Rb.
unfold leaf_body,function_body,guestFn_htab_find_leaf in E;cbn [panLang.body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;unfold node_field_address in Rb;rewrite Rb in E;cbn [shape_of ValWord] in E.
destruct (bool_decide _) in E;[|injection E as <- <-;discriminate Repeats].
set (u:=set_var (strlit "b") (ValWord b) s) in *.
lazymatch type of E with context [evaluate(Seq ?p ?q,?st)]=>destruct (evaluate(Seq p q,st)) as [res z] eqn:Body in E end.
injection E as -> <-;rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body;cbn [evaluate_body eval] in Body.
assert (Bu:has_word u (strlit "b") b) by apply bind_same.
assert (Ku:has_word u (strlit "keybits") bits) by (apply bind_other;[discriminate|exact Bits]).
change (set_locals (locals s |+ (strlit "b",ValWord b)) s) with u in Body;rewrite Bu,Ku in Body;cbn [ValWord word_cmp] in Body;destruct (bool_decide(b=bits)) eqn:Same.
- change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Body;rewrite (evaluate_eqn panLang.Break) in Body;cbn [evaluate_body] in Body.
injection Body as <- <-;discriminate Repeats.
- assert (Diff:b<>bits) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
split;[exact Diff|].
change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in Body.
rewrite (evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body.
assert (N:has_word u (strlit "nodes") nodes) by (apply bind_other;[discriminate|exact B]).
assert (J:has_word u (strlit "n") i) by (apply bind_other;[discriminate|exact I]).
destruct (eval u _) as [[[v]|xs|nm xs]|] in Body;try (injection Body as <- <-;discriminate Repeats).
destruct (negb _) in Body.
+ left;pose proof (take_selected_child u z nodes i 8 r N J Body Repeats) as ->;apply restore_after_assignment;discriminate.
+ right;pose proof (take_selected_child u z nodes i 16 r N J Body Repeats) as ->;apply restore_after_assignment;discriminate.
Qed.
End Qz848.

Module Qz849.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz24 Qz158 Qz159 Qz7b Qzce Qzc Qzf.
Import Qz15a Qz535 Qz53b.
Import Qz531 Qz848 Qz83a.
Definition lookup_word(m:repair_memory) nodes i off:=theWord(m(node_field_word nodes i(n2w off))).
Fixpoint check_lookup_tree(depth:nat)(m:repair_memory)nodes bits (accept:word 64->bool)i:bool:=
if bool_decide(i=n2w 0) then true else
if bool_decide(lookup_word m nodes i 24=bits) then accept i else
match depth with O=>false | S d=>check_lookup_tree d m nodes bits accept(lookup_word m nodes i 8) &&
check_lookup_tree d m nodes bits accept(lookup_word m nodes i 16) end.
Lemma checked_leaf_loop {F}(s t:state 64 F) nodes bits accept depth i:
has_word s(strlit "nodes")nodes ->has_word s(strlit "keybits")bits ->has_word s(strlit "n")i ->
check_lookup_tree depth(memory s) nodes bits accept i=true ->evaluate(leaf_loop,s)=(None,t) ->
exists leaf,has_word t(strlit "n")leaf /\(leaf=n2w 0 \/accept leaf=true).
Proof.
remember(clock s) as fuel;revert s i depth Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s i depth -> B K I Check Run;change leaf_loop with(While(cursor_guard(strlit "n"))leaf_body) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
cbn [cursor_guard eval] in Run;rewrite I in Run;cbn [ValWord word_cmp] in Run.
destruct(bool_decide(i=n2w 0)) eqn:Zero.
{ apply bool_decide_spec in Zero;subst i;injection Run as <-;exists(n2w 0);auto. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Run.
destruct(clock s=?0) eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(leaf_body,dec_clock s)) as[res u] eqn:E in Run.
assert(Repeat:repeats_loop res=true ->exists child d,has_word u(strlit "n")child /\has_word u(strlit "nodes")nodes /\has_word u(strlit "keybits")bits /\ check_lookup_tree d(memory u)nodes bits accept child=true).
{ intro Rep;destruct(actual_child_step (dec_clock s) u _ _ _ _ B I K E Rep) as(Diff & Link).
assert(Other:bool_decide(lookup_word(memory s)nodes i 24=bits)=false).
{ destruct(bool_decide(lookup_word(memory s)nodes i 24=bits)) eqn:Q;[apply bool_decide_spec in Q;exfalso;exact(Diff Q)|reflexivity]. }
destruct depth as[|d];cbn [check_lookup_tree] in Check;rewrite Zero,Other in Check;try discriminate Check.
apply Bool.andb_true_iff in Check as[L H];destruct Link as[->| ->].
all:lazymatch goal with |-context[set_var _ (ValWord ?child) _]=>exists child,d end.
all:split;[apply bind_same|split;[apply bind_other;[discriminate|exact B]|split;[apply bind_other;[discriminate|exact K]|first[exact L|exact H]]]]. }
assert(Step:clock u<clock s) by(pose proof(evaluate_clock _ _ _ _ E) as Cl;cbn [dec_clock set_clock clock] in Cl;lia).
destruct res as[r|];[destruct r|];try discriminate Run.
all:try solve[destruct(Repeat eq_refl) as(child & d & J & B' & K' & Ch);exact(IH _ Step u child d eq_refl B' K' J Ch Run)].
injection Run as <-;exists i;split;[unfold has_word;rewrite(leaf_break_binding _ _ (strlit "n") ltac:(discriminate) E);exact I|right].
pose proof(break_at_leaf_tag (dec_clock s) u _ _ _ _ B I K (leaf_tag_defined (dec_clock s) u _ _ _ B I E ltac:(discriminate)) E) as Same.
assert(At:bool_decide(lookup_word(memory s)nodes i 24=bits)=true) by(apply bool_decide_spec;exact Same).
destruct depth;cbn [check_lookup_tree] in Check;rewrite Zero,At in Check;exact Check.
Qed.
End Qz849.

Module Qz84a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz24 Qz158 Qz159 Qz7b Qzce Qzc Qzf.
Import Qz15a Qz535 Qz53b.
Import Qz849 Qz843 Qz15b Qz187 Qz161 Qz8c Qz183.
Lemma read_table_value {F}(s:state 64 F) tab off v:
has_word s(strlit "t")tab ->eval s(table_arg off)=Some v ->v=ValWord(load_table(memory s)tab off).
Proof.
intros T R;pose proof(known_header_domain _ _ _ _ T R) as D;rewrite(header_read_at s tab off _ T D (loaded_word _ _)) in R;injection R as <-;reflexivity.
Qed.
Definition check_table_leaves depth m tab accept:=
check_lookup_tree depth m (load_table m tab 40) ((load_table m tab 0)*n2w 8)%w accept(load_table m tab 56).
Theorem checked_table_lookup {F}(s t:state 64 F)tab ret depth accept:
has_word s(strlit "t")tab ->check_table_leaves depth(memory s)tab accept=true ->
evaluate(function_body guestFn_htab_find_leaf,s)=(Some(panSem.Return ret),t) ->
exists i,ret=ValWord i /\(i=n2w 0 \/accept i=true).
Proof.
intros T Check E;set(bytes:=load_table(memory s)tab 0);set(nodes:=load_table(memory s)tab 40);set(root:=load_table(memory s)tab 56).
destruct(returned_decl _ _ _ _ _ _ _ E) as(bits & last & Read & Body & ->).
change(eval s read_key_bits=Some bits) in Read;unfold read_key_bits in Read;cbn [eval extra.OPT_MMAP] in Read.
destruct(eval s(table_arg 0)) as[v|] eqn:V;[|discriminate Read].
pose proof(read_table_value _ _ _ _ T V) as ->;change(Some(ValWord(bytes*n2w 8)%w)=Some bits) in Read;injection Read as <-.
set(one:=set_var(strlit "keybits")(ValWord(bytes*n2w 8)%w)s) in *.
destruct(returned_decl _ _ _ _ _ _ _ Body) as(ptr & mid & Read & Tail & ->).
change(eval one(table_arg 40)=Some ptr) in Read;pose proof(read_table_value one tab 40 ptr ltac:(apply bind_other;[discriminate|exact T]) Read) as ->.
clear Read;change(load_table(memory one)tab 40) with nodes in *;set(two:=set_var(strlit "nodes")(ValWord nodes)one) in *.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as(i & fin & Read & Run & ->).
change(eval two(table_arg 56)=Some i) in Read;pose proof(read_table_value two tab 56 i ltac:(repeat(apply bind_other;[discriminate|]);exact T) Read) as ->.
change(load_table(memory two)tab 56) with root in *;set(entry:=set_var(strlit "n")(ValWord root)two) in *.
destruct(seq_return_after leaf_loop (panLang.Return(Var Local(strlit "n"))) entry fin ret
ltac:(intros a b w R;exact(proj2(walk_preserves_sound (strlit "t") leaf_loop eq_refl a b _ R))) Run) as(u & Loop & End).
destruct(checked_leaf_loop entry u nodes (bytes*n2w 8)%w accept depth root
ltac:(apply bind_other;[discriminate|apply bind_same]) ltac:(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]])
(bind_same _ _ _) Check Loop) as(leaf & L & Good).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite L in End;destruct(_<=?_) in End;[injection End as <- _;exists leaf;auto|discriminate End].
Qed.
End Qz84a.

Module Qz84b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import Qz82c.
Import Qz82d Qz359 Qz830 Qz735.


Import Qz831 Qz832 Qz835 Qz836 Qz537.
Import Qz83a Qz837 Qz847 Qz846 Qz843.
Import Qz84a.
Fixpoint check_rollback_run (passes depth:nat)(m:repair_memory)tab (saved:word 64):bool:=
if w2n(load_table m tab 24)<=? w2n saved then true else
match passes with O=>false | S remaining=>check_table_leaves depth m tab
(fun leaf=>check_rollback_run remaining depth(selected_delete m tab leaf)tab saved) end.
Lemma enabled_count {F}(s:state 64 F) tab saved v:
has_word s(strlit "t")tab ->has_word s(strlit "n")saved ->
eval s truncate_guard=Some(ValWord v) ->v<>n2w 0 ->
(w2n(load_table(memory s)tab 24)<=?w2n saved)=false.
Proof.
intros T N G NZ;destruct(truncate_guard_fields s v G NZ) as(tab' & n' & current & T' & N' & Dom & Cell & Above).
unfold has_word in T',N';rewrite T in T';rewrite N in N';injection T' as <-;injection N' as <-.
unfold load_table;unfold gas_cell in Cell;rewrite Cell;apply N.leb_gt;exact Above.
Qed.
Lemma checked_run_backedge {F}(s u finish:state 64 F) tab saved depth n r:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "n")saved ->enters_loop truncate_guard s=true ->
evaluate(truncate_body,dec_clock s)=(None,u) ->evaluate(truncate_loop,s)=(r,finish) ->r<>Some TimeOut ->
check_table_leaves depth(memory s)tab(fun leaf=>check_rollback_run n depth(selected_delete(memory s)tab leaf)tab saved)=true ->
has_word u(strlit "t")tab /\has_word u(strlit "n")saved /\ check_rollback_run n depth(memory u)tab saved=true.
Proof.
intros M T N On Body Loop Done Checked.
destruct(actual_reached_deletion truncate_body (dec_clock s) (dec_clock s) u (reached_root _ _) (proj1 M) Body) as(Loc & rv & Call & Fail).
assert(One:rv=ValWord(n2w 1)).
{ destruct(decide(rv=ValWord(n2w 1))) as[E|E];[exact E|exfalso];specialize(Fail E).
apply(terminating_while_changes_state truncate_guard truncate_body s u finish None r On Body eq_refl Loop Done).
rewrite Fail;destruct s;reflexivity. }
subst rv;destruct Call as(args & ls & sh & entry & last & RS & C & Fr & _ & Del & End & Arg).
pose proof(f_equal (@memory 64 F) Fr) as Me;change(memory entry=memory s) in Me.
pose proof(f_equal (@code 64 F) Fr) as Ce;change(code entry=code s) in Ce.
destruct(selected_lookup_memory entry last tab (eq_trans Ce(proj1 M))(Arg tab T) Del) as(findst & z & leaf & Tf & Ff & NZ & Lookup & Result).
pose proof(f_equal (@memory 64 F) Ff:memory findst=memory entry) as Mf.
rewrite <-Me,<-Mf in Checked;destruct(checked_table_lookup _ _ _ _ depth _ Tf Checked Lookup) as(i & Val & Good);injection Val as <-.
destruct Good as[Z|Paid];[contradiction|];rewrite Mf in Paid;rewrite <-Result in Paid.
pose proof(f_equal (@memory 64 F) End) as Out;change(memory u=memory last) in Out.
split;[unfold has_word;rewrite Loc;exact T|split;[unfold has_word;rewrite Loc;exact N|rewrite Out;exact Paid]].
Qed.
Theorem replayed_truncate_cost {F}(s t:state 64 F)tab saved passes depth r k:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "n")saved ->check_rollback_run passes depth(memory s)tab saved=true ->
evaluate(truncate_loop,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps truncate_loop s=Some k ->
k<=truncate_cost(N.of_nat passes).
Proof.
intros M T N Check Run Done Work;unfold truncate_cost.
eapply(ranked_fine_work statement_steps truncate_guard truncate_body
(fun st j=>mapped st /\has_word st(strlit "t")tab /\has_word st(strlit "n")saved /\evaluate(truncate_loop,st)=(r,t) /\
exists n,j=N.of_nat n /\check_rollback_run n depth(memory st)tab saved=true) 5268402250320);
[|exact(conj M(conj T(conj N(conj Run(ex_intro _ passes(conj eq_refl Check))))))|exact Run|exact Done|exact Work].
intros st j v res u (Map & Tb & Sv & Loop & n & -> & Check0) G NZ Tick Body OK.
pose proof(enabled_count st tab saved v Tb Sv G NZ) as Enabled;destruct n as[|n];cbn [check_rollback_run] in Check0;rewrite Enabled in Check0;try discriminate.
split;[intros h H;exact(deletion_pass_bound (dec_clock st) res u h Map Body OK H)|].
destruct res as[exit|];[destruct exit;try lia;exfalso;eapply truncate_never_continues;exact Body|].
assert(Zero:(clock st=?0)=false) by(apply N.eqb_neq;lia).
assert(Take:negb(bool_decide(v=n2w 0))=true) by(destruct(bool_decide(v=n2w 0)) eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
assert(On:enters_loop truncate_guard st=true) by(unfold enters_loop;rewrite G;cbn [ValWord];rewrite Take,Zero;reflexivity).
destruct(checked_run_backedge st u t tab saved depth n r Map Tb Sv On Body Loop Done Check0) as(Tu & Nu & Ch).
exists(N.of_nat n);split;[lia|split;[exact(mapped_preserved _ _ _ _ Body Map)|split;[exact Tu|split;[exact Nu|split;[|exists n;auto]]]]].
change(evaluate(While truncate_guard truncate_body,st)=(r,t)) in Loop;rewrite evaluate_eqn in Loop;cbn [evaluate_body] in Loop;
rewrite G in Loop;cbn [ValWord] in Loop;rewrite Take,Zero,fix_clock_evaluate,Body in Loop;exact Loop.
Qed.
End Qz84b.

Module Qz84c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz24 Qz158 Qz159 Qz7b Qzce Qzc Qzf.
Import Qz15a Qz535 Qz53b.
Import Qz531 Qz848 Qz83a.
Import Qz17 Qz10 Qz849 Qz84a Qz84b Qz843 Qz846 Qz16a.
Fixpoint lookup_max (depth:nat)(m:repair_memory) nodes bits(visit:word 64->option nat)i:option nat:=
if bool_decide(i=n2w 0) then Some O else
if bool_decide(lookup_word m nodes i 24=bits) then visit i else
match depth with O=>None | S d=>
match lookup_max d m nodes bits visit(lookup_word m nodes i 8), lookup_max d m nodes bits visit(lookup_word m nodes i 16) with
|Some lo,Some hi=>Some(Nat.max lo hi) |_,_=>None end end.
Lemma lookup_max_sound depth m nodes bits visit accept:
forall i n budget,(forall leaf k,visit leaf=Some k ->(k<=budget)%nat ->accept leaf=true) ->
lookup_max depth m nodes bits visit i=Some n ->(n<=budget)%nat ->check_lookup_tree depth m nodes bits accept i=true.
Proof.
induction depth as[|d IH];intros i n budget Good Run Le;cbn [lookup_max] in Run;cbn [check_lookup_tree];
destruct(bool_decide(i=n2w 0));[reflexivity| |reflexivity|];destruct(bool_decide(lookup_word m nodes i 24=bits));try exact(Good i n Run Le);try discriminate Run.
destruct(lookup_max d m nodes bits visit(lookup_word m nodes i 8)) as[a|] eqn:A;[|discriminate Run].
destruct(lookup_max d m nodes bits visit(lookup_word m nodes i 16)) as[b|] eqn:B;[|discriminate Run].
injection Run as <-;apply Bool.andb_true_iff;split;[eapply IH;[exact Good|exact A|lia]|eapply IH;[exact Good|exact B|lia]].
Qed.
Fixpoint rollback_pass_bound (fuel depth:nat)(m:repair_memory)tab (saved:word 64):option nat:=
if w2n(load_table m tab 24)<=?w2n saved then Some O else
match fuel with O=>None |S remaining=>
option_map S(lookup_max depth m(load_table m tab 40)((load_table m tab 0)*n2w 8)%w
(fun leaf=>rollback_pass_bound remaining depth(selected_delete m tab leaf)tab saved)(load_table m tab 56)) end.
Lemma pass_bound_checked fuel depth:
forall m tab saved n budget,rollback_pass_bound fuel depth m tab saved=Some n ->(n<=budget)%nat ->
check_rollback_run budget depth m tab saved=true.
Proof.
induction fuel as[|fuel IH];intros m tab saved n budget Run Le;cbn [rollback_pass_bound] in Run;
destruct budget as[|budget];cbn [check_rollback_run];destruct(w2n(load_table m tab 24)<=?w2n saved);try reflexivity;try discriminate Run.
all:destruct(lookup_max depth m _ _ _ _) as[res|] eqn:Res;try discriminate Run;injection Run as <-;try lia.
unfold check_table_leaves;eapply(lookup_max_sound depth m _ _ _ _ _ res budget);[|exact Res|lia].
intros leaf k Recur K;exact(IH _ _ _ _ _ Recur K).
Qed.
End Qz84c.

Module Qz84d.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2c1 Qzdb Qz150 Qz2c9.
Import Qz2cd Qz83a Qz843.
Definition active_pointer {F}(s:state 64 F) key:option(word 64):=
match FLOOKUP(globals s)key with Some(Val(Word w))=>Some w|_=>None end.
Fixpoint read_frames (depth:nat)(m:repair_memory)(ev rec:word 64):option(list(word 64*word 64)):=
match depth with O=>None |S rest=>
if bool_decide(load_table m rec 16=n2w 0) then Some[(ev,rec)] else
option_map(cons(ev,rec))(read_frames rest m (theWord(m rec))(load_table m rec 8)) end.
Lemma read_frames_sound {F} depth(s:state 64 F) ev rec fs:
read_frames depth(memory s)ev rec=Some fs ->spill_chain s ev rec fs.
Proof.
revert ev rec fs;induction depth as[|depth IH];intros ev rec fs Run;cbn [read_frames] in Run;[discriminate Run|].
destruct(bool_decide(load_table(memory s)rec 16=n2w 0)) eqn:Root.
- injection Run as <-;constructor;apply bool_decide_spec in Root;unfold gas_cell;rewrite(loaded_word(memory s)(rec+n2w 16)%w);f_equal;exact Root.
- destruct(read_frames depth(memory s)(theWord(memory s rec))(load_table(memory s)rec 8)) as[tail|] eqn:Next;[|discriminate Run].
injection Run as <-;eapply(spill_child _ ev rec _ _ (load_table(memory s)rec 16)(load_table(memory s)rec 40)).
+ intro E;assert(Same:bool_decide(load_table(memory s)rec 16=n2w 0)=true) by(apply bool_decide_spec;exact E);congruence.
+ repeat split;apply loaded_word.
+ exact(IH _ _ _ Next).
Qed.
Lemma read_frames_complete {F}(s:state 64 F) ev rec fs:
spill_chain s ev rec fs ->forall depth,(length fs<=depth)%nat ->read_frames depth(memory s)ev rec=Some fs.
Proof.
intro Chain;induction Chain as[ev rec K|ev rec parent prev kind msg tail NZ Link Sub IH];intros depth Enough;
destruct depth as[|depth];cbn [List.length] in Enough;try lia;cbn [read_frames].
- unfold load_table,gas_cell in *;rewrite K;reflexivity.
- destruct Link as(P & R & K & M);unfold load_table,gas_cell in *;rewrite P,R,K;cbn [theWord].
destruct(bool_decide(kind=n2w 0)) eqn:Zero;[apply bool_decide_spec in Zero;contradiction|].
rewrite(IH depth ltac:(lia));reflexivity.
Qed.
Definition metered_weight(m:repair_memory)(f:word 64*word 64):=
w2n(load_table m(fst f)64)+w2n(load_table m(fst f)192)+1+
(if ((w2n(load_table m(snd f)32)=?0) &&negb(w2n(load_table m(fst f)104)=?0)) then 1 else 0).
Definition meter_value(m:repair_memory)fs:=List.fold_right(fun f n=>metered_weight m f+n) 0 fs.
Lemma measured_cell {F}(s:state 64 F)p off:w2n(load_table(memory s)p off)=cell_nat s p off.
Proof. unfold load_table,cell_nat,gas_cell;destruct(memory s _);reflexivity. Qed.
Lemma metered_value_eq {F}(s:state 64 F) fs:meter_value(memory s)fs=chain_weight s fs.
Proof. induction fs as[|f fs IH];[reflexivity|].
change(metered_weight(memory s) f+meter_value(memory s)fs=frame_weight s f+chain_weight s fs).
unfold metered_weight,frame_weight,runnable_bit;rewrite !measured_cell,IH;reflexivity. Qed.
Definition reflected_potential {F} depth(s:state 64 F):=
match active_pointer s(strlit "ev"),active_pointer s(strlit "cur_cont") with
|Some ev,Some rec=>option_map(meter_value(memory s))(read_frames depth(memory s)ev rec)|_,_=>None end.
Theorem reflected_potential_exact {F}(s:state 64 F)n:
gas_potential s n <->exists depth,reflected_potential depth s=Some n.
Proof.
split.
- intros(ev & rec & fs & E & R & Chain & ->);exists(length fs);unfold reflected_potential,active_pointer;rewrite E,R;cbn [ValWord].
rewrite(read_frames_complete _ _ _ _ Chain _ (Nat.le_refl _));cbn [option_map];rewrite metered_value_eq;reflexivity.
- intros(d & Run);unfold reflected_potential,active_pointer in Run.
destruct(FLOOKUP(globals s)(strlit "ev")) as[[[ev]| | ]|] eqn:E;try discriminate Run;
destruct(FLOOKUP(globals s)(strlit "cur_cont")) as[[[rec]| | ]|] eqn:R;try discriminate Run;
destruct(read_frames d(memory s)ev rec) as[fs|] eqn:Trace;try discriminate Run.
injection Run as <-;exists ev,rec,fs;split;[exact E|split;[exact R|split;[exact(read_frames_sound _ _ _ _ _ Trace)|apply metered_value_eq]]].
Qed.
End Qz84d.

Module Qz84e.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qze9 Qz1d Qz3 Qz17 Qz5f Qz7e Qzf9 Qz230 Qz237 Qz23a Qz23e Qz23c.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz240 Qz23f Qz1c7 Qz241 Qz243 Qz233 Qz235 Qz5.
Import Qz244 Qz245 Qz278 Qz279.
Import Qz27a Qz27f.
Import Qz293 Qz292 Qz294 Qz28f Qz28a.
Import Qz295 Qz296.
Import Qz6df.
Import Qz6e0 Qz6e3.
Import Qz6e4 Qz27c Qz1a2.
Import Qz6e5 Qz2c1 Qzce.
Import Qz303 Qz313.
Import Qz236 Qz1ce Qz1df Qz22f.
Import HostMemory.
Import Qz1c5.
Import Qz6e6 Qz6e7 Qz6e8 Qz37c Qze8 Qz6ed.
Import Qz6ee Qz43a.
Import Qz6f4 Qz6f5 Qz6f6 Qz289 Qz6e1.
Import Qz6fc Qz6fe Qz1ab Qz2d3 Qz2e1.
Import Qz2f3 Qz6ff Qz700.
Import Qz701 Qz71c.
Import Qz16a.
Import Qz312 Qz71d Qz73a Qz3ba.
Import Qz820 Qz62d Qz62a Qz81a Qz815 Qz817 Qz818.
Import Qz828 Qz829 Qz823 Qz82a Qz22 Qz814 Qz82 Qz81.
Import Qzc Qz1 Qz1a3 Qzba Qz62e Qz23b Qz1c8 Qz7b Qz234 Qz437.
Import Qz82b Qz837 Qz835 Qz831 Qz535.
Import Qzdb Qzf Qz155 Qz156 Qz153 Qz82c Qz83c Qz83a Qz537 Qz7f Qz63 Qz836.
Import words.

Import Qz84b Qz159 Qz10 Qzc Qz84c Qzbc Qzbd.
Import Qz84d Qz843 Qz2cd Qz2e4 Qz2cb Qz4eb Qz2ce Qz507 Qze5 Qz2b0 Qz2e3 Qz70c.
Import alignment.
Import Parameters.
Definition check_chain_cells fs (test:word 64->bool):=List.forallb(fun f:word 64*word 64=>
List.forallb(fun off=>test(fst f+n2w off)%w)gas_offsets &&List.forallb(fun off=>test(snd f+n2w off)%w)record_offsets)fs.
Lemma chain_cells_exact fs test:check_chain_cells fs test=true <->chain_footprint fs(fun a=>test a=true).
Proof.
unfold check_chain_cells,chain_footprint,frame_footprint,protected_offsets;rewrite List.forallb_forall;split;intros H f In;specialize(H f In).
- apply Bool.andb_true_iff in H as[L R];split;intros off In';[exact(proj1(List.forallb_forall _ _) L off In')|exact(proj1(List.forallb_forall _ _) R off In')].
- apply Bool.andb_true_iff;destruct H as[L R];split;apply List.forallb_forall;assumption.
Qed.
Definition located_frame_check (ev rec:word 64) tail:=
let below:=w2n rec+104 in
(scratchStart<=?w2n ev) && (w2n ev+280<=?scratchEnd) &&aligned 3 ev &&(below<=?w2n ev) &&
check_chain_cells tail(fun a=>((w2n a<?w2n ev)||(w2n ev+280<=?w2n a)) && (below<=?w2n a)).
Lemma located_frame_exact ev rec tail:located_frame_check ev rec tail=true <->separated_records ev rec tail.
Proof.
unfold located_frame_check,separated_records,frame_record,outside_live_frame;rewrite !Bool.andb_true_iff,!N.leb_le,chain_cells_exact.
unfold chain_footprint,frame_footprint,protected_offsets;setoid_rewrite Bool.andb_true_iff;setoid_rewrite Bool.orb_true_iff;
setoid_rewrite N.ltb_lt;setoid_rewrite N.leb_le;tauto.
Qed.
Definition stack_region_check ev rec tail (base:word 64) cap:=
(w2n base+32*cap<?dimword 64) &&check_chain_cells((ev,rec)::tail)(fun a=> (w2n a<?w2n base)||(w2n base+32*cap<=?w2n a)).
Lemma stack_region_exact ev rec tail base cap:stack_region_check ev rec tail base cap=true <->operand_region ev rec tail base cap.
Proof.
unfold stack_region_check,operand_region,outside_interval;rewrite Bool.andb_true_iff,N.ltb_lt,chain_cells_exact;
unfold chain_footprint,frame_footprint,protected_offsets;setoid_rewrite Bool.orb_true_iff;setoid_rewrite N.ltb_lt;setoid_rewrite N.leb_le;reflexivity.
Qed.
Definition stack_check(m:Qz83a.repair_memory) (scratch:word 64) ev rec tail:=
let base:=load_table m ev 8 in let sp:=load_table m ev 16 in let cap:=w2n(load_table m ev 232) in
stack_region_check ev rec tail base cap &&(w2n sp<=?cap)&&(0<?cap)&&(cap<=?1024)&&(w2n scratch<=?w2n rec).
Lemma stack_check_sound {F}(s:state 64 F) ev rec tail hp fp scratch:
arena_pointers s hp fp scratch ->ordered_arenas hp fp scratch ->stack_check(memory s)scratch ev rec tail=true ->operand_layout s ev rec tail.
Proof.
intros(_ & Fp & Sp) (_ & _ & _ & Order & _) H;unfold stack_check in H;rewrite !Bool.andb_true_iff,!N.leb_le,N.ltb_lt,stack_region_exact in H.
exists(load_table(memory s)ev 8),(load_table(memory s)ev 16),(load_table(memory s)ev 232).
destruct H as((((R & Bound) & Pos) & Cap) & Place);split;[exact R|split;[apply loaded_word|split;[apply loaded_word|split;[apply loaded_word|split;[exact Bound|split;[lia|]]]]]].
exists fp,scratch;auto.
Qed.
End Qz84e.

Module Qz84f.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qze9 Qz1d Qz3 Qz17 Qz5f Qz7e Qzf9 Qz230 Qz237 Qz23a Qz23e Qz23c.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz240 Qz23f Qz1c7 Qz241 Qz243 Qz233 Qz235 Qz5.
Import Qz244 Qz245 Qz278 Qz279.
Import Qz27a Qz27f.
Import Qz293 Qz292 Qz294 Qz28f Qz28a.
Import Qz295 Qz296.
Import Qz6df.
Import Qz6e0 Qz6e3.
Import Qz6e4 Qz27c Qz1a2.
Import Qz6e5 Qz2c1 Qzce.
Import Qz303 Qz313.
Import Qz236 Qz1ce Qz1df Qz22f.
Import HostMemory.
Import Qz1c5.
Import Qz6e6 Qz6e7 Qz6e8 Qz37c Qze8 Qz6ed.
Import Qz6ee Qz43a.
Import Qz6f4 Qz6f5 Qz6f6 Qz289 Qz6e1.
Import Qz6fc Qz6fe Qz1ab Qz2d3 Qz2e1.
Import Qz2f3 Qz6ff Qz700.
Import Qz701 Qz71c.
Import Qz16a.
Import Qz312 Qz71d Qz73a Qz3ba.
Import Qz820 Qz62d Qz62a Qz81a Qz815 Qz817 Qz818.
Import Qz828 Qz829 Qz823 Qz82a Qz22 Qz814 Qz82 Qz81.
Import Qzc Qz1 Qz1a3 Qzba Qz62e Qz23b Qz1c8 Qz7b Qz234 Qz437.
Import Qz82b Qz837 Qz835 Qz831 Qz535.
Import Qzdb Qzf Qz155 Qz156 Qz153 Qz82c Qz83c Qz83a Qz537 Qz7f Qz63 Qz836.
Import words.

Import Qz84b Qz159 Qz10 Qzc Qz84c Qzbc Qzbd.
Definition rollback_function_quote n:=8+truncate_cost(N.of_nat n).
Theorem replayed_rollback_function {F}(s t:state 64 F)tab saved depth r k n:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "n")saved ->
check_rollback_run n depth(memory s)tab saved=true ->
evaluate(function_body guestFn_htab_truncate,s)=(r,t) ->r<>Some TimeOut ->
source_work statement_steps (function_body guestFn_htab_truncate)s=Some k ->k<=rollback_function_quote n.
Proof.
intros M T N Calc Run Done Work.
change(evaluate(Dec(strlit "stride") One(table_arg 8)(Seq truncate_loop(panLang.Return(panLang.Const(n2w 0)))),s)=(r,t)) in Run.
assert(A:forall v,eval s(table_arg 8)=Some v ->forall u o h,
evaluate(Seq truncate_loop(panLang.Return(panLang.Const(n2w 0))),set_var(strlit "stride") v s)=(o,u) -> o<>Some TimeOut ->
source_work statement_steps (Seq truncate_loop(panLang.Return(panLang.Const(n2w 0))))(set_var(strlit "stride")v s)=Some h ->
h<=1+truncate_cost(N.of_nat n)+(1+operand_steps (panLang.Const(n2w 0):exp 64))).
{ intros v V u o h;apply fine_then_return;intros exit last j;apply(replayed_truncate_cost (set_var(strlit "stride")v s)last tab saved n depth exit j M);
[apply bind_other;[discriminate|exact T]|apply bind_other;[discriminate|exact N]|exact Calc]. }
pose proof(fine_decl_at _ _ _ _ s t r k _ A Run Done Work) as Bound.
change(k<=5+(1+truncate_cost(N.of_nat n)+2)) in Bound;unfold rollback_function_quote;lia.
Qed.
Theorem computed_rollback_function {F}(s t:state 64 F)tab saved fuel depth r k n:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "n")saved ->
rollback_pass_bound fuel depth(memory s)tab saved=Some n ->
evaluate(function_body guestFn_htab_truncate,s)=(r,t) ->r<>Some TimeOut ->
source_work statement_steps (function_body guestFn_htab_truncate)s=Some k ->k<=rollback_function_quote n.
Proof. intros M T N Calc;apply(replayed_rollback_function s t tab saved depth r k n M T N).
exact(pass_bound_checked _ _ _ _ _ _ _ Calc (Nat.le_refl _)). Qed.
End Qz84f.

Module Qz850.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qze9 Qz1d Qz3 Qz17 Qz5f Qz7e Qzf9 Qz230 Qz237 Qz23a Qz23e Qz23c.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz240 Qz23f Qz1c7 Qz241 Qz243 Qz233 Qz235 Qz5.
Import Qz244 Qz245 Qz278 Qz279.
Import Qz27a Qz27f.
Import Qz293 Qz292 Qz294 Qz28f Qz28a.
Import Qz295 Qz296.
Import Qz6df.
Import Qz6e0 Qz6e3.
Import Qz6e4 Qz27c Qz1a2.
Import Qz6e5 Qz2c1 Qzce.
Import Qz303 Qz313.
Import Qz236 Qz1ce Qz1df Qz22f.
Import HostMemory.
Import Qz1c5.
Import Qz6e6 Qz6e7 Qz6e8 Qz37c Qze8 Qz6ed.
Import Qz6ee Qz43a.
Import Qz6f4 Qz6f5 Qz6f6 Qz289 Qz6e1.
Import Qz6fc Qz6fe Qz1ab Qz2d3 Qz2e1.
Import Qz2f3 Qz6ff Qz700.
Import Qz701 Qz71c.
Import Qz16a.
Import Qz312 Qz71d Qz73a Qz3ba.
Import Qz820 Qz62d Qz62a Qz81a Qz815 Qz817 Qz818.
Import Qz828 Qz829 Qz823 Qz82a Qz22 Qz814 Qz82 Qz81.
Import Qzc Qz1 Qz1a3 Qzba Qz62e Qz23b Qz1c8 Qz7b Qz234 Qz437.
Import Qz82b Qz837 Qz835 Qz831 Qz535.
Import Qzdb Qzf Qz155 Qz156 Qz153 Qz82c Qz83c Qz83a Qz537 Qz7f Qz63 Qz836.
Import words.

Import Qz84b Qz159 Qz10 Qzc Qz84c Qzbc Qzbd.
Import Qz1c6 Qz612 Qz84d Qz84e Qz843 Qz251 Qz2dc Qz704 Qz70d Qz715 Qz71c Qz2e4 Qz2e3 Qz70c Qz2cd Qz2f3 Qz84f.
Import Parameters.
Definition frame_inputs {F}(s:state 64 F) depth ev rec tail:=
active_pointer s(strlit "ev")=Some ev /\active_pointer s(strlit "cur_cont")=Some rec /\
read_frames depth(memory s)ev rec=Some((ev,rec)::tail).
Lemma current_inputs {F}(s:state 64 F) ev rec tail:
current_chain s ev rec tail ->exists d,frame_inputs s d ev rec tail.
Proof.
intros(E & R & Chain);exists(length((ev,rec)::tail));unfold frame_inputs,active_pointer;rewrite E,R;split;[reflexivity|split;[reflexivity|]].
exact(read_frames_complete _ _ _ _ Chain _ (Nat.le_refl _)).
Qed.




Definition gas_drop_check {F} depth(s:state 64 F)n:=match reflected_potential depth s with Some m=>m<?n|None=>false end.
End Qz850.

Module Qz851.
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
Import Qz71f Qz726 Qz3b6 Qz1d Qz3ba.
Import alist.
Definition marks_buffer (p:prog 64):=match p with
|DecCall k _ f [Op asm.Add[Var Local a;Var Local b]] _=> bool_decide(k=strlit "buf") && bool_decide(f=strlit "alloc") &&
bool_decide(a=strlit "hl") && bool_decide(b=strlit "payload")
|_=>false end.
Definition measures_header k f (args:list(exp 64)):=bool_decide(k=strlit "hl") && bool_decide(f=strlit "rlp_list_header_len") &&
same_args args [Var Local(strlit "payload")].
Fixpoint check_header fresh (p:prog 64):bool:=
(if marks_buffer p then fresh else true) &&
match p with
| Seq a b|If _ a b=>check_header false a && check_header false b
| While _ b|Dec _ _ _ b=>check_header false b
| DecCall k _ f args b=>check_header(measures_header k f args)b
| Call(Some(_,Some(_,(_,h)))) _ _=>check_header false h
| _=>true end.






Local Opaque guest_table.
End Qz851.

Module Qz852.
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
Import Qz71f Qz726 Qz3b6 Qz1d Qz3ba.
Import alist.
Import Qz851 Qz19d.
Local Opaque guest_table.








Definition payload_room {F} root (start:state 64 F):=forall s,reached root start fill_buffer s ->mapped s ->
forall n,has_word s(strlit "payload")n ->w2n n+9<dimword 64.
End Qz852.

Module Qz853.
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
Import Qz71f Qz726 Qz3b6 Qz1d Qz3ba.
Import alist.
Import Qz851 Qz19d.
Local Opaque guest_table.
Import Qz852.
Import Qz191.
Fixpoint has_buffer (p:prog 64):bool:=marks_buffer p ||
match p with
|Dec _ _ _ b|DecCall _ _ _ _ b|While _ b|Call(Some(_,Some(_,(_,b)))) _ _=>has_buffer b
|Seq a b|If _ a b=>has_buffer a || has_buffer b
|_=>false end.
Fixpoint buffer_spine (p:prog 64):bool:=match p with
|Dec _ _ _ b=>buffer_spine b
|DecCall _ _ _ _ b=>(negb(marks_buffer p) || negb(has_buffer b)) && buffer_spine b
|Seq a b=>negb(has_buffer a) && buffer_spine b
|If _ a b=>negb(has_buffer a || has_buffer b)
|While _ b|Call(Some(_,Some(_,(_,b)))) _ _=>negb(has_buffer b)
|_=>true end.
Definition checked_spine_entry(d:funname*(list(varname*shape)*(prog 64*shape))):=
let p:=fst(snd(snd d)) in (negb(has_buffer p) || bool_decide(fst d=strlit "_node_rlp_finish")) && buffer_spine p.
Example guest_buffer_spines:forallb checked_spine_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Transparent guest_table.
Lemma all_spines f ps b rt:FLOOKUP guest_table f=Some(ps,(b,rt)) ->
(negb(has_buffer b)||bool_decide(f=strlit "_node_rlp_finish")) && buffer_spine b=true.
Proof.
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst)) f=Some(ps,(b,rt)) ->(negb(has_buffer b)||bool_decide(f=strlit "_node_rlp_finish")) && buffer_spine b=true).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _) as [v|] eqn:L;[|discriminate].
intros [= ->];apply ALOOKUP_In in L;apply List.in_rev in L;pose proof guest_buffer_spines as T.
rewrite forallb_forall in T;exact(T _ L).
Qed.
Lemma buffer_path_contains {F} (u:state 64 F) p s:caller_path marks_buffer fill_buffer u p s ->has_buffer p=true.
Proof.
induction 1;[reflexivity| | |];cbn [has_buffer];rewrite H;cbn;try assumption.
apply Bool.orb_true_iff;right;assumption.
Qed.
Definition buffer_path_post {F} (post:state 64 F->Prop) p s:=forall u,caller_path marks_buffer fill_buffer u p s ->post u.
Lemma clean_buffer_post {F} (post:state 64 F->Prop) p s:has_buffer p=false ->buffer_path_post post p s.
Proof. intros Missing u P;pose proof(buffer_path_contains u p s P);congruence. Qed.
Lemma clean_buffer_spine p:has_buffer p=false ->buffer_spine p=true.
Proof.
induction p;cbn [has_buffer buffer_spine];try reflexivity;
repeat match goal with |-context[match ?o with _=>_ end]=>destruct o as [o|] || destruct o end;
intros H;repeat rewrite Bool.orb_false_iff in H;intuition;repeat match goal with H:?x=false |-context[?x]=>rewrite H end;
cbn;auto.
Qed.
End Qz853.

Module Qz854.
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
Import Qz71f Qz726 Qz3b6 Qz1d Qz3ba.
Import alist.
Import Qz851 Qz19d.
Local Opaque guest_table.
Import Qz852.
Import Qz191.
Import Qz853 Qz821.
Local Opaque guest_table.
Section Transfers.
Context {F:Type} (post:state 64 F->Prop) (start:state 64 F).
Hypothesis finish:forall st,reached Qz1d.entry_call start (function_body guestFn__node_rlp_finish) st ->
buffer_path_post post (function_body guestFn__node_rlp_finish) st.
Definition spine_fact p s:=buffer_spine p=true /\buffer_path_post post p s.
Lemma off_spine p s:has_buffer p=false ->spine_fact p s.
Proof. intro H;exact(conj(clean_buffer_spine p H)(clean_buffer_post post p s H)). Qed.
Lemma enter_spine s f args b ls rt:code s=guest_table ->Qz7e.entry_call s f args b ls rt ->
reached Qz1d.entry_call start b(set_locals ls(dec_clock s)) ->spine_fact b(set_locals ls(dec_clock s)).
Proof.
intros C (vs & _ & L & _) R;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as [[ps [p sh]]|] eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];destruct(proj1(andb_true_iff _ _)(all_spines _ _ _ _ D)) as [Name Sp].
split;[exact Sp|destruct(has_buffer p) eqn:Has;[|exact(clean_buffer_post post _ _ Has)]].
cbn in Name;apply bool_decide_spec in Name;subst f;rewrite finish_callee_decl in D;injection D as _ <- _;apply finish,R.
Qed.
Theorem every_spine_post p s:code start=guest_table ->reached Qz1d.entry_call start p s ->spine_fact p s.
Proof.
intros C R;induction R.
- apply off_spine;reflexivity.
- destruct IHR as [Sp Post];pose proof(path_code _ _ C _ _ R) as Code;destruct H;cbn [buffer_spine] in Sp.
+ split;[exact Sp|intros dest Path;apply(Post dest);eapply after_dec;[reflexivity|exact H|exact H0|exact Path]].
+ apply andb_true_iff in Sp as [No _];apply off_spine,Bool.negb_true_iff,No.
+ apply andb_true_iff in Sp as [_ S];split;[exact S|intros dest Path;apply(Post dest);eapply after_seq;[reflexivity|exact H|exact Path]].
+ apply Bool.negb_true_iff in Sp;apply Bool.orb_false_iff in Sp as [A B];destruct(negb _);apply off_spine;assumption.
+ eapply enter_spine;[exact Code|exact H|eapply reached_child;[exact R|eapply called_run;eassumption]].
+ eapply enter_spine;[exact Code|exact H|eapply reached_child;[exact R|eapply bound_run;eassumption]].
+ apply off_spine,Bool.negb_true_iff,Sp.
+ apply off_spine;cbn [has_buffer marks_buffer];apply Bool.negb_true_iff,Sp.
+ apply off_spine,Bool.negb_true_iff,Sp.
+ apply andb_true_iff in Sp as [Safe S];destruct(marks_buffer(DecCall key sh f args q)) eqn:Marked.
* cbn in Safe;apply off_spine,Bool.negb_true_iff,Safe.
* split;[exact S|intros dest Path;apply(Post dest);eapply after_bind;eassumption].
Qed.


End Transfers.
End Qz854.

Module Qz855.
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
Import Qz3b7 Qz3ae Qz51.
Import Qz3b9 Qz3ba.
Import Qz3bb Qz3ca Qz29f.
Import Qz851 Qz19d Qz854 Qz853 Qz191.
Definition buffer_suffix {F} (dest:state 64 F):=caller_path marks_buffer fill_buffer dest.




Lemma header_payload {F} (dest s:state 64 F):buffer_suffix dest prepend_header s ->
FLOOKUP(locals dest)payload_key=FLOOKUP(locals s)payload_key.
Proof.
intro Path;inversion Path;subst.
match goal with H:caller_path _ _ _ fill_buffer _|-_=>inversion H;subst end.
- cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- congruence || discriminate.
Qed.
End Qz855.

Module Qz856.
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
Import Qz3b7 Qz3ae Qz51.
Import Qz3b9 Qz3ba.
Import Qz3bb Qz3ca Qz29f.
Import Qz851 Qz19d Qz854 Qz853 Qz191.
Import Qz855 Qz3b8 Qz3bf Qz3bd.



Definition read_size_word {F}(s:state 64 F)(e:exp 64):option(word 64):=
match eval s e with Some(panSem.Val(panSem.Word w))=>Some w|_=>None end.


Lemma read_size_at {F}(s:state 64 F) e w:eval s e=Some(ValWord w) ->read_size_word s e=Some w.
Proof. intro E;unfold read_size_word;rewrite E;reflexivity. Qed.
End Qz856.

Module Qz857.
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
Import Qz3b7 Qz3ae Qz51.
Import Qz3b9 Qz3ba.
Import Qz3bb Qz3ca Qz29f.
Import Qz851 Qz19d Qz854 Qz853 Qz191.
Import Qz855.
Fixpoint finish_prefix_payload {F}(p:prog 64)(s:state 64 F):option(panSem.v 64):=
match p with
|Dec k _ e tail=>match eval s e with Some v=>finish_prefix_payload tail(set_var k v s)|None=>None end
|Seq first tail=>match evaluate(first,s) with (None,u)=>finish_prefix_payload tail u|_=>None end
|DecCall _ _ _ _ _=>FLOOKUP(locals s)payload_key
|_=>None end.
End Qz857.

Module Qz858.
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
Definition unwind_floor:=sourceBase-8.
Definition unwind_slots_left (address:N):=1+(heapEnd+39-N.max unwind_floor address)/40.
Definition unwind_pass_limit:=Eval vm_compute in unwind_slots_left 0.
End Qz858.

Module Qz859.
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
Import Qz3d Qz58 Qz4d.
Import Qz10 Qz359 Qz629 Qz628 Qz62c Qz627.
Import Qz81e Qz81c Qz106 Qz7a8 Qzd2 Qz11.
Import Qz820 Qz858.
Import Qz38b Qzba Qzce Qz7d Qz313 Qz263 Qz72 Qzbe Qz277 Qz77.
Import Qz1d Qz6e6 Qz726 Qz312 Qz71d.
Import Qz739.
Import Qz3ba.
Import Qz81f Qz62d Qz62a Qz2ff.
Definition transition_up:=4+(4+segment_price erase_unwind unwind_step_ticks)*unwind_pass_limit.
Definition transition_delete_price:=Eval vm_compute in (2+(2+(2+(1+(counted_down+(1+(transition_up+2))))))).
Local Opaque segment_price.
End Qz859.

Module Qz85a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz304 Qz7a Qz303 Qz30d Qz312 Qz2 Qz1 Qzd2 Qz5d Qzbd Qz17 Qz7e Qzc.
Open Scope N_scope.
Import Qz105 Qz4c Qz4d Qz1b Qz308 Qz307 Qz8c Qz3e Qz61.
Import asm.
Import Qz30b Qz727.
Local Opaque evaluate.
Import Qz728 Qz729 Qz96 Qz51 Qz305 Qz3c Qz95.
Import Qz72a Qz72b Qz625 Qz9b.
Import Qz72c Qz72d.
Import Qz730 Qz72f Qz732 Qz731 Qz734 Qz733 Qz72e Qz737 Qz50 Qzba Qz1d9 Qz78 Qz10 Qzf.
Import FunctionalExtensionality.
Import Qz738 Qz314.
Import Qz7b Qz726 Qz725.
Definition needs_node {F} p:=forall(s t:state 64 F),evaluate(p,s)=(None,t) ->
exists n,has_word s(strlit "node")n.
Lemma choice_needs_node {F}:@needs_node F insert_choice.
Proof.
intros s t E;let p:=eval hnf in insert_choice in change(evaluate(p,s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E.
destruct(FLOOKUP(locals s)(strlit "node")) as [[[n]| |]|] eqn:N;try discriminate E;exists n;exact N.
Qed.
Lemma decl_needs_node {F} k sh e p:k<>strlit "node" ->@needs_node F p ->@needs_node F(Dec k sh e p).
Proof.
intros Other P s t E;destruct(normal_decl _ _ _ _ _ _ E) as (val & z & _ & B & _).
destruct(P _ _ B) as (n & N);exists n;unfold has_word in *;cbn [set_var set_locals locals] in N;
rewrite FLOOKUP_UPDATE in N;destruct(decide _);congruence.
Qed.
Lemma row_needs_node {F}:@needs_node F insert_row.
Proof.
repeat(apply decl_needs_node;[discriminate|]).
intros s t E;destruct(sequence_normal _ _ _ _ E) as (u & Reset & Rest).
destruct(sequence_normal _ _ _ _ Rest) as (v & Choice & Tail).
destruct(choice_needs_node u v Choice) as (n & N);exists n;unfold has_word in *.
lazymatch type of Reset with evaluate(?p,s)=_=>rewrite(framed_sound (strlit "node") p eq_refl s u None Reset I) in N end;exact N.
Qed.
End Qz85a.

Module Qz85b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz306 Qz304 Qz303 Qz191 Qz3e Qz3c Qz7e Qz105 Qz305 Qz2 Qz1 Qz95 Qz7a Qz5.
Open Scope N_scope.
Import Qz60.
Definition binary_go {F}(s:state 64 F):=has_word s(strlit "go")(n2w 0) \/has_word s(strlit "go")(n2w 1).
Definition flag_write (p:prog 64):bool:=match p with
|Assign Local key (panLang.Const w)=>bool_decide(key=strlit "go" /\(w=n2w 0 \/ w=n2w 1))|_=>false end.
Example insert_flag_writes:check_local_post flag_write [strlit "go"] insert_row=true.
Proof. vm_compute;reflexivity. Qed.
Lemma insert_flag_binary {F}(s t:state 64 F):binary_go s ->evaluate(insert_row,s)=(None,t) ->binary_go t.
Proof.
intros Old Run;refine(check_local_post_sound insert_row s [strlit "go"] binary_go _ flag_write _
insert_row insert_flag_writes s t (reached_root _ _) Run Old).
- intros a b S;unfold binary_go,has_word;rewrite(S _ (or_introl eq_refl));auto.
- intros p a b Mark Site E _;unfold flag_write in Mark.
repeat match type of Mark with context[match ?x with _=>_ end]=>destruct x;try discriminate Mark end.
apply bool_decide_spec in Mark as[-> [->| ->]];
destruct(assignment_state _ _ _ _ E) as(v & [= <-] & ->);
unfold binary_go,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;auto.
Qed.
End Qz85b.

Module Qz85c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz304 Qz7a Qz303 Qz30d Qz312 Qz2 Qz1 Qzd2 Qz5d Qzbd Qz17 Qz7e Qzc.
Open Scope N_scope.
Import Qz105 Qz4c Qz4d Qz1b Qz308 Qz307 Qz8c Qz3e Qz61.
Import asm.
Import Qz30b Qz727.
Local Opaque evaluate.
Import Qz728 Qz729 Qz96 Qz51 Qz305 Qz3c Qz95.
Import Qz72a Qz72b Qz625 Qz9b.
Import Qz72c Qz72d.
Import Qz730 Qz72f Qz732 Qz731 Qz734 Qz733 Qz72e Qz737 Qz50 Qzba Qz1d9 Qz78 Qz10 Qzf.
Import FunctionalExtensionality.
Import Qz3d Qz38b Qz629.
Import Parameters.
Lemma insertion_choice_domain {F}(s t:state 64 F) node:
mapped s ->has_word s(strlit "node")node ->evaluate(insert_choice,s)=(None,t) ->w2n node<heapEnd.
Proof.
intros Map N E;let p:=eval hnf in insert_choice in change(evaluate(p,s)=(None,t)) in E.
pose proof(branch_guard s _ node (n2w 0) N) as Guard;destruct(bool_decide(node=n2w 0)) eqn:Null.
- apply bool_decide_spec in Null;subst;vm_compute;reflexivity.
- rewrite(take_false _ _ _ _ Guard) in E;destruct(normal_decl _ _ _ _ _ _ E) as(val & fin & Read & _).
destruct(loaded_inside false (increment(strlit "node")(n2w 0)) s val (proj2 Map) Read) as(addr & A & R).
rewrite(increment_eval _ _ _ _ N),(proj1 WORD_ADD_0) in A;injection A as <-;lia.
Qed.
Lemma returning_insert_node {F}(s t:state 64 F)node:
mapped s ->has_word s(strlit "node")node ->evaluate(insert_row,s)=(None,t) ->w2n node<heapEnd.
Proof.
intros Map N Run.
do 4 (destruct(normal_decl _ _ _ _ _ _ Run) as(?x & ?u & ?Read & Tail & _);clear Run;rename Tail into Run).
destruct(sequence_normal _ _ _ _ Run) as(v & Reset & Rest).
destruct(sequence_normal _ _ _ _ Rest) as(z & Choose & Last).
destruct(assigned_value _ _ _ _ Reset) as(zero & [= <-] & ->).
lazymatch type of Choose with evaluate(_,?st)=_=>apply(insertion_choice_domain st z node);[exact Map| |exact Choose] end.
unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N.
Qed.
Definition insert_cache_limit:=heapEnd+24.
Lemma changed_insert_address {F}(s t:state 64 F) a:
mapped s ->cursor_or_empty s ->evaluate(insert_row,s)=(None,t) ->~inactive(strlit "go")t ->
memory t a<>memory s a ->w2n a<insert_cache_limit.
Proof.
intros Map Cur Run On Changed;destruct(insert_row_cache s t (proj1 Map) Cur Run) as[Off|(_ & node & slot & N & S & Foot)];[contradiction|].
pose proof(returning_insert_node s t node Map N Run) as Bound.
rewrite Foot in Changed;destruct(bool_decide(repaired_cache slot node a)) eqn:Cell;[|contradiction].
apply bool_decide_spec in Cell;destruct Cell as[[->|[->| ->]] _];unfold insert_cache_limit,word_add;rewrite w2n_n2w;
change(heapEnd) with 33806089704 in *;change(dimword 64) with 18446744073709551616;
change(w2n(n2w 8:word 64)) with 8 || change(w2n(n2w 16:word 64)) with 16 || change(w2n(n2w 24:word 64)) with 24;
rewrite N.mod_small by lia;lia.
Qed.
End Qz85c.

Module Qz85d.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz304 Qz7a Qz303 Qz30d Qz312 Qz2 Qz1 Qzd2 Qz5d Qzbd Qz17 Qz7e Qzc.
Open Scope N_scope.
Import Qz105 Qz4c Qz4d Qz1b Qz308 Qz307 Qz8c Qz3e Qz61.
Import asm.
Import Qz30b Qz727.
Local Opaque evaluate.
Import Qz728 Qz729 Qz96 Qz51 Qz305 Qz3c Qz95.
Import Qz72a Qz72b Qz625 Qz9b.
Import Qz72c Qz72d.
Import Qz730 Qz72f Qz732 Qz731 Qz734 Qz733 Qz72e Qz737 Qz50 Qzba Qz1d9 Qz78 Qz10 Qzf.
Import FunctionalExtensionality.

Definition packed_cursor (slot node:word 64):N:=
if bool_decide(slot=n2w 0) then w2n node
else if bool_decide(node=n2w 0) then dimword 64+w2n slot else 2*dimword 64+w2n slot.
Lemma packed_cursor_limit slot node:packed_cursor slot node<3*dimword 64.
Proof. unfold packed_cursor;pose proof(w2n_lt slot);pose proof(w2n_lt node);repeat destruct(bool_decide _);lia. Qed.
Lemma packed_cursor_inj m slot node slot' node':
(slot<>n2w 0 ->node<>n2w 0 ->m slot=panSem.Word node) ->
(slot'<>n2w 0 ->node'<>n2w 0 ->m slot'=panSem.Word node') ->
packed_cursor slot node=packed_cursor slot' node' ->slot=slot' /\node=node'.
Proof.
intros L R;unfold packed_cursor;pose proof(w2n_lt slot);pose proof(w2n_lt slot');pose proof(w2n_lt node);pose proof(w2n_lt node').
destruct(bool_decide(slot=n2w 0)) eqn:S0;destruct(bool_decide(slot'=n2w 0)) eqn:S1;
destruct(bool_decide(node=n2w 0)) eqn:N0;destruct(bool_decide(node'=n2w 0)) eqn:N1;
repeat match goal with H:bool_decide ?P=true |- _=>apply bool_decide_spec in H
|H:bool_decide ?P=false |- _=>let N:=fresh in assert(N:~P) by(intro K;pose proof(proj2(bool_decide_spec P) K);congruence);clear H end;
intro Equal;try lia;try solve[split;[congruence|apply w2n_11;lia]|split;[apply w2n_11;lia|congruence]].
assert(S:slot=slot') by(apply w2n_11;lia);subst slot';split;[reflexivity|].
assert(A:m slot=panSem.Word node) by auto;assert(B:m slot=panSem.Word node') by auto;congruence.
Qed.
Definition cursor_word {F}(s:state 64 F)k:word 64:=n2w(local_index s k).
Lemma cursor_word_ok {F}(s:state 64 F) k w:has_word s(strlit k)w ->cursor_word s k=w.
Proof. intro H;unfold cursor_word,local_index;rewrite(ordered_index_word w2n _ _ _ H),n2w_w2n;reflexivity. Qed.
Definition cursor_label {F}(s:state 64 F):=packed_cursor(cursor_word s "slot")(cursor_word s "node").
Definition cursor_registers:=map strlit ["level";"result"].
Definition cursor_radix:=3*dimword 64.
Definition insertion_label {F}(s:state 64 F):=cursor_label s+cursor_radix*encode_slots cursor_registers s.
Definition insertion_labels:=cursor_radix*bank_size cursor_registers.
Lemma insertion_label_bound {F}(s:state 64 F):insertion_label s<insertion_labels.
Proof.
unfold insertion_label,insertion_labels,cursor_radix,cursor_label;pose proof(packed_cursor_limit (cursor_word s "slot")(cursor_word s "node")).
pose proof(slot_bank_bound cursor_registers s);change(dimword 64) with 18446744073709551616 in *;lia.
Qed.
Lemma cursor_contents {F}(s:state 64 F):cursor_or_empty s ->
let p:=cursor_word s "slot" in let n:=cursor_word s "node" in
p<>n2w 0 -> n<>n2w 0 ->memory s p=panSem.Word n.
Proof.
intros [(p & n & P & N & H)|N];cbv zeta;rewrite(cursor_word_ok _ _ _ N).
- rewrite(cursor_word_ok _ _ _ P);auto.
- contradiction.
Qed.

Lemma insertion_label_recovers {F}(s u:state 64 F):
cursor_or_empty s ->cursor_or_empty u ->memory s=memory u ->
insertion_label s=insertion_label u ->
encode_slots(map strlit ["node";"slot";"level";"result"])s=
encode_slots(map strlit ["node";"slot";"level";"result"])u.
Proof.
intros S U Mem Eq;unfold insertion_label in Eq.
pose proof(packed_cursor_limit (cursor_word s "slot")(cursor_word s "node")) as L.
pose proof(packed_cursor_limit (cursor_word u "slot")(cursor_word u "node")) as R.
fold(cursor_label s) in L;fold(cursor_label u) in R;unfold cursor_radix in Eq.
change(dimword 64) with 18446744073709551616 in Eq,L,R.
assert(Reg:encode_slots cursor_registers s=encode_slots cursor_registers u) by lia.
assert(Label:cursor_label s=cursor_label u) by lia.
pose proof(cursor_contents s S) as Cs;pose proof(cursor_contents u U) as Cu;rewrite <-Mem in Cu.
destruct(packed_cursor_inj _ _ _ _ _ Cs Cu Label) as[Slot Node].
unfold cursor_word in Slot,Node;apply(f_equal w2n) in Slot,Node;rewrite !w2n_n2w in Slot,Node.
assert(Bnd:forall (st:state 64 F) key,local_index st key<dimword 64).
{ intros st key;unfold local_index,ordered_index;destruct(FLOOKUP(locals st)(strlit key)) as [[[w]| |]|];try reflexivity;apply w2n_lt. }
rewrite !N.mod_small in Slot,Node by apply Bnd.
change(local_index s "node"+dimword 64*(local_index s "slot"+dimword 64*encode_slots cursor_registers s)=
local_index u "node"+dimword 64*(local_index u "slot"+dimword 64*encode_slots cursor_registers u)).
rewrite Slot,Node,Reg;reflexivity.
Qed.
End Qz85d.

Module Qz85e.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz304 Qz7a Qz303 Qz30d Qz312 Qz2 Qz1 Qzd2 Qz5d Qzbd Qz17 Qz7e Qzc.
Open Scope N_scope.
Import Qz105 Qz4c Qz4d Qz1b Qz308 Qz307 Qz8c Qz3e Qz61.
Import asm.
Import Qz30b Qz727.
Local Opaque evaluate.
Import Qz728 Qz729 Qz96 Qz51 Qz305 Qz3c Qz95.
Import Qz72a Qz72b Qz625 Qz9b.
Import Qz72c Qz72d.
Import Qz730 Qz72f Qz732 Qz731 Qz734 Qz733 Qz72e Qz737 Qz50 Qzba Qz1d9 Qz78 Qz10 Qzf.
Import FunctionalExtensionality.
Import Qz738 Qz85b Qz85c Qz85d.
Definition insertion_registers:=map strlit ["node";"slot";"level";"result"].
Lemma encode_slots_app {F}(s:state 64 F) xs ys:
encode_slots (xs++ys) s=encode_slots xs s+bank_size xs*encode_slots ys s.
Proof.
induction xs as[|x xs IH];[change(encode_slots ys s=0+1*encode_slots ys s);lia|].
cbn [List.app encode_slots];rewrite IH.
unfold bank_size;cbn [List.length];rewrite Nat2N.inj_succ,N.pow_succ_r';ring.
Qed.
Definition running_insert {F}(entry s:state 64 F):=fallback_state entry s /\has_word s(strlit "go")(n2w 1).
Lemma reconstruct_running_insert {F}(entry s u:state 64 F):
running_insert entry s ->running_insert entry u ->
encode_slots insertion_registers s=encode_slots insertion_registers u ->
insertion_environment s=insertion_environment u ->set_clock(clock s)u=s.
Proof.
intros [S Go] [U Go'] Index Env;apply(reconstruct_insert_state entry s u S U);[|exact Env].
change(encode_slots(insertion_registers++[strlit "go"])s=encode_slots(insertion_registers++[strlit "go"])u).
rewrite !encode_slots_app,Index;cbn [encode_slots];rewrite(ordered_index_word w2n _ _ _ Go),(ordered_index_word w2n _ _ _ Go');reflexivity.
Qed.
Definition running_insert_iterations:=1+(1+insert_cache_limit)*insertion_labels.
Definition running_insert_loop:=4+(4+segment_price insert_row insert_step_ticks)*running_insert_iterations.
Local Opaque insert_cache_limit occupied_prefix occupied_heap bank_size encode_slots insert_row segment_price.
Theorem running_insert_descent {F} (s:state 64 F):
mapped s ->cursor_or_empty s ->words_in changing_slots s ->has_word s(strlit "go")(n2w 1) ->
Qzd2.work_at s (While descent_guard insert_row) running_insert_loop.
Proof.
intros M Cur Words Go r t k Run NT W.
assert(Init:running_insert s s) by exact(conj(conj M(conj Cur(conj Words(fun k _=>eq_refl))))Go).
pose proof(phased_while_fine statement_steps descent_guard insert_row (running_insert s)
(fun st=>occupied_prefix (N.to_nat insert_cache_limit)(memory st)) insertion_label insertion_environment
insertion_labels (segment_price insert_row insert_step_ticks) insert_fine_row
(fun st H=>proj1(proj1 H)) (fun st _=>insertion_label_bound st)
(fun a b Sa Sb Lab Env=>reconstruct_running_insert s a b Sa Sb
(insertion_label_recovers a b (proj1(proj2(proj1 Sa))) (proj1(proj2(proj1 Sb))) (f_equal fst Env) Lab) Env)) as Bound.
assert(Step:forall st res u,running_insert s st ->0<clock st ->
evaluate(insert_row,dec_clock st)=(res,u) ->repeats_loop res=true ->
(running_insert s u /\occupied_prefix (N.to_nat insert_cache_limit)(memory u)<=occupied_prefix (N.to_nat insert_cache_limit)(memory st) /\
(occupied_prefix (N.to_nat insert_cache_limit)(memory u)=occupied_prefix (N.to_nat insert_cache_limit)(memory st) ->insertion_environment u=insertion_environment st)) \/
enters_loop descent_guard u=false).
{ intros st res u [(Map & Link & Slots & Frame) Flag] _ E Repeats.
destruct res as [o|];[destruct o;try discriminate Repeats;exfalso;exact(row_no_continue _ _ E)|].
destruct(classical_dec(inactive(strlit "go")u)) as [Off|Live].
- right;unfold enters_loop;cbn [descent_guard run_guard eval];unfold inactive,has_word in Off;rewrite Off;reflexivity.
- left;destruct(continuing_row_heap st u (proj1 Map) Link E Live) as [Next Clear].
split.
+ split;[|destruct(insert_flag_binary (dec_clock st) u (or_intror Flag) E) as[Z|One];[contradiction|exact One]].
split;[exact(mapped_preserved _ _ _ _ E Map)|split;[exact Next|split;[exact(row_keeps_scalar_slots changing_slots (dec_clock st) u Slots E)|]]].
intros key Out;rewrite(row_outside_slots _ _ E key Out);exact(Frame key Out).
+ split;[exact(prefix_mono _ _ _ Clear)|intro Same].
assert(Heap:memory u=memory st).
{ apply functional_extensionality;intro a;destruct(decide(memory u a=memory st a)) as [Eq|Diff];[exact Eq|].
pose proof(changed_insert_address (dec_clock st) u a Map Link E Live Diff) as Inside.
pose proof(prefix_drop (N.to_nat insert_cache_limit) (memory st) (memory u) Clear (N.to_nat(w2n a))
(nat_projection_lt _ _ Inside) ltac:(rewrite N2Nat.id,n2w_w2n;exact Diff));lia. }
destruct(row_quiet_or_off (dec_clock st) u (proj1 Map) E) as [Stop|Unchanged];[contradiction|].
unfold insertion_environment;rewrite Heap,Unchanged;reflexivity. }
specialize(Bound Step s r t k Init Run NT W);unfold running_insert_loop,running_insert_iterations.
change(statement_steps(While descent_guard insert_row)) with 4 in Bound.
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l,N.add_le_mono_l,N.mul_le_mono_r,N.add_le_mono_l;pose proof(prefix_cap (N.to_nat insert_cache_limit)(memory s)) as Cap;rewrite N2Nat.id in Cap;exact Cap.
Qed.
End Qz85e.

Module Qz85f.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz304 Qz7a Qz303 Qz30d Qz312 Qz2 Qz1 Qzd2 Qz5d Qzbd Qz17 Qz7e Qzc.
Open Scope N_scope.
Import Qz105 Qz4c Qz4d Qz1b Qz308 Qz307 Qz8c Qz3e Qz61.
Import asm.
Import Qz30b Qz727.
Local Opaque evaluate.
Import Qz728 Qz729 Qz96 Qz51 Qz305 Qz3c Qz95.
Import Qz72a Qz72b Qz625 Qz9b.
Import Qz72c Qz72d.
Import Qz730 Qz72f Qz732 Qz731 Qz734 Qz733 Qz72e Qz737 Qz50 Qzba Qz1d9 Qz78 Qz10 Qzf.
Import FunctionalExtensionality.
Import Qz738 Qz314.
Import Qz85a Qz85e Qz739 Qz725 Qz726 Qz1d.
Definition running_entry_price:=declaration_work insertion_prologue
(1+running_insert_loop+(1+operand_steps(Var Local(strlit "result"):exp 64))).
Local Opaque running_insert_loop.
Theorem running_entry_work {F} (s:state 64 F) node level:
mapped s ->has_word s(strlit "node") node ->has_word s(strlit "level")level ->
Qzd2.work_at s (function_body guestFn__mpt_insert_node) running_entry_price.
Proof.
intros M Node Level;rewrite insertion_prologue_checked;apply declaration_work_sound.
cbn [insertion_prologue insert_decl insertion_tail after_declarations];intros x [= <-] y [= <-] z [= <-].
set(entry:=set_var(strlit "go")(ValWord(n2w 1))(set_var(strlit "slot")(ValWord(n2w 0))(set_var(strlit "result")(ValWord(n2w 0))s))).
assert(Scalars:words_in changing_slots entry).
{ intros key K;cbn [changing_slots List.map List.In] in K;destruct K as [<-|[<-|[<-|[<-|[<-|[]]]]]];
unfold has_word,entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
first [exists node;exact Node|exists level;exact Level|eexists;reflexivity]. }
assert(Link:cursor_or_empty entry).
{ left;exists(n2w 0),node;unfold has_word,entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
split;[reflexivity|split;[exact Node|congruence]]. }
intros r t k E NT W;refine(fine_then_return (While descent_guard insert_row) _ entry t r k _ _ E NT W).
apply(running_insert_descent entry M Link Scalars);unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Import Qz7b.
Lemma invalid_node_budget {F} (s:state 64 F) iterations:1<=iterations ->
mapped s ->(~exists n,has_word s(strlit "node")n) ->
Qzd2.work_at s (While descent_guard insert_row) (4+(4+segment_price insert_row insert_step_ticks)*iterations).
Proof.
intros One M Bad r t k E NT W;set(price:=segment_price insert_row insert_step_ticks).
assert(B:k<=statement_steps(While descent_guard insert_row)+(statement_steps(While descent_guard insert_row)+price)*1).
{ eapply(ranked_fine_work statement_steps descent_guard insert_row (fun st j=>st=s /\j=1) price);
[|split;reflexivity|exact E|exact NT|exact W].
intros st j x res u [-> ->] G NZ Pos B Ok;split;[intros h H;exact(insert_fine_row (dec_clock s) _ _ _ M B Ok H)|].
destruct res as [o|];[destruct o|];try reflexivity;exfalso;first[exact(row_no_continue _ _ B)|exact(Bad(row_needs_node (dec_clock s) u B))]. }
change(statement_steps(While descent_guard insert_row)) with 4 in B.
eapply N.le_trans;[exact B|];apply N.add_le_mono_l,N.mul_le_mono_l;exact One.
Qed.
Local Transparent running_insert_loop.
Lemma running_from_level {F} (s:state 64 F) level:
mapped s ->has_word s(strlit "level")level ->
Qzd2.work_at s (function_body guestFn__mpt_insert_node) running_entry_price.
Proof.
intros M L;destruct(classical_dec(exists node,has_word s(strlit "node")node)) as [[n N]|Bad].
- exact(running_entry_work s n level M N L).
- rewrite insertion_prologue_checked;apply declaration_work_sound.
cbn [insertion_prologue insert_decl insertion_tail after_declarations];intros x [= <-] y [= <-] z [= <-].
intros r t k E NT W;eapply fine_then_return;[|exact E|exact NT|exact W].
apply(invalid_node_budget _ running_insert_iterations);[unfold running_insert_iterations;lia|exact M|];intros (n & N);apply Bad;exists n.
unfold has_word in *;cbn [set_var set_locals locals] in N;rewrite !FLOOKUP_UPDATE in N;exact N.
Qed.
Theorem installed_running_insert {F} (start:state 64 F):code start=guest_table ->
reached_budget Qz1d.entry_call start (function_body guestFn__mpt_insert_node) running_entry_price.
Proof.
intros C s r t k Site M;destruct(reached_short_insertion start s C Site) as (n & K & Zero & Bound).
exact(running_from_level s (n2w 0) M Zero r t k).
Qed.
End Qz85f.

Module Qz860.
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
Import Qz3d Qz58 Qz4d.
Import Qz10 Qz359 Qz629 Qz628 Qz62c Qz627.
Import Qz81e Qz81c Qz106 Qz7a8 Qzd2 Qz11.
Import Qz820 Qz858.
Import Qz38b Qzba Qzce Qz7d Qz313 Qz263 Qz72 Qzbe Qz277 Qz77.
Import Qz1d Qz6e6 Qz726 Qz312 Qz71d.
Import Qz739.
Import Qz3ba.
Import Qz81f Qz62d Qz62a Qz2ff.
Import Qz859 Qz85f.
Definition running_set_table:=fold_left add_counted_call trie_wrappers (trie_ops_table
|+ (strlit "_mpt_insert_node",running_entry_price) |+ (strlit "_mpt_delete_node_body",transition_delete_price)).
Definition running_set_price:=Eval vm_compute in match normal_lookup running_set_table(strlit "mpt_set") with Some n=>n|None=>0 end.
Lemma running_set_checked:normal_lookup running_set_table(strlit "mpt_set")=Some running_set_price.
Proof. vm_compute;reflexivity. Qed.
End Qz860.

Module Qz861.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qze9 Qz1d Qz3 Qz17 Qz5f Qz7e Qzf9 Qz230 Qz237 Qz23a Qz23e Qz23c.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz240 Qz23f Qz1c7 Qz241 Qz243 Qz233 Qz235 Qz5.
Import Qz244 Qz245 Qz278 Qz279.
Import Qz27a Qz27f.
Import Qz293 Qz292 Qz294 Qz28f Qz28a.
Import Qz295 Qz296.
Import Qz6df.
Import Qz6e0 Qz6e3.
Import Qz6e4 Qz27c Qz1a2.
Import Qz6e5 Qz2c1 Qzce.
Import Qz303 Qz313.
Import Qz236 Qz1ce Qz1df Qz22f.
Import HostMemory.
Import Qz1c5.
Import Qz6e6 Qz6e7 Qz6e8 Qz37c Qze8 Qz6ed.
Import Qz6ee Qz43a.
Import Qz6f4 Qz6f5 Qz6f6 Qz289 Qz6e1.
Import Qz6fc Qz6fe Qz1ab Qz2d3 Qz2e1.
Import Qz2f3 Qz6ff Qz700.
Import Qz701 Qz71c.
Import Qz16a.
Import Qz312 Qz71d Qz73a Qz3ba.
Import Qz820 Qz62d Qz62a Qz81a Qz815 Qz817 Qz818.
Import Qz828 Qz829 Qz823 Qz82a Qz22 Qz814 Qz82 Qz81.
Import Qzc Qz1 Qz1a3 Qzba Qz62e Qz23b Qz1c8 Qz7b Qz234 Qz437.
Import Qz82b Qz837 Qz835 Qz831 Qz535.
Import Qzdb Qzf Qz155 Qz156 Qz153 Qz82c Qz83c Qz83a Qz537 Qz7f Qz63 Qz836.
Import words.

Import Qz84b Qz159 Qz10 Qzc Qz84c Qzbc Qzbd.
Import Qz1c6 Qz612 Qz84d Qz84e Qz843 Qz251 Qz2dc Qz704 Qz70d Qz715 Qz71c Qz2e4 Qz2e3 Qz70c Qz2cd Qz2f3 Qz84f.
Import Parameters.
Import Qz850.
Import Qz3b7 Qz856 Qz853 Qz854 Qz852 Qz3ca Qz855 Qz851 Qz3b9 Qz82a Qz358 Qz19d Qz62e.
Import Qz857 Qz858 Qz859.
Import Qz860.
Definition running_state_root_quote:=full_root_calc running_set_price unit_root_price from_witness_work.
Definition running_state_root:=Eval vm_compute in match running_state_root_quote with Some n=>n|None=>0 end.
Lemma running_state_root_checked:running_state_root_quote=Some running_state_root.
Proof. vm_compute;reflexivity. Qed.










Local Opaque sorted_bal_price capped_word_price unit_state_root counted_access_price full_root_calc transaction_cost incorporation_work capped_message_price.
End Qz861.

Module Qz862.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz323 Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz327 Qz346 Qz444.
Definition record_release_args a f args names:=
if bool_decide(f=restore_name a) then
(match a with ScratchMark=>reads_local_mark args|FrameMark=>false end) ||
match args with [e]=>known_mark a e names|_=>false end else true.
Fixpoint record_sources a names (p:prog 64):bool:=match p with
|Seq l r=>record_sources a names l &&record_sources a(frame_survivors l names)r
|If _ l r=>record_sources a names l &&record_sources a names r
|While _ b=>record_sources a(frame_survivors b names)b
|Dec k _ e b=>record_sources a(slot_after_value a k e names)b
|DecCall k _ f args b=>record_release_args a f args names &&record_sources a(erase_mark k names)b
|panLang.Call(Some(_,Some(_, (k,b)))) f args=>record_release_args a f args names &&record_sources a(erase_mark k names)b
|panLang.Call _ f args=>record_release_args a f args names
|_=>true end.
Definition record_entry a (d:funname*(list(varname*shape)*(prog 64*shape))):=record_sources a [] (fst(snd(snd d))).
Example checked_record_sources a:forallb(record_entry a)(functions guestAst)=true.
Proof. destruct a;vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma record_callee {F} a (s:state 64 F) f args b ls sh:
code s=guest_table ->Qz7e.entry_call s f args b ls sh ->record_sources a [] b=true.
Proof.
intros C (vs & V & L & T);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as [[ps [q rt]]|] eqn:D;[|discriminate L];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst)) f=Some(ps,(q,rt))) in D.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _) as [value|] eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;pose proof(checked_record_sources a) as Check.
apply forallb_forall with(x:=(f,(ps,(q,rt)))) in Check;[exact Check|exact Found].
Qed.
Local Opaque guest_table evaluate.


Section Records.
Context {F:Type} (a:arena_kind) (root:prog 64) (start:state 64 F).
Let origin v:=exists p s e,reached root start p s /\uses_mark_expr p e /\record_mark a e=true /\eval s e=Some v.




End Records.
End Qz862.

Module Qz863.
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
Local Opaque guestAst guest_table evaluate.
Import Qz862 Qz34b Qz347 Qz349 Qz346 Qz326.
Import Qz2f4 Qz856.
Import alignment.








Definition frame_order_check (sp w:word 64):bool :=
(scratchStart<=?w2n w) && (w2n w<=?w2n sp) && (w2n w mod 8=?0).


Lemma frame_order_exact sp w:frame_order_check sp w=true <->safe_frame_mark sp w.
Proof. unfold frame_order_check,safe_frame_mark;rewrite !Bool.andb_true_iff,!N.leb_le,N.eqb_eq,aligned_iff;change (2^3) with 8;tauto. Qed.
End Qz863.

Module Qz864.
Import Base.
Import string.
Import mlstring.
Import panLang.
Import Qz31f Qz5ef.

Lemma checked_call_isolated p f args:
complete_pairs p=true ->calls_here p f args ->only_lexical_release f args=true.
Proof.
destruct p;cbn [calls_here];try contradiction;intros Checked [<- <-].
- destruct o as [[dest handler]|];[destruct handler as [[name [key tail]]|]|];
cbn [complete_pairs] in Checked;try exact Checked.
apply Bool.andb_true_iff in Checked;tauto.
- cbn [complete_pairs] in Checked;apply Bool.andb_true_iff in Checked;tauto.
Qed.

Lemma solitary_scratch_mark args:
only_lexical_release (strlit "scratch_release") args=true ->
args=[Var Local(strlit "mark")].
Proof.
change((match args with [Var Local key]=>bool_decide(key=strlit "mark")|_=>false end)=true -> args=[Var Local(strlit "mark")]).
destruct args as [|e [|a tail]];try discriminate.
- destruct e;try discriminate;destruct v;try discriminate.
intro H;apply bool_decide_spec in H;subst;reflexivity.
- destruct e;try discriminate;destruct v;discriminate.
Qed.

Lemma solitary_frame_impossible args:
only_lexical_release (strlit "frame_mem_release") args=false.
Proof. reflexivity. Qed.
End Qz864.

Module Qz865.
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
Local Opaque guestAst guest_table evaluate.
Import Qz862 Qz34b Qz347 Qz349 Qz346 Qz326.
Import Qz2f4 Qz856 Qz19d.
Import alignment.
Import Qz863 Qz34a Qz84d.
Import extra.
Import Qz60f Qz62f Qz864 Qz5f2.
Definition pair_words_check {F} tag (s:state 64 F) :=
match read_size_word s (scratch_operand tag),read_size_word s (frame_operand tag) with
|Some scratch,Some frame=> (w2n scratch<=?scratchEnd) && (w2n scratch mod 8=?0) && frame_order_check scratch frame
|_,_=>true
end.
Lemma pair_words_check_sound {F} tag (s:state 64 F) scratch frame:
eval s(scratch_operand tag)=Some(ValWord scratch) ->
eval s(frame_operand tag)=Some(ValWord frame) ->
pair_words_check tag s=true ->
w2n scratch<=scratchEnd /\ aligned 3 scratch /\ safe_frame_mark scratch frame.
Proof.
intros S Fm;unfold pair_words_check;rewrite(read_size_at _ _ _ S),(read_size_at _ _ _ Fm).
rewrite !Bool.andb_true_iff,N.leb_le,N.eqb_eq,aligned_iff,frame_order_exact.
change(2^3) with 8;tauto.
Qed.
Definition checked_saved_pairs {F} (start:state 64 F):=
forall tag s,reached Qz1d.entry_call start(scratch_restore tag)s ->
unpaired_releases_from Qz1d.entry_call start (clock s+1) ->
saved_pair_words Qz1d.entry_call start (clock s+1) ->
pair_words_check tag s=true.

Lemma narrow_pair_history {F} root (start:state 64 F) lo hi:
lo<=hi ->unpaired_releases_from root start lo ->saved_pair_words root start lo ->
unpaired_releases_from root start hi /\ saved_pair_words root start hi.
Proof.
intros Bound Standalone Saved;split.
- intros p s f args b ls sh Check Site Here Enter Time;apply(Standalone p s f args b ls sh Check Site Here Enter);lia.
- intros tag s scratch frame Site Time;apply(Saved tag s scratch frame Site);lia.
Qed.

Lemma checked_pair_step {F} (start:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->checked_saved_pairs start ->
unpaired_releases_from Qz1d.entry_call start (lower+1) ->
saved_pair_words Qz1d.entry_call start (lower+1) ->
unpaired_releases_from Qz1d.entry_call start lower /\saved_pair_words Qz1d.entry_call start lower.
Proof.
intros M B Checked Prior Pairs;split.
- intros p s f args b ls sh Check Site Here Enter Low Range hp fp sp w P W;split.
+ intros ->;refine(source_release_marks start M B p s args b ls sh w Site _ (N.le_0_l _) Enter W);destruct p;exact Here.
+ pose proof(checked_call_isolated _ _ _ Check Here) as Form.
split.
* intros ->;rewrite solitary_frame_impossible in Form;discriminate.
* intros ->;apply solitary_scratch_mark in Form;subst args.
apply(lexical_release_order Qz1d.entry_call start s p b ls sh w hp fp sp (proj1 M) eq_refl Site Here Enter W P).
intros st shape tail At Strict.
apply(consumer_arenas start st (DecCall mark_key shape(strlit "scratch_mark")[]tail) (lower+1) M B Prior Pairs);[reflexivity|exact At|lia].
- intros tag s scratch frame At Low S Fm.
destruct(narrow_pair_history Qz1d.entry_call start (lower+1) (clock s+1) ltac:(lia) Prior Pairs) as [P R].
exact(pair_words_check_sound tag s scratch frame S Fm (Checked tag s At P R)).
Qed.
Theorem checked_pair_order {F} (start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->checked_saved_pairs start ->
unpaired_releases_from Qz1d.entry_call start 0 /\saved_pair_words Qz1d.entry_call start 0.
Proof.
intros M B Sites.
assert(R:forall fuel lower,clock start<lower+fuel ->
unpaired_releases_from Qz1d.entry_call start lower /\ saved_pair_words Qz1d.entry_call start lower).
{ induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros lower Bound;destruct(N.eq_dec fuel 0) as [->|Pos].
- split.
+ intros p s f args b ls sh _ At _ _ Low;pose proof(path_clock_bound _ _ _ _ At);lia.
+ intros tag s scratch frame At Low;pose proof(path_clock_bound _ _ _ _ At);lia.
- destruct(IH (fuel-1) ltac:(lia) (lower+1) ltac:(lia)) as [Prior Pairs].
exact(checked_pair_step start lower M B Sites Prior Pairs). }
apply(R (clock start+1) 0);lia.
Qed.
End Qz865.

Module Qz866.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import Qz3 Qz5 Qz1a3 Qz7e Qz480 Qz45.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz31c Qz2b8.
Section Origin.
Context {F:Type}.
Variable tag:mlstring.
Variable err:panSem.v 64.
Let target:option(result 64):=Some(Exception tag err).

Theorem exception_origin (x:prog 64*state 64 F) :
forall t,evaluate x=(target,t) ->
exists label e u,reached (fst x)(snd x)(Raise label e)u /\ label=tag /\eval u e=Some err.
Proof.
induction x as [[p s] IH] using(well_founded_induction eval_lt_wf);intros t Run;cbn [fst snd].
assert(Descend:forall q u z,child_run p s q u ->evaluate(q,u)=(target,z) ->
exists label e v,reached p s (Raise label e)v /\label=tag /\eval v e=Some err).
{ intros q u z Edge Body;destruct(IH(q,u)(child_decreases _ _ _ _ Edge) z Body) as (label & e & v & R & T & E).
exists label,e,v;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact R]|auto]. }
clear IH;destruct p.
all:try solve[rewrite evaluate_eqn in Run;discriminate Run].
all:rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite ?fix_clock_evaluate in Run.
all:try solve[case_evals Run; repeat match type of Run with context[if ?b then _ else _]=>destruct b;try discriminate Run end;discriminate Run].
- destruct(eval s e) as [v|] eqn:V;[|discriminate Run].
destruct(bool_decide _) eqn:Shape;[|discriminate Run].
destruct(evaluate(p,set_locals(locals s |+ (m,v))s)) as [r u] eqn:Body.
injection Run as -> _.
eapply (Descend p (set_var m v s));[apply dec_run;[exact V|now apply bool_decide_spec in Shape]|exact Body].
- destruct(OPT_MMAP _ _) as [vs|];[|discriminate Run].
destruct(pan_primop _ _);[destruct(is_valid_value _ _ _ _)|];discriminate Run.
- destruct(eval s e) as [[[w]| | ]|],(eval s e0);try discriminate Run.
destruct(mem_stores _ _ _ _);discriminate Run.
- destruct(eval s e) as [[[w]| | ]|],(eval s e0) as [[[x]| | ]|];try discriminate Run.
destruct(mem_store_32 _ _ _ _ _);discriminate Run.
- destruct(eval s e) as [[[w]| | ]|],(eval s e0) as [[[x]| | ]|];try discriminate Run.
destruct(mem_store_byte _ _ _ _ _);discriminate Run.
- destruct(evaluate(p1,s)) as[[r|]u] eqn:First.
+ injection Run as -> _;eapply Descend;[apply seq_left_run|exact First].
+ eapply Descend;[exact(seq_right_run _ _ _ _ First)|exact Run].
- destruct(eval s e) as [[[w]| | ]|] eqn:Cond;try discriminate Run.
pose proof(branch_run e p1 p2 s w Cond) as Edge.
destruct(negb _);[eapply Descend;[exact Edge|exact Run]|eapply Descend;[exact Edge|exact Run]].
- destruct(eval s e) as [[[w]| | ]|] eqn:Cond;try discriminate Run.
destruct(negb(bool_decide(w=n2w 0))) eqn:On;[|discriminate Run].
assert(Nonzero:w<>n2w 0) by(intro Z;subst;discriminate On).
destruct(clock s=?0) eqn:Clock in Run;[discriminate Run|apply N.eqb_neq in Clock].
rewrite ?fix_clock_evaluate in Run.
destruct(evaluate(p,dec_clock s)) as[[r|]u] eqn:Body;[destruct r|];try discriminate Run.
+ eapply (Descend (While e p) u t);[eapply while_next_run;[exact Cond|exact Nonzero|exact Clock|exact Body|auto]|exact Run].
+ apply(Descend p (dec_clock s) u).
* exact(while_body_run e p s w Cond Nonzero Clock).
* assert(Result:target=Some(Exception m v)) by exact(eq_sym(f_equal fst Run)).
rewrite Result;exact Body.
+ eapply (Descend (While e p) u t);[eapply while_next_run;[exact Cond|exact Nonzero|exact Clock|exact Body|auto]|exact Run].
- destruct o as [[dst handler]|].
all:destruct(extra.OPT_MMAP _ _) as[vs|] eqn:Args;[|discriminate Run].
all:destruct(lookup_code _ _ _) as[[b[ls rt]]|] eqn:L;[|discriminate Run].
all:destruct(clock s=?0) eqn:Clock;[discriminate Run|apply N.eqb_neq in Clock].
all:rewrite ?fix_clock_evaluate in Run.
all:assert(Entry:entry_call s m l b ls rt) by(exists vs;auto).
all:destruct(evaluate(b,set_locals ls(dec_clock s))) as[[r|]u] eqn:Body;[destruct r|];try discriminate Run.
all:try solve[destruct(negb _) in Run;[discriminate Run|destruct dst as [[kind key]|];try discriminate Run;destruct(is_valid_value _ _ _ _) in Run;discriminate Run]].
all:try solve[destruct(negb _) in Run;discriminate Run].
+ destruct handler as [[catch [key h]]|].
* destruct(bool_decide _) eqn:Tag in Run.
-- apply bool_decide_spec in Tag;subst.
destruct(FLOOKUP(eshapes s)catch) as[shape|] eqn:Sh;[|discriminate Run].
destruct(_&&_)%bool eqn:Good in Run;[|discriminate Run].
apply andb_true_iff in Good as[Shape Valid];apply bool_decide_spec in Shape.
eapply Descend;[eapply handler_run;eassumption|exact Run].
-- eapply Descend;[eapply called_run;exact Entry|let R:=fresh "Result" in pose proof(eq_sym(f_equal fst Run)) as R;cbn [fst] in R;rewrite R;exact Body].
* eapply Descend;[eapply called_run;exact Entry|let R:=fresh "Result" in pose proof(eq_sym(f_equal fst Run)) as R;cbn [fst] in R;rewrite R;exact Body].
+ eapply Descend;[eapply called_run;exact Entry|let R:=fresh "Result" in pose proof(eq_sym(f_equal fst Run)) as R;cbn [fst] in R;rewrite R;exact Body].
- destruct(extra.OPT_MMAP _ _) as[vs|] eqn:Args;[|discriminate Run].
destruct(lookup_code _ _ _) as[[b[ls rt]]|] eqn:L;[|discriminate Run].
destruct(clock s=?0) eqn:Clock;[discriminate Run|apply N.eqb_neq in Clock];rewrite ?fix_clock_evaluate in Run.
assert(Entry:entry_call s m0 l b ls rt) by(exists vs;auto).
destruct(evaluate(b,set_locals ls(dec_clock s))) as[[r|]u] eqn:Body;[destruct r|];try discriminate Run.
+ destruct(_&&_)%bool eqn:Good in Run;[|discriminate Run].
apply andb_true_iff in Good as [S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,set_var m v(set_locals(locals s)u))) as [r last] eqn:Tail.
injection Run as -> _.
eapply Descend;[eapply continuation_run;eassumption|exact Tail].
+ eapply Descend;[eapply bound_run;exact Entry|let R:=fresh "Result" in pose proof(eq_sym(f_equal fst Run)) as R;cbn [fst] in R;rewrite R;exact Body].
- case_evals Run;repeat match type of Run with context[match ?v with Some _=>_|None=>_ end]=>destruct v;try discriminate Run end.
all:destruct(ffi.call_FFI _ _ _ _);discriminate Run.
- destruct(FLOOKUP _ _) as [shape|];[|discriminate Run].
destruct(eval s e) as [v|] eqn:V;[|discriminate Run].
destruct(_ && _)%bool;[|discriminate Run].
injection Run as -> -> _;exists tag,e,s;repeat split;apply reached_root || exact V.
- case_evals Run;destruct(lookup_kvar _ _ _) as [[[previous]| | ]|];try discriminate Run.
unfold sh_mem_load in Run;repeat match type of Run with context[if ?b then _ else _]=>destruct b;try discriminate Run end.
all:destruct(ffi.call_FFI _ _ _ _);discriminate Run.
- case_evals Run;unfold sh_mem_store in Run;repeat match type of Run with context[if ?b then _ else _]=>destruct b;try discriminate Run end.
all:destruct(ffi.call_FFI _ _ _ _);discriminate Run.
Qed.
End Origin.
End Qz866.

Module Qz867.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import Qz5 Qz7e Qz46c Qz38f Qz2c9 Qz2a3 Qz349 Qz5f2 Qz46b Qz320.

Import panSem panProps.
Import Qz6d2 Qz1d Qz19d Qz6d7 Qz191 Qz1.
Local Opaque root_open root_open_cont after_open_site preparation evaluate guest_table.

Import words.
Import finite_map.
Import asm.
Import Qz1a2.

Definition caught_revert_guard:exp 64:=Cmp asm.Equal(Var Local(strlit "perr"))(panLang.Const(n2w 1)).
Example child_revert_shape:child_revert_if=If caught_revert_guard child_revert_branch panLang.Skip.
Proof. reflexivity. Qed.
Lemma revert_selected {F} (s t:state 64 F):
child_run child_revert_if s child_revert_branch t -> s=t /\ has_word s(strlit "perr")(n2w 1).
Proof.
rewrite child_revert_shape;intro Step;inversion Step;subst.
destruct(negb(bool_decide(w=n2w 0))) eqn:On in H4;[|discriminate H4].
split;[reflexivity|].

change((match FLOOKUP(locals t)(strlit "perr") with
|Some(Val(Word a))=>Some(ValWord(if bool_decide(a=n2w 1) then n2w 1 else n2w 0))
|_=>None end)=Some(ValWord w)) in H5.
destruct(FLOOKUP(locals t)(strlit "perr")) as [[[a]| | ]|] eqn:A;try discriminate H5.
destruct(bool_decide(a=n2w 1)) eqn:Same.
- apply bool_decide_spec in Same;subst a;exact A.
- injection H5 as <-;discriminate On.
Qed.
Theorem child_restore_requires_revert {F} (start s:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start(scratch_restore child_pair)s ->
exists en failed,reached Qz1d.entry_call start depth_prepare en /\
evaluate(depth_prepare,en)=(Some(Exception(strlit "EvmErr")(ValWord(n2w 1))),failed).
Proof.
intros C Path;destruct checked_child_restore_parents as (A & B & D & E & _).
destruct(recover_sole_parent _ _ _ _ _ A C Path eq_refl) as (u1 & P1 & X1).
destruct(recover_sole_parent _ _ _ _ _ B C P1 eq_refl) as (u2 & P2 & X2).
destruct(recover_sole_parent _ _ _ _ _ D C P2 eq_refl) as (u3 & P3 & X3).
destruct(recover_sole_parent _ _ _ _ _ E C P3 eq_refl) as (u4 & P4 & X4).
destruct(revert_selected _ _ X2) as [_ Value].
assert(Local:locals u2=locals u3).
{ unfold child_revert_if,prep_handler in X3;inversion X3;subst;reflexivity. }
unfold has_word in Value;rewrite Local in Value.
assert(Decl:FLOOKUP guest_table(strlit "depth0_prepare")=Some([],(depth_prepare,One))) by(vm_compute;reflexivity).
unfold catch_prepare in X4;inversion X4;subst.
- match goal with Entry:Qz7e.entry_call u4 _ _ _ _ _ |- _=>destruct Entry as (vs & Args & Look & _) end.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ C _ _ P4) Decl Look) as Eq;discriminate Eq.
- cbn [set_var set_locals locals] in Value;rewrite FLOOKUP_UPDATE in Value;injection Value as ->.
match goal with Entry:Qz7e.entry_call u4 _ _ _ _ _ |- _=>pose proof Entry as (vs & Args & Look & Time) end.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ C _ _ P4) Decl Look) as Eq;subst.
match goal with Run:evaluate(_,?en)=(Some(Exception _ _),?failed) |- _=>exists en,failed end.
split;[eapply reached_child;[exact P4|eapply called_run;eassumption]|assumption].
Qed.
End Qz867.

Module Qz868.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz5 Qz19d Qz7e Qz2f4 Qz38f Qz4c1 Qz866 Qz867 Qz5f2 Qz349 Qz1d.

Theorem depth_preparation_no_revert {F} (s t:state 64 F) :
code s=guest_table ->
evaluate(depth_prepare,s)<>(Some(Exception(strlit "EvmErr")(ValWord(n2w 1))),t).
Proof.
intros C Run.
destruct(exception_origin (strlit "EvmErr") (ValWord(n2w 1)) (depth_prepare,s) t Run)
as (label & e & u & At & -> & Value).
pose proof(excluded_reach may_raise_revert checked_preparation_members closed_preparation_members
depth_prepare s (Raise (strlit "EvmErr") e) u C preparation_revert_source_check At) as Excluded.
change((match e with Const w=>bool_decide(w=n2w 1)|_=>true end)=false) in Excluded.
destruct e;try discriminate Excluded.
cbn [eval] in Value;injection Value as ->;discriminate Excluded.
Qed.

Theorem child_restore_unreachable {F} (start s:state 64 F) :
code start=guest_table ->~reached Qz1d.entry_call start(scratch_restore child_pair)s.
Proof.
intros C Path;destruct(child_restore_requires_revert start s C Path) as (en & failed & At & Run).
exact(depth_preparation_no_revert en failed (path_code _ _ C _ _ At) Run).
Qed.
End Qz868.

Module Qz869.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qze9 Qz1d Qz3 Qz17 Qz5f Qz7e Qzf9 Qz230 Qz237 Qz23a Qz23e Qz23c.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz240 Qz23f Qz1c7 Qz241 Qz243 Qz233 Qz235 Qz5.
Import Qz244 Qz245 Qz278 Qz279.
Import Qz27a Qz27f.
Import Qz293 Qz292 Qz294 Qz28f Qz28a.
Import Qz295 Qz296.
Import Qz6df.
Import Qz6e0 Qz6e3.
Import Qz6e4 Qz27c Qz1a2.
Import Qz6e5 Qz2c1 Qzce.
Import Qz303 Qz313.
Import Qz236 Qz1ce Qz1df Qz22f.
Import HostMemory.
Import Qz1c5.
Import Qz6e6 Qz6e7 Qz6e8 Qz37c Qze8 Qz6ed.
Import Qz6ee Qz43a.
Import Qz6f4 Qz6f5 Qz6f6 Qz289 Qz6e1.
Import Qz6fc Qz6fe Qz1ab Qz2d3 Qz2e1.
Import Qz2f3 Qz6ff Qz700.
Import Qz701 Qz71c.
Import Qz16a.
Import Qz312 Qz71d Qz73a Qz3ba.
Import Qz820 Qz62d Qz62a Qz81a Qz815 Qz817 Qz818.
Import Qz828 Qz829 Qz823 Qz82a Qz22 Qz814 Qz82 Qz81.
Import Qzc Qz1 Qz1a3 Qzba Qz62e Qz23b Qz1c8 Qz7b Qz234 Qz437.
Import Qz82b Qz837 Qz835 Qz831 Qz535.
Import Qzdb Qzf Qz155 Qz156 Qz153 Qz82c Qz83c Qz83a Qz537 Qz7f Qz63 Qz836.
Import words.

Import Qz84b Qz159 Qz10 Qzc Qz84c Qzbc Qzbd.
Import Qz1c6 Qz612 Qz84d Qz84e Qz843 Qz251 Qz2dc Qz704 Qz70d Qz715 Qz71c Qz2e4 Qz2e3 Qz70c Qz2cd Qz2f3 Qz84f.
Import Parameters.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qze9 Qz1d Qz3 Qz17 Qz5f Qz7e Qzf9 Qz230 Qz237 Qz23a Qz23e Qz23c.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz240 Qz23f Qz1c7 Qz241 Qz243 Qz233 Qz235 Qz5.
Import Qz244 Qz245 Qz278 Qz279.
Import Qz27a Qz27f.
Import Qz293 Qz292 Qz294 Qz28f Qz28a.
Import Qz295 Qz296.
Import Qz6df.
Import Qz6e0 Qz6e3.
Import Qz6e4 Qz27c Qz1a2.
Import Qz6e5 Qz2c1 Qzce.
Import Qz303 Qz313.
Import Qz236 Qz1ce Qz1df Qz22f.
Import HostMemory.
Import Qz1c5.
Import Qz6e6 Qz6e7 Qz6e8 Qz37c Qze8 Qz6ed.
Import Qz6ee Qz43a.
Import Qz6f4 Qz6f5 Qz6f6 Qz289 Qz6e1.
Import Qz6fc Qz6fe Qz1ab Qz2d3 Qz2e1.
Import Qz2f3 Qz6ff Qz700.
Import Qz701 Qz71c.
Import Qz16a.
Import Qz312 Qz71d Qz73a Qz3ba.
Import Qz820 Qz62d Qz62a Qz81a Qz815 Qz817 Qz818.
Import Qz828 Qz829 Qz823 Qz82a Qz22 Qz814 Qz82 Qz81.
Import Qzc Qz1 Qz1a3 Qzba Qz62e Qz23b Qz1c8 Qz7b Qz234 Qz437.
Import Qz82b Qz837 Qz835 Qz831 Qz535.
Import Qzdb Qzf Qz155 Qz156 Qz153 Qz82c Qz83c Qz83a Qz537 Qz7f Qz63 Qz836.
Import words.

Import Qz84b Qz159 Qz10 Qzc Qz84c Qzbc Qzbd.
Import Qz1c6 Qz612 Qz84d Qz84e Qz843 Qz251 Qz2dc Qz704 Qz70d Qz715 Qz71c Qz2e4 Qz2e3 Qz70c Qz2cd Qz2f3 Qz84f.
Import Parameters.
Import Qz850.
Import Qz3b7 Qz856 Qz853 Qz854 Qz852 Qz3ca Qz855 Qz851 Qz3b9 Qz82a Qz358 Qz19d Qz62e.
Import Qz857 Qz858 Qz859.
Import Qz860.
Import Qz861 Qz612 Qz443 Qz440.
Import Qz62f.
Import Qz868 Qz865 Qz60f Qz5f2 Qz349.
Definition checked_live_saved_pairs {F} (start:state 64 F):=
forall tag s,tag<>child_pair ->
reached Qz1d.entry_call start(scratch_restore tag)s ->
unpaired_releases_from Qz1d.entry_call start (clock s+1) ->
saved_pair_words Qz1d.entry_call start (clock s+1) ->
pair_words_check tag s=true.
Lemma live_saved_pairs_sound {F} (start:state 64 F):
panSem.code start=guest_table ->checked_live_saved_pairs start ->checked_saved_pairs start.
Proof.
intros C Live tag s At Prior Saved.
destruct tag.
- exact(Live system_pair s ltac:(discriminate) At Prior Saved).
- exact(Live transaction_pair s ltac:(discriminate) At Prior Saved).
- exact(Live continuation_pair s ltac:(discriminate) At Prior Saved).
- exfalso;exact(child_restore_unreachable start s C At).
Qed.
End Qz869.

Module Qz86a.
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

Definition delete_record_layout (q:word 64) (limit:N) : heap_assertion.
Proof.
refine {| cells:=fun a=>a=(q+n2w 8)%w \/ a=(q+n2w 16)%w \/ a=(q+n2w 32)%w;
holds:=fun m=>exists node,m(q+n2w 8)%w=panSem.Word node /\
((m(q+n2w 16)%w=panSem.Word(n2w 2) /\ w2n node+56<=limit) \/
(m(q+n2w 16)%w=panSem.Word(n2w 3) /\ w2n node+176<=limit /\
exists slot,m(q+n2w 32)%w=panSem.Word slot /\ w2n slot<16)) |}.
intros m m' Same (node & Value & Shape);exists node.
rewrite (Same _ (or_introl eq_refl)),(Same _ (or_intror(or_introl eq_refl))),
(Same _ (or_intror(or_intror eq_refl)));auto.
Defined.

Local Lemma record_guard_value {F}(s:state 64 F) q tag w:
has_word s top_key q ->memory s(q+n2w 16)%w=panSem.Word tag ->
eval s frame_kind_guard=Some(ValWord w) ->
w=(if bool_decide(tag=n2w 2) then n2w 1 else n2w 0).
Proof.
intros T Cell G;unfold frame_kind_guard in G.
set(e:=panLang.Load One (increment top_key(n2w 16))) in G.
cbn [eval] in G;fold e in G.
destruct(eval s e) as[v|] eqn:R;[|discriminate].
rewrite(frame_load_value _ _ _ _ _ T Cell R) in G.
cbn [word_cmp ValWord] in G;destruct(bool_decide(tag=n2w 2));now injection G.
Qed.

Local Lemma record_child_address {F}(s:state 64 F) q node slot a:
has_word s top_key q ->has_word s(strlit "fnode")node ->
memory s(q+n2w 32)%w=panSem.Word slot ->eval s delete_child_addr=Some(ValWord a) ->
a=(node+n2w(32+w2n slot*8))%w.
Proof.
intros T Nn Cell A;unfold delete_child_addr in A;cbn [eval extra.OPT_MMAP] in A;fold saved_slot in A;rewrite Nn in A.
destruct(eval s saved_slot) as[v|] eqn:R;[|discriminate].
rewrite(frame_load_value _ _ _ _ _ T Cell R) in A.
change(Some(ValWord(node+(n2w 32+((slot*n2w 8)+n2w 0)))%w)=Some(ValWord a)) in A.
rewrite(proj1 WORD_ADD_0),<-(n2w_w2n slot),word_mul_n2w,word_add_n2w in A;now injection A.
Qed.

Theorem record_supplies_unwind_slots {F}(s:state 64 F) q node res fp limit:
has_word s top_key q ->has_word s(strlit "fnode")node ->has_word s(strlit "res")res ->
memory s(q+n2w 8)%w=panSem.Word node ->holds(delete_record_layout q limit)(memory s) ->
limit<=w2n fp ->unwind_slots s fp.
Proof.
intros T Nn R Cell (nd & Stored & Cases) Bound;rewrite Cell in Stored;injection Stored as <-.
exists node,res;split;[exact Nn|split;[exact R|]].
intros w G;pose proof(w2n_lt fp) as Fit.
destruct Cases as[(Tag & Room)|(Tag & Room & slot & S & Small)];
rewrite(record_guard_value _ _ _ _ T Tag G).
- change(res<>n2w 0 ->memory s res=panSem.Word(n2w 3) ->w2n(node+n2w 48)%w<w2n fp).
intros;rewrite frame_slot_offset by lia;lia.
- change(forall a,eval s delete_child_addr=Some(ValWord a) ->w2n a<w2n fp).
intros a A;rewrite(record_child_address _ _ _ _ _ T Nn S A),frame_slot_offset by lia;lia.
Qed.
End Qz86a.

Module Qz86b.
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
Definition push_record_inputs {F}(s:state 64 F) (extension:bool) limit :=
exists node,has_word s(strlit "node")node /\
if extension then w2n node+56<=limit /\ exists seg len,
has_word s(strlit "seg")seg /\ has_word s(strlit "sl")len
else w2n node+176<=limit /\ exists idx,has_word s(strlit "idx")idx /\ w2n idx<16.

Lemma installed_record_writes {F} ext(s t:state 64 F) q parent limit:
has_word s(push_key ext)q ->has_word s top_key parent ->push_record_inputs s ext limit ->
evaluate(deletion_push_body(push_key ext),s)=(None,t) ->
holds(delete_record_layout q limit)(memory t).
Proof.
intros Q T (node & Nn & Inputs) E;exists node.
destruct ext.
- destruct Inputs as(Room & seg & len & S & L).
destruct(ext_push_effect _ _ _ _ _ _ _ Q T Nn S L E) as(_ & _ & _ & Mem).
split;[|left;split;[|exact Room]];rewrite Mem,read_written_offset;try reflexivity;repeat constructor.
- destruct Inputs as(Room & idx & Iw & Cap).
destruct(branch_push_effect _ _ _ _ _ _ Q T Nn Iw E) as(_ & _ & _ & Mem).
split;[|right;split;[|split;[exact Room|exists idx;split;[|exact Cap]]]];
rewrite Mem,read_written_offset;try reflexivity;repeat constructor.
Qed.
End Qz86b.

Module Qz86c.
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
Definition layout_stack m limit fs:=List.Forall
(fun q:word 64=>w2n q+40<=dimword 64 /\ holds(delete_record_layout q limit)m)fs.

Lemma layout_stack_above m m' limit fs low:
deletion_stack m low fs ->layout_stack m limit fs ->
(forall a,low<=w2n a ->m' a=m a) ->layout_stack m' limit fs.
Proof.
revert low;induction fs as[|q fs IH];intros low Chain Layout High;[constructor|].
destruct Chain as(Bound & Nz & Parent & Tail).
inversion Layout as[|? ? [Fit View] Views];subst;constructor.
- split;[exact Fit|].
eapply(heap_frame _ (fun a=>w2n a<low) m m');[| |exact View].
+ intros a Outside;apply High;lia.
+ intros a Read;change(a=(q+n2w 8)%w \/ a=(q+n2w 16)%w \/ a=(q+n2w 32)%w) in Read.
destruct Read as[Eq|[Eq|Eq]];subst a;rewrite frame_slot_offset by lia;lia.
- apply(IH _ Tail Views);intros;apply High;lia.
Qed.

Lemma allocated_record_layout {F} ext(s t:state 64 F) sp fp fs limit:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->0<w2n fp<=w2n sp ->
has_word s top_key(parent_of fs) ->deletion_stack(memory s)(w2n sp)fs ->
layout_stack(memory s)limit fs ->push_record_inputs s ext limit ->
evaluate(allocating_push ext,s)=(None,t) ->
exists q,has_word t top_key q /\ globals t=globals s |+ (strlit "scratch_ptr",ValWord q) /\
w2n fp<=w2n q /\ w2n q+40<=w2n sp /\ deletion_stack(memory t)(w2n q)(q::fs) /\
layout_stack(memory t)limit(q::fs).
Proof.
intros C Sp Fp Range Top Stack Layout Inputs E.
assert(Fields:push_locals s ext).
{ destruct Inputs as(node & Nn & All);split;[now exists node|].
destruct ext;[exact(proj2 All)|destruct All as(_ & idx & Id & _);now exists idx]. }
destruct(allocated_deletion_stack ext s t sp fp fs C Sp Fp Range Top Stack Fields E)
as(q & T & G & Above & Room & Chain & High).
exists q;split;[exact T|split;[exact G|split;[exact Above|split;[exact Room|split;[exact Chain|]]]]].
constructor;[split;[pose proof(w2n_lt sp);lia|]|exact(layout_stack_above _ _ _ _ _ Stack Layout High)].
destruct(normal_bind _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & v & z & u & Args & L & Alloc & Fill & ->).
unfold lookup_code in L;rewrite C,scratch_lookup_sized in L;injection Args as <-.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply(scratch_sized_return (n2w 40) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as(p & low & P & F0 & Ge & Fit & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p)) in P;rewrite Sp in P;injection P as <-.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st) in * end.
set(ptr:=scratch_base(n2w 40)sp) in *.
assert(Q:has_word entry(push_key ext)ptr) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Other:forall key w,push_key ext<>key ->has_word s key w ->has_word entry key w)
by(intros key w Diff W;unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact W).
assert(Par:has_word entry top_key(parent_of fs)) by(apply Other;[destruct ext;discriminate|exact Top]).
assert(Fresh:push_record_inputs entry ext limit).
{ destruct Inputs as(node & Nn & All);exists node;split;[apply Other;[destruct ext;discriminate|exact Nn]|].
destruct ext;[destruct All as(B & seg & len & S & Ls);split;[exact B|exists seg,len;split]|destruct All as(B & idx & Id & Cap);split;[exact B|exists idx;split;[|exact Cap]]];
(apply Other;[discriminate|assumption]). }
pose proof(installed_record_writes ext entry u ptr _ limit Q Par Fresh Fill) as View.
assert(New:has_word u top_key ptr).
{ destruct(initializes_stack ext entry u ptr _ Q Par) as(ws & (_ & New & _) & _).
- destruct Fresh as(node & Nn & All);split;[now exists node|];destruct ext;[exact(proj2 All)|destruct All as(_ & idx & Id & _);now exists idx].
- exact Fill.
- exact New. }
assert(T':has_word(leave_local s u(push_key ext))top_key ptr) by(apply leave_word;[destruct ext;discriminate|exact New]).
unfold has_word in T,T';rewrite T' in T;injection T as <-;exact View.
Qed.
End Qz86c.

Module Qz86d.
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

Import Qz86a.
Import Qz196.
Lemma scalar_result_call {F} (s t:state 64 F) f args params body:
FLOOKUP(code s)(strlit f)=Some(params,(body,One)) ->
evaluate(result_call f args,s)=(None,t) ->exists w,has_word t(strlit "res")w.
Proof.
intros D E;unfold result_call in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|];[|discriminate].
unfold lookup_code in E;rewrite D in E;destruct(_ && _)%bool in E;[|discriminate].
destruct(clock s=?0) in E;[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_)) as[[r|]u] eqn:Run;[destruct r|];try discriminate.
destruct(bool_decide(shape_of v=One)) eqn:S;[|discriminate].
apply bool_decide_spec in S;destruct(shaped_one v S) as(w & ->).
destruct(is_valid_value _ _ _ _) in E;[injection E as <-|discriminate].
exists w;unfold has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem unwind_finish_result {F}(s t:state 64 F):
code s=guest_table ->evaluate(unwind_finish,s)=(None,t) ->exists w,has_word t(strlit "res")w.
Proof.
intros C E;rewrite unwind_branches,evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s frame_kind_guard) as[[[w]| |]|];[|discriminate E|discriminate E|discriminate E].
destruct(negb _).
- eapply scalar_result_call;[|exact E];rewrite C;vm_compute;reflexivity.
- destruct(seq_done _ _ _ _ E) as(mid & Store & Call).
eapply scalar_result_call;[|exact Call];rewrite(evaluate_code_invariant _ _ _ _ Store),C;vm_compute;reflexivity.
Qed.
End Qz86d.

Module Qz86e.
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

Import Qz86a.
Import Qz86c Qz86d.
Theorem laid_out_unwind_row {F}(s t:state 64 F) q fs hp fp sp low limit res:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n fp<=low ->limit<=w2n fp ->has_word s top_key q ->has_word s(strlit "res")res ->
deletion_stack(memory s)low(q::fs) ->layout_stack(memory s)limit(q::fs) ->
evaluate(erase_unwind,s)=(None,t) ->
exists next rv,arena_pointers t next fp sp /\ordered_arenas next fp sp /\
has_word t top_key(parent_of fs) /\has_word t(strlit "res")rv /\
deletion_stack(memory t)(w2n q+40)fs /\layout_stack(memory t)limit fs.
Proof.
intros M P O Low Ceiling T R Chain Layout Run.
inversion Layout as[|? ? [Fit (node & Cell & Contents)] Remaining];subst.
rewrite unwind_code in Run;destruct(normal_decl _ _ _ _ _ _ Run) as(v & u & Read & Body & ->).
pose proof(frame_load_value s q 8 node v T Cell Read) as ->.
set(entry:=set_var(strlit "fnode")(ValWord node)s) in *.
assert(Env:has_word entry top_key q /\has_word entry(strlit "fnode")node /\has_word entry(strlit "res")res).
{ unfold entry,has_word,top_key in *;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Env as(Te & Nd & Re).
assert(Slots:unwind_slots entry fp).
{ eapply(record_supplies_unwind_slots entry q node res fp limit Te Nd Re Cell);[now exists node|exact Ceiling]. }
destruct(seq_done _ _ _ _ Body) as(mid & Finish & Pop).
destruct(mapped_unwind_finish entry mid hp fp sp M P O Slots Finish) as(next & Rise & Ptr & Ord & High).
assert(Tm:has_word mid top_key q).
{ unfold has_word;rewrite(framed_sound top_key unwind_finish eq_refl _ _ _ Finish I);exact Te. }
assert(Links:deletion_stack(memory mid)low(q::fs)).
{ apply(stack_above (memory s) _ _ _ Chain);intros a H;apply High;lia. }
destruct(pop_deletion_stack mid u low q fs Tm Links Pop) as(Next & Tail).
destruct(unwind_finish_result entry mid (proj1 M) Finish) as(rv & Result).
destruct(assignment_state _ _ _ _ Pop) as(x & ReadPop & ->).
exists next,rv;split;[exact Ptr|split;[exact Ord|split;[apply leave_word;[discriminate|exact Next]|]]].
split.
- apply leave_word;[discriminate|];unfold has_word,top_key;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Result.
- split;[exact Tail|].
destruct Chain as(Bound & Nz & Parent & Rest).
apply(layout_stack_above (memory s) (memory mid) limit fs (w2n q+40) Rest Remaining).
intros a H;apply High;lia.
Qed.
End Qz86e.

Module Qz86f.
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

Import Qz86a.
Import Qz86e Qz86c Qz629.
Import Qz10 Qzd2 Qzc.
Definition ready_unwind {F}(s:state 64 F) fs limit:=
exists hp fp sp low res,arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\
w2n fp<=low /\limit<=w2n fp /\has_word s top_key(parent_of fs) /\has_word s(strlit "res")res /\
deletion_stack(memory s)low fs /\layout_stack(memory s)limit fs.

Theorem ready_unwind_work {F}(s t:state 64 F) fs limit r k:
mapped s ->ready_unwind s fs limit ->evaluate(While stack_guard erase_unwind,s)=(r,t) ->
r<>Some TimeOut ->source_work statement_steps(While stack_guard erase_unwind)s=Some k ->
k<=4+(4+segment_price erase_unwind unwind_step_ticks)*unwind_pass_limit.
Proof.
intros M Start E NT W.
assert(Cap:possible_pops fs<=unwind_pass_limit).
{ destruct Start as(hp & fp & sp & low & rv & P & O & Low & Ceiling & T & R & Stack & Layout).
pose proof(frames_fit_domain _ _ _ Stack) as Count.
change(possible_pops fs<=1+(heapEnd+39-unwind_floor)/40).
destruct O as(_ & _ & B & _).
assert(unwind_floor<=low) by(change(2952790016<=w2n fp) in B;change(2701131768<=low);lia).
assert(D:(heapEnd+39-low)/40<=(heapEnd+39-unwind_floor)/40) by(apply N.Div0.div_le_mono;lia).
lia. }
set(inv:=fun st:state 64 F=>fun n:N=>mapped st /\exists frames,ready_unwind st frames limit /\n=possible_pops frames).
set(price:=segment_price erase_unwind unwind_step_ticks).
assert(B:k<=statement_steps(While stack_guard erase_unwind)+(statement_steps(While stack_guard erase_unwind)+price)*possible_pops fs).
{ eapply(ranked_fine_work statement_steps stack_guard erase_unwind inv price);
[|exact(conj M(ex_intro _ fs(conj Start eq_refl)))|exact E|exact NT|exact W].
intros st n v out u (Ms & frames & Ready & ->) G Nz Clock Run Good.
destruct Ready as(hp & fp & sp & low & rv & P & O & Low & Ceiling & Top & Result & Stack & Layout).
destruct frames as[|q tail].
- unfold stack_guard,run_guard in G;cbn [eval] in G;rewrite Top in G;change(Some(ValWord(n2w 0))=Some(ValWord v)) in G;injection G as <-;contradiction.
- split;[intros h H;exact(unwind_fine_row (dec_clock st) out u h Ms Run Good H)|].
assert(Pos:0<possible_pops(q::tail)) by(cbn [possible_pops];destruct(_ <? _);lia).
destruct out as[exit|];[destruct exit|];try exact Pos;try solve[exfalso;exact(row_free_sound erase_unwind eq_refl F _ _ Run)].
pose proof(normal_unwind_address (dec_clock st) u Ms Run) as Dom.
change(has_word st top_key q) in Top;change(local_index st "top"<heapEnd) in Dom;
unfold local_index in Dom;fold top_key in Dom;rewrite(ordered_index_word w2n _ _ _ Top) in Dom.
destruct(laid_out_unwind_row (dec_clock st) u q tail hp fp sp low limit rv Ms P O Low Ceiling Top Result Stack Layout Run)
as(next & val & Ptr & Ord & Next & Res & Rest & Layout').
exists(possible_pops tail);split;[cbn [possible_pops];apply N.ltb_lt in Dom;rewrite Dom;lia|].
split;[exact(mapped_preserved _ _ _ _ Run Ms)|exists tail;split;[|reflexivity]].
exists next,fp,sp,(w2n q+40),val;split;[exact Ptr|split;[exact Ord|]].
destruct Stack as(Q & _);split;[lia|split;[exact Ceiling|split;[exact Next|split;[exact Res|exact(conj Rest Layout')]]]]. }
change(statement_steps(While stack_guard erase_unwind)) with 4 in B;unfold price in B;nia.
Qed.
End Qz86f.

Module Qz870.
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
Import Qz3d Qz58 Qz4d.
Import Qz10 Qz359 Qz629 Qz628 Qz62c Qz627.
Import Qz81e Qz81c Qz106 Qz7a8 Qzd2 Qz11.
Import Qz820 Qz858.
Import Qz38b Qzba Qzce Qz7d Qz313 Qz263 Qz72 Qzbe Qz277 Qz77.
Import Qz1d Qz6e6 Qz726 Qz312 Qz71d.
Import Qz739.
Import Qz3ba.
Import Qz81f Qz62d Qz62a Qz2ff.
Import Qzf Qz86f Qz859 Qz860 Qz85f.
Definition descent_record_layout {F} root(start:state 64 F):=forall s mid,
reached root start (function_body guestFn__mpt_delete_node_body)s ->mapped s ->
evaluate(While descent_guard erase_step,delete_start s)=(None,mid) ->
enters_loop stack_guard mid=true ->exists fs,ready_unwind mid fs scratchStart.
Theorem layout_delete_budget {F}root(start:state 64 F):
descent_record_layout root start ->
reached_budget root start (function_body guestFn__mpt_delete_node_body) transition_delete_price.
Proof.
intros Descent s r t k At M.
assert(B:work_at s (function_body guestFn__mpt_delete_node_body) (2+(2+(2+(1+(counted_down+(1+(transition_up+2)))))))).
{ do 3 (apply checked_declare;intros ? [= <-] _).
change(work_at (delete_start s) (Seq(While descent_guard erase_step)
(Seq(While stack_guard erase_unwind)(panLang.Return(named "res")))) (1+(counted_down+(1+(transition_up+2))))).
apply seq_work_after.
- intros o u h;exact(mapped_erase_descent_work (delete_start s) o u h M).
- intros mid Down.
apply seq_work_after.
+ intros o u h;destruct(enters_loop stack_guard mid) eqn:Guard.
* destruct(Descent s mid At M Down Guard) as(fs & Ready).
exact(ready_unwind_work mid u fs scratchStart o h (mapped_preserved _ _ _ _ Down M) Ready).
* intros Run NT Work;rewrite source_work_unfold in Work;cbn [work_layer] in Work;rewrite Guard in Work;injection Work as <-.
unfold transition_up;apply N.le_add_r.
+ intros u _ o z h _ _ W;rewrite source_work_unfold in W;cbn [work_layer] in W;injection W as <-;reflexivity. }
exact(B r t k).
Qed.
Theorem running_set_from_descent {F}(s:state 64 F):mapped s ->
descent_record_layout Qz1d.entry_call s ->
reached_budget Qz1d.entry_call s (function_body guestFn_mpt_set) running_set_price.
Proof.
intros M Slots;pose proof(proj1 M) as C;set(root:=Qz1d.entry_call).
pose proof(reached_put root s _ _ _ _ _ _ (trie_base_env root s) decl_mpt_insert_node (installed_running_insert s C)) as Ins.
pose proof(reached_put root s _ _ _ _ _ _ Ins decl_mpt_delete_node_body (layout_delete_budget root s Slots)) as Both.
pose proof(fold_property add_counted_call (fun m=>reached_env root s(normal_lookup m)) (add_counted_reached root s) trie_wrappers _ Both) as Env.
exact(Env _ _ _ _ _ declmpt_set running_set_checked).
Qed.
End Qz870.

Module Qz871.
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


Lemma invalidation_record_field {F} (s t:state 64 F) killed p size off:
code s=guest_table ->has_word s(strlit "node")killed ->evaluate(invalidate_site,s)=(None,t) ->
w2n killed+32<dimword 64 ->w2n p+size<dimword 64 ->off+8<=size ->
(killed=p \/disjoint_intervals killed 32 p size) -> (off=0 \/32<=off) ->
memory t(p+n2w off)%w=memory s(p+n2w off)%w.
Proof.
intros C Node Run K P O Sep Fld;rewrite(proj2(invalidate_call_words s t killed C Node Run)).
destruct(decide _) as [Inside|];[|reflexivity]. exfalso;unfold disjoint_intervals in Sep.
destruct Inside as [Eq|[Eq|[Eq|[]]]];apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;destruct Sep as [->|Apart];lia.
Qed.


Import Qz3dd Qz3f7.
End Qz871.

Module Qz872.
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
Definition branch_pool {F} (s:state 64 F) (live:word64->Prop) (node hp st pad:word64):=
let value:=theWord(memory s(node+n2w 160)%w) in let vlen:=theWord(memory s(node+n2w 168)%w) in let ptr:=byte_align value in
sourceBase<=w2n node /\aligned 3 node /\w2n node+176<=w2n hp /\w2n hp<=w2n heap_limit /\
aligned 3 st /\aligned 3 pad /\after_workspace st pad node /\memory s node=panSem.Word(n2w 3) /\
w2n vlen<=heapEnd /\
((n2w 0<+vlen)%w=true ->memaddrs s ptr /\w2n ptr+8<=w2n hp /\after_workspace st pad ptr /\disjoint_intervals ptr 8 node 176) /\
(forall i,i<16 ->slot_at(memory s)node i<>n2w 0 ->live(slot_at(memory s)node i)) /\
(forall c,live c ->w2n c+32<=w2n hp /\after_workspace st pad c /\disjoint_intervals c 32 node 176 /\
ordinaryDomain(c+n2w 16)%w /\w2n(theWord(memory s(c+n2w 16)%w))<=heapEnd /\
((n2w 0<+vlen)%w=true ->disjoint_intervals ptr 8 c 32)) /\
(forall c d,live c ->live d ->c=d \/disjoint_intervals c 32 d 32).
Theorem branch_pool_input {F} (s:state 64 F) live node hp st pad:mapped s ->
branch_pool s live node hp st pad ->branch_input s node hp st pad.
Proof.
intros M (Base & Al & Size & Lim & As & Ap & WS & Tag & VL & Value & Members & Obj & Apart).
apply(populated_branch_input s node hp st pad M Base Al Size Lim As Ap WS Tag VL Value).
- intros i I Non;destruct(Obj _ (Members i I Non)) as (CS & CW & CA & _);auto.
- intros i I Need;pose proof(Members i I(proj1 Need)) as Live.
destruct(Obj _ Live) as (_ & _ & _ & Dom & SizeC & ValueC).
split;[exact Dom|split;[exact SizeC|split;[intros j J N;apply Apart;[exact Live|apply Members;assumption]|exact ValueC]]].
Qed.
End Qz872.

Module Qz873.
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
Definition leaf_fields:list(word64*field_source):=
[(n2w 0,field_literal(n2w 1));(n2w 8,field_literal(n2w 0));(n2w 16,field_literal(n2w 0));(n2w 24,field_literal(n2w 0));
(n2w 32,field_local(strlit "nib"));(n2w 40,field_local(strlit "nlen"));(n2w 48,field_local(strlit "vptr"));(n2w 56,field_local(strlit "vlen"))].
Lemma leaf_tail_exact {F} (s t:state 64 F) base nib nlen ptr len ret:
has_word s(strlit "nd")base ->has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(node_tail guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
memory t base=panSem.Word(n2w 1) /\ memory t(base+n2w 48)%w=panSem.Word ptr /\memory t(base+n2w 56)%w=panSem.Word len.
Proof.
intros Base Nib Nlen Ptr Len Run.
assert(V:forall off f,In(off,f)leaf_fields ->exists v,field_value s f=Some(Val v)).
{ intros off f H;repeat destruct H as [H|H];try contradiction;injection H as E1 E2;subst off f;cbn [field_value];eauto; eexists;eassumption || reflexivity. }
pose proof(constructor_word_sound (strlit "nd") leaf_fields s t base ret Base V Run) as W.
unfold has_word in *.
split;[rewrite <-(proj1 WORD_ADD_0 base) at 1|split];
match goal with |-memory t ?a=_=>specialize(W a);cbn [leaf_fields constructor_word field_value] in W;rewrite Nib,Nlen,Ptr,Len in W;
repeat match type of W with context[if decide ?P then _ else _]=>destruct(decide P) as [Eq|Neq];[try solve[apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];clear Eq|try solve[exfalso;apply Neq;reflexivity];clear Neq] end;now injection W end.
Qed.
Import alignment.
Theorem fresh_leaf_layout {F} (s t:state 64 F) hp nib nlen ptr len ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
w2n len<=heapEnd ->
((n2w 0<+len)%w=true ->memaddrs s(byte_align ptr) /\ w2n(byte_align ptr)+8<=w2n hp) ->
evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\leaf_input t(heap_next hp(n2w 64))hp.
Proof.
intros Map H Lim Nib Nlen Ptr Len Size Data Run.
assert(Sc:scalar_bindings (List.map strlit ["nib";"nlen";"vptr";"vlen"]) s).
{ intros k [<-|[<-|[<-|[<-|[]]]]];eexists;eassumption. }
destruct(leaf_fresh s t hp ret (proj1 Map) H Lim Sc Run) as (Ret & End & _);split;[exact Ret|].
pose proof(evaluate_invariants _ _ _ _ Run) as (Domain & _).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & v & z & u & [= <-] & Look & Alloc & Tail & ->).
unfold lookup_code in Look;rewrite(proj1 Map),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
apply(heap_alloc_return _ _ (n2w 64) _) in Alloc;[|exact(proj1 Map)|unfold has_word;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 64:word64)))(strlit "n")=Some(ValWord(n2w 64:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as (base & Old & _ & _ & -> & _);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in Old;rewrite H in Old;injection Old as <-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x) in Tail end.
assert(K:has_word entry(strlit "nd")hp /\has_word entry(strlit "nib")nib /\has_word entry(strlit "nlen")nlen /\has_word entry(strlit "vptr")ptr /\has_word entry(strlit "vlen")len).
{ unfold entry,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as (Nd & Ni & Nl & P & L);destruct(leaf_tail_exact entry u hp nib nlen ptr len ret Nd Ni Nl P L Tail) as (Kind & Field & Length).
assert(V:forall off f,In(off,f)leaf_fields ->exists v,field_value entry f=Some(Val v)).
{ intros off f Member;repeat destruct Member as [Member|Member];try contradiction;injection Member as E1 E2;subst off f;cbn [field_value];eauto; eexists;eassumption || reflexivity. }
pose proof(stored_fields_in_domain (strlit "nd") leaf_fields entry u hp ret Nd V Tail) as Valid.
assert(A48:memaddrs entry(hp+n2w 48)%w) by(apply(Valid _ (field_local(strlit "vptr")));cbn;tauto).
assert(A56:memaddrs entry(hp+n2w 56)%w) by(apply(Valid _ (field_local(strlit "vlen")));cbn;tauto).
pose proof(evaluate_invariants _ _ _ _ Tail) as (EntryDomain & _).
destruct(first_at_from_domain u ptr len) as (vf & First).
{ intros Pos;change(memaddrs u=memaddrs s) in Domain;rewrite Domain;exact(proj1(Data Pos)). }
exists ptr,len,vf;cbn [leave_local set_locals];change(memaddrs u=memaddrs s) in Domain;repeat split;try assumption;try (rewrite Domain;assumption).
- change(memaddrs u(hp+n2w 48)%w);now rewrite EntryDomain.
- change(memaddrs u(hp+n2w 56)%w);now rewrite EntryDomain.
- intro Pos;pose proof(proj2(Data Pos));lia.
Qed.
End Qz873.

Module Qz874.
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
Import Qz873.
Lemma leaf_tail_cache {F} (s t:state 64 F) base nib nlen ptr len ret:
has_word s(strlit "nd")base ->has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(node_tail guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
memory t(base+n2w 16)%w=panSem.Word(n2w 0).
Proof.
intros Base Nib Nlen Ptr Len Run.
assert(V:forall off f,In(off,f)leaf_fields ->exists v,field_value s f=Some(Val v)).
{ intros off f H;repeat destruct H as [H|H];try contradiction;injection H as E1 E2;subst off f;cbn [field_value];eauto; eexists;eassumption || reflexivity. }
pose proof(constructor_word_sound (strlit "nd") leaf_fields s t base ret Base V Run) as W.
unfold has_word in *.

match goal with |-memory t ?a=_=>specialize(W a);cbn [leaf_fields constructor_word field_value] in W;rewrite Nib,Nlen,Ptr,Len in W;
repeat match type of W with context[if decide ?P then _ else _]=>destruct(decide P) as [Eq|Neq];[try solve[apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];clear Eq|try solve[exfalso;apply Neq;reflexivity];clear Neq] end;now injection W end.
Qed.
Theorem allocated_leaf_cache {F} (s t:state 64 F) hp nib nlen ptr len ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
memory t(hp+n2w 16)%w=panSem.Word(n2w 0) /\memaddrs t(hp+n2w 16)%w.
Proof.
intros Map H Lim Nib Nlen Ptr Len Run.
pose proof(evaluate_invariants _ _ _ _ Run) as (Domain & _).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & v & z & u & [= <-] & Look & Alloc & Tail & ->).
unfold lookup_code in Look;rewrite(proj1 Map),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
apply(heap_alloc_return _ _ (n2w 64) _) in Alloc;[|exact(proj1 Map)|unfold has_word;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 64:word64)))(strlit "n")=Some(ValWord(n2w 64:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as (base & Old & _ & _ & -> & _);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in Old;rewrite H in Old;injection Old as <-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x) in Tail end.
assert(K:has_word entry(strlit "nd")hp /\has_word entry(strlit "nib")nib /\has_word entry(strlit "nlen")nlen /\has_word entry(strlit "vptr")ptr /\has_word entry(strlit "vlen")len).
{ unfold entry,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as (Nd & Ni & Nl & P & L);pose proof(leaf_tail_cache entry u hp nib nlen ptr len ret Nd Ni Nl P L Tail) as Cache.
assert(V:forall off f,In(off,f)leaf_fields ->exists v,field_value entry f=Some(Val v)).
{ intros off f Member;repeat destruct Member as [Member|Member];try contradiction;injection Member as E1 E2;subst off f;cbn [field_value];eauto; eexists;eassumption || reflexivity. }
pose proof(stored_fields_in_domain (strlit "nd") leaf_fields entry u hp ret Nd V Tail) as Valid.
assert(D16:memaddrs entry(hp+n2w 16)%w) by(apply(Valid _ (field_literal(n2w 0)));cbn;tauto).
pose proof(proj1(evaluate_invariants _ _ _ _ Tail)) as D;split;[exact Cache|change(memaddrs u(hp+n2w 16)%w);now rewrite D].
Qed.
End Qz874.

Module Qz875.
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



Definition split_slot_expr br key:exp 64:=Op Add[Var Local br;panLang.Const(n2w 32);Panop Mul[LoadByte(Var Local key);panLang.Const(n2w 8)]].
Lemma split_slot_address {F} (s:state 64 F) br key node (src:word64) i:
has_word s br node ->has_word s key src ->eval s(LoadByte(panLang.Const src))=Some(ValWord(n2w i)) ->
eval s(split_slot_expr br key)=Some(ValWord(slot_address node i)).
Proof.
intros B K Byte;assert(R:eval s(LoadByte(Var Local key))=Some(ValWord(n2w i))) by(cbn [eval] in Byte|-*;rewrite K;exact Byte).
unfold split_slot_expr;cbn [eval extra.OPT_MMAP] in R|-*;rewrite B,R.
change(Some(ValWord(node+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address node i))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.
Lemma keep_split_byte {F} (s t:state 64 F) (k:word64):
memaddrs t=memaddrs s ->be t=be s ->memory t(byte_align k)=memory s(byte_align k) ->
eval t(LoadByte(panLang.Const k))=eval s(LoadByte(panLang.Const k)).
Proof. intros D BE W;cbn [eval ValWord];unfold mem_load_byte;rewrite D,BE,W;reflexivity. Qed.
End Qz875.

Module Qz876.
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
Definition split_leaf_args k l v vl:list(exp 64):=[Op Add[Var Local k;panLang.Const(n2w 1)];Op Sub[Var Local l;panLang.Const(n2w 1)];Var Local v;Var Local vl].
Definition split_attach lf k l v vl:=DecCall lf One(strlit "node_new_leaf")(split_leaf_args k l v vl)
(panLang.Store(split_slot_expr(strlit "br")k)(Var Local lf)).
End Qz876.

Module Qz877.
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
Definition terminal_stores key ptr len:prog 64:=Seq(panLang.Store(increment key(n2w 160))(Var Local ptr))(panLang.Store(increment key(n2w 168))(Var Local len)).
End Qz877.

Module Qz878.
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


Definition split_step lf k l v vl:=If(Cmp Equal(Var Local l)(panLang.Const(n2w 0)))
(terminal_stores(strlit "br") v vl)(split_attach lf k l v vl).




Definition fresh_split_pool {F} (s:state 64 F) node hp:=exists live,
branch_pool s live node hp sponge_state_address sponge_pad_address /\forall c,live c ->w2n node+176<=w2n c.
End Qz878.

Module Qz879.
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
Import Qz7 Qz2a Qz7b Qzce Qz17 Qz1f Qzc Qz10 Qz3 Qz1 Qzbc Qzfe Qz3c Qz5 Qz27 Qz4d Qzd2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz18 Qz176 Qz6 Qzf Qz49 Qz2.
Import Qz549 Qz178.
Import Qz54a Qz54c.
Import Qz54e Qz54f Qz159 Qz3e.
Import Qz550 Qz50 Qz54b Qz551.
Import byte alignment.
Import Qz60 Qza3 Qz6bd Qz6bc Qza4 Qz384 Qz46 Qz1b.
Import Qz6be Qz31 Qz7 Qz8c Qz61 Qza8.
Lemma loop_nibble_prefix {F} full d p size dst:
nibble_pairs d 0 p ->byte_assign_block p=true ->nested_stride(strlit "i")p=Some d ->
nested_stride(strlit "out")p=Some 0 ->nested_stride(strlit "n")p=Some 0 ->
0<d ->(full=false ->d=1) ->size+d<dimword 64 ->2*size<=dimword 64 ->
forall x (s t:state 64 F),x<=size ->cursor s(strlit "i")(strlit "n")x size ->has_word s(strlit "out")dst ->
nibble_prefix s dst(2*x) ->evaluate(While(chunk_guard(strlit "i")(strlit "n")d full)p,s)=(None,t) ->
exists y,y<=size<y+d /\cursor t(strlit "i")(strlit "n")y size /\has_word t(strlit "out")dst /\nibble_prefix t dst(2*y).
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Cap x;remember (size-x) as rem;revert x Heqrem.
induction rem as [rem IH] using (well_founded_induction N.lt_wf_0).
intros x -> s t Bound Cur D Prefix E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite(chunk_guard_eval _ _ _ _ full x size Cur Bound Fits Unit) in E.
destruct(N.leb_spec(x+d)size) as [Go|Done];[|injection E as <-;exists x;auto].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,dec_clock s)) as [[r|] u] eqn:B.
{ pose proof(byte_assign_exit p Ordinary _ _ _ B);destruct r;contradiction || discriminate E. }
destruct Cur as (I & Narg).
assert(P:nibble_prefix u dst(2*(x+d))) by(apply(nibble_pairs_sound d 0 p Shape (dec_clock s) u dst x D I ltac:(lia));[rewrite N.add_0_r;exact Prefix|exact B]).
pose proof(nested_stride_sound _ _ _ Step (dec_clock s) _ I) as I';rewrite B,word_add_n2w in I'.
pose proof(nested_stride_sound _ _ _ Out (dec_clock s) _ D) as D';rewrite B,(proj1 WORD_ADD_0) in D'.
pose proof(nested_stride_sound _ _ _ Len (dec_clock s) _ Narg) as N';rewrite B,(proj1 WORD_ADD_0) in N'.
exact(IH (size-(x+d)) ltac:(lia)(x+d) eq_refl u t Go (conj I' N') D' P E).
Qed.
Theorem key_to_nibbles_modular {F} (s t:state 64 F) dst n ret:
has_word s(strlit "out")dst ->has_word s(strlit "n")n ->w2n n+4<dimword 64 ->2*w2n n<=dimword 64 ->
evaluate(function_body guestFn_key_to_nibbles,s)=(Some(panSem.Return ret),t) ->nibble_prefix t dst(2*w2n n).
Proof.
intros D Narg Fits Cap E;destruct(returned_decl _ _ _ _ _ _ _ E) as (zero & final & [= <-] & Run & ->).
set(start:=set_var(strlit "i")(ValWord(n2w 0))s) in Run.
destruct(seq_return_after _ _ _ _ _ (fun a b w=>byte_loop_no_return _ nibble_four_body a b w eq_refl) Run) as (u & Wide & Tail).
destruct(seq_return_after _ _ _ _ _ (fun a b w=>byte_loop_no_return _ nibble_one_body a b w eq_refl) Tail) as (z & Narrow & Ret).
assert(DS:has_word start(strlit "out")dst) by(unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Cur:cursor start(strlit "i")(strlit "n")0(w2n n)) by(unfold cursor,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,n2w_w2n;auto).
destruct(loop_nibble_prefix true 4 nibble_four_body (w2n n)dst(proj1 guest_nibble_pairs) eq_refl eq_refl eq_refl eq_refl ltac:(lia) ltac:(discriminate) Fits Cap 0 start u ltac:(lia) Cur DS ltac:(intros j J;lia) Wide) as (x & Bound & C & Du & Data).
destruct(loop_nibble_prefix false 1 nibble_one_body (w2n n)dst(proj2 guest_nibble_pairs) eq_refl eq_refl eq_refl eq_refl ltac:(lia) ltac:(auto) ltac:(lia) Cap x u z (proj1 Bound) C Du Data Narrow) as (y & Stop & _ & _ & Full).
assert(Eq:y=w2n n) by lia;subst y;pose proof(return_zero_state _ _ _ Ret) as ->;exact Full.
Qed.
Theorem key_to_nibbles_contents {F} (s t:state 64 F) dst n ret:
has_word s(strlit "out")dst ->has_word s(strlit "n")n ->w2n n+4<dimword 64 ->w2n dst+2*w2n n<=dimword 64 ->
evaluate(function_body guestFn_key_to_nibbles,s)=(Some(panSem.Return ret),t) ->nibble_prefix t dst(2*w2n n).
Proof. intros D N Fit Bound Run;exact(key_to_nibbles_modular s t dst n ret D N Fit ltac:(lia) Run). Qed.
End Qz879.

Module Qz87a.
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
Import Qza8 Qz29b Qz29c Qza7.
Lemma branch_clear_words {F} (s z:state 64 F) base pc ls sh value :
code s=guest_table ->lookup_code (code s)(strlit "memzero")[ValWord base;ValWord(n2w 176)]=Some(pc,(ls,sh)) ->
aligned 3 base ->w2n base+176<=dimword 64 ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->zero_words_before z base 22.
Proof.
intros C L A room clear;unfold lookup_code in L;rewrite C,memzero_lookup_region in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
intros j J;refine(zeroed_word_range 176 _ z base value ltac:(vm_compute;reflexivity) eq_refl _ _ A room clear j J).
all:unfold has_word;change (locals(set_locals _ _)) with (FEMPTY |+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w 176)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem new_branch_fields {F} (s t:state 64 F) base value :
code s=guest_table -> FLOOKUP (globals s) (strlit "heap_ptr")=Some(ValWord base) ->
w2n base<=w2n heap_limit -> aligned 3 base ->
evaluate(function_body guestFn_node_new_branch,s)=(Some(panSem.Return value),t) ->
memory t base=panSem.Word(n2w 3) /\forall j,0<j<22 ->memory t(base+n2w(8*j))%w=panSem.Word(n2w 0).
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
pose proof(branch_clear_words nd z base pc ls sh ret Cn L aligned_base room clear) as Zero.
set(after:=set_locals(locals nd)z) in tail.
assert(W:has_word after(strlit "nd")base) by(unfold has_word,after,nd;cbn [set_locals set_var locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(fs:=[(n2w 0:word64,field_literal(n2w 3))]).
assert(V:forall off f,In(off,f)fs ->exists v,field_value after f=Some(Val v)) by(intros off f [Pair|[]];injection Pair as E1 E2;subst off f;eexists;reflexivity).
pose proof(constructor_word_sound (strlit "nd")fs after v base value W V tail) as Read.
cbn [fs constructor_word field_value] in Read;rewrite (proj1 WORD_ADD_0) in Read.
split.
- specialize(Read base);destruct(decide(base=base));[now injection Read|contradiction].
- intros j J;specialize(Read(base+n2w(8*j))%w);destruct(decide _) as [Eq|Ne].
+ apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by lia;lia.
+ change(memory after(base+n2w(8*j))%w) with(memory z(base+n2w(8*j))%w) in Read;rewrite(Zero j ltac:(lia)) in Read;now injection Read.
Qed.
End Qz87a.

Module Qz87b.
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

Import Qz87a Qz328 Qz875 Qz2a0 Qz878 Qz876 Qz436 Qza8.
Import Qz2ff Qz1a3 ProtectedGlobal Qz2a5 Qz1d Qz5e2 Qz400.
Definition split_body:=function_body guestFn__create_branch_from_two_leaves.
End Qz87b.

Module Qz87c.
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
Definition nibble_slice {F} (s:state 64 F) (key len:word64)(floor:N):=
w2n key+w2n len<=floor /\nibble_prefix s key(w2n len).


Lemma nibble_slice_suffix {F} (s:state 64 F) key len floor off:
floor<dimword 64 ->nibble_slice s key len floor ->off<=w2n len ->
nibble_slice s (key+n2w off)%w (n2w(w2n len-off)) floor.
Proof.
intros Bound (Fit & Bytes) Off;unfold nibble_slice;rewrite w2n_n2w,N.mod_small by lia;rewrite frame_slot_offset by lia.
split;[lia|intros i I;replace ((key+n2w off)+n2w i)%w with (key+n2w(off+i))%w;[apply Bytes;lia|rewrite <-word_add_n2w;word_ring]].
Qed.
Theorem converted_key_slice {F} (s t:state 64 F) dst n floor ret:
has_word s(strlit "out")dst ->has_word s(strlit "n")n ->w2n n+4<dimword 64 ->
w2n dst+2*w2n n<=floor ->floor<dimword 64 ->
evaluate(function_body guestFn_key_to_nibbles,s)=(Some(panSem.Return ret),t) ->
nibble_slice t dst(n2w(2*w2n n))floor.
Proof.
intros D N Fit Cap Lim Run;unfold nibble_slice;rewrite w2n_n2w,N.mod_small by lia.
split;[exact Cap|exact(key_to_nibbles_contents s t dst n ret D N Fit ltac:(lia) Run)].
Qed.
End Qz87c.

Module Qz87d.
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
Definition nibble_output_call src len dest:prog 64:=panLang.Call(Some(None,None))(strlit "key_to_nibbles")[src;len;dest].
Lemma converted_output_call {F} (s t:state 64 F) src size dest n dst floor:
code s=guest_table ->eval s size=Some(ValWord n) ->eval s dest=Some(ValWord dst) ->
w2n n+4<dimword 64 ->w2n dst+2*w2n n<=floor ->floor<dimword 64 ->
evaluate(nibble_output_call src size dest,s)=(None,t) ->
nibble_slice t dst(n2w(2*w2n n))floor /\globals t=globals s /\locals t=locals s.
Proof.
intros C N D Fit Room Limit Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as (vs & pc & ls & sh & ret & z & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite N,D in Args;destruct(eval s src) as [v|] eqn:Read;[injection Args as <-|discriminate].
assert(Decl:FLOOKUP guest_table(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_key_to_nibbles,One))) by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "key_to_nibbles")[v;ValWord n;ValWord dst]=Some(pc,(ls,sh))) in Look.
rewrite C in Look;unfold lookup_code in Look;rewrite Decl in Look. destruct(_ && _)%bool in Look. 2:discriminate Look. injection Look as E1 E2 E3. subst pc ls sh.
lazymatch type of Body with evaluate(_,?x)=_=>set(entry:=x) in Body end.
assert(Keys:has_word entry(strlit "out")dst /\has_word entry(strlit "n")n).
{ unfold entry,has_word;cbn [set_locals locals ZIP MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
destruct Keys as (Out & Count);split;[exact(converted_key_slice entry z dst n floor ret Out Count Fit Room Limit Body)|].
exact(conj(proj1(nibble_output_range entry z dst n ret Out Count Fit ltac:(lia) Body))eq_refl).
Qed.
End Qz87d.

Module Qz87e.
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
Definition key_count hashed:exp 64:=if hashed:bool then panLang.Const(n2w 32) else Var Local(strlit "klen").
Definition key_capacity hashed:exp 64:=if hashed:bool then panLang.Const(n2w 64) else Panop Mul[panLang.Const(n2w 2);Var Local(strlit "klen")].
Definition encode_buffer hashed key src:prog 64:=DecCall key One(strlit "alloc")[key_capacity hashed]
(Seq(nibble_output_call src(key_count hashed)(Var Local key))
(panLang.Return(panLang.RStruct[Var Local key;key_capacity hashed]))).
Definition key_words hashed (n:word64):=if hashed:bool then 32 else w2n n.
Lemma key_size_eval {F} (s:state 64 F) hashed n:has_word s(strlit "klen")n ->
eval s(key_count hashed)=Some(ValWord(n2w(key_words hashed n))) /\eval s(key_capacity hashed)=Some(ValWord(n2w(2*key_words hashed n))).
Proof.
intros L;destruct hashed;[split;reflexivity|]. cbn [key_words key_count key_capacity eval extra.OPT_MMAP];rewrite n2w_w2n,L.
split;[reflexivity|cbn [ValWord andb list.EVERY forallb List.map pan_op option_map option.OPTION_BIND];rewrite L;change(Some(ValWord(n2w 2*n)%w)=Some(ValWord(n2w(2*w2n n))));rewrite <-word_mul_n2w,n2w_w2n;reflexivity].
Qed.
Definition encoded_key {F} (s:state 64 F) hp (bytes:N) (ret:panSem.v 64):=
let n:=n2w bytes:word64 in let next:=heap_next hp n in
ret=panSem.RStruct[ValWord hp;ValWord n] /\FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord next) /\
w2n next<=w2n heap_limit /\nibble_slice s hp n(w2n next).
Theorem encode_buffer_result {F} (s t:state 64 F) hp n hashed key src ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "klen")n ->key<>strlit "klen" ->2*key_words hashed n+4<dimword 64 ->
evaluate(encode_buffer hashed key src,s)=(Some(panSem.Return ret),t) ->encoded_key t hp(2*key_words hashed n)ret.
Proof.
intros C Hp Lim L Diff Bound Run;set(count:=key_words hashed n) in *;set(bytes:=2*count) in *.
destruct(key_size_eval s hashed n L) as (_ & Size);destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & rv & z & u & Args & Look & Alloc & Tail & ->).
cbn [extra.OPT_MMAP] in Args;rewrite Size in Args;injection Args as <-.
pose proof(evaluate_code_invariant _ _ _ _ Alloc) as Cz.
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w bytes)]=Some(pc,(ls,sh))) in Look.
rewrite C in Look;unfold lookup_code in Look;rewrite alloc_lookup_fields in Look. destruct(_ && _)%bool in Look. 2:discriminate Look. injection Look as E1 E2 E3. subst pc ls sh.
apply(heap_alloc_return _ _ (n2w bytes) _) in Alloc;[|exact C|unfold has_word;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w bytes:word64)))(strlit "n")=Some(ValWord(n2w bytes)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as (base & Old & Room & Cap & -> & _ & G);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in Old;rewrite Hp in Old;injection Old as <-.
specialize(Room Lim);rewrite w2n_n2w,N.mod_small in Room by lia.
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st) in Tail end.
assert(Keys:has_word entry key hp /\has_word entry(strlit "klen")n).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as (K & Le);destruct(key_size_eval entry hashed n Le) as (Count & _).
destruct(returning_sequence (nibble_output_call src(key_count hashed)(Var Local key)) _ entry u ret eq_refl Tail) as (y & Call & End).
assert(W:w2n(n2w count:word64)=count) by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold bytes in Bound;lia]).
destruct(converted_output_call entry y src _ (Var Local key)(n2w count)hp (w2n(heap_next hp(n2w bytes))) (eq_trans Cz C) Count K ltac:(rewrite W;unfold bytes in Bound;lia) ltac:(rewrite W;exact Room) (w2n_lt _) Call) as (Slice & Gl & Loc).
assert(YK:has_word y key hp) by(unfold has_word;rewrite Loc;exact K).
assert(YL:has_word y(strlit "klen")n) by(unfold has_word;rewrite Loc;exact Le).
destruct(key_size_eval y hashed n YL) as (_ & Bytes).
rewrite evaluate_eqn in End;cbn [evaluate_body eval extra.OPT_MMAP] in End;rewrite YK,Bytes in End.
cbn [option.OPTION_BIND] in End;destruct(_<=?_) in End;[injection End as <- <-|discriminate].
unfold encoded_key;fold count bytes;split;[reflexivity|split;[change(FLOOKUP(globals y)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w bytes))));rewrite Gl;change(globals entry) with(globals z);rewrite G,FLOOKUP_UPDATE;reflexivity|split;[exact Cap|rewrite W in Slice;exact Slice]]].
Qed.
End Qz87e.

Module Qz87f.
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
Definition secure_key_guard:=match function_body guestFn_mpt_nibble_key with Seq(If g _ _) _=>g|_=>panLang.Const(n2w 0) end.
Definition key_hash_call:prog 64:=panLang.Call(Some(None,None))(strlit "keccak256")[Var Local(strlit "key");Var Local(strlit "klen");Var Global(strlit "mpt_hash_scratch")].
Definition encode_hash_key:=encode_buffer true(strlit "nb")(Var Global(strlit "mpt_hash_scratch")).
Definition encode_plain_key:=encode_buffer false(strlit "nb2")(Var Local(strlit "key")).
Example key_conversion_cases:function_body guestFn_mpt_nibble_key=Seq(If secure_key_guard(Seq key_hash_call encode_hash_key)panLang.Skip)encode_plain_key.
Proof. reflexivity. Qed.
Lemma encode_cannot_fall {F} (s t:state 64 F) mode k src:evaluate(encode_buffer mode k src,s)<>(None,t).
Proof.
intro Run;destruct(normal_bind _ _ _ _ _ _ _ Run) as (vs & b & ls & sh & v & z & u & _ & _ & _ & Tail & _).
destruct(seq_done _ _ _ _ Tail) as (y & Call & R).
rewrite evaluate_eqn in R;cbn [evaluate_body] in R;destruct(eval y _) as [w|];[destruct(_<=?_)|];discriminate.
Qed.
Example key_hash_preserves_heap:call_global_check (strlit "heap_ptr")(preserves_key(strlit "heap_ptr")16)key_hash_call=true.
Proof. vm_compute;reflexivity. Qed.
Theorem trie_key_encoding {F} (s t:state 64 F) hp n ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "klen")n ->2*w2n n+4<dimword 64 ->
evaluate(function_body guestFn_mpt_nibble_key,s)=(Some(panSem.Return ret),t) ->
exists hashed,w2n hp+2*key_words hashed n<=w2n(heap_next hp(n2w(2*key_words hashed n))) /\
encoded_key t hp(2*key_words hashed n)ret /\exists cond,eval s secure_key_guard=Some(ValWord cond) /\hashed=negb(bool_decide(cond=n2w 0)).
Proof.
intros Code Hp Lim N Fit Run;rewrite key_conversion_cases in Run.
rewrite(evaluate_eqn(Seq _ _)) in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _)) in Run;cbn [evaluate_body] in Run;destruct(eval s secure_key_guard) as [[[cond]| | ]|] eqn:Guard;try discriminate Run.
destruct(negb(bool_decide(cond=n2w 0))) eqn:Mode.
- destruct(evaluate(Seq key_hash_call encode_hash_key,s)) as [[r|] u] eqn:Secure.
2:{ destruct(seq_done _ _ _ _ Secure) as (z & Hash & Rest);exfalso;exact(encode_cannot_fall z u _ _ _ Rest). }
injection Run as -> ->;destruct(returning_sequence key_hash_call _ s t ret eq_refl Secure) as (z & Hash & Enc).
pose proof(full_globals_sound _ _ (preserves_key_sound _ 16) key_hash_call key_hash_preserves_heap s z None Code Hash) as GH.
assert(K:has_word z(strlit "klen")n) by(unfold has_word;rewrite(framed_sound _ key_hash_call eq_refl s z None Hash Logic.I);exact N).
pose proof(encode_buffer_result z t hp n true (strlit "nb")(Var Global(strlit "mpt_hash_scratch"))ret (eq_trans(evaluate_code_invariant _ _ _ _ Hash)Code) (eq_trans GH Hp) Lim K ltac:(discriminate) ltac:(vm_compute;reflexivity) Enc) as Data.
exists true;split;[destruct Data as (_ & _ & _ & A & _);exact A|split;[exact Data|exists cond;auto]].
- rewrite(evaluate_eqn panLang.Skip) in Run;cbn [evaluate_body] in Run.
pose proof(encode_buffer_result s t hp n false (strlit "nb2")(Var Local(strlit "key"))ret Code Hp Lim N ltac:(discriminate) Fit Run) as Data.
exists false;split;[destruct Data as (_ & _ & _ & A & _);cbn [key_words] in A;rewrite w2n_n2w,(N.mod_small (2*w2n n)) in A by lia;exact A|split;[exact Data|exists cond;auto]].
Qed.
End Qz87f.
